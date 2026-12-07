(******************************************************************************
 *                                  OxCaml                                    *
 * -------------------------------------------------------------------------- *
 *                               MIT License                                  *
 *                                                                            *
 * Copyright (c) 2026 Jane Street Group LLC                                   *
 * opensource-contacts@janestreet.com                                         *
 *                                                                            *
 * Permission is hereby granted, free of charge, to any person obtaining a    *
 * copy of this software and associated documentation files (the "Software"), *
 * to deal in the Software without restriction, including without limitation  *
 * the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
 * and/or sell copies of the Software, and to permit persons to whom the      *
 * Software is furnished to do so, subject to the following conditions:       *
 *                                                                            *
 * The above copyright notice and this permission notice shall be included    *
 * in all copies or substantial portions of the Software.                     *
 *                                                                            *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
 * THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
 * FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
 * DEALINGS IN THE SOFTWARE.                                                  *
 ******************************************************************************)

(* Rules of the way up, in the model, for a [Let_cont] whose handler loses
   parameters and gains extra ones. Each definition here whose name has
   [masked] follows the one of FlambdaModelLetContExtraSpec.v whose name has
   [extra], with three changes. [rebuilt_under] (FlambdaModelExitsSpec.v)
   relates a term to its rebuilt term, and [answers] say how the rebuilt term
   may end where the term leaves. README.md explains the terms model, the way
   up and in range.

   (a) A second mask, over the extra parameters: the rebuilt handler has the
   parameters that the first mask keeps and the extra parameters that the
   second keeps, interleaved by [at_places] (FlambdaModelLetContExtraSpec.v),
   and it does not use a dropped extra parameter ([mask_fits]).
   (b) The handler of the term may use an extra parameter, if its free
   variables have the same values with the extra parameters bound as without
   them ([handler_reads_same]).
   (c) [passes], which says what values may be passed for the extra
   parameters at an exit, also takes the variables from which the term runs,
   so that an extra value may be a function of the values where the
   [Let_cont] starts.

   By readings of the compiler's text of Simplify, an extra parameter for
   aliases may be a variable that the term binds already, passed as itself at
   every application, and the parameters that the n-way join adds are tied by
   the handler's environment to variables in scope where the [Let_cont]
   starts. The way down is in FlambdaModelLetContExtraDownSpec.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaNominalSpec FlambdaUnusedParamsSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelLetContExtraSpec.
Import ListNotations.

(* ======================================================================== *)
(* What the handler of the term uses, and what may be passed                *)
(* ======================================================================== *)

(* Each free variable of [handler] has the same lookup in [all_vars] as in
   [handler_vars]. *)
Definition handler_reads_same (handler : expr) (handler_vars all_vars : env)
    : Prop :=
  ∀ y : variable,
    var_free_in_expr y handler -> lookup y all_vars = lookup y handler_vars.

(* If no extra parameter is free in the handler, binding the extra parameters
   gives [handler_reads_same]. *)
Definition handler_reads_same_new_statement : Prop :=
  ∀ (extra : list variable) (extras : list value) (handler : expr)
    (handler_vars all_vars : env),
    (∀ z : variable, z ∈ extra -> ~ var_free_in_expr z handler) ->
    bind_params extra extras handler_vars = Some all_vars ->
    handler_reads_same handler handler_vars all_vars.

(* [passes] says the same at the variables of a handler with these parameters
   bound as at the variables where the handler is defined, as
   [answers_stable] (FlambdaModelExitsSpec.v) says of answers. *)
Definition passes_stable (params : list variable)
    (passes : env -> exit_world -> list value -> Prop) : Prop :=
  ∀ (vars handler_vars : env) (vs : list value),
    bind_params params vs vars = Some handler_vars ->
    ∀ (w : exit_world) (extras : list value),
      passes handler_vars w extras <-> passes vars w extras.

(* For a given exit and extra values, [passes] depends only on the values of
   the variables that satisfy [read]: what it permits at one environment, it
   permits at any that gives those variables the same values. *)
Definition passes_reads (read : variable -> Prop)
    (passes : env -> exit_world -> list value -> Prop) : Prop :=
  ∀ vars vars' : env,
    (∀ y : variable, read y -> lookup y vars = lookup y vars') ->
    ∀ (w : exit_world) (extras : list value),
      passes vars w extras -> passes vars' w extras.

(* A [passes] that depends on no parameter says the same with the parameters
   bound. *)
Definition passes_stable_reads_statement : Prop :=
  ∀ (read : variable -> Prop) (params : list variable)
    (passes : env -> exit_world -> list value -> Prop),
    passes_reads read passes ->
    (∀ y : variable, read y -> y ∉ params) ->
    passes_stable params passes.

(* ======================================================================== *)
(* A [Let_cont] that is not recursive                                       *)
(* ======================================================================== *)

(* [after], except at the exits by [k]. At such an exit that [metadata]
   accepts, the rebuilt term leaves as [world_at_places] gives, from [mask],
   [places] and the part that [extra_mask] keeps of some values that [passes]
   permits at the variables of the start; at one that it does not, any
   ending is permitted. *)
(* CR-someday mshinwell: [answers_masked_at] gives [passes] the variables
   where the run starts. The rules of this file are not shown to cover an
   extra argument bound in the body whose value neither those variables nor
   the exit fixes. *)
Definition answers_masked_at (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (extra_mask : option (list bool))
    (passes : env -> exit_world -> list value -> Prop) (after : answers)
    : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if Pos.eqb (exit_cont w) k
    then
      (* CR-someday mshinwell: At an exit by [k] that [metadata] does not
         accept, these answers permit any ending, so
         [apply_cont_masked_at_statement] does not constrain the rebuilt
         application there. *)
      accepts metadata w ->
      ∃ extras : list value,
        passes vars w extras
        ∧ o
          = Leaves
              (world_at_places mask places (keep_all_or extra_mask extras) w)
    else after vars w o.

(* This statement unfolds [answers_masked_at] at the exits by [k] and at the
   others, so that proofs need not. *)
Definition masked_at_parts_statement : Prop :=
  ∀ (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (extra_mask : option (list bool))
    (passes : env -> exit_world -> list value -> Prop) (after : answers)
    (vars : env) (w : exit_world) (o : ending),
    (exit_cont w = k ->
     answers_masked_at k metadata mask places extra_mask passes after vars w o
     <-> (accepts metadata w ->
          ∃ extras : list value,
            passes vars w extras
            ∧ o
              = Leaves
                  (world_at_places mask places
                     (keep_all_or extra_mask extras) w)))
    ∧ (exit_cont w <> k ->
       answers_masked_at k metadata mask places extra_mask passes after vars
         w o
       <-> after vars w o).

(* [answers_masked_at] keeps [answers_avoid], [answers_stable] where
   [passes_stable] holds, and [answers_fail_any]: this and the next two. *)
Definition masked_at_avoid_statement : Prop :=
  ∀ (k k0 : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (extra_mask : option (list bool))
    (passes : env -> exit_world -> list value -> Prop) (after : answers),
    answers_avoid k after ->
    answers_avoid k
      (answers_masked_at k0 metadata mask places extra_mask passes after).

Definition masked_at_stable_statement : Prop :=
  ∀ (params : list variable) (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (extra_mask : option (list bool))
    (passes : env -> exit_world -> list value -> Prop) (after : answers),
    passes_stable params passes ->
    answers_stable params after ->
    answers_stable params
      (answers_masked_at k metadata mask places extra_mask passes after).

Definition masked_at_fail_any_statement : Prop :=
  ∀ (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (extra_mask : option (list bool))
    (passes : env -> exit_world -> list value -> Prop) (after : answers),
    answers_fail_any after ->
    answers_fail_any
      (answers_masked_at k metadata mask places extra_mask passes after).

(* The rebuilt application of [k] takes arguments from the masked list and
   [extra_args] as [places] directs, stopping when [places] or the next
   required list runs out. The statement assumes that at every start under
   [tenv], in range and with closed static code, where the handler accepts
   the values of the arguments, [extra_args] give the part that [extra_mask]
   keeps of some values that [passes] permits. *)
Definition apply_cont_masked_at_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (extra_mask : option (list bool))
    (passes : env -> exit_world -> list value -> Prop) (ac : apply_cont)
    (extra_args : list simple),
    (∀ (statics : static_env) (hp : heap) (rd : read_record)
       (vars valuation : env) (vs : list value),
      starts good tenv statics vars valuation ->
      static_code_closed statics ->
      start_in_range (Apply_cont ac) vars statics hp ->
      eval_simples vars (ac_args ac) = Some vs ->
      accepts metadata (Exit_world (ac_continuation ac) vs statics hp rd) ->
      ∃ extras : list value,
        passes vars (Exit_world (ac_continuation ac) vs statics hp rd) extras
        ∧ eval_simples vars extra_args
          = Some (keep_all_or extra_mask extras)) ->
    rebuilt_under good tenv
      (answers_masked_at (ac_continuation ac) metadata mask places extra_mask
         passes after)
      (Apply_cont ac)
      (Apply_cont
         (Apply_cont_expr (ac_continuation ac)
            (at_places places (keep_all_or mask (ac_args ac)) extra_args)
            (ac_trap_action ac))).

(* Every exit by [k] of a run of [e] from a [good] start under [tenv], in
   range and with closed static code, admits [target] for a handler with
   [params], [metadata], the body [handler] and the extra parameters [extra].
   If the handler accepts the values of the exit and [params] can be bound to
   them, [passes] permits some extra values. Any that it permits are in range,
   and with [params] bound to the values of the exit and [extra] to the extra
   values, a run starts under [target] at a [good'] valuation and
   [handler_reads_same] holds. *)
(* CR-someday mshinwell: An added [Let] whose [Simple] is an extra argument
   for aliases of another continuation has no statement of this folder that
   gives the value of that [Simple] at each entry. *)
Definition exits_admit_masked
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (e : expr) (k : continuation)
    (params : list variable) (metadata : handler_metadata) (handler : expr)
    (extra : list variable)
    (passes : env -> exit_world -> list value -> Prop)
    (target : Typing_env.t) : Prop :=
  ∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (w : exit_world) (handler_vars valuation : env),
    starts good tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range e vars statics hp ->
    exits_world (alone e vars statics hp rd) w ->
    exit_cont w = k ->
    map kind_of_value (exit_values w) = hm_params_kinds metadata ->
    values_of_subkinds (exit_statics w) (exit_values w)
      (hm_params_subkinds metadata)
    = true ->
    bind_params params (exit_values w) vars = Some handler_vars ->
    (∃ extras : list value, passes vars w extras)
    ∧ ∀ extras : list value,
        passes vars w extras ->
        forallb value_in_range extras = true
        ∧ ∃ all_vars valuation' : env,
            bind_params extra extras handler_vars = Some all_vars
            ∧ starts good' target (exit_statics w) all_vars valuation'
            ∧ handler_reads_same handler handler_vars all_vars.

(* This is the rule of the way up for a [Let_cont] that is not recursive, as
   [let_cont_extra_rebuilt_statement] of FlambdaModelLetContExtraSpec.v with
   the three changes of the head: the second mask, [exits_admit_masked] for
   the entries, and [passes] at the variables of the start. *)
Definition let_cont_masked_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (after : answers) (k : continuation)
    (params : list variable) (metadata metadata' : handler_metadata)
    (mask : option (list bool)) (places : list bool) (extra : list variable)
    (extra_mask : option (list bool))
    (passes : env -> exit_world -> list value -> Prop)
    (handler handler' body body' : expr),
    code_closed body = true ->
    code_closed body' = true ->
    answers_avoid k after ->
    answers_stable (params ++ extra) after ->
    mask_fits mask params handler' ->
    mask_fits extra_mask extra handler' ->
    places_fit places (length (keep_all_or mask params))
      (length (keep_all_or extra_mask extra)) ->
    (∀ z : variable, z ∈ extra -> z ∉ params) ->
    (∀ (vars : env) (w : exit_world) (extras : list value),
      accepts metadata w ->
      passes vars w extras ->
      accepts metadata'
        (world_at_places mask places (keep_all_or extra_mask extras) w)) ->
    exits_admit_masked good good' tenv body k params metadata handler extra
      passes target ->
    rebuilt_under good tenv
      (answers_masked_at k metadata mask places extra_mask passes after) body
      body' ->
    rebuilt_under good' target after handler handler' ->
    rebuilt_under good tenv after
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k
         (Handler
            (at_places places (keep_all_or mask params)
               (keep_all_or extra_mask extra))
            metadata' handler')
         body').

(* ======================================================================== *)
(* A recursive [Let_cont]                                                   *)
(* ======================================================================== *)

(* [after], except at the exits by a continuation of [ks]. At every such exit
   the rebuilt term leaves as [world_at_places] gives, from the masks and
   places of that continuation and some values that its [passes_at]
   permits. *)
Definition answers_masked_among
    (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (extra_mask_at : continuation -> option (list bool))
    (passes_at : continuation -> env -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers) : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if among (exit_cont w) ks
    then
      ∃ extras : list value,
        passes_at (exit_cont w) vars w extras
        ∧ o
          = Leaves
              (world_at_places (mask_at (exit_cont w))
                 (places_at (exit_cont w))
                 (keep_all_or (extra_mask_at (exit_cont w)) extras) w)
    else after vars w o.

(* This statement unfolds [answers_masked_among] at the exits by [ks] and at
   the others, so that proofs need not. *)
Definition masked_among_parts_statement : Prop :=
  ∀ (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (extra_mask_at : continuation -> option (list bool))
    (passes_at : continuation -> env -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers) (vars : env)
    (w : exit_world) (o : ending),
    (among (exit_cont w) ks = true ->
     answers_masked_among mask_at places_at extra_mask_at passes_at ks after
       vars w o
     <-> ∃ extras : list value,
           passes_at (exit_cont w) vars w extras
           ∧ o
             = Leaves
                 (world_at_places (mask_at (exit_cont w))
                    (places_at (exit_cont w))
                    (keep_all_or (extra_mask_at (exit_cont w)) extras) w))
    ∧ (among (exit_cont w) ks = false ->
       answers_masked_among mask_at places_at extra_mask_at passes_at ks
         after vars w o
       <-> after vars w o).

(* [answers_masked_among] keeps [answers_avoid], [answers_stable] where
   [passes_stable] holds for each continuation of [ks], and
   [answers_fail_any]: this and the next two. *)
Definition masked_among_avoid_statement : Prop :=
  ∀ (k : continuation) (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (extra_mask_at : continuation -> option (list bool))
    (passes_at : continuation -> env -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers),
    answers_avoid k after ->
    answers_avoid k
      (answers_masked_among mask_at places_at extra_mask_at passes_at ks
         after).

Definition masked_among_stable_statement : Prop :=
  ∀ (params : list variable) (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (extra_mask_at : continuation -> option (list bool))
    (passes_at : continuation -> env -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers),
    (∀ k : continuation,
      among k ks = true -> passes_stable params (passes_at k)) ->
    answers_stable params after ->
    answers_stable params
      (answers_masked_among mask_at places_at extra_mask_at passes_at ks
         after).

Definition masked_among_fail_any_statement : Prop :=
  ∀ (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (extra_mask_at : continuation -> option (list bool))
    (passes_at : continuation -> env -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers),
    answers_fail_any after ->
    answers_fail_any
      (answers_masked_among mask_at places_at extra_mask_at passes_at ks
         after).

(* As [apply_cont_masked_at_statement], for an application of a continuation
   of [ks]; but here [extra_args] must have such values at every start where
   the arguments have values, whether or not the handler accepts them. *)
Definition apply_cont_masked_among_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (extra_mask_at : continuation -> option (list bool))
    (passes_at : continuation -> env -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers) (ac : apply_cont)
    (extra_args : list simple),
    among (ac_continuation ac) ks = true ->
    (∀ (statics : static_env) (hp : heap) (rd : read_record)
       (vars valuation : env) (vs : list value),
      starts good tenv statics vars valuation ->
      static_code_closed statics ->
      start_in_range (Apply_cont ac) vars statics hp ->
      eval_simples vars (ac_args ac) = Some vs ->
      ∃ extras : list value,
        passes_at (ac_continuation ac) vars
          (Exit_world (ac_continuation ac) vs statics hp rd) extras
        ∧ eval_simples vars extra_args
          = Some (keep_all_or (extra_mask_at (ac_continuation ac)) extras)) ->
    rebuilt_under good tenv
      (answers_masked_among mask_at places_at extra_mask_at passes_at ks
         after)
      (Apply_cont ac)
      (Apply_cont
         (Apply_cont_expr (ac_continuation ac)
            (at_places (places_at (ac_continuation ac))
               (keep_all_or (mask_at (ac_continuation ac)) (ac_args ac))
               extra_args)
            (ac_trap_action ac))).

(* As [exits_admit_masked], for a handler defined outside [e], under the
   variables [def_vars], over which [e] runs with the variables [bound] bound;
   the parameters and the extra parameters are bound over [def_vars]. If
   [target] is [None], [e] has no such exit. *)
Definition exits_admit_masked_outside
    (good : env -> Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (bound : list variable) (e : expr)
    (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler : expr) (extra : list variable)
    (passes : env -> exit_world -> list value -> Prop)
    (target : option Typing_env.t) : Prop :=
  ∀ (def_vars : env) (bound_values : list value) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) (w : exit_world)
    (handler_vars valuation : env),
    bind_params bound bound_values def_vars = Some vars ->
    starts (good def_vars) tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range e vars statics hp ->
    exits_world (alone e vars statics hp rd) w ->
    exit_cont w = k ->
    map kind_of_value (exit_values w) = hm_params_kinds metadata ->
    values_of_subkinds (exit_statics w) (exit_values w)
      (hm_params_subkinds metadata)
    = true ->
    bind_params params (exit_values w) def_vars = Some handler_vars ->
    match target with
    | Some target_env =>
      (∃ extras : list value, passes vars w extras)
      ∧ ∀ extras : list value,
          passes vars w extras ->
          forallb value_in_range extras = true
          ∧ ∃ all_vars valuation' : env,
              bind_params extra extras handler_vars = Some all_vars
              ∧ starts (good def_vars) target_env (exit_statics w) all_vars
                  valuation'
              ∧ handler_reads_same handler handler_vars all_vars
    (* CR-someday mshinwell: If [target] is [None], the recursive rule
       excludes entries from the body or a handler with an environment when
       the exit values are accepted by [metadata] and bind [params]. *)
    | None => False
    end.

(* The entries of the handlers of a recursive group satisfy
   [exits_admit_masked_outside]: those from the body, which runs under [tenv],
   and those from each handler of the group that has an environment, which
   runs under it with its parameters and all its extra parameters bound. *)
Definition entries_admit_masked
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (target : continuation -> option Typing_env.t)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> env -> exit_world -> list value -> Prop)
    (handlers : list (continuation * continuation_handler)) (body : expr)
    : Prop :=
  ∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler : expr),
    lookup k handlers = Some (Handler params metadata handler) ->
    exits_admit_masked_outside (within good tenv) tenv [] body k params
      metadata handler (extra_at k) (passes_at k) (target k)
    ∧ ∀ (k_from : continuation) (params_from : list variable)
        (metadata_from : handler_metadata) (handler_from : expr)
        (target_from : Typing_env.t),
        lookup k_from handlers
        = Some (Handler params_from metadata_from handler_from) ->
        target k_from = Some target_from ->
        exits_admit_masked_outside (within good tenv) target_from
          (params_from ++ extra_at k_from) handler_from k params metadata
          handler (extra_at k) (passes_at k) (target k).

(* Each handler of the group that has an environment has, in [handlers'], a
   handler of the same continuation whose parameters are those that its two
   masks keep, interleaved by its places. The masks fit it ([mask_fits]); it
   accepts the interleaved values at every exit that the handler of the group
   accepts, for all extra values that [passes_at] permits there; and it is a
   rebuilding of that handler under its environment. *)
Definition handlers_rebuilt_masked
    (good : Typing_env.t -> static_env -> env -> Prop)
    (target : continuation -> option Typing_env.t)
    (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (extra_at : continuation -> list variable)
    (extra_mask_at : continuation -> option (list bool))
    (passes_at : continuation -> env -> exit_world -> list value -> Prop)
    (after : answers)
    (handlers handlers' : list (continuation * continuation_handler)) : Prop :=
  ∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler : expr) (target_env : Typing_env.t),
    lookup k handlers = Some (Handler params metadata handler) ->
    target k = Some target_env ->
    ∃ (metadata' : handler_metadata) (handler' : expr),
      lookup k handlers'
      = Some
          (Handler
             (at_places (places_at k) (keep_all_or (mask_at k) params)
                (keep_all_or (extra_mask_at k) (extra_at k)))
             metadata' handler')
      ∧ mask_fits (mask_at k) params handler'
      ∧ mask_fits (extra_mask_at k) (extra_at k) handler'
      ∧ places_fit (places_at k) (length (keep_all_or (mask_at k) params))
          (length (keep_all_or (extra_mask_at k) (extra_at k)))
      ∧ (∀ z : variable, z ∈ extra_at k -> z ∉ params)
      ∧ (∀ (vars : env) (w : exit_world) (extras : list value),
          accepts metadata w ->
          passes_at k vars w extras ->
          accepts metadata'
            (world_at_places (mask_at k) (places_at k)
               (keep_all_or (extra_mask_at k) extras) w))
      ∧ rebuilt_under good target_env after handler handler'.

(* This is the rule of the way up for a recursive [Let_cont], as
   [let_cont_rec_extra_rebuilt_statement] of FlambdaModelLetContExtraSpec.v
   with the three changes of the head. The body, and each handler that has an
   environment ([handlers_rebuilt_masked]), are rebuilt under
   [answers_masked_among]; the entries satisfy [entries_admit_masked]. *)
Definition let_cont_rec_masked_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (target : continuation -> option Typing_env.t)
    (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (extra_at : continuation -> list variable)
    (extra_mask_at : continuation -> option (list bool))
    (passes_at : continuation -> env -> exit_world -> list value -> Prop)
    (after : answers)
    (handlers handlers' : list (continuation * continuation_handler))
    (body body' : expr),
    code_closed (Let_cont_recursive handlers body) = true ->
    code_closed (Let_cont_recursive handlers' body') = true ->
    (handlers_bind_statics handlers = false ->
     handlers_bind_statics handlers' = false) ->
    (∀ k : continuation,
      lookup k handlers = None -> lookup k handlers' = None) ->
    (∀ k : continuation,
      lookup k handlers' <> None -> answers_avoid k after) ->
    (∀ (k : continuation) (params : list variable)
       (metadata : handler_metadata) (handler : expr),
      lookup k handlers = Some (Handler params metadata handler) ->
      target k <> None ->
      answers_stable (params ++ extra_at k) after) ->
    entries_admit_masked good tenv target extra_at passes_at handlers body ->
    rebuilt_under good tenv
      (answers_masked_among mask_at places_at extra_mask_at passes_at
         (map fst handlers) after)
      body body' ->
    handlers_rebuilt_masked good target mask_at places_at extra_at
      extra_mask_at passes_at
      (answers_masked_among mask_at places_at extra_mask_at passes_at
         (map fst handlers) after)
      handlers handlers' ->
    rebuilt_under good tenv after (Let_cont_recursive handlers body)
      (Let_cont_recursive handlers' body').
