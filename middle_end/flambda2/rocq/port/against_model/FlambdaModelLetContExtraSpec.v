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

(* Rules of the model for the way up of a [Let_cont] whose handler loses
   parameters and gains extra ones, with extra arguments where its
   continuation is applied, as when Simplify unboxes a parameter. They follow
   the rules of FlambdaModelExitsSpec.v; the proofs are in
   FlambdaModelLetContExtraProofs.v. README.md explains the terms model, the
   way up and the way down.

   A rule is given a mask of the parameters that stay ([keep_all_or]), the
   extra parameters, the places that interleave the two ([at_places]), and a
   relation [passes] that gives the values that may be passed for the extra
   parameters at an exit by the continuation. [rebuilt_under] says when a
   term is a rebuilding of another under the answers [after].

   [let_cont_extra_rebuilt_statement] and, for a recursive group,
   [let_cont_rec_extra_rebuilt_statement] conclude that the rebuilt
   [Let_cont] is a rebuilding. They assume that every entry into a handler
   that has an environment starts a run under it with its parameters and
   extra parameters bound, and that no extra parameter of such a handler is
   one of its parameters or free in it. The way down with extra parameters
   is in FlambdaModelLetContExtraDownSpec.v. The account of the compiler's
   text, which the rules do not use, cites simplify/apply_cont_rewrite.ml
   (lines 26 to 32, 69 to 85, 113 to 125, 155 to 240),
   simplify/continuation_extra_params_and_args.ml (18 to 22),
   simplify/unboxing/unboxing_epa.ml (60 to 82) and
   simplify/unboxing/build_unboxing_denv.ml (20 to 59, 198 to 290). *)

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
  FlambdaModelTagsSpec FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The places of the parameters that stay and of the extra ones             *)
(* ======================================================================== *)

(* [at_places] takes, at each place, the next element of [kept] where the
   place is [true] and the next element of [extras] where it is [false]. It
   stops early where the list to take from is empty. *)
Fixpoint at_places {A : Type} (places : list bool) (kept extras : list A)
    : list A :=
  match places with
  | [] => []
  | true :: places =>
    match kept with
    | a :: kept => a :: at_places places kept extras
    | [] => []
    end
  | false :: places =>
    match extras with
    | a :: extras => a :: at_places places kept extras
    | [] => []
    end
  end.

(* The places are those of [kept] parameters that stay and [extra] extra
   ones. *)
Definition places_fit (places : list bool) (kept extra : nat) : Prop :=
  length (filter (fun place : bool => place) places) = kept
  ∧ length (filter negb places) = extra.

(* The exit world [w] with the values that the mask keeps and the extra
   values [extras], at their places. *)
Definition world_at_places (mask : option (list bool)) (places : list bool)
    (extras : list value) (w : exit_world) : exit_world :=
  world_with (at_places places (keep_all_or mask (exit_values w)) extras) w.

(* ======================================================================== *)
(* A [Let] of a new variable before a rebuilt term                          *)
(* ======================================================================== *)

(* From every start under [tenv] with closed static code and with its
   variables, static environment and heap in range, [d] has a value of the
   kind [kind], in range, and leaves the heap and the record as they are. *)
Definition named_gives_value
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (kind : flambda_kind) (d : named) : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record)
    (vars valuation : env),
    starts good tenv statics vars valuation ->
    static_code_closed statics ->
    env_in_range vars ->
    statics_in_range statics ->
    heap_in_range hp ->
    ∃ v : value,
      exec_named statics hp rd vars d = Some (v, hp, rd)
      ∧ kind_of_value v = kind
      ∧ value_in_range v = true.

(* The way up of a [Let] of a new variable [x] put before a rebuilt term.
   The term [e'] is rebuilt under an environment [tenv'] at which a run
   starts with [x] bound to the value of [d] ([let_starts]). *)
Definition let_new_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (after : answers) (x : variable)
    (kind : flambda_kind) (d : named) (e e' : expr),
    ~ var_free_in_expr x e ->
    named_gives_value good tenv kind d ->
    let_starts good good' tenv x kind d tenv' ->
    answers_stable [x] after ->
    rebuilt_under good' tenv' after e e' ->
    rebuilt_under good tenv after e (Let x kind d e').

(* ======================================================================== *)
(* A [Let_cont] that is not recursive                                       *)
(* ======================================================================== *)

(* [after], but at the exits by [k], as [answers_kept_at] of
   FlambdaModelExitsSpec.v: where the handler accepts the values of the exit,
   the rebuilt term leaves by [k] with the values that the mask keeps and, at
   their places, some values that may be passed for that exit; where it does
   not, every ending is permitted. *)
Definition answers_extra_at (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (passes : exit_world -> list value -> Prop) (after : answers) : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if Pos.eqb (exit_cont w) k
    then
      (* CR-someday mshinwell: At an exit by [k] whose values the handler
         does not accept, every ending of the rebuilt term is permitted. *)
      accepts metadata w ->
      ∃ extras : list value,
        passes w extras ∧ o = Leaves (world_at_places mask places extras w)
    else after vars w o.

(* The two cases of [answers_extra_at], stated so that proofs need not
   unfold it. *)
Definition extra_at_parts_statement : Prop :=
  ∀ (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (passes : exit_world -> list value -> Prop) (after : answers)
    (vars : env) (w : exit_world) (o : ending),
    (exit_cont w = k ->
     answers_extra_at k metadata mask places passes after vars w o
     <-> (accepts metadata w ->
          ∃ extras : list value,
            passes w extras
            ∧ o = Leaves (world_at_places mask places extras w)))
    ∧ (exit_cont w <> k ->
       answers_extra_at k metadata mask places passes after vars w o
       <-> after vars w o).

(* [answers_extra_at] keeps the three properties of answers:
   [answers_avoid], [answers_stable] and [answers_fail_any]. *)
Definition extra_at_avoid_statement : Prop :=
  ∀ (k k0 : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (passes : exit_world -> list value -> Prop) (after : answers),
    answers_avoid k after ->
    answers_avoid k (answers_extra_at k0 metadata mask places passes after).

Definition extra_at_stable_statement : Prop :=
  ∀ (params : list variable) (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (passes : exit_world -> list value -> Prop) (after : answers),
    answers_stable params after ->
    answers_stable params
      (answers_extra_at k metadata mask places passes after).

Definition extra_at_fail_any_statement : Prop :=
  ∀ (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (passes : exit_world -> list value -> Prop) (after : answers),
    answers_fail_any after ->
    answers_fail_any (answers_extra_at k metadata mask places passes after).

(* The rule of an application of [k]. The premise asks, from every start
   under [tenv] in range with closed static code at which the handler accepts
   the values of the arguments, that [extra_args] have values that may be
   passed for that exit. *)
(* CR-someday mshinwell: [apply_cont_extra_at_statement] and
   [apply_cont_extra_among_statement] rebuild an application of the continuation
   only as an [Apply_cont] with its extra arguments, so they leave out an
   application that is rebuilt as something else, such as one whose extra
   arguments are invalid. *)
(* CR-someday mshinwell: A call that returns to the continuation has no rule
   here or in FlambdaModelLetContExtraMaskedSpec.v that passes extra arguments
   at its return. *)
Definition apply_cont_extra_at_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (passes : exit_world -> list value -> Prop) (ac : apply_cont)
    (extra_args : list simple),
    (∀ (statics : static_env) (hp : heap) (rd : read_record)
       (vars valuation : env) (vs : list value),
      starts good tenv statics vars valuation ->
      static_code_closed statics ->
      start_in_range (Apply_cont ac) vars statics hp ->
      eval_simples vars (ac_args ac) = Some vs ->
      accepts metadata (Exit_world (ac_continuation ac) vs statics hp rd) ->
      ∃ extras : list value,
        eval_simples vars extra_args = Some extras
        ∧ passes (Exit_world (ac_continuation ac) vs statics hp rd) extras) ->
    rebuilt_under good tenv
      (answers_extra_at (ac_continuation ac) metadata mask places passes
         after)
      (Apply_cont ac)
      (Apply_cont
         (Apply_cont_expr (ac_continuation ac)
            (at_places places (keep_all_or mask (ac_args ac)) extra_args)
            (ac_trap_action ac))).

(* [exits_admit] of FlambdaModelExitsSpec.v, with the extra parameters
   [extra]. When [e] runs alone from a start under [tenv] in range with
   closed static code and exits by [k] with values that the handler accepts
   and that [params] can bind, some values may be passed; and each list that
   may be passed is in range and, with [extra] bound to it, starts a run under
   [target] with a valuation that is [good']. *)
Definition exits_admit_extra
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (e : expr) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (extra : list variable) (passes : exit_world -> list value -> Prop)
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
    (∃ extras : list value, passes w extras)
    ∧ ∀ extras : list value,
        passes w extras ->
        forallb value_in_range extras = true
        ∧ ∃ all_vars valuation' : env,
            bind_params extra extras handler_vars = Some all_vars
            ∧ starts good' target (exit_statics w) all_vars valuation'.

(* The way up of a [Let_cont] that is not recursive, as
   [let_cont_kept_rebuilt_statement] of FlambdaModelExitsSpec.v, but the
   rebuilt handler has, at their places, the parameters that the mask keeps
   and the extra parameters. The handler is rebuilt under [target], which
   the exits of the body by [k] allow ([exits_admit_extra]). *)
(* CR-someday mshinwell: [at_places] interleaves the parameters kept by
   [keep_all_or] with the extra parameters without reordering either list.
   [let_cont_extra_rebuilt_statement] leaves out other orders;
   [handlers_rebuilt_extra] imposes the same restriction on each recursive
   handler that has a target environment. *)
Definition let_cont_extra_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (after : answers) (k : continuation)
    (params : list variable) (metadata metadata' : handler_metadata)
    (mask : option (list bool)) (places : list bool) (extra : list variable)
    (passes : exit_world -> list value -> Prop)
    (handler handler' body body' : expr),
    code_closed body = true ->
    code_closed body' = true ->
    answers_avoid k after ->
    answers_stable (params ++ extra) after ->
    mask_fits mask params handler' ->
    places_fit places (length (keep_all_or mask params)) (length extra) ->
    (* CR-someday mshinwell: This premise, and its conjunct in
       [handlers_rebuilt_extra], leave out an extra parameter that is a
       parameter of the handler or free in it. *)
    (∀ z : variable, z ∈ extra -> z ∉ params ∧ ~ var_free_in_expr z handler)
    ->
    (∀ (w : exit_world) (extras : list value),
      accepts metadata w ->
      passes w extras ->
      accepts metadata' (world_at_places mask places extras w)) ->
    exits_admit_extra good good' tenv body k params metadata extra passes
      target ->
    rebuilt_under good tenv
      (answers_extra_at k metadata mask places passes after) body body' ->
    rebuilt_under good' target after handler handler' ->
    rebuilt_under good tenv after
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k
         (Handler (at_places places (keep_all_or mask params) extra) metadata'
            handler')
         body').

(* ======================================================================== *)
(* A recursive [Let_cont]                                                   *)
(* ======================================================================== *)

(* [after], but at the exits by the continuations [ks]: the rebuilt term
   leaves by the same continuation with the values that its mask keeps and,
   at their places, some values that may be passed for that exit. As in
   [answers_same_among] of FlambdaModelExitsSpec.v, an exit whose values the
   handler does not accept is not set apart. *)
Definition answers_extra_among (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers) : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if among (exit_cont w) ks
    then
      ∃ extras : list value,
        passes_at (exit_cont w) w extras
        ∧ o
          = Leaves
              (world_at_places (mask_at (exit_cont w))
                 (places_at (exit_cont w)) extras w)
    else after vars w o.

(* The two cases of [answers_extra_among], stated so that proofs need not
   unfold it. *)
Definition extra_among_parts_statement : Prop :=
  ∀ (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers) (vars : env)
    (w : exit_world) (o : ending),
    (among (exit_cont w) ks = true ->
     answers_extra_among mask_at places_at passes_at ks after vars w o
     <-> ∃ extras : list value,
           passes_at (exit_cont w) w extras
           ∧ o
             = Leaves
                 (world_at_places (mask_at (exit_cont w))
                    (places_at (exit_cont w)) extras w))
    ∧ (among (exit_cont w) ks = false ->
       answers_extra_among mask_at places_at passes_at ks after vars w o
       <-> after vars w o).

(* [answers_extra_among] keeps the three properties of answers:
   [answers_avoid], [answers_stable] and [answers_fail_any]. *)
Definition extra_among_avoid_statement : Prop :=
  ∀ (k : continuation) (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers),
    answers_avoid k after ->
    answers_avoid k
      (answers_extra_among mask_at places_at passes_at ks after).

Definition extra_among_stable_statement : Prop :=
  ∀ (params : list variable) (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers),
    answers_stable params after ->
    answers_stable params
      (answers_extra_among mask_at places_at passes_at ks after).

Definition extra_among_fail_any_statement : Prop :=
  ∀ (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers),
    answers_fail_any after ->
    answers_fail_any
      (answers_extra_among mask_at places_at passes_at ks after).

(* The rule of an application of a continuation of the group, as
   [apply_cont_extra_at_statement] but without the test that the handler
   accepts the arguments. *)
Definition apply_cont_extra_among_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (passes_at : continuation -> exit_world -> list value -> Prop)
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
        eval_simples vars extra_args = Some extras
        ∧ passes_at (ac_continuation ac)
            (Exit_world (ac_continuation ac) vs statics hp rd) extras) ->
    rebuilt_under good tenv
      (answers_extra_among mask_at places_at passes_at ks after)
      (Apply_cont ac)
      (Apply_cont
         (Apply_cont_expr (ac_continuation ac)
            (at_places (places_at (ac_continuation ac))
               (keep_all_or (mask_at (ac_continuation ac)) (ac_args ac))
               extra_args)
            (ac_trap_action ac))).

(* [exits_admit_outside] of FlambdaModelExitsSpec.v, with the extra
   parameters [extra], for a handler defined outside [e] under the variables
   [def_vars], over which [e] runs with [bound] bound. When [e] runs alone
   from a start under [tenv] in range with closed static code and exits by
   [k] with values that the handler accepts and that [params] can bind, some
   values may be passed; and each list that may be passed is in range and,
   with [extra] also bound, starts a run under [target]. *)
Definition exits_admit_extra_outside
    (good : env -> Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (bound : list variable) (e : expr)
    (k : continuation) (params : list variable) (metadata : handler_metadata)
    (extra : list variable) (passes : exit_world -> list value -> Prop)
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
      (∃ extras : list value, passes w extras)
      ∧ ∀ extras : list value,
          passes w extras ->
          forallb value_in_range extras = true
          ∧ ∃ all_vars valuation' : env,
              bind_params extra extras handler_vars = Some all_vars
              ∧ starts (good def_vars) target_env (exit_statics w) all_vars
                  valuation'
    (* CR-someday mshinwell: A handler without an environment admits no
       entry that meets the conditions above. *)
    | None => False
    end.

(* [entries_admit] of FlambdaModelExitsSpec.v, with the extra parameters:
   every entry into a handler of the group admits its environment
   ([exits_admit_extra_outside]), both from the body, which runs under
   [tenv], and from a handler that has an environment, which runs under it
   with its parameters and its extra parameters bound. *)
Definition entries_admit_extra
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (target : continuation -> option Typing_env.t)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (handlers : list (continuation * continuation_handler)) (body : expr)
    : Prop :=
  ∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler : expr),
    lookup k handlers = Some (Handler params metadata handler) ->
    exits_admit_extra_outside (within good tenv) tenv [] body k params
      metadata (extra_at k) (passes_at k) (target k)
    ∧ ∀ (k_from : continuation) (params_from : list variable)
        (metadata_from : handler_metadata) (handler_from : expr)
        (target_from : Typing_env.t),
        lookup k_from handlers
        = Some (Handler params_from metadata_from handler_from) ->
        target k_from = Some target_from ->
        exits_admit_extra_outside (within good tenv) target_from
          (params_from ++ extra_at k_from) handler_from k params metadata
          (extra_at k) (passes_at k) (target k).

(* [handlers_rebuilt] of FlambdaModelExitsSpec.v, with the extra
   parameters. For each continuation of the group that has an environment,
   the rebuilt group has a handler with, at their places, the parameters that
   its mask keeps and its extra parameters. The premises that
   [let_cont_extra_rebuilt_statement] takes on the old and new handlers hold,
   and the new one is rebuilt under that environment. *)
Definition handlers_rebuilt_extra
    (good : Typing_env.t -> static_env -> env -> Prop)
    (target : continuation -> option Typing_env.t)
    (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> exit_world -> list value -> Prop)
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
                (extra_at k))
             metadata' handler')
      ∧ mask_fits (mask_at k) params handler'
      ∧ places_fit (places_at k) (length (keep_all_or (mask_at k) params))
          (length (extra_at k))
      ∧ (∀ z : variable,
          z ∈ extra_at k -> z ∉ params ∧ ~ var_free_in_expr z handler)
      ∧ (∀ (w : exit_world) (extras : list value),
          accepts metadata w ->
          passes_at k w extras ->
          accepts metadata'
            (world_at_places (mask_at k) (places_at k) extras w))
      ∧ rebuilt_under good target_env after handler handler'.

(* The way up of a recursive [Let_cont], of the form of
   [let_cont_rec_rebuilt_statement] of FlambdaModelExitsSpec.v. The body and
   each handler that has an environment are rebuilt under
   [answers_extra_among] ([handlers_rebuilt_extra]), and every entry into a
   handler admits its environment ([entries_admit_extra]). *)
Definition let_cont_rec_extra_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (target : continuation -> option Typing_env.t)
    (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> exit_world -> list value -> Prop)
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
    entries_admit_extra good tenv target extra_at passes_at handlers body ->
    rebuilt_under good tenv
      (answers_extra_among mask_at places_at passes_at (map fst handlers)
         after)
      body body' ->
    handlers_rebuilt_extra good target mask_at places_at extra_at passes_at
      (answers_extra_among mask_at places_at passes_at (map fst handlers)
         after)
      handlers handlers' ->
    rebuilt_under good tenv after (Let_cont_recursive handlers body)
      (Let_cont_recursive handlers' body').
