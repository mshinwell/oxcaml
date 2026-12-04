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

(* THE ORIGIN OF THIS FILE. The definitions and statements here are
   those of FlambdaModelLetContExtraSpec.v, a file of this folder,
   changed in three places that the head below names:
   [answers_masked_at], [exits_admit_masked],
   [apply_cont_masked_at_statement] and
   [let_cont_masked_rebuilt_statement] are [answers_extra_at],
   [exits_admit_extra], [apply_cont_extra_at_statement] and
   [let_cont_extra_rebuilt_statement] of that file;
   [answers_masked_among], [exits_admit_masked_outside],
   [entries_admit_masked], [handlers_rebuilt_masked],
   [apply_cont_masked_among_statement] and
   [let_cont_rec_masked_rebuilt_statement] are its
   [answers_extra_among], [exits_admit_extra_outside],
   [entries_admit_extra], [handlers_rebuilt_extra],
   [apply_cont_extra_among_statement] and
   [let_cont_rec_extra_rebuilt_statement]. [passes_stable] is of the
   kind of [answers_stable] of FlambdaModelExitsSpec.v.
   [handler_reads_same] and [passes_reads] are written after no
   definition. No file of the compiler was read for this file. *)

(* A [Let_cont] whose handler loses parameters and gains extra ones,
   A SECOND FORM: the rules of FlambdaModelLetContExtraSpec.v, of the
   way up, changed in three places. That file stays, and what its
   head says of the rules stands here but for the three places. This
   file is to be reviewed: the definitions and the statements.

   THE THREE CHANGES.

   (a) A SECOND MASK, OVER THE EXTRA PARAMETERS. The handler is
   judged with all the extra parameters bound; the rebuilt handler
   has, at their places, the parameters that the first mask keeps and
   the extra parameters that the second mask keeps, and it does not
   use an extra parameter that goes ([mask_fits], of the second mask
   too). What may be passed is still said of ALL the extra
   parameters; an application of the rebuilt term has [Simple]s for
   those that stay only ([apply_cont_masked_at_statement]).

   (b) THE HANDLER OF THE TERM MAY READ AN EXTRA PARAMETER, if it
   reads the same value. It is no more asked that an extra parameter
   is not free in the handler of the term. It is asked, at each
   entry, that the handler of the term reads, with the extra
   parameters bound, the values that it reads without them
   ([handler_reads_same], in [exits_admit_masked]). Where no extra
   parameter is free in the handler of the term that holds
   ([handler_reads_same_new_statement]).

   (c) WHAT MAY BE PASSED IS SAID AT THE VARIABLES OF THE START, as
   the answers are: [passes] is given the variables from which the
   term is run, the world of the exit and the values. So it may say
   "the extra value is what this primitive gives of the value that a
   variable had where the [Let_cont] starts". The rules of the terms
   between the [Let_cont] and an application ask that the answers say
   the same with a variable bound ([answers_stable]); the answers
   here do if [passes] does ([passes_stable],
   [masked_at_stable_statement]), and [passes] does if it reads only
   variables that are not bound again ([passes_reads],
   [passes_stable_reads_statement]).

   WHAT OF SIMPLIFY THE CHANGES ARE FOR. Two accounts are below; FOR THE
   RULES NO FILE OF THE COMPILER, NO ROCQ TEXT OF SIMPLIFY, AND NEITHER
   THE COUNTS NOR THE STATEMENTS NAMED BELOW WERE READ. Each is a
   reading or a count, and no theorem.

   For (a) and (b): two counts outside this tree. They are by the names
   of the variables, over eight sets of compiled files. Where Simplify,
   at a handler that is not recursive, puts a [Let] around the rebuilt
   handler (a binding of [lets_to_introduce]), the variable of the [Let]
   is most often an
   ORIGINAL parameter of the handler, and less often an extra
   parameter (in both, by the account in the head of
   FlambdaModelLetAddedSpec.v, a parameter that the analysis of
   aliases has removed): over the standard library with the default
   flags, 1372 and 665 of 2054 such bindings. In both, the [Simple]
   of the [Let] is a variable among the extra arguments for aliases
   of the same continuation, which comes in as an extra parameter
   UNDER THAT SAME VARIABLE: a variable that the term has already,
   whose argument at every application is that variable (a reading of
   the compiler's text for Simplify's [Let_cont] gave the same account).
   Read in the terms of these rules: the variable of the
   [Let] goes by the first mask where it is an original parameter,
   and by the second where it is an extra one; the [Simple] of the
   [Let] is an extra parameter that stays; and the [Let] around the
   rebuilt handler is the rule
   FlambdaModelLetAddedSpec.let_added_rebuilt_statement, applied to
   the handler under its environment, where all the parameters and
   all the extra ones are bound: the rebuilt handler of a rule here
   is then that [Let], which does not use its variable from outside.
   Nothing makes such an extra parameter new for the handler of the
   term, whence (b). By the second count, in the same set: no extra
   parameter has the variable of an original parameter of its
   continuation; the variable of an extra parameter occurs in the
   handler of the term for 12 extra parameters, at the 10113 handlers
   that are not recursive and have one (the count does not tell a
   free occurrence from a bound one); and most extra parameters go,
   16134 against 4425 that stay: the second mask. Where an extra
   parameter is not free in the handler of the term, (b) asks no
   more than was asked. Where the handler reads it (in a term whose
   variables are all bound it is then in scope where the [Let_cont]
   starts), that the value passed for it is the value that it had
   there is a thing that [passes] can say with (c): then the handler
   reads the same value.

   For (c): a reading of Simplify's text, made for the theorems about
   Simplify's [Switch] with the rules of FlambdaModelLetContExtraSpec.v,
   of the parameters that the n-way join adds at a join point. The
   parameters that the join adds are new, are placed after the
   parameters, and are passed as [Simple]s in scope at the use; the
   environment of the handler ties such a parameter to variables in
   scope where the [Let_cont] starts, so that no relation on the exit
   alone serves.
   By that reading, the proposed [passes] for the theorems about Simplify's
   [Switch], in the class that their statements cover (each use knows exactly
   the variables of the fork), is: some use whose environment the variables of
   the start, with the parameters bound to the values of the exit, satisfy, and
   the values of the [Simple]s of that use under those variables; and the
   proposal is also to show that the body binds none of those variables again.
   By the same reading, outside that class the
   [Simple] of a use may be a variable that the body binds, whose value
   need not be a function of the variables of the start: nothing here is
   claimed of that.

   WHAT STAYS OUTSIDE. By the first count, a [Let] around a rebuilt
   handler whose [Simple] is a variable among the extra arguments for
   aliases of ANOTHER continuation (5 of the 2054): the rules do not
   ask who binds the [Simple], but nobody has said how its value at
   the entries would be given. And what the
   head of FlambdaModelLetContExtraSpec.v lists: a call that returns
   to the continuation; an application whose extra arguments are
   invalid; parameters in another order; a handler of a recursive
   group that has no environment. The rules are about the model only:
   that a term which Simplify makes reads as the rebuilt term of a
   rule is not proved here.

   WHAT THE USER OWES, beyond what that head lists. The second mask,
   and that the rebuilt handler does not use an extra parameter that
   goes. At each entry, that the handler of the term reads the same
   values with the extra parameters bound. For a [passes] that reads
   variables: that the terms between the [Let_cont] and an
   application do not bind them again. At an application: values of
   ALL the extra parameters that may be passed, of which those that
   stay are the values of the [Simple]s given.

   THE [Let] OF A NEW VARIABLE before an application is the rule of
   FlambdaModelLetContExtraSpec.v as it is
   ([let_new_rebuilt_statement]: it is of any answers).

   THE WAY DOWN IS NOT HERE: its rules, with these premises on the
   entries, are in FlambdaModelLetContExtraDownSpec.v.

   The proofs are in FlambdaModelLetContExtraMaskedProofs.v, which
   needs no review.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaNominalSpec FlambdaUnusedParamsSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelLetContExtraSpec.
Import ListNotations.

(* ======================================================================== *)
(* What the handler of the term reads, and what may be passed               *)
(* ======================================================================== *)

(* The handler reads, from the variables [all_vars], the values that
   it reads from [handler_vars]: the two give its free variables the
   same values. *)
Definition handler_reads_same (handler : expr) (handler_vars all_vars : env)
    : Prop :=
  ∀ y : variable,
    var_free_in_expr y handler -> lookup y all_vars = lookup y handler_vars.

(* Where no extra parameter is free in the handler, it reads the same
   with the extra parameters bound. *)
Definition handler_reads_same_new_statement : Prop :=
  ∀ (extra : list variable) (extras : list value) (handler : expr)
    (handler_vars all_vars : env),
    (∀ z : variable, z ∈ extra -> ~ var_free_in_expr z handler) ->
    bind_params extra extras handler_vars = Some all_vars ->
    handler_reads_same handler handler_vars all_vars.

(* [passes] says the same at the variables of a handler with these
   parameters as at the variables where the handler is defined (as
   [answers_stable] of FlambdaModelExitsSpec.v, of answers). *)
Definition passes_stable (params : list variable)
    (passes : env -> exit_world -> list value -> Prop) : Prop :=
  ∀ (vars handler_vars : env) (vs : list value),
    bind_params params vs vars = Some handler_vars ->
    ∀ (w : exit_world) (extras : list value),
      passes handler_vars w extras <-> passes vars w extras.

(* [passes] reads, of the variables, those of [read] only: what it
   permits at some variables it permits at any that give those the
   same values. *)
Definition passes_reads (read : variable -> Prop)
    (passes : env -> exit_world -> list value -> Prop) : Prop :=
  ∀ vars vars' : env,
    (∀ y : variable, read y -> lookup y vars = lookup y vars') ->
    ∀ (w : exit_world) (extras : list value),
      passes vars w extras -> passes vars' w extras.

(* A [passes] that reads no variable among the parameters says the
   same with them bound. *)
Definition passes_stable_reads_statement : Prop :=
  ∀ (read : variable -> Prop) (params : list variable)
    (passes : env -> exit_world -> list value -> Prop),
    passes_reads read passes ->
    (∀ y : variable, read y -> y ∉ params) ->
    passes_stable params passes.

(* ======================================================================== *)
(* A [Let_cont] that is not recursive                                       *)
(* ======================================================================== *)

(* [after], but for the exits by [k]: where the handler with this
   metadata accepts the values of the exit, the rebuilt term leaves
   by [k] with the values that the mask keeps and, at the places of
   the extra parameters that stay, those of SOME values of all the
   extra parameters that may be passed for that exit, at the
   variables of the start; where it does not, every ending is
   permitted. *)
Definition answers_masked_at (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (extra_mask : option (list bool))
    (passes : env -> exit_world -> list value -> Prop) (after : answers)
    : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if Pos.eqb (exit_cont w) k
    then
      accepts metadata w ->
      ∃ extras : list value,
        passes vars w extras
        ∧ o
          = Leaves
              (world_at_places mask places (keep_all_or extra_mask extras) w)
    else after vars w o.

(* Stated, so that no proof need unfold it. *)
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

(* It keeps the three properties of answers; the second, if [passes]
   says the same with the parameters bound. *)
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

(* THE LEAF. An application of [k]: the application with the
   arguments that the mask keeps and, at the places of the extra
   parameters that stay, the [Simple]s [extra_args] is a rebuilding
   of it, if from every start where the arguments of the application
   have values that the handler accepts, some values of ALL the extra
   parameters may be passed for that exit, at the variables of that
   start, of which those that the second mask keeps are the values of
   those [Simple]s. *)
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

(* Every exit of the term by [k] admits [target] for a handler with
   these parameters, this body and the extra parameters [extra],
   defined where the run started: at an exit whose values are of the
   kinds that the handler gives and of what it states of them, some
   values may be passed for the extra parameters, at the variables of
   the start; and whatever values may be, they are in range and, with
   the parameters bound to the values of the exit and the extra
   parameters to those, a run starts under [target], with the static
   environment of the exit and a valuation that is [good'], and the
   handler reads there the values that it reads with its parameters
   bound and no extra one. *)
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

(* THE WAY UP. As [let_cont_extra_rebuilt_statement] of
   FlambdaModelLetContExtraSpec.v, but the rebuilt handler has, at
   their places, the parameters that the first mask keeps and the
   extra parameters that the second mask keeps, and uses none that
   goes; the extra parameters are not parameters of the handler of
   the term, and at each entry the handler of the term reads the same
   values with them bound ([exits_admit_masked]); and what may be
   passed is said at the variables of the start. NO STATEMENT HERE IS
   OF THE WAY DOWN: see the head. *)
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

(* [after], but for the exits by the continuations [ks], where the
   rebuilt term leaves by the same continuation with the values that
   the mask of that continuation keeps and, at the places of its
   extra parameters that stay, those of some values of all its extra
   parameters that may be passed for that exit, at the variables of
   the start. *)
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

(* Stated, so that no proof need unfold it. *)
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

(* It keeps the three properties of answers; the second, if what may
   be passed for each continuation says the same with the parameters
   bound. *)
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

(* THE LEAF, in a group: as [apply_cont_masked_at_statement], of an
   application of a continuation of the group. *)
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

(* [exits_admit_extra_outside] of FlambdaModelLetContExtraSpec.v,
   with the body of the handler and with what may be passed said at
   the variables from which the term runs: every exit of the term by
   [k] admits [target] for a handler with these parameters, this body
   and the extra parameters [extra] that is DEFINED OUTSIDE THE TERM,
   under variables [def_vars], over which the term runs with the
   variables [bound] bound. Some values may be passed for the extra
   parameters; whatever values may be, they are in range and, with
   the parameters and the extra parameters bound over [def_vars], a
   run starts under [target], and the handler reads there the values
   that it reads with its parameters bound and no extra one. WHERE
   [target] IS NO ENVIRONMENT, THE TERM HAS NO SUCH EXIT. *)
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
    | None => False
    end.

(* THE ENTRIES OF THE HANDLERS: [entries_admit_extra] of
   FlambdaModelLetContExtraSpec.v with [exits_admit_masked_outside].
   An entry from the body starts under the environment of the
   [Let_cont]; an entry from a handler of the group that has an
   environment starts under it with the parameters and ALL the extra
   parameters of that handler bound. *)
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

(* THE HANDLERS REBUILT. Each handler of the group that has an
   environment has, in the rebuilt group, a handler of the same
   continuation with, at their places, the parameters that the mask
   of the continuation keeps and its extra parameters that its second
   mask keeps; the two masks fit that handler; the extra parameters
   are not parameters of the handler of the group; that handler
   accepts the values that it is passed wherever the handler of the
   group accepts its own; and it is a rebuilding of the handler of
   the group under its environment, where all the parameters and all
   the extra ones are bound. Of a handler that has no environment
   THIS asks nothing. *)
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

(* THE WAY UP. As [let_cont_rec_extra_rebuilt_statement] of
   FlambdaModelLetContExtraSpec.v, UNDER ALL ITS PREMISES, with the
   three changes: each handler that has an environment has in the
   rebuilt group, at their places, the parameters that the mask of
   its continuation keeps and its extra parameters that its second
   mask keeps ([handlers_rebuilt_masked]); the body and those
   handlers are rebuilt under [answers_masked_among]; every entry
   into a handler starts a run under the environment of that handler
   with all its parameters and all its extra parameters bound, where
   the handler reads the same values ([entries_admit_masked]); and
   the answers say the same with those bound. NO STATEMENT HERE IS OF
   THE WAY DOWN: see the head. *)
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
