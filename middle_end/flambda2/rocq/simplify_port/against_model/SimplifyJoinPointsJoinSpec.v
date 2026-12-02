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

(* THE JOIN AT A JOIN POINT: a statement of [join] of Simplify
   (Join_points.v), which [compute_handler_env] calls where the
   environment of a handler is made by joining the environments of
   the uses of its continuation.

   THIS STATEMENT IS OF A RETURN OF THE JOIN WITH NO ANALYSIS, WHICH
   THE N-WAY JOIN DOES NOT GIVE (it answers an analysis at each
   return): under the join that the model has, it says nothing of a
   return of [join]. The statement for that join is in
   SimplifyJoinPointsJoinNWaySpec.v.

   IN ONE SENTENCE: [join] passes to the handler what is shown of the
   answer of the join of typing environments, under the reading: the
   typing environment of the environment that it returns reads as an
   environment that has [shown], where the answer of that join does.
   THE STATEMENT IS TRUE OF EVERY PROPERTY [shown] OF THAT ANSWER,
   ALSO OF ONE THAT NO ENVIRONMENT HAS: it says nothing of what a
   join answers, and it shows something only where a statement that
   uses it gives a [shown] that holds of the answer (the statements
   of [compute_handler_env] where a join is made).

   REACH: reach not shown. A count outside this tree (version 8 of
   the table of reach, 27 November 2026, row
   compute_handler_env_join): the table has no row for [join]; its
   row of the caller where a join is made has, at the default flags,
   2516 calls, of which 2234 are calls where no premise of the
   caller's statement that a run decides fails (3133 and 2783 at
   -O3). The premises about the calls made inside, and so the four
   premises of this statement, are not decided there. (No run of
   Simplify on a term is recorded in which the four premises about
   the calls hold together: it is asked of the tester. OUTSIDE, by
   the premises: a use whose
   environment has, since the fork, an equation of a common
   subexpression that is propagated to the handler, as a body with a
   primitive that can be shared before the use may have; extra
   parameters, which the lifting of continuations gives, off by
   default; a join of typing environments that returns an analysis,
   as the n-way join does. The six fields of the groups that had no
   test have one now, on inputs built by hand (a test outside this
   tree, test 61, on 27 November 2026).)

   WHAT THE FUNCTION DOES. It asks the join of the equations of
   common subexpressions; it brings the extra parameters into the
   environment of the fork and into the environment of each use; it
   calls the join of typing environments ([T.cut_and_n_way_join]) on
   the typing environment of the fork and those of the uses; it sets
   the answer as the typing environment of the fork's environment;
   and, where the join answered an analysis, it adds extra parameters
   from it.

   WHERE IT IS CALLED. [compute_handler_env] calls [join] where the
   flag of the join at join points is set, or the continuation has
   one use (or none). AT THE DEFAULT FLAGS THAT IS: no use, or one
   use that is not the inlinable use of a continuation that is not
   recursive.

   WHICH PREMISES. For the readings and arguments chosen in this
   instance, the four conditions below are premises that the statement
   shows and that no contract covers, not tests of one run. Their
   return requirements range over every fuel and every state, subject
   to the guards and choices in their definitions. The theorem cannot
   be applied with those readings and arguments when one of these
   premises fails; this does not rule out other instances. THE FOUR:
   - THE JOIN OF THE EQUATIONS OF COMMON SUBEXPRESSIONS ANSWERS
     NOTHING ([cse_join_nothing]). It answers nothing where no
     equation is propagated to the handler. A run in which one is
     propagated is NOT covered. (The text gives that join three
     getters, functions of a use. THEY ARE NOT WRITTEN HERE: the
     premise is said of some three getters that do, on the uses,
     what the three of the text do, and one claim,
     [cse_join_getters], takes it to the call of the text.)
   - THERE IS NO EXTRA PARAMETER FROM AN EARLIER PASS
     ([no_extra_params], SimplifyJoinHandlerNoJoinSpec.v).
   - FOR EACH USE THE EXTRA ARGUMENTS ANSWER "OK" ([extra_args_ok]).
     Where they have nothing for a use the function stops; where they
     say that the use is invalid, the function drops that use from the
     join, and such a run is NOT covered.
   - THE JOIN OF TYPING ENVIRONMENTS, WHERE IT RETURNS, ANSWERS NO
     ANALYSIS (in [join_answers]). The compiler's join answers an
     analysis under the n-way join (types/join_levels.ml 46 to 69)
     and none under the binary join, which is the default. SO A
     RETURN OF THE N-WAY JOIN IS SHUT OUT BY THIS PREMISE. (The
     statement is about the declared function and says nothing of the
     flags; of a call that does not return it holds emptily.)
     WITH THE FLAG FOR THE JOIN ALGORITHM AT CHECKED the compiler
     makes both joins and answers an analysis (types/join_levels.ml
     70 to 127): that return is shut out too.
     THE MODEL'S JOIN IS THE TEXT OF THE N-WAY JOIN, AND THE MODEL
     HAS NO TEXT OF THE BINARY JOIN: so no theorem of the model about
     its own join is about the binary join. THE RUNS OF THE COUNT OF
     REACH ABOVE MADE THE BINARY JOIN: they had no flag for the join,
     and the default is the binary join at -O3 too
     (driver/oxcaml_flags.ml 212; a test outside this tree, test 75,
     27 November 2026, read the default at -Oclassic, -O2, -O3 and
     with no such flag: the binary join at each).

   THE STATEMENT. Under the readings, the eight groups of contracts
   that it shows and ALL THE PREMISES OF THE STATEMENT, for every
   property [shown] of environments of the model: if, wherever the
   join of typing environments returns on the typing environment of
   the fork, the typing environments of the uses, in their order,
   with their ids and kinds, and the parameters, it answers no
   analysis and an environment that reads as an environment of the
   model that has [shown] ([join_answers]), then, IF THE FUNCTION
   RETURNS, it returns no analysis, the extra parameters and
   arguments that it was given, and an environment whose typing
   environment reads as an environment of the model that has
   [shown].
   SO THE STATEMENT SAYS NOTHING OF WHAT A JOIN OF TYPING ENVIRONMENTS
   ANSWERS: that is the premise [join_answers], about this call, and
   [shown] is what a caller supposes of the answer. It says that the
   typing environment of what [join] gives the handler reads as an
   environment that has [shown]. IT DOES NOT SAY THAT IT IS THE
   ANSWER ITSELF (the proof keeps the answer; the statement shows
   only its reading, and a reading need not tell two environments
   apart), and it says nothing of the other fields.

   WHAT NO CONTRACT COVERS IS A PREMISE THAT THE STATEMENT SHOWS: the
   four above. Each concerns the calls specified by the readings and
   arguments of this instance. IT IS NO RECORD OF ONE RUN: the return
   requirements range over every fuel and every state, subject to the
   guards and choices in their definitions. They do not assert that
   [Join_points.join] itself returns.

   NOT SAID: that the function returns (an assertion of the function
   on the scope of the fork stops it where it fails). Nothing is said
   of the other fields of the environment returned.
   THE LIMITS of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   The proofs are in SimplifyJoinPointsJoinProofs.v. This file follows
   no file of the compiler; its three premises about calls name calls
   of the Rocq text of Simplify (Join_points.v 70 to 71; 235 to 245;
   227 to 230 and 270 to 277; the OCaml original:
   simplify/join_points.ml 32; 139 to 148; 134 to 137 and 166 to
   173), each as a property of what a declared call returns. NO
   PROGRAM OF THE TEXT IS WRITTEN HERE.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Common_subexpression_elimination Continuation_extra_params_and_args
  Continuation_use_kind Downwards_env Flambda2_types Lifted_constant_state
  Name_occurrences Option Or_invalid Scope Symbol.
From SimplifyPortAgainstModel Require Export SimplifyJoinHandlerOneUseSpec
  SimplifyJoinPointsContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premises about the calls                                          *)
(* ======================================================================== *)

(* The uses as the join of typing environments receives them: the
   typing environment of each, as the text has it, with its id and
   its kind, in the order of the uses. *)
Definition use_tes (X : expr_readings)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t
            SimplifyPort.decl.Apply_cont_rewrite_id.t
            SimplifyPort.decl.Continuation_use_kind.t))
    : list
        (tuple3 SimplifyPort.decl.Flambda2_types.Typing_env.t
           SimplifyPort.decl.Apply_cont_rewrite_id.t
           SimplifyPort.decl.Continuation_use_kind.t) :=
  map
    (fun u =>
       match u with
       | T3 denv_use id kind => T3 (denv_typing_env X denv_use) id kind
       end)
    use_envs.

(* FOR EACH USE THE EXTRA ARGUMENTS ANSWER "OK": A PREMISE ABOUT THE
   EXTRA PARAMETERS AND ARGUMENTS GIVEN, NOT COVERED BY A CONTRACT.
   For the id of each use: wherever the getter of the extra arguments
   returns, and wherever the lookup of the id in what it returned
   then returns, it returns [Ok] of some arguments. *)
Definition extra_args_ok
    (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t
            SimplifyPort.decl.Apply_cont_rewrite_id.t
            SimplifyPort.decl.Continuation_use_kind.t))
    : Prop :=
  forall (denv_use : SimplifyPort.decl.Downwards_env.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (kind : SimplifyPort.decl.Continuation_use_kind.t),
    In (T3 denv_use id kind) use_envs ->
    if_returns
      (SimplifyPort.decl.Continuation_extra_params_and_args.extra_args extra)
      (fun args =>
         if_returns (SimplifyPort.decl.Apply_cont_rewrite_id.Map.find id args)
           (fun answer =>
              exists l, answer = SimplifyPort.decl.Or_invalid.Ok l)).

(* THE THREE GETTERS THAT THE JOIN OF THE EQUATIONS OF COMMON
   SUBEXPRESSIONS IS GIVEN, SAID BY WHAT THEY DO ON THE USES OF THE
   LIST, AND NOT WRITTEN: for each use, the first runs as the getter
   of the typing environment of the environment of the use
   ([runs_as], SimplifyJoinPointsContractsSpec.v); the second returns
   the id of the use and leaves the state as it was; the third runs
   as the getter of the equations of the environment of the use. The
   three functions of the text do so. *)
Definition getters_of_uses
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t
            SimplifyPort.decl.Apply_cont_rewrite_id.t
            SimplifyPort.decl.Continuation_use_kind.t))
    (get_te :
       tuple3 SimplifyPort.decl.Downwards_env.t
         SimplifyPort.decl.Apply_cont_rewrite_id.t
         SimplifyPort.decl.Continuation_use_kind.t ->
       M SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (get_id :
       tuple3 SimplifyPort.decl.Downwards_env.t
         SimplifyPort.decl.Apply_cont_rewrite_id.t
         SimplifyPort.decl.Continuation_use_kind.t ->
       M SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (get_cse :
       tuple3 SimplifyPort.decl.Downwards_env.t
         SimplifyPort.decl.Apply_cont_rewrite_id.t
         SimplifyPort.decl.Continuation_use_kind.t ->
       M SimplifyPort.decl.Common_subexpression_elimination.t)
    : Prop :=
  forall (denv_use : SimplifyPort.decl.Downwards_env.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (kind : SimplifyPort.decl.Continuation_use_kind.t),
    In (T3 denv_use id kind) use_envs ->
    runs_as (get_te (T3 denv_use id kind))
      (SimplifyPort.decl.Downwards_env.typing_env denv_use)
    /\ (forall (n : nat) (s : ocaml_state),
          run (get_id (T3 denv_use id kind)) n s = Returned id s)
    /\ runs_as (get_cse (T3 denv_use id kind))
         (SimplifyPort.decl.Downwards_env.cse denv_use).

(* THE JOIN OF THE EQUATIONS OF COMMON SUBEXPRESSIONS ANSWERS NOTHING:
   A PREMISE ABOUT THAT CALL, NOT COVERED BY A CONTRACT. FOR SOME
   THREE GETTERS THAT DO ON THE USES WHAT [getters_of_uses] SAYS (the
   three of the text are such): wherever the getter of the equations
   of the fork's environment returns, and wherever the join of them
   with those of the uses, with those three getters, then returns,
   it returns nothing. The claim [cse_join_getters] takes this to
   the call of the text. *)
Definition cse_join_nothing (X : expr_readings)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t
            SimplifyPort.decl.Apply_cont_rewrite_id.t
            SimplifyPort.decl.Continuation_use_kind.t))
    (params' : SimplifyPort.decl.Bound_parameters.t) : Prop :=
  exists get_te get_id get_cse,
    getters_of_uses use_envs get_te get_id get_cse
    /\ if_returns (SimplifyPort.decl.Downwards_env.cse denv)
         (fun cse =>
            if_returns
              (SimplifyPort.decl.Common_subexpression_elimination.join
                 (denv_typing_env X denv) cse use_envs get_te get_id get_cse
                 params')
              (fun result => result = None)).

(* WHAT THE JOIN OF TYPING ENVIRONMENTS ANSWERS, for one choice of the
   parameters, of the scope to cut after and of the symbols: wherever
   it returns on the typing environment of the fork's environment,
   the typing environments of the uses ([use_tes]), those parameters,
   that scope, those symbols and no other name allowed, it answers NO
   ANALYSIS, and an environment that reads as an environment of the
   model that has [shown]. *)
Definition join_call_answers (R : readings) (X : expr_readings)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t
            SimplifyPort.decl.Apply_cont_rewrite_id.t
            SimplifyPort.decl.Continuation_use_kind.t))
    (shown : Typing_env.t -> Prop)
    (params2 : SimplifyPort.decl.Bound_parameters.t)
    (cut : SimplifyPort.decl.Scope.t)
    (consts : SimplifyPort.decl.Symbol.Set_.t) : Prop :=
  if_returns
    (SimplifyPort.decl.Flambda2_types.cut_and_n_way_join
       (denv_typing_env X denv) (use_tes X use_envs) params2 cut consts
       SimplifyPort.decl.Name_occurrences.empty)
    (fun answer =>
       snd answer = None
       /\ exists target : Typing_env.t,
            env_reads R (fst answer) target /\ shown target).

(* The same from the extra parameters: wherever the getter of the
   extra parameters returns, and the appending of them to the
   parameters, the join answers so for the parameters appended. *)
Definition join_answers_from (R : readings) (X : expr_readings)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t
            SimplifyPort.decl.Apply_cont_rewrite_id.t
            SimplifyPort.decl.Continuation_use_kind.t))
    (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
    (shown : Typing_env.t -> Prop) (cut : SimplifyPort.decl.Scope.t)
    (consts : SimplifyPort.decl.Symbol.Set_.t) : Prop :=
  if_returns
    (SimplifyPort.decl.Continuation_extra_params_and_args.extra_params extra)
    (fun extra_params =>
       if_returns
         (SimplifyPort.decl.Bound_parameters.append params' extra_params)
         (fun params2 =>
            join_call_answers R X denv use_envs shown params2 cut consts)).

(* A PREMISE ABOUT THE CALLS OF [join], NOT COVERED BY A CONTRACT. IT
   IS NO RECORD OF ONE RUN. Wherever the getter of the scope of the
   fork returns, the getter of the symbols of the constants lifted
   after the fork and the choice of the scope to cut after: the join
   of typing environments answers as [join_answers_from] says, for
   what those calls returned. *)
Definition join_answers (R : readings) (X : expr_readings)
    (cut_after : option SimplifyPort.decl.Scope.t)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (lifted : SimplifyPort.decl.Lifted_constant_state.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t
            SimplifyPort.decl.Apply_cont_rewrite_id.t
            SimplifyPort.decl.Continuation_use_kind.t))
    (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
    (shown : Typing_env.t -> Prop) : Prop :=
  if_returns (SimplifyPort.decl.Downwards_env.get_continuation_scope denv)
    (fun definition_scope =>
       if_returns
         (SimplifyPort.decl.Lifted_constant_state.all_defined_symbols lifted)
         (fun consts =>
            if_returns
              (SimplifyPort.decl.Option.value cut_after definition_scope)
              (fun cut =>
                 join_answers_from R X denv params' use_envs extra shown cut
                   consts))).

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

Definition join_points_join_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    parameters R X J ->
    denv_texts X ->
    folds ->
    two_lists ->
    maps ->
    typing_env_texts X ->
    param_definitions J ->
    join_calls ->
    forall (shown : Typing_env.t -> Prop)
      (cut_after : option SimplifyPort.decl.Scope.t)
      (denv : SimplifyPort.decl.Downwards_env.t)
      (params' : SimplifyPort.decl.Bound_parameters.t)
      (lifted : SimplifyPort.decl.Lifted_constant_state.t)
      (use_envs :
         list
           (tuple3 SimplifyPort.decl.Downwards_env.t
              SimplifyPort.decl.Apply_cont_rewrite_id.t
              SimplifyPort.decl.Continuation_use_kind.t))
      (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t),
      no_extra_params J extra ->
      extra_args_ok extra use_envs ->
      cse_join_nothing X denv use_envs params' ->
      join_answers R X cut_after denv params' lifted use_envs extra shown ->
      if_returns
        (SimplifyPort.Join_points.join cut_after denv params' lifted use_envs
           extra)
        (fun '(T3 handler_denv analysis extra') =>
           analysis = None
           /\ extra' = extra
           /\ exists target : Typing_env.t,
                env_reads R (denv_typing_env X handler_denv) target
                /\ shown target).
