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

(* The rules for a call that is kept: what holds where a call leaves,
   and what a call does that is rebuilt to a call with the same first
   step. Lemmas of the model, stated with the two conditions of
   FlambdaModelExitsSpec.v, which this file requires; nothing of that
   file changes.

   This file names the model only; it moves to the model's folder
   later. It is to be reviewed: the definitions and the statements.

   WHAT OF SIMPLIFY THE RULES ARE FOR: a call of a function that
   Simplify does not inline, on the path where it knows nothing of
   the callee
   ([simplify_function_call_where_callee's_type_unavailable] of
   simplify/simplify_apply_expr.ml, with [simplify_apply_shared]
   before it and [rebuild_apply] on the way up). The account of that
   path was given to the writer of the rules by the writer of the
   theorems about Simplify's [Apply], in a note, and by the owner of
   the model's statements, in a message; the writer of the rules read
   no file of the compiler and none of Simplify's Rocq text for them.
   By that account Simplify records, on the way down, ONE use of the
   return continuation and ONE use of the exception continuation,
   each at the environment of the call, with the unknown types of an
   arity for the values: the return arity of the call; for the
   exception, one value and then the extra arguments. On the way up
   the call is made again with its callee and its arguments replaced
   by what they were simplified to. The rules are about the model
   only: that a use of Simplify reads as the use of a rule, and that
   the call of a rule is the one that Simplify makes, is not proved
   here.

   THE VALUES OF AN EXIT OF A CALL ARE NOT ARGUMENTS THAT THE TERM
   NAMES, BUT FOR THE EXTRA ARGUMENTS OF THE EXCEPTION CONTINUATION.
   What a call gives its return continuation is what the machine
   makes of the call: what the code that runs returns or, where the
   call is a partial application, the value of the partial
   application, with no code run (FlambdaSemanticsSpec.run_call and
   call_function). What it gives its exception continuation is what
   the code raises and, after it, the values of the extra arguments
   of the call, which the term does name ([ap_exn_extra_args]; the
   machine puts them after the others:
   FlambdaSemanticsSpec.with_extra_args and apply_cont_value). NO
   RULE HERE USES THAT THE LAST VALUES OF SUCH AN EXIT ARE THOSE OF
   THE EXTRA ARGUMENTS. The use of a rule is at an environment that
   follows the environment of the call ([results_start]): one that
   has, for all the values of the exit, some [Simple]s that hold
   them. The rule that names such an environment defines a variable
   for each value, at the kind that the handler gives the parameter,
   and nothing more is known of it
   ([results_start_declared_statement]).

   WHAT THE MACHINE DOES AT A CALL, as far as the rules use it. The
   code that runs binds nothing static
   (FlambdaSemanticsSpec.call_code), so the static environment of an
   exit is that of the start ([quiet_keeps_statics_statement]);
   [starts] reads no heap, so what the code did to the heap asks
   nothing. An exit of a call is by its return continuation or its
   exception continuation, where the static code is closed
   ([apply_leaves_by_statement]). The rule of the way down asks
   nothing of the kinds of what the call returns: [exits_shown] is
   about the exits whose values are of the kinds, and of what is
   stated beyond the kinds, of the handler that they reach.

   EACH RULE HOLDS UNDER ALL ITS PREMISES, and says nothing where one
   fails. FOR WHAT NO RULE OF THIS FILE IS GIVEN, AND WHICH CALLS
   THAT IS. The two definitions that the rules of a use and of a
   rebuilding take, [results_start] and [call_as], are conditions on
   runs of the machine, not on the text of an environment or of a
   call: they exclude nothing by the form of what they are given.
   What is said below is that THIS FILE HAS NO RULE THAT GIVES THEM
   in the cases named, not that they fail there.

   The way down. [results_start] may hold of an environment whose
   types say more than the kinds. The one rule here that gives it
   ([results_start_declared_statement]) is for the environment that
   defines the variables at their kinds and knows nothing more of
   them: FOR A USE WHOSE TYPES SAY MORE THAN THE KINDS NO RULE HERE
   GIVES [results_start]. By the account that is a call of code whose
   result types Simplify knows, and a call at an arity that states
   something beyond kinds (the return arity of the call or, where
   Simplify knows the code, the result arity of the code): the types
   that Simplify gives the values have what the arity states, and the
   machine does not test, where code returns, what an arity states
   beyond kinds (decision D81, and the CR at
   FlambdaSemanticsSpec.call_code). ([results_start] supposes of the
   values what the HANDLER states of its parameters, so a rule for an
   environment that says as much as the handler states could be
   added; none is here.)

   The way up ([apply_rebuilt_as_statement]). [call_as] says that the
   second call has the first step of the first where the first has a
   step: it is an equality of steps of the machine, not of the two
   calls as they are written, and it asks nothing where the first
   call has no step (the call then goes wrong, and nothing is asked
   of a rebuilding of a term where the term goes wrong). The rules
   here that give it are for a call and itself, for two in a row,
   and for the callee and the arguments replaced
   ([call_as_simples_statement], which leaves the two continuations
   and the kind of the call as they are). FOR A CALL WHOSE RETURN
   CONTINUATION OR EXCEPTION CONTINUATION IS NOT LEFT AS IT IS, AND
   FOR A CALL WHOSE KIND IS CHANGED, NO RULE HERE GIVES [call_as]. By
   the account the first is: a call whose return continuation has
   lost or gained a parameter (Simplify then puts the call under a
   new continuation); a call whose return or exception continuation
   has become another; a call whose exception continuation has gained
   extra arguments. The second: by the account Simplify changes the
   kind on this path in three cases (a direct call of code that was
   never simplified; a list of code ids of which one was never
   simplified; a call of unknown arity whose callee has a type that
   gives code ids) and, on another path, chooses a newer version of
   the code; by the message, two of the three changes are no
   refinement in the model without a premise. And a call that is
   inlined is not a call that is kept. HOW MANY CALLS OF A PROGRAM
   THE RULES OF THE WAY UP OF THIS FILE REACH HAS NOT BEEN COUNTED,
   AND IT MAY BE FEW: they give [call_as] neither for a call whose
   result is not used, where Simplify removes the parameter of the
   handler, nor for a call whose kind Simplify changes.

   The proofs are in FlambdaModelCallsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaSubkindSpec FlambdaExitWorldSpec FlambdaBindersSpec
  FlambdaRunUnderSpec FlambdaNominalSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaSimplifyApplySpec.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* What the machine does at a call                                          *)
(* ======================================================================== *)

(* A term that binds nothing static
   (FlambdaSemanticsSpec.binds_statics) leaves the static environment
   that it started with. A call is such a term, whatever code it
   runs: the machine does not run code whose body binds something
   static. No premise on code. *)
Definition quiet_keeps_statics_statement : Prop :=
  ∀ (e : expr) (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (w : exit_world),
    binds_statics e = false ->
    exits_world (alone e vars statics hp rd) w ->
    exit_statics w = statics.

(* A call leaves by its two continuations only, where the static code
   is closed. (It is [leaves_by_free_statement] of
   FlambdaModelExitsSpec.v at a call.) *)
Definition apply_leaves_by_statement : Prop :=
  ∀ (ap : apply_expr) (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (w : exit_world),
    static_code_closed statics ->
    exits_world (alone (Apply ap) vars statics hp rd) w ->
    exit_cont w = ap_continuation ap ∨ exit_cont w = ap_exn_continuation ap.

(* What a call returns is of the kinds of its return arity, where the
   static code is closed and the two continuations of the call
   differ: the code that runs returns through what its return
   continuation stands for (FlambdaSemanticsSpec.Return_at), which
   tests the kinds, and a partial application is one value of kind
   [Value] given by a call that expects one.
   FlambdaWellKindedSpec.call_returns_at_kinds_statement says, of the
   one step of a full call, that the return continuation of the code
   stands for that test; this is of every exit of the whole run of
   the call, through the calls that an over-application makes. WHERE
   THE TWO CONTINUATIONS ARE THE SAME
   the statement says nothing: an exception leaves by the same
   continuation with values that nothing tests. *)
Definition apply_returns_kinds_statement : Prop :=
  ∀ (ap : apply_expr) (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (w : exit_world),
    static_code_closed statics ->
    ap_continuation ap <> ap_exn_continuation ap ->
    exits_world (alone (Apply ap) vars statics hp rd) w ->
    exit_cont w = ap_continuation ap ->
    map kind_of_value (exit_values w) = unarize (ap_return_arity ap).

(* ======================================================================== *)
(* The way down                                                             *)
(* ======================================================================== *)

(* The environment [tenv'] and the [Simple]s [results] follow a call
   under [tenv], for a handler with this metadata: from a start under
   [tenv] whose variables are in range, and for any values in range
   of the kinds that the handler gives its parameters and of what it
   states of them, a run starts under [tenv'], with the same static
   environment and variables in range, in which [results] hold those
   values. *)
Definition results_start (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (metadata : handler_metadata)
    (tenv' : Typing_env.t) (results : list simple) : Prop :=
  ∀ (statics : static_env) (vars valuation : env) (vs : list value),
    starts good tenv statics vars valuation ->
    env_in_range vars ->
    map kind_of_value vs = hm_params_kinds metadata ->
    values_of_subkinds statics vs (hm_params_subkinds metadata) = true ->
    forallb value_in_range vs = true ->
    ∃ vars' valuation' : env,
      starts good tenv' statics vars' valuation'
      ∧ eval_simples vars' results = Some vs
      ∧ env_in_range vars'.

(* THE USE OF A CALL. Every exit of a call, by any continuation, with
   values that the handler accepts, is the use at an environment that
   follows the call. It is so of the return continuation and of the
   exception continuation alike, and of a call of any kind. *)
Definition apply_exits_shown_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (ap : apply_expr) (k : continuation) (metadata : handler_metadata)
    (tenv' : Typing_env.t) (results : list simple),
    results_start good tenv metadata tenv' results ->
    exits_shown good tenv (Apply ap) k metadata [(tenv', results)].

(* A continuation that is neither of the two has no use. *)
Definition apply_exits_shown_other_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (ap : apply_expr) (k : continuation) (metadata : handler_metadata),
    k <> ap_continuation ap ->
    k <> ap_exn_continuation ap ->
    exits_shown good tenv (Apply ap) k metadata [].

(* The property of valuations follows the definition of some
   variables, bound to values in range of their kinds: it holds of
   the valuation that binds them as the machine binds parameters. *)
Definition good_declares (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (params : list (variable * flambda_kind)) : Prop :=
  ∀ (statics : static_env) (vars valuation valuation' : env)
    (vs : list value),
    starts good tenv statics vars valuation ->
    map kind_of_value vs = map snd params ->
    forallb value_in_range vs = true ->
    bind_params (map fst params) vs valuation = Some valuation' ->
    good (Typing_env.add_definitions_of_params tenv params) statics
      valuation'.

(* THE ENVIRONMENT THAT KNOWS ONLY THE KINDS. Variables that the
   environment does not know, one for each parameter of the handler
   and all different, are defined at the kinds that the handler gives
   its parameters: that environment and those variables follow the
   call. The environment has the invariant of the model
   (FlambdaTypingEnvInvariantSpec.typing_env_invariant), as where the
   model defines the parameters of a handler. *)
Definition results_start_declared_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (metadata : handler_metadata) (params : list (variable * flambda_kind)),
    typing_env_invariant tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    map snd params = hm_params_kinds metadata ->
    good_declares good tenv params ->
    results_start good tenv metadata
      (Typing_env.add_definitions_of_params tenv params)
      (map Var (map fst params)).

(* The environment with parameters defined knows every name that the
   environment knows, at any name mode. So a list of outer places
   that is known to the environment of a call is known to the
   environment of its use ([outers_known_more_statement] of
   FlambdaModelExitsSpec.v). No premise on the parameters. *)
Definition declared_knows_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind))
    (n : name),
    Typing_env.mem None tenv n = true ->
    Typing_env.mem None (Typing_env.add_definitions_of_params tenv params) n
    = true.

(* THE PROPERTIES OF FlambdaModelExitsSpec.v FOLLOW SUCH A
   DEFINITION: the property that every valuation has; a property with
   a list of outer places kept, none of which knows a variable that
   is defined; a property with the tags of blocks; a property with
   the values in range. *)
Definition good_declares_always_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind)),
    good_declares good_always tenv params.

Definition good_declares_within_all_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env)) (tenv : Typing_env.t)
    (params : list (variable * flambda_kind)),
    outers_known tenv outers ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    good_declares good tenv params ->
    good_declares (within_all good outers) tenv params.

Definition good_declares_tags_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (params : list (variable * flambda_kind)),
    typing_env_invariant tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    good_declares good tenv params ->
    good_declares (with_tags good) tenv params.

Definition good_declares_range_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (params : list (variable * flambda_kind)),
    good_declares good tenv params ->
    good_declares (with_range good) tenv params.

(* ======================================================================== *)
(* The way up, the two continuations left as they are                       *)
(* ======================================================================== *)

(* The call [ap'] does as the call [ap] does: from a start under
   [tenv] where [ap] has a step, [ap'] has the same step. (It is the
   form of FlambdaStubCallsSpec.demote_call_step_statement.) *)
Definition call_as (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (ap ap' : apply_expr) : Prop :=
  ∀ (statics : static_env) (vars valuation : env) (hp : heap)
    (rd : read_record),
    starts good tenv statics vars valuation ->
    step (alone (Apply ap) vars statics hp rd) <> Undefined ->
    step (alone (Apply ap') vars statics hp rd)
    = step (alone (Apply ap) vars statics hp rd).

Definition call_as_same_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (ap : apply_expr),
    call_as good tenv ap ap.

Definition call_as_trans_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (ap ap' ap'' : apply_expr),
    call_as good tenv ap ap' ->
    call_as good tenv ap' ap'' ->
    call_as good tenv ap ap''.

(* The callee and the arguments replaced by [Simple]s that have their
   values from every start ([simple_as]). The call has a callee. (The
   statement has the form of the model's
   FlambdaSimplifyApplySpec.apply_canonical_statement, with
   [simple_as] where that one has the canonical elements of an
   environment, and [call_as] for its equivalence of terms.) *)
Definition call_as_simples_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (ap : apply_expr) (callee callee' : simple) (args : list simple),
    ap_callee ap = Some callee ->
    simple_as good tenv callee callee' ->
    Forall2 (simple_as good tenv) (ap_args ap) args ->
    call_as good tenv ap (with_callee_and_args ap callee' args).

(* THE CALL KEPT. A call that does as the call does is a rebuilding
   of it, where the answers permit, at every exit of the call from a
   start that the judgement counts, that the rebuilt term leaves as
   the term does. The premise on the answers is one direction, and it
   is asked only of the exits that the call has from such a start:
   they are by its two continuations ([apply_leaves_by_statement]),
   and those by its return continuation have values of the kinds of
   its return arity where the two differ
   ([apply_returns_kinds_statement]). *)
Definition apply_rebuilt_as_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (ap ap' : apply_expr),
    call_as good tenv ap ap' ->
    (∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
       (valuation : env) (w : exit_world),
      starts good tenv statics vars valuation ->
      static_code_closed statics ->
      start_in_range (Apply ap) vars statics hp ->
      exits_world (alone (Apply ap) vars statics hp rd) w ->
      after vars w (Leaves w)) ->
    rebuilt_under good tenv after (Apply ap) (Apply ap').
