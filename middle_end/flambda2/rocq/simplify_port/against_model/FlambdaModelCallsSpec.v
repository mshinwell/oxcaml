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
   step, to a call with other continuations, to a call under a new
   continuation, or to a direct call. Lemmas of the model, stated
   with the two conditions of FlambdaModelExitsSpec.v, which this
   file requires; nothing of that file changes.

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

   THE CONTINUATIONS OF A CALL ON THE WAY UP, ITS KIND, AND A USE
   WHOSE TYPES STATE SUBKINDS. A second account was given to the
   writer of the rules by the writer of the theorems about Simplify's
   [Apply], in a page and in messages; the writer of the rules read
   none of the lines of the compiler that the page names
   ([rebuild_apply] of simplify/simplify_apply_expr.ml, and
   [rewrite_fixed_arity_apply] of simplify/expr_builder.ml with what
   it calls). By that account: where the return continuation has no
   rewrite, or one that does nothing, the call returns to that
   continuation or to its alias, and, where the call can return, the
   exception continuation is replaced by its alias
   ([apply_renamed_rebuilt_statement]). Where the rewrite does
   something, the call is put under a new
   continuation, a wrapper, with one parameter for each component of
   the return arity, at its kind AND AT WHAT THE ARITY STATES BEYOND
   IT, whose handler applies the return continuation to the
   arguments that the rewrite makes of those parameters
   ([apply_under_new_rebuilt_statement] is for the call under a new
   continuation whose handler gives its parameters as they are;
   that the wrapper, which gives the arguments of the rewrite, is a
   rebuilding of that term is for the user of the rules to show, by
   the rules of a [Let_cont] and of an [Apply_cont] of
   FlambdaModelExitsSpec.v under their premises, with
   [apply_exits_admit_statement] for the exits of the call). By the
   messages: on the path of a direct call that is
   kept and not inlined, where the result types of the code are not
   known, the types of the use are the unknown types of the result
   arity of the code, with what it states beyond kinds
   ([params_start_equation_statement]); and the kind of the call is
   made direct at a code id that a meet of code ids answers
   ([call_as_direct_statement], which is for the code of the closure
   that the callee is, and for no other code id). And by a count of
   the tester (its table of reach, version 15, a count outside this
   tree, on runs of Simplify on the tree's test units; the writer of
   the rules did not make it, and read these numbers in its lines
   D10 and meets_give of the direct call kept): at 933 of the 954
   direct calls that are kept and not inlined at the default flags,
   and at 840 of the 859 at -O3, by the table's test of the
   subkinds, what Simplify has recorded for a parameter of the
   handler of the exception continuation does not imply what the use
   states of the value, and the compiler's meet of the type of the
   use with the unknown type of what is recorded does not read as
   that unknown type (told to the writer of the rules in a message:
   the handler's parameter may be null, the type of the use is of a
   value that is not null). For the return continuation, of the 954
   calls: that meet does not read as that unknown type at 59, reads
   as it at 865 and is not decided at 30; of the 859 calls at -O3:
   at 49, at 778 and at 32. For a use whose types say what the
   handler does not state there is
   [exits_shown_accepted_statement], under a premise about the runs
   of the call.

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
   types say more than the kinds. Two rules here give it: for the
   environment that defines the variables at their kinds and knows
   nothing more of them ([results_start_declared_statement]); and,
   through [params_start], for such an environment in which
   variables are then given types, each a type that every value of
   the kind has which is of what the HANDLER states of its parameter
   at that position ([params_start_equation_statement],
   [results_start_bound_statement]). The type is a parameter of that
   rule: the model has no type of a subkind that says something
   (FlambdaTypeGrammar.unknown_with_subkind takes a kind). FOR A USE
   WHOSE TYPES SAY MORE THAN THE HANDLER STATES OF ITS PARAMETERS NO
   RULE HERE GIVES [results_start]. By the first account that is a
   call of code whose result types Simplify knows, and a call at an
   arity that states more than the handler does: the machine does
   not test, where code returns, what an arity states beyond kinds
   (decision D81, and the CR at FlambdaSemanticsSpec.call_code).
   FOR SUCH A USE ONE RULE SHOWS THE EXITS OF THE CALL UNDER A
   PREMISE ABOUT ITS RUNS ([exits_shown_accepted_statement]): the use
   is taken at the metadata that states what its types say, where
   [results_start] has its rules, and every exit of the call by the
   continuation that the handler accepts is of what that metadata
   states. No rule of this file gives that premise: the machine
   tests neither what a return arity states beyond kinds nor what
   is raised. The rule decides nothing about what code returns or
   raises: where the premise fails of some run, it says nothing.

   The way up. [call_as] says that the second call has the first
   step of the first where the first has a step: it is an equality
   of steps of the machine, not of the two calls as they are written,
   and it asks nothing where the first call has no step (the call
   then goes wrong, and nothing is asked of a rebuilding of a term
   where the term goes wrong). The rules here that give it are for a
   call and itself, for two in a row, for the callee and the
   arguments replaced ([call_as_simples_statement]), and for the kind
   made direct at the code of the closure that the callee is
   ([call_as_direct_statement]). A call that does as the call does is
   a rebuilding of it ([apply_rebuilt_as_statement]); one that does
   as the call with two other continuations does is a rebuilding of
   it where the answers permit the same values by those two
   ([apply_renamed_rebuilt_statement]); and a rebuilding of the call
   under a new continuation is a rebuilding of the call
   ([apply_under_new_rebuilt_statement]).

   NOT COVERED, each of these by no rule here:
   - A WRAPPER THAT STATES MORE THAN KINDS, but in one case.
     [apply_under_new_rebuilt_statement] has the premise
     [returns_accepted]: what the call returns is accepted by the
     handler of the new continuation, or the answers permit every
     ending there. The machine does not test what a return arity
     states beyond kinds, so nothing gives that what a call returns
     is of what the wrapper states. The premise is given for a
     wrapper that states kinds only
     ([returns_accepted_kinds_statement]), and under the answers of a
     continuation that stays whose handler accepts no value that the
     wrapper does not ([returns_accepted_kept_at_statement]). No rule
     here gives it otherwise.
   - A CALL OF A CLOSURE WHOSE CODE SIMPLIFY REBUILDS UNDER A NEW
     CODE ID. [call_as_direct_statement] asks that the callee is,
     from every start under the environment, a closure of the code
     that the direct call names: it is for the code of the closure,
     and for no newer version of it. On this machine a direct call
     of a closure of other code than the code named has no step
     (FlambdaSemanticsSpec.shape_of_closure_call). So [call_as]
     fails of a call and the direct call of a newer version of the
     code of its callee WHERE THERE IS A START under the environment
     at which the call has a step and its callee is a closure of
     the older code: there the second call has not that step. Of
     the starts at which the call has no step [call_as] asks
     nothing. The model states that replacement of another machine
     (FlambdaCodeAgeCallsSpec.v), which no rule here is about.
   - A kind changed in another way. By the first account Simplify
     changes the kind in three cases on the path where it knows
     nothing of the callee (a direct call of code that was never
     simplified; a list of code ids of which one was never
     simplified; a call of unknown arity whose callee has a type
     that gives code ids); by the message, two of the three changes
     are no refinement in the model without a premise.
   - A call whose exception continuation has gained extra arguments.
   - A call that is inlined: it is not a call that is kept.
   HOW MANY CALLS OF A PROGRAM THE RULES OF THE WAY UP OF THIS FILE
   REACH HAS NOT BEEN COUNTED BY THE WRITER OF THE RULES.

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

(* ======================================================================== *)
(* A call with other continuations                                          *)
(* ======================================================================== *)

(* The call with two other continuations. *)
Definition with_continuations (ap : apply_expr) (k exn : continuation)
    : apply_expr :=
  Apply_expr (ap_callee ap) (ap_call_kind ap) (ap_args ap) k exn
    (ap_exn_extra_args ap) (ap_args_arity ap) (ap_return_arity ap).

Definition with_continuations_same_statement : Prop :=
  ∀ ap : apply_expr,
    with_continuations ap (ap_continuation ap) (ap_exn_continuation ap) = ap.

(* The world of an exit, left by another continuation. *)
Definition world_by (k : continuation) (w : exit_world) : exit_world :=
  Exit_world k (exit_values w) (exit_statics w) (exit_heap w) (exit_reads w).

(* The world of an exit of a call, as the call with the continuations
   [k'] and [exn'] leaves it: by [k'] where the call leaves by its
   return continuation, by [exn'] where it leaves by its exception
   continuation. *)
Definition world_renamed (ap : apply_expr) (k' exn' : continuation)
    (w : exit_world) : exit_world :=
  if Pos.eqb (exit_cont w) (ap_continuation ap)
  then world_by k' w
  else if Pos.eqb (exit_cont w) (ap_exn_continuation ap)
       then world_by exn' w
       else w.

(* Stated, so that no proof need unfold it. *)
Definition world_renamed_parts_statement : Prop :=
  ∀ (ap : apply_expr) (k' exn' : continuation) (w : exit_world),
    (exit_cont w = ap_continuation ap ->
     world_renamed ap k' exn' w = world_by k' w)
    ∧ (exit_cont w <> ap_continuation ap ->
       exit_cont w = ap_exn_continuation ap ->
       world_renamed ap k' exn' w = world_by exn' w)
    ∧ (exit_cont w <> ap_continuation ap ->
       exit_cont w <> ap_exn_continuation ap ->
       world_renamed ap k' exn' w = w).

(* THE CALL WITH OTHER CONTINUATIONS. A call that does as the call
   with the continuations [k'] and [exn'] does is a rebuilding of the
   call, where the answers permit, at every exit of the call from a
   start that the judgement counts, that the rebuilt term leaves with
   the same values by [k'] or by [exn']. The two continuations of the
   call differ. *)
Definition apply_renamed_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (ap ap' : apply_expr) (k' exn' : continuation),
    ap_continuation ap <> ap_exn_continuation ap ->
    call_as good tenv (with_continuations ap k' exn') ap' ->
    (∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
       (valuation : env) (w : exit_world),
      starts good tenv statics vars valuation ->
      static_code_closed statics ->
      start_in_range (Apply ap) vars statics hp ->
      exits_world (alone (Apply ap) vars statics hp rd) w ->
      after vars w (Leaves (world_renamed ap k' exn' w))) ->
    rebuilt_under good tenv after (Apply ap) (Apply ap').

(* ======================================================================== *)
(* A call under a new continuation                                          *)
(* ======================================================================== *)

(* The handler that gives its parameters to [k]. (The model's
   FlambdaWrapReturnsSpec.wrapper is this handler with one parameter
   left out of the arguments; there a call returns to [k] itself,
   bound again under a [Let_cont], and here to a new continuation.) *)
Definition forwarding_handler (k : continuation) (ys : list variable)
    (metadata : handler_metadata) : continuation_handler :=
  Handler ys metadata (Apply_cont (Apply_cont_expr k (map Var ys) None)).

(* The call under a new continuation [k'], to which it returns, and
   whose handler gives what the call returns to the return
   continuation of the call. *)
Definition call_under_new (ap : apply_expr) (k' : continuation)
    (ys : list variable) (metadata : handler_metadata) : expr :=
  Let_cont_non_recursive k'
    (forwarding_handler (ap_continuation ap) ys metadata)
    (Apply (with_continuations ap k' (ap_exn_continuation ap))).

(* WHAT THE CALL RETURNS IS ACCEPTED: at every exit of the call by its
   return continuation, from a start that the judgement counts, a
   handler with this metadata accepts the values, or the answers
   permit every ending. *)
Definition returns_accepted
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (ap : apply_expr) (metadata : handler_metadata)
    : Prop :=
  ∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (valuation : env) (w : exit_world),
    starts good tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range (Apply ap) vars statics hp ->
    exits_world (alone (Apply ap) vars statics hp rd) w ->
    exit_cont w = ap_continuation ap ->
    accepts metadata w ∨ ∀ o : ending, after vars w o.

(* A handler that states the kinds of the return arity, and nothing
   more of its parameters, accepts what the call returns. *)
Definition returns_accepted_kinds_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (ap : apply_expr) (metadata : handler_metadata),
    ap_continuation ap <> ap_exn_continuation ap ->
    hm_params_kinds metadata = unarize (ap_return_arity ap) ->
    hm_params_subkinds metadata = [] ->
    returns_accepted good tenv after ap metadata.

(* Under the answers of a continuation that stays, whose handler
   accepts no value that this one does not: every ending is permitted
   where that handler does not accept the values. *)
Definition returns_accepted_kept_at_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (ap : apply_expr) (metadata metadata0 : handler_metadata)
    (mask : option (list bool)),
    (∀ w : exit_world, accepts metadata0 w -> accepts metadata w) ->
    returns_accepted good tenv
      (answers_kept_at (ap_continuation ap) metadata0 mask after) ap metadata.

(* THE CALL UNDER A NEW CONTINUATION. A rebuilding of the call under
   a new continuation is a rebuilding of the call. The parameters of
   the new handler are distinct, and as many as the kinds that it
   gives; the new continuation is not the exception continuation of
   the call; the two continuations of the call differ; and what the
   call returns is accepted. *)
Definition apply_under_new_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (ap : apply_expr) (k' : continuation)
    (ys : list variable) (metadata : handler_metadata) (e' : expr),
    ap_continuation ap <> ap_exn_continuation ap ->
    k' <> ap_exn_continuation ap ->
    distinct ys = true ->
    length ys = length (hm_params_kinds metadata) ->
    returns_accepted good tenv after ap metadata ->
    rebuilt_under good tenv after (call_under_new ap k' ys metadata) e' ->
    rebuilt_under good tenv after (Apply ap) e'.

(* ======================================================================== *)
(* The environment of parameters bound to what a call gives                 *)
(* ======================================================================== *)

(* The environment [target] follows the binding of the parameters,
   for a handler with this metadata: from a start under [tenv], with
   the parameters bound to ANY values in range of the kinds that the
   handler gives them and of what it states of them, a run starts
   under [target], with the same static environment and a valuation
   that is [good']. (FlambdaModelJoinExitsSpec.target_shown, of this
   folder, is a property of the same kind, for the environment of a
   handler that is made with meets; it says with what the valuation
   of the handler agrees, which this one does not.) *)
Definition params_start (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (metadata : handler_metadata)
    (params : list variable) (target : Typing_env.t) : Prop :=
  ∀ (statics : static_env) (vars valuation : env) (vs : list value)
    (handler_vars : env),
    starts good tenv statics vars valuation ->
    map kind_of_value vs = hm_params_kinds metadata ->
    values_of_subkinds statics vs (hm_params_subkinds metadata) = true ->
    forallb value_in_range vs = true ->
    bind_params params vs vars = Some handler_vars ->
    ∃ valuation' : env, starts good' target statics handler_vars valuation'.

(* The environment that knows only the kinds follows it. *)
Definition params_start_declared_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (metadata : handler_metadata) (params : list (variable * flambda_kind)),
    typing_env_invariant tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    map snd params = hm_params_kinds metadata ->
    good_declares good tenv params ->
    params_start good good tenv metadata (map fst params)
      (Typing_env.add_definitions_of_params tenv params).

(* The parameters that are defined may occur in terms under that
   environment. *)
Definition declared_in_scope_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind))
    (x : variable),
    typing_env_invariant tenv ->
    distinct (map fst params) = true ->
    (∀ y : variable,
      y ∈ map fst params -> Typing_env.mem None tenv (Name_var y) = false) ->
    x ∈ map fst params ->
    in_scope_in_terms (Typing_env.add_definitions_of_params tenv params) x.

(* The property of valuations follows a variable given a type that
   its value has: where the first holds of a valuation under the
   environment, and the value that the valuation has for the variable
   has the type, the second holds of that valuation under the
   environment with the equation. *)
Definition good_typed (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (ty : flambda_type) : Prop :=
  ∀ (statics : static_env) (valuation : env) (v : value),
    good tenv statics valuation ->
    lookup x valuation = Some v ->
    type_satisfied statics valuation v ty ->
    good' (Typing_env.replace_equation tenv (Name_var x) ty) statics valuation.

(* THE PROPERTIES OF FlambdaModelExitsSpec.v FOLLOW SUCH AN EQUATION:
   the property that every valuation has; a property with a list of
   outer places kept; a property with the tags of blocks, where no
   name under a [Get_tag] relation in the type holds an immediate; a
   property with the values in range. *)
Definition good_typed_always_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (x : variable) (ty : flambda_type),
    good_typed good good_always tenv x ty.

Definition good_typed_within_all_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env)) (tenv : Typing_env.t) (x : variable)
    (ty : flambda_type),
    good_typed good good' tenv x ty ->
    good_typed (within_all good outers) (within_all good' outers) tenv x ty.

Definition good_typed_tags_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (ty : flambda_type),
    (∀ valuation : env, type_tags_of_blocks valuation ty) ->
    good_typed good good' tenv x ty ->
    good_typed (with_tags good) (with_tags good') tenv x ty.

Definition good_typed_range_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (ty : flambda_type),
    good_typed good good' tenv x ty ->
    good_typed (with_range good) (with_range good') tenv x ty.

(* ONE PARAMETER GIVEN A TYPE. An environment that follows the
   binding still follows it after the parameter at one position is
   given a type that every value of its kind has which is of what the
   handler states at that position. The type names variables that may
   occur in terms under the environment, and the property of
   valuations follows the equation. *)
Definition params_start_equation_statement : Prop :=
  ∀ (good good' good'' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (metadata : handler_metadata)
    (params : list variable) (i : nat) (x : variable) (k : flambda_kind)
    (sk : param_subkind) (ty : flambda_type),
    params_start good good' tenv metadata params target ->
    distinct params = true ->
    nth_error params i = Some x ->
    nth_error (hm_params_kinds metadata) i = Some k ->
    nth_error (hm_params_subkinds metadata) i = Some sk ->
    in_scope_in_terms target x ->
    (∀ y : variable, y ∈ free_variables ty -> in_scope_in_terms target y) ->
    (∀ (statics : static_env) (vars : env) (v : value),
      kind_of_value v = k ->
      value_at statics sk v = true ->
      type_satisfied statics vars v ty) ->
    good_typed good' good'' target x ty ->
    params_start good good'' tenv metadata params
      (Typing_env.replace_equation target (Name_var x) ty).

(* THE WAY DOWN. Such an environment, with the parameters as the
   results, follows a call. *)
Definition results_start_bound_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (metadata : handler_metadata)
    (params : list variable),
    distinct params = true ->
    length params = length (hm_params_kinds metadata) ->
    params_start good good tenv metadata params target ->
    results_start good tenv metadata target (map Var params).

(* THE EXITS OF A CALL ADMIT IT, by any continuation, for a handler
   with those parameters. *)
Definition apply_exits_admit_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (ap : apply_expr) (k : continuation)
    (params : list variable) (metadata : handler_metadata),
    params_start good good' tenv metadata params target ->
    exits_admit good good' tenv (Apply ap) k params metadata target.

(* There are variables that an environment does not know, as many as
   wanted, all different. *)
Definition fresh_params_exist_statement : Prop :=
  ∀ (tenv : Typing_env.t) (kinds : list flambda_kind),
    ∃ params : list (variable * flambda_kind),
      map snd params = kinds
      ∧ distinct (map fst params) = true
      ∧ ∀ x : variable,
          x ∈ map fst params ->
          Typing_env.mem None tenv (Name_var x) = false.

(* ======================================================================== *)
(* A call made direct                                                       *)
(* ======================================================================== *)

(* A call whose callee is, from every start, a closure of the code
   [c] does as the direct call of [c] does. The call has a callee.
   (The model has this of a call of unknown arity, as an equivalence:
   of two states, FlambdaApplySpec.apply_indirect_known_statement;
   and of two terms under an environment of whose callee's type the
   prover proves an entry,
   FlambdaSimplifyApplySpec.apply_direct_proved_statement, after
   which this statement is written. [callee_code_proved_statement]
   of that file gives the premise here from such an answer of the
   prover, with [starts_satisfies_statement] of
   FlambdaModelExitsSpec.v. This statement is for a call of every
   kind, and it is one way: where the call has a step.) *)
Definition call_as_direct_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (ap : apply_expr) (callee : simple) (c : code_id),
    ap_callee ap = Some callee ->
    (∀ (statics : static_env) (vars valuation : env) (v : value),
      starts good tenv statics vars valuation ->
      eval_simple vars callee = Some v ->
      ∃ slots : list (value_slot * value),
        closure_of statics v = Some (c, slots)) ->
    call_as good tenv ap (with_call_kind ap (Direct c)).

(* ======================================================================== *)
(* A use whose types say more than the handler states                       *)
(* ======================================================================== *)

(* THE EXITS SHOWN FOR A HANDLER THAT STATES LESS. Uses that show the
   exits of a term by [k] that a handler with the metadata
   [metadata'] accepts show those that a handler with [metadata]
   accepts, where every exit of the term by [k], from a start that
   the judgement counts, that the second accepts is accepted by the
   first. THE PREMISE IS ABOUT THE RUNS OF THE TERM. For a call it
   says that what the call gives [k] is of what [metadata'] states,
   and NO RULE OF THIS FILE GIVES IT: the machine tests neither what
   a return arity states beyond kinds nor what is raised. The rule
   decides nothing about what code returns or raises: where the
   premise fails of some run, the rule says nothing. *)
Definition exits_shown_accepted_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (e : expr) (k : continuation) (metadata metadata' : handler_metadata)
    (uses : list (Typing_env.t * list simple)),
    (∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
       (valuation : env) (w : exit_world),
      starts good tenv statics vars valuation ->
      static_code_closed statics ->
      start_in_range e vars statics hp ->
      exits_world (alone e vars statics hp rd) w ->
      exit_cont w = k ->
      accepts metadata w ->
      accepts metadata' w) ->
    exits_shown good tenv e k metadata' uses ->
    exits_shown good tenv e k metadata uses.
