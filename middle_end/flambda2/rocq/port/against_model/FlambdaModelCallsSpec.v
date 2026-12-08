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

(* Lemmas of the model about a call that Simplify keeps: where a call leaves,
   which environments the uses of its continuations may have on the way down,
   and when a call rebuilt on the way up is a rebuilding of it in the sense of
   [rebuilt_under] (FlambdaModelExitsSpec.v). They are for a call that
   Simplify does not inline, on the path where it knows nothing of the callee
   ([simplify_function_call_where_callee's_type_unavailable] of
   simplify/simplify_apply_expr.ml, with [simplify_apply_shared] before it and
   [rebuild_apply] on the way up), and for the changes to continuations made
   by [rebuild_apply] with [rewrite_fixed_arity_apply] of
   simplify/expr_builder.ml. The lemmas are about the model only.

   On the way down Simplify records one use of each continuation of the call.
   [apply_exits_shown_statement] shows the exits of a call by one use at an
   environment that follows the call ([results_start]);
   [exits_shown_accepted_statement] is for a use whose types say more than
   the handler states of its parameters. On the way up Simplify makes the
   call again with its callee and arguments simplified ([call_as]).
   [apply_rebuilt_as_statement], [apply_renamed_rebuilt_statement] and
   [apply_under_new_rebuilt_statement] make a rebuilding of the call kept as
   it is, given two other continuations, or put under a new continuation.

   README.md explains the terms model and Rocq text of Simplify. The proofs
   are in FlambdaModelCallsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaSubkindSpec FlambdaExitWorldSpec FlambdaBindersSpec
  FlambdaRunUnderSpec FlambdaNominalSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaSimplifyApplySpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* What the machine does at a call                                          *)
(* ======================================================================== *)

(* A term that binds nothing static ([binds_statics]) leaves with the static
   environment that it started with. A call is such a term whatever code it
   runs, since the machine does not run code whose body binds something
   static. *)
Definition quiet_keeps_statics_statement : Prop :=
  ∀ (e : expr) (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (w : exit_world),
    binds_statics e = false ->
    exits_world (alone e vars statics hp rd) w ->
    exit_statics w = statics.

(* With closed static code, a call leaves by one of its two continuations.
   It is [leaves_by_free_statement] of FlambdaModelExitsSpec.v at a call. *)
Definition apply_leaves_by_statement : Prop :=
  ∀ (ap : apply_expr) (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (w : exit_world),
    static_code_closed statics ->
    exits_world (alone (Apply ap) vars statics hp rd) w ->
    exit_cont w = ap_continuation ap ∨ exit_cont w = ap_exn_continuation ap.

(* With closed static code, what a call gives its return continuation is of
   the kinds of its return arity, at every exit of its whole run: code
   returns through a [Return_at], which tests the kinds, and a partial
   application gives one value of kind [Value]. The two continuations must
   differ: where they are the same, an exception leaves by it with values
   that nothing tests. *)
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

(* [tenv'] and [results] follow a call under [tenv], for a handler with this
   metadata: from a start under [tenv] with its variables in range, for any
   values in range that the handler accepts (of the kinds of its parameters
   and of the subkinds that it states of them), a run starts under [tenv'],
   with the same static environment and variables in range, in which
   [results] hold those values. *)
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

(* The use of a call: every exit whose values the handler accepts, from a
   start in range under [tenv] with closed static code, is shown by one use
   at an environment that follows the call. This holds for
   any continuation, including both of the call's, and for a call of any
   kind. *)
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

(* [good] follows the definition of the variables [params], bound to values
   in range of their kinds: it holds, under [tenv] with them defined, of the
   valuation that binds them as the machine binds parameters. *)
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

(* The environment that knows only the kinds: variables that [tenv] does not
   bind, all different, defined at the kinds of the handler's parameters,
   follow the call. [tenv] has the model's invariant
   ([typing_env_invariant]), as where the model defines a handler's
   parameters. *)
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

(* The environment with parameters defined binds every name that [tenv]
   binds, without a minimum name mode. So outer places known to the
   environment of a call are known to that of its use
   ([outers_known_more_statement] of FlambdaModelExitsSpec.v). *)
Definition declared_knows_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind))
    (n : name),
    Typing_env.mem None tenv n = true ->
    Typing_env.mem None (Typing_env.add_definitions_of_params tenv params) n
    = true.

(* The properties of FlambdaModelExitsSpec.v follow such a definition: the
   property that every valuation has, [within_all] with a list of outer
   places, [with_tags] and [with_range]. *)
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

(* The call [ap'] does as [ap] does: from a start under [tenv] where [ap] has
   a step, [ap'] has the same step. It is an equality of steps of the machine,
   in the form of FlambdaStubCallsSpec.demote_call_step_statement. *)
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

(* The call with its callee and arguments replaced by [Simple]s that have
   their values from every start ([simple_as]) matches every defined first
   step of the call. It has the form of
   FlambdaSimplifyApplySpec.apply_canonical_statement, with [simple_as] for
   the canonical elements and [call_as] for its equivalence of terms. *)
Definition call_as_simples_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (ap : apply_expr) (callee callee' : simple) (args : list simple),
    ap_callee ap = Some callee ->
    simple_as good tenv callee callee' ->
    Forall2 (simple_as good tenv) (ap_args ap) args ->
    call_as good tenv ap (with_callee_and_args ap callee' args).

(* The call kept: a call that does as the call does is a rebuilding of it,
   where the answers permit that the rebuilt term leaves as the term does at
   every exit of the call from a start in range under [tenv] with closed
   static code. Those exits are by the two continuations
   ([apply_leaves_by_statement]); by the return continuation, where the two
   differ, their values have the kinds of the return arity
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
(* CR-someday mshinwell: [with_continuations] keeps [ap_exn_extra_args], and no
   rule of this file is for a call whose exception continuation has gained extra
   arguments, as Simplify may give it on the way up ([rebuild_apply]). *)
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

(* An exit by the return continuation goes by [k']; otherwise an exit by the
   exception continuation goes by [exn']. Any other exit is unchanged. *)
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

(* The original continuations differ. If [ap'] matches each defined first
   step of the call with continuations [k'] and [exn'], and the answers
   permit the renamed world at each exit from an in-range start under [tenv]
   with closed static code, [ap'] is a rebuilding of [ap]. *)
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

(* The handler that gives its parameters, as they are, to [k]. *)
Definition forwarding_handler (k : continuation) (ys : list variable)
    (metadata : handler_metadata) : continuation_handler :=
  Handler ys metadata (Apply_cont (Apply_cont_expr k (map Var ys) None)).

(* The call under a new continuation [k'], to which it returns, and whose
   handler gives what the call returns to the call's return continuation. *)
Definition call_under_new (ap : apply_expr) (k' : continuation)
    (ys : list variable) (metadata : handler_metadata) : expr :=
  Let_cont_non_recursive k'
    (forwarding_handler (ap_continuation ap) ys metadata)
    (Apply (with_continuations ap k' (ap_exn_continuation ap))).

(* What the call returns is accepted: at every exit of the call by its return
   continuation, from a start in range under [tenv] with closed static code,
   a handler with this metadata accepts the values, or the answers permit
   every ending. *)
(* CR-someday mshinwell: No rule of this file gives [returns_accepted] for a
   new handler that states more than kinds, as Simplify's wrapper may, except
   under [answers_kept_at]: the machine does not test what a return arity
   states beyond kinds (the CR at FlambdaCallSpec.call_code). *)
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

(* When the call's two continuations differ, a handler that states the kinds
   of the return arity, and nothing more of its parameters, accepts what the
   call returns. *)
Definition returns_accepted_kinds_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (ap : apply_expr) (metadata : handler_metadata),
    ap_continuation ap <> ap_exn_continuation ap ->
    hm_params_kinds metadata = unarize (ap_return_arity ap) ->
    hm_params_subkinds metadata = [] ->
    returns_accepted good tenv after ap metadata.

(* Under [answers_kept_at] at the return continuation, with a handler that
   accepts no value that this one does not, what the call returns is
   accepted: every ending is permitted where that handler rejects the
   values. *)
Definition returns_accepted_kept_at_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (ap : apply_expr) (metadata metadata0 : handler_metadata)
    (mask : option (list bool)),
    (∀ w : exit_world, accepts metadata0 w -> accepts metadata w) ->
    returns_accepted good tenv
      (answers_kept_at (ap_continuation ap) metadata0 mask after) ap metadata.

(* The call under a new continuation: a rebuilding of [call_under_new] is a
   rebuilding of the call. *)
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

(* [target] follows the binding of the parameters, for a handler with this
   metadata: from a start under [tenv], with [params] bound to any values in
   range that the handler accepts, a run starts under [target] with the same
   static environment and a valuation that is [good']. *)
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

(* The environment with the parameters defined at their kinds, and nothing
   more of them, follows the binding. *)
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

(* The parameters so defined may occur in terms under that environment. *)
Definition declared_in_scope_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind))
    (x : variable),
    typing_env_invariant tenv ->
    distinct (map fst params) = true ->
    (∀ y : variable,
      y ∈ map fst params -> Typing_env.mem None tenv (Name_var y) = false) ->
    x ∈ map fst params ->
    in_scope_in_terms (Typing_env.add_definitions_of_params tenv params) x.

(* [good'] follows the equation of [x] to [ty]: where [good] holds of a
   valuation under [tenv] and its value for [x] has the type [ty], [good']
   holds of it under [tenv] with the equation. *)
Definition good_typed (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (ty : flambda_type) : Prop :=
  ∀ (statics : static_env) (valuation : env) (v : value),
    good tenv statics valuation ->
    lookup x valuation = Some v ->
    type_satisfied statics valuation v ty ->
    good' (Typing_env.replace_equation tenv (Name_var x) ty) statics valuation.

(* The properties of FlambdaModelExitsSpec.v follow such an equation: the
   property that every valuation has, [within_all] with a list of outer
   places, [with_tags] where no name under a [Get_tag] relation in the type
   holds an immediate ([type_tags_of_blocks]), and [with_range]. *)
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

(* One parameter given a type: an environment that follows the binding still
   does after the parameter at one position is given a type that every value
   of its kind and subkind has. The type is a parameter of the lemma. *)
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
    (* CR-someday mshinwell: This rule cannot give a parameter a type stronger
       than its handler's kind and subkind imply, even when Simplify knows the
       result type of the code. *)
    (∀ (statics : static_env) (vars : env) (v : value),
      kind_of_value v = k ->
      value_at statics sk v = true ->
      type_satisfied statics vars v ty) ->
    good_typed good' good'' target x ty ->
    params_start good good'' tenv metadata params
      (Typing_env.replace_equation target (Name_var x) ty).

(* The way down: such an environment, with the parameters as the results,
   follows a call. *)
Definition results_start_bound_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (metadata : handler_metadata)
    (params : list variable),
    distinct params = true ->
    length params = length (hm_params_kinds metadata) ->
    params_start good good tenv metadata params target ->
    results_start good tenv metadata target (map Var params).

(* The exits of a call by any continuation allow [target] for a handler with
   these parameters ([exits_admit]). *)
Definition apply_exits_admit_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (ap : apply_expr) (k : continuation)
    (params : list variable) (metadata : handler_metadata),
    params_start good good' tenv metadata params target ->
    exits_admit good good' tenv (Apply ap) k params metadata target.

(* For any environment and kinds there are variables of those kinds, all
   different, that the environment does not bind. *)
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

(* If every value of the callee from a start under [tenv] is a closure of
   [c], the direct call of [c] matches every defined first step of the
   original call. It follows
   FlambdaSimplifyApplySpec.apply_direct_proved_statement; that file's
   [callee_code_proved_statement] gives the premise from an answer of the
   prover, with [starts_satisfies_statement] (FlambdaModelExitsSpec.v). *)
(* CR-someday mshinwell: [call_as_direct_statement], like every rule of this
   file, is not for a call whose kind is changed otherwise than to [Direct] at
   the code of its callee. Simplify may demote a direct call, forget a set of
   code ids, or promote an unknown-arity call to known arity. In the model a
   known-arity call must be full and its code id allowed. *)
Definition call_as_direct_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (ap : apply_expr) (callee : simple) (c : code_id),
    ap_callee ap = Some callee ->
    (* CR-someday mshinwell: This premise leaves out a direct call that names
       a newer version of the callee's code, as where Simplify rebuilds the
       code under a new code id: on this machine a direct call of a closure
       of other code than the code named has no step
       (FlambdaCallSpec.shape_of_closure_call). FlambdaCodeAgeCallsSpec.v
       describes that replacement on another machine. *)
    (∀ (statics : static_env) (vars valuation : env) (v : value),
      starts good tenv statics vars valuation ->
      eval_simple vars callee = Some v ->
      ∃ slots : list (value_slot * value),
        closure_of statics v = Some (c, slots)) ->
    call_as good tenv ap (with_call_kind ap (Direct c)).

(* ======================================================================== *)
(* A use whose types say more than the handler states                       *)
(* ======================================================================== *)

(* Uses that show the exits of a term by [k] for a handler with [metadata']
   show those for a handler with [metadata], where every exit by [k] that
   [metadata] accepts, from a start in range under [tenv] with closed static
   code, is accepted by [metadata']. For a call one can choose [metadata'] to
   express the types of its use. *)
Definition exits_shown_accepted_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (e : expr) (k : continuation) (metadata metadata' : handler_metadata)
    (uses : list (Typing_env.t * list simple)),
    (* CR-someday mshinwell: For a call, this premise says that each exit by
       [k] that [metadata] accepts from such a start must satisfy
       [metadata'], and no rule of this file gives it: the machine tests
       neither what a return arity states beyond kinds nor what is raised. *)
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
