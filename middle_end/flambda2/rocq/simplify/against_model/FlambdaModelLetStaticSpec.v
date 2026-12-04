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

(* Lemmas of the model about a [Let_static] whose group binds no code, kept
   with its group as it is and its body rebuilt under an environment that
   follows the group ([let_static_starts]). They use the judgements
   [rebuilt_under] (the way up) and [exits_shown] (the way down) of
   FlambdaModelExitsSpec.v. The proofs are in FlambdaModelLetStaticProofs.v.
   README.md explains the terms model, starts, in range and [good].

   The rules are meant for a [Let] of static constants at the toplevel of a
   unit, each kept at its symbol: the case [Static_consts] of
   simplify/simplify_named.ml, simplify/simplify_static_const.ml, and
   [place_lifted_constants] of simplify/expr_builder.ml. The original and
   rebuilt [Let_static] have the same bindings. From the same start, either
   both enter their bodies with the same static environment, or neither
   takes a step. On the way down, uses that account for the body's exits
   by [k] also account for those of the [Let_static] by [k].

   [let_static_rebuilt_statement] is written after [let_static_typed_statement]
   (lines 396 to 401 of deprecated/simplify/FlambdaSimplifyStaticsSpec.v), and
   [let_static_starts_typed_statement] after
   [add_static_bindings_env_satisfies_statement] (lines 388 to 393 of that
   file). [let_static_starts] and [let_static_exits_shown_statement] are
   [let_starts] and [let_exits_shown_statement] of FlambdaModelExitsSpec.v,
   said of a [Let_static]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaSimplifyStaticsSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A group that binds no code                                               *)
(* ======================================================================== *)

(* The binding binds no code: it binds a symbol, or it names deleted
   code, which the machine does not bind. *)
Definition binding_binds_no_code (binding : static_binding) : bool :=
  match binding with
  | Bind_code _ _ => false
  | Bind_deleted_code _ | Bind_symbol _ _ => true
  end.

Definition bindings_bind_no_code (bindings : list static_binding) : bool :=
  forallb binding_binds_no_code bindings.

(* A group that binds no code leaves the code of the static environment
   as it is. *)
Definition no_code_keeps_code_statement : Prop :=
  ∀ (vars : env) (bindings : list static_binding)
    (statics statics' : static_env),
    bindings_bind_no_code bindings = true ->
    eval_static_bindings vars bindings statics = Some statics' ->
    static_code statics' = static_code statics.

(* ======================================================================== *)
(* The environment follows a [Let_static]                                   *)
(* ======================================================================== *)

(* A group has run in range when the variables and the static environments
   before and after it are in range (FlambdaRangeSpec.v). This holds if the
   [Let_static] starts in range and its bindings evaluate successfully. *)
Definition static_run_in_range (vars : env) (statics statics' : static_env)
    : Prop :=
  env_in_range vars ∧ statics_in_range statics ∧ statics_in_range statics'.

Definition let_static_run_in_range_statement : Prop :=
  ∀ (bindings : list static_binding) (body : expr) (vars : env)
    (statics statics' : static_env) (hp : heap),
    start_in_range (Let_static bindings body) vars statics hp ->
    eval_static_bindings vars bindings statics = Some statics' ->
    static_run_in_range vars statics statics'
    ∧ start_in_range body vars statics' hp.

(* [tenv'] follows the group: from a start under [tenv] where the group
   has run in range to a static environment, a run starts under [tenv']
   with that static environment, the same variables and a [good']
   valuation, which may differ from the valuation of the start. *)
Definition let_static_starts
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (bindings : list static_binding)
    (tenv' : Typing_env.t) : Prop :=
  ∀ (statics statics' : static_env) (vars valuation : env),
    starts good tenv statics vars valuation ->
    static_run_in_range vars statics statics' ->
    eval_static_bindings vars bindings statics = Some statics' ->
    ∃ valuation' : env, starts good' tenv' statics' vars valuation'.

(* ======================================================================== *)
(* The way up and the way down                                              *)
(* ======================================================================== *)

(* The way up: [rebuilt_under] holds of the [Let_static] kept with its
   group if it holds of the body under an environment that follows the
   group. [after] takes the variables at the start, which the group does
   not change, so nothing more is asked of it. *)
Definition let_static_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (after : answers)
    (bindings : list static_binding) (body body' : expr),
    (* CR-someday mshinwell: This premise, and the same premise of
       [let_static_exits_shown_statement], leave out a group that binds
       code: the judgements are of a static environment whose code is
       closed, and nothing here shows that the code a group binds is
       closed. *)
    bindings_bind_no_code bindings = true ->
    let_static_starts good good' tenv bindings tenv' ->
    rebuilt_under good' tenv' after body body' ->
    rebuilt_under good tenv after (Let_static bindings body)
      (Let_static bindings body').

(* The way down: uses that account for the exits by [k] of the body, under
   an environment that follows the group, account for those of the
   [Let_static]. The same property [good] holds before and after the
   group. *)
Definition let_static_exits_shown_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (bindings : list static_binding)
    (body : expr) (k : continuation) (metadata : handler_metadata)
    (uses : list (Typing_env.t * list simple)),
    bindings_bind_no_code bindings = true ->
    let_static_starts good good tenv bindings tenv' ->
    exits_shown good tenv' body k metadata uses ->
    exits_shown good tenv (Let_static bindings body) k metadata uses.

(* ======================================================================== *)
(* One way in which the environment follows a [Let_static]                  *)
(* ======================================================================== *)

(* [add_static_bindings] (deprecated/simplify/FlambdaSimplifyStaticsSpec.v),
   the environment that the model makes for the body, follows the group.
   It defines the symbols of the group, each with the type of its constant
   where it has one. [good_always] adds no further condition on the valuation
   required by [starts]. *)
Definition let_static_starts_typed_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (bindings : list static_binding),
    let_static_starts good good_always tenv bindings
      (add_static_bindings tenv bindings).
