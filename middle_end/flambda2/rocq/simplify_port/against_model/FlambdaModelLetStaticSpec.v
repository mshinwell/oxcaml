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

(* THE ORIGIN OF THIS FILE. Two statements here are written after two
   statements of the model's simplify/FlambdaSimplifyStaticsSpec.v, a
   file of this project that has the same notice.
   [let_static_rebuilt_statement] is after
   [let_static_typed_statement] (its lines 396 to 401): the same two
   terms, with one group in both, and the body under the environment
   of the group; that statement is of the model's refinement of two
   terms under an environment
   (FlambdaTypingEnvRefinementSpec.expr_refines_under), for any group
   and for the environment that the model makes for the body
   ([add_static_bindings]); the one here is of the judgement of the
   way up ([rebuilt_under]), with the environment of the body a
   parameter. [let_static_starts_typed_statement] is
   [add_static_bindings_env_satisfies_statement] (its lines 388 to
   393) with the valuation hidden, and the premise of
   [let_static_starts] that the group has a static environment is a
   line of that statement. [let_static_exits_shown_statement] and
   [let_static_starts] are [let_exits_shown_statement] and
   [let_starts] of FlambdaModelExitsSpec.v, a file of the same
   writer, said of a [Let_static]. No file of the compiler was read
   for this file. *)

(* A [Let_static] that binds no code, rebuilt: its bindings as they
   are, and its body rebuilt under the environment that knows the
   symbols. Lemmas of the model, stated with the two conditions of
   FlambdaModelExitsSpec.v, which this file requires; nothing of that
   file changes.

   This file names the model only. It is to be reviewed: the
   definitions and the statements.

   WHAT OF SIMPLIFY THE RULES ARE FOR: a [Let] of static constants at
   the toplevel of a unit, whose group binds no code and no closure:
   blocks of constants, boxed numbers and strings, each kept at its
   symbol, with no constant shared and none put in another place. The
   account of it was given to the writer of the rules by the writer of
   the theorems about Simplify's [Let], in a page and in a message
   (the case [Static_consts] of simplify/simplify_named.ml,
   simplify/simplify_static_const.ml, and [place_lifted_constants] of
   simplify/expr_builder.ml on the way up); the writer of the rules
   read no file of the compiler and none of Simplify's Rocq text for
   them. The form of the first rule and of [let_static_starts] is the
   form that that writer asked for, but that the rule has the premise
   that the group binds no code, and that [let_static_starts] gives
   its user that the group has run in range and asks for a valuation
   that may be another one than that of the start. The rules ask of
   a group only that it binds no code: a group that binds a symbol to
   a closure of code bound before is not left out. The rules are
   about the model only: that a [Let] of Simplify reads as the
   [Let_static] of a rule, and that the environment of Simplify is
   the one of a rule, is not proved here.

   WHAT THE MACHINE DOES AT A [Let_static]
   (FlambdaSemanticsSpec.step, [eval_static_bindings]): it adds the
   bindings of the group to the static environment, in their order,
   and goes on with the body under the same variables. A binding of
   deleted code adds nothing and stops nothing, whether its code id
   is bound or not. The machine has no step where a binding of code
   is of a code id that is bound already, or a binding of a symbol is
   of a symbol that is bound already (by the static environment of
   the start or by a binding before it in the group), or a constant
   of the group has no value. THE TWO TERMS OF A RULE HAVE THE SAME
   GROUP, so from one start they come by that step to the same static
   environment, or neither has a step: no rule here relates different
   static environments made by the first step of a [Let_static]. What
   follows that step is judged by [after], as everywhere in
   FlambdaModelExitsSpec.v. The world of an exit has its static
   environment (FlambdaExitWorldSpec.exit_world); where [after] is
   [answers_same] it asks the same world, static environment
   included, and another [after] may permit a rebuilt body that
   leaves with other statics. Nothing is asked of the place of the
   [Let_static] in its unit; from a start where the group has no
   value the term goes wrong, and the rules ask nothing there.

   WHAT IS NOT HERE. A group that binds code (the judgements are of
   a static environment whose code is closed, and nothing here says
   that code which a group binds is closed). A group that is rebuilt
   to another group: constants in another order, a constant bound to
   another symbol, two equal constants made one, a field replaced by
   another [Simple]. A [Let_static] that is not kept. The model's
   [Let_set_of_closures].

   The proofs are in FlambdaModelLetStaticProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaSimplifyStaticsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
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

(* Such a group leaves the code of the static environment as it is. *)
Definition no_code_keeps_code_statement : Prop :=
  ∀ (vars : env) (bindings : list static_binding)
    (statics statics' : static_env),
    bindings_bind_no_code bindings = true ->
    eval_static_bindings vars bindings statics = Some statics' ->
    static_code statics' = static_code statics.

(* ======================================================================== *)
(* The environment follows a [Let_static]                                   *)
(* ======================================================================== *)

(* A GROUP HAS RUN IN RANGE: the variables, the static environment
   where it ran and the static environment that it left are in range
   (FlambdaRangeSpec.v). Where the [Let_static] is from a start in
   range, they are ([let_static_run_in_range_statement]). *)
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

(* The environment follows a [Let_static]: from a start under [tenv],
   where the group has run in range to a static environment, a run
   starts under [tenv'] with that static environment, the same
   variables and a valuation that is [good']. It is the like of
   [let_starts] of FlambdaModelExitsSpec.v. The valuation may be
   another one than that of the start. *)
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

(* The way up, the [Let_static] kept with its group as it is: its
   body is rebuilt under the environment that follows the group.
   [after] is of the variables at the start, which the group leaves as
   they are, so nothing more is asked of it. *)
Definition let_static_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (after : answers)
    (bindings : list static_binding) (body body' : expr),
    bindings_bind_no_code bindings = true ->
    let_static_starts good good' tenv bindings tenv' ->
    rebuilt_under good' tenv' after body body' ->
    rebuilt_under good tenv after (Let_static bindings body)
      (Let_static bindings body').

(* The way down. The exits of a [Let_static] are those of its body,
   which starts under the environment that follows the group. One
   property is kept all the way. *)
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

(* The environment that the model makes for the body of a
   [Let_static] (FlambdaSimplifyStaticsSpec.add_static_bindings: the
   symbols of the group defined, each with the type of its constant
   where it has one) follows the group, at the property that every
   valuation has. It is
   FlambdaSimplifyStaticsSpec.add_static_bindings_env_satisfies_statement
   with the valuation hidden. NO RULE HERE GIVES [let_static_starts]
   AT ANOTHER PROPERTY OF VALUATIONS, or at another environment. *)
Definition let_static_starts_typed_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (bindings : list static_binding),
    let_static_starts good good_always tenv bindings
      (add_static_bindings tenv bindings).
