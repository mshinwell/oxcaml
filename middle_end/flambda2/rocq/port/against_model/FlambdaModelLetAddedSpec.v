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

(* This file states lemmas of the model about adding, around a rebuilt term,
   a [Let] that binds again a variable that every start binds, to a [Simple]
   that has its value. They are stated with the judgements of
   FlambdaModelExitsSpec.v and proved in FlambdaModelLetAddedProofs.v.
   README.md explains the terms model and starts.

   Simplify puts such [Let]s around the rebuilt handler of a continuation.
   By an account of simplify/simplify_let_cont_expr.ml
   ([add_lets_around_handler], lines 546 to 603, and lines 272 to 312), each
   parameter that the analysis of aliases removes is bound by a [Let] to the
   [Simple] of which it is an alias; in a recursive group too, such a
   parameter leaves its handler (lines 261 to 270). Nothing says that the
   environment of the handler knows these aliases. Simplify also puts there
   phantom bindings ([add_phantom_params_bindings], lines 605 to 628), which
   the model does not have. The lemmas serve where the variable is an
   original parameter of the handler and the [Simple] has its value from
   every start of the handler. No statement of this folder applies them to a
   handler that Simplify rebuilds.

   [var_bound_of_kind_typed_statement] follows the model's
   [in_scope_in_terms_bound_statement] (types/env/FlambdaTypingEnvSpec.v,
   lines 610 to 618), stated at the [starts] of FlambdaModelExitsSpec.v. If
   the [Simple] is the canonical element of the variable in terms,
   [simple_as_canonical_statement] (FlambdaModelExitsSpec.v) gives
   [simple_as]; otherwise the caller must establish [simple_as], for
   example with a [good] that gives the two one value. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaNominalSpec
  FlambdaWellFormedSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A variable that every start binds                                        *)
(* ======================================================================== *)

(* From every start under [tenv], the machine binds [x] to a value of the
   kind [kind]. *)
Definition var_bound_of_kind
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (x : variable) (kind : flambda_kind) : Prop :=
  ∀ (statics : static_env) (vars valuation : env),
    starts good tenv statics vars valuation ->
    ∃ v : value, lookup x vars = Some v ∧ kind_of_value v = kind.

(* Every start binds a variable in scope in terms to a value of the kind
   of its type in [tenv]. *)
Definition var_bound_of_kind_typed_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (x : variable) (ty : flambda_type),
    in_scope_in_terms tenv x ->
    Typing_env.find tenv (Name_var x) None = Some ty ->
    var_bound_of_kind good tenv x (FlambdaTypeGrammar.kind ty).

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* If [e'] is a rebuilding of [e], so is the [Let] of [x] to [s] around [e'],
   under the same [tenv] and [after]. The lemma assumes that every start
   binds [x] to a value of kind [kind] and that [s] has its value. Where
   [tenv] does not make [x] and [s] aliases, no statement of this folder gives
   what the analysis of aliases claims, that the two have one value at each
   entry. *)
Definition let_added_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (x : variable) (kind : flambda_kind) (s : simple)
    (e e' : expr),
    var_bound_of_kind good tenv x kind ->
    simple_as good tenv (Var x) s ->
    rebuilt_under good tenv after e e' ->
    rebuilt_under good tenv after e (Let x kind (Simple s) e').

(* Where [s] is not [Var x], [x] is not free in the [Let], as [mask_fits]
   (FlambdaModelParamsDroppedSpec.v) asks of each parameter that a mask drops,
   for example in the rebuilt handler of [let_cont_kept_rebuilt_statement]. *)
Definition let_added_not_free_statement : Prop :=
  ∀ (x : variable) (kind : flambda_kind) (s : simple) (e' : expr),
    s <> Var x -> ~ var_free_in_expr x (Let x kind (Simple s) e').
