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


(* [expr_refines_in] and [expr_equivalent_in] hold up to bound names.

   These relations (FlambdaTypesSpec.v) ask [expr_refines] and
   [expr_equivalent] only under the environments of values that satisfy a
   typing environment of the naive types ([env_satisfies]). Two terms are
   the same up to bound names when [alpha_equivalent] (FlambdaAlphaSpec.v)
   relates them, and such terms are equivalent under all environments
   ([alpha_equivalent_sound_statement]). As in
   nominal/FlambdaAlphaRefinesSpec.v, for each relation one statement
   replaces the first term by a term that is the same up to bound names, and
   the other replaces the second. The README.md of middle_end/flambda2/rocq/
   explains the terms refinement, equivalent and up to bound names. The
   proofs are in FlambdaTypesAlphaProofs.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaAlphaSpec.
From OxCamlFlambda2Types Require Import FlambdaTypesSpec.
Import ListNotations.

(* Where [source] and [variant] are the same up to bound names and
   [target] refines [variant] relative to the typing environment
   [tenv], [target] refines [source] relative to [tenv]. *)
Definition expr_refines_in_from_variant_statement : Prop :=
  ∀ (tenv : typing_env) (source variant target : expr),
    alpha_equivalent source variant ->
    expr_refines_in tenv variant target ->
    expr_refines_in tenv source target.

(* Where [target] and [variant] are the same up to bound names and
   [variant] refines [source] relative to [tenv], [target] refines
   [source] relative to [tenv]. *)
Definition expr_refines_in_from_target_variant_statement : Prop :=
  ∀ (tenv : typing_env) (source target variant : expr),
    alpha_equivalent target variant ->
    expr_refines_in tenv source variant ->
    expr_refines_in tenv source target.

(* Where [e] and [variant] are the same up to bound names and [variant]
   and [e'] are equivalent relative to [tenv], [e] and [e'] are
   equivalent relative to [tenv]. *)
Definition expr_equivalent_in_from_variant_statement : Prop :=
  ∀ (tenv : typing_env) (e variant e' : expr),
    alpha_equivalent e variant ->
    expr_equivalent_in tenv variant e' ->
    expr_equivalent_in tenv e e'.

(* Where [e'] and [variant] are the same up to bound names and [e] and
   [variant] are equivalent relative to [tenv], [e] and [e'] are
   equivalent relative to [tenv]. *)
Definition expr_equivalent_in_from_target_variant_statement : Prop :=
  ∀ (tenv : typing_env) (e e' variant : expr),
    alpha_equivalent e' variant ->
    expr_equivalent_in tenv e variant ->
    expr_equivalent_in tenv e e'.
