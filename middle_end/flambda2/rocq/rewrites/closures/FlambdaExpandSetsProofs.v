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

(* Proofs of the statements of FlambdaExpandSetsSpec.v. This file needs
   no review: a reviewer who has checked the statements needs nothing
   from here.

   One node is FlambdaClosuresSpec.let_set_of_closures_expands_statement,
   or is left as it is. The three rewrites that [expand_sets] is made
   of each give an equivalence from one
   (FlambdaSpineWalkSpec.walk_spine_equivalent_statement,
   FlambdaRecHandlersSpec.rewrite_rec_handlers_equivalent_statement,
   FlambdaNormaliseSpec.rewrite_code_equivalent_statement). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaClosuresSpec
  FlambdaClosuresProofs FlambdaNormaliseSpec FlambdaNormaliseProofs
  FlambdaRecHandlersSpec FlambdaRecHandlersProofs FlambdaSpineWalkSpec
  FlambdaSpineWalkProofs FlambdaExpandSetsSpec.
From OxCamlFlambda2 Require Import FlambdaClosureTermsSpec.
Import ListNotations.

Lemma expand_set_equivalent (e : expr) : expr_equivalent e (expand_set e).
Proof.
  assert (Hsame : ∀ e' : expr, expr_equivalent e' e')
    by (intros e' vars conts statics hp rd; apply equivalent_refl).
  destruct e as [ | xs decls slots body | | | | | | | ]; try apply Hsame.
  cbn [expand_set].
  destruct (distinct xs) eqn:Hdistinct; [ | apply Hsame ].
  destruct (let_closures xs decls slots body) as [expanded | ] eqn:Hlet;
    [ | apply Hsame ].
  exact
    (let_set_of_closures_expands xs decls slots body expanded Hlet
       Hdistinct).
Qed.

Lemma expand_sets_outside_code_equivalent (e : expr) :
  expr_equivalent e (expand_sets_outside_code e).
Proof.
  unfold expand_sets_outside_code.
  apply (expr_equivalent_trans _ (walk_spine expand_set e)).
  - exact (walk_spine_equivalent expand_set expand_set_equivalent e).
  - apply rewrite_rec_handlers_equivalent.
    exact (walk_spine_equivalent expand_set expand_set_equivalent).
Qed.

Theorem expand_sets_equivalent : expand_sets_equivalent_statement.
Proof.
  intros e. unfold expand_sets.
  apply (expr_equivalent_trans _ (expand_sets_outside_code e)).
  - apply expand_sets_outside_code_equivalent.
  - apply rewrite_code_equivalent.
    exact expand_sets_outside_code_equivalent.
Qed.

Theorem expand_sets_parity : expand_sets_parity_statement.
Proof. intros i. reflexivity. Qed.
