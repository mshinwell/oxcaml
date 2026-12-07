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


(* Proofs of the statements of FlambdaStaticNamesVariantSpec.v. Nothing
   here needs review.

   The identity renaming gives the reflexive case, the inverse renaming
   the symmetric one and the composite the transitive one, with the
   laws of alpha-equivalence and the fact that a renaming applied to
   two alpha-equivalent terms keeps them so. A unit replaced by a
   static variant goes in two steps: the renaming first, by the
   statements of FlambdaStaticNamesObserversSpec.v for units run from
   their imports, and then the sameness up to bound names, by those of
   FlambdaAlphaObserversSpec.v. The static environment of the imports
   binds no code, so its code is closed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaHeapSpec FlambdaSemanticsStateSpec FlambdaSemanticsSpec
  FlambdaBindersSpec
  FlambdaImportsSpec FlambdaExitWorldSpec FlambdaRunUnderSpec
  FlambdaObserversSpec FlambdaNominalSpec FlambdaAlphaSpec
  FlambdaAlphaObserversSpec FlambdaAlphaObserversProofs
  FlambdaStaticNamesSpec FlambdaStaticNamesProofs
  FlambdaStaticNamesObserversSpec FlambdaStaticNamesObserversProofs
  FlambdaStaticNamesVariantSpec.
Import ListNotations.

(* ======================================================================== *)
(* The relation                                                             *)
(* ======================================================================== *)

Theorem alpha_equivalent_static_variant :
  alpha_equivalent_static_variant_statement.
Proof.
  intros symbols code_ids e e' Halpha.
  exists identity_static_renaming.
  split; [ intros s _; reflexivity | ].
  split; [ intros id _; reflexivity | ].
  rewrite relabel_expr_identity. exact Halpha.
Qed.

Theorem static_variant_fewer : static_variant_fewer_statement.
Proof.
  intros symbols symbols' code_ids code_ids' e e' Hsymbols Hcode_ids
    (r & Hfix_symbols & Hfix_code_ids & Halpha).
  exists r. split; [ | split; [ | exact Halpha ] ].
  - intros s Hin. apply Hfix_symbols, Hsymbols, Hin.
  - intros id Hin. apply Hfix_code_ids, Hcode_ids, Hin.
Qed.

(* The inverse renaming fixes each name that the renaming fixes. *)
Lemma inverse_fixes (r : static_renaming) (name : positive) :
  (relabel_symbol r name = name ->
   relabel_symbol (inverse_static_renaming r) name = name)
  ∧ (relabel_code_id r name = name ->
     relabel_code_id (inverse_static_renaming r) name = name).
Proof.
  destruct (relabel_names_inverse r name)
    as (Hsymbol & _ & Hcode_id & _).
  split; intros Hfixed; rewrite Hfixed in *; assumption.
Qed.

Theorem static_variant_symmetric : static_variant_symmetric_statement.
Proof.
  intros symbols code_ids e e' (r & Hfix_symbols & Hfix_code_ids & Halpha).
  exists (inverse_static_renaming r).
  split; [ | split ].
  - intros s Hin. apply (proj1 (inverse_fixes r s)), Hfix_symbols, Hin.
  - intros id Hin. apply (proj2 (inverse_fixes r id)), Hfix_code_ids, Hin.
  - apply Alpha_sym.
    rewrite <- (proj1 (relabel_expr_inverse r e)) at 1.
    apply relabel_alpha_equivalent. exact Halpha.
Qed.

Theorem static_variant_transitive : static_variant_transitive_statement.
Proof.
  intros symbols code_ids e1 e2 e3
    (r1 & Hfix_symbols1 & Hfix_code_ids1 & Halpha1)
    (r2 & Hfix_symbols2 & Hfix_code_ids2 & Halpha2).
  exists (compose_static_renaming r2 r1).
  split; [ | split ].
  - intros s Hin. rewrite relabel_symbol_compose, (Hfix_symbols1 s Hin).
    apply Hfix_symbols2, Hin.
  - intros id Hin. rewrite relabel_code_id_compose, (Hfix_code_ids1 id Hin).
    apply Hfix_code_ids2, Hin.
  - rewrite relabel_expr_compose.
    apply (Alpha_trans _ (relabel_expr r2 e2)); [ | exact Halpha2 ].
    apply relabel_alpha_equivalent. exact Halpha1.
Qed.

(* ======================================================================== *)
(* Under observers                                                          *)
(* ======================================================================== *)

Theorem under_observers_static_variant :
  under_observers_static_variant_statement.
Proof.
  intros slots imports symbols code_ids before after after' Himports
    (r & Hfix_symbols & _ & Halpha) Hrefines.
  assert (Hfixed :
    ∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s)
    by (intros s Hin; apply Hfix_symbols, Himports, Hin).
  apply (refines_under_observers_from_target_variant slots _ _ _ before
           after' (relabel_expr r after)).
  - apply Alpha_sym. exact Halpha.
  - apply (unit_under_observers_relabel_target r slots imports before after
             Hfixed).
    exact Hrefines.
Qed.

Theorem under_observers_from_static_variant :
  under_observers_from_static_variant_statement.
Proof.
  intros slots imports symbols code_ids before' before after Himports
    (r & Hfix_symbols & _ & Halpha) Hrefines.
  assert (Hfixed :
    ∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s)
    by (intros s Hin; apply Hfix_symbols, Himports, Hin).
  apply (unit_under_observers_relabel_source r slots imports before' after
           Hfixed).
  exact (refines_under_observers_from_variant slots _ _ _
           (relabel_expr r before') before after Halpha Hrefines).
Qed.

(* ======================================================================== *)
(* At the worlds                                                            *)
(* ======================================================================== *)

(* The static environment of the imports binds no code. *)
Lemma imports_statics_code_closed (imports : list (symbol * import_class)) :
  static_code_closed (imports_statics imports).
Proof. unfold static_code_closed, imports_statics. constructor. Qed.

Theorem observed_static_variant : observed_static_variant_statement.
Proof.
  intros slots imports symbols code_ids before after after' Himports
    Hclosed (r & Hfix_symbols & _ & Halpha) Hrefines.
  assert (Hfixed :
    ∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s)
    by (intros s Hin; apply Hfix_symbols, Himports, Hin).
  apply (observed_variant slots _ _ _ before (relabel_expr r after) after').
  - rewrite relabel_code_closed. exact Hclosed.
  - apply imports_statics_code_closed.
  - exact Halpha.
  - apply (unit_observed_relabel_target r slots imports before after
             Hfixed).
    exact Hrefines.
Qed.

Theorem observed_from_static_variant : observed_from_static_variant_statement.
Proof.
  intros slots imports symbols code_ids before' before after Himports
    Hclosed (r & Hfix_symbols & _ & Halpha) Hrefines.
  assert (Hfixed :
    ∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s)
    by (intros s Hin; apply Hfix_symbols, Himports, Hin).
  apply (unit_observed_relabel_source r slots imports before' after
           Hfixed).
  apply (observed_from_variant slots _ _ _ (relabel_expr r before') before
           after).
  - rewrite relabel_code_closed. exact Hclosed.
  - apply imports_statics_code_closed.
  - exact Halpha.
  - exact Hrefines.
Qed.
