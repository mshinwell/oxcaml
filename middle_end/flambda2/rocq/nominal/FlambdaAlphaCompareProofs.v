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


(* Proofs of the statements of FlambdaAlphaCompareSpec.v. There is no
   statement here, and nothing here needs review.

   The comparison accepts two terms that are the same up to bound names,
   and it is symmetric and transitive; the comparison in which the first
   term may state more follows from it and is transitive too. So a term
   may give its place to its variant on either side. The test of scope
   reads only whether code is closed and which names are free, and two
   terms that are the same up to bound names agree on both. *)

From Stdlib Require Import PArith List Bool Setoid.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaBindersSpec FlambdaNominalSpec
  FlambdaAlphaSpec
  FlambdaAlphaProofs FlambdaCompareSpec FlambdaCompareAlphaSpec
  FlambdaCompareAlphaProofs FlambdaCompareOrderSpec
  FlambdaCompareOrderProofs FlambdaCompareOrderLawsSpec
  FlambdaCompareOrderLawsProofs FlambdaGuardScopeSpec
  FlambdaAlphaCompareSpec.
Import ListNotations.

(* ======================================================================== *)
(* The comparison up to bound names                                         *)
(* ======================================================================== *)

(* The comparison accepts a term and its variant, in either order. *)
Lemma expr_eqb_variant_both (e variant : expr) :
  alpha_equivalent e variant ->
  expr_eqb [] [] e variant = true /\ expr_eqb [] [] variant e = true.
Proof.
  intros Halpha.
  pose proof (alpha_equivalent_accepted e variant Halpha) as Haccepted.
  split; [exact Haccepted | exact (expr_eqb_symmetric _ _ Haccepted)].
Qed.

Theorem expr_eqb_from_variant : expr_eqb_from_variant_statement.
Proof.
  intros e variant e' Halpha.
  destruct (expr_eqb_variant_both e variant Halpha) as [Hto Hfrom].
  apply eq_true_iff_eq. split; intros Hcompared.
  - exact (expr_eqb_transitive _ _ _ Hfrom Hcompared).
  - exact (expr_eqb_transitive _ _ _ Hto Hcompared).
Qed.

Theorem expr_eqb_from_target_variant : expr_eqb_from_target_variant_statement.
Proof.
  intros e e' variant Halpha.
  destruct (expr_eqb_variant_both e' variant Halpha) as [Hto Hfrom].
  apply eq_true_iff_eq. split; intros Hcompared.
  - exact (expr_eqb_transitive _ _ _ Hcompared Hto).
  - exact (expr_eqb_transitive _ _ _ Hcompared Hfrom).
Qed.

(* ======================================================================== *)
(* The comparison in which the first term may state more                    *)
(* ======================================================================== *)

(* The comparison in which the first term may state more accepts a term
   and its variant, in either order. *)
Lemma expr_says_at_least_variant_both (e variant : expr) :
  alpha_equivalent e variant ->
  expr_says_at_least [] [] e variant = true
  /\ expr_says_at_least [] [] variant e = true.
Proof.
  intros Halpha.
  destruct (expr_eqb_variant_both e variant Halpha) as [Hto Hfrom].
  split; apply expr_eqb_says_at_least; assumption.
Qed.

Theorem expr_says_at_least_from_variant :
  expr_says_at_least_from_variant_statement.
Proof.
  intros e variant e' Halpha.
  destruct (expr_says_at_least_variant_both e variant Halpha)
    as [Hto Hfrom].
  apply eq_true_iff_eq. split; intros Hcompared.
  - exact (expr_says_at_least_transitive _ _ _ Hfrom Hcompared).
  - exact (expr_says_at_least_transitive _ _ _ Hto Hcompared).
Qed.

Theorem expr_says_at_least_from_target_variant :
  expr_says_at_least_from_target_variant_statement.
Proof.
  intros e e' variant Halpha.
  destruct (expr_says_at_least_variant_both e' variant Halpha)
    as [Hto Hfrom].
  apply eq_true_iff_eq. split; intros Hcompared.
  - exact (expr_says_at_least_transitive _ _ _ Hcompared Hto).
  - exact (expr_says_at_least_transitive _ _ _ Hcompared Hfrom).
Qed.

(* ======================================================================== *)
(* The test of scope                                                        *)
(* ======================================================================== *)

(* Whether some names are all among a list depends only on which names
   are in the list. *)
Lemma all_among_same_allowed (names allowed allowed' : list positive) :
  same_names allowed allowed' ->
  FlambdaContainerTypesSpec.all_among names allowed
  = FlambdaContainerTypesSpec.all_among names allowed'.
Proof.
  intros Hsame.
  apply eq_true_iff_eq.
  rewrite (FlambdaContainerTypesProofs.all_among names allowed),
    (FlambdaContainerTypesProofs.all_among names allowed').
  split; intros Hamong name Hname; specialize (Hamong name Hname);
    [rewrite <- (Hsame name) | rewrite (Hsame name)]; exact Hamong.
Qed.

(* Whether some names are all among a list depends only on which names
   they are. *)
Lemma all_among_same_names (names names' allowed : list positive) :
  same_names names names' ->
  FlambdaContainerTypesSpec.all_among names allowed
  = FlambdaContainerTypesSpec.all_among names' allowed.
Proof.
  intros Hsame.
  apply eq_true_iff_eq.
  rewrite (FlambdaContainerTypesProofs.all_among names allowed),
    (FlambdaContainerTypesProofs.all_among names' allowed).
  split; intros Hamong name Hname; apply Hamong;
    [rewrite (Hsame name) | rewrite <- (Hsame name)]; exact Hname.
Qed.

Theorem scope_kept_from_variant : scope_kept_from_variant_statement.
Proof.
  intros e variant e' Halpha. unfold scope_kept.
  rewrite (all_among_same_allowed _ _ _
             (alpha_equivalent_free_variables e variant Halpha)),
    (all_among_same_allowed _ _ _
       (alpha_equivalent_free_continuations e variant Halpha)).
  reflexivity.
Qed.

Theorem scope_kept_from_target_variant :
  scope_kept_from_target_variant_statement.
Proof.
  intros e e' variant Halpha. unfold scope_kept.
  rewrite (alpha_equivalent_code_closed e' variant Halpha),
    (all_among_same_names _ _ _
       (alpha_equivalent_free_variables e' variant Halpha)),
    (all_among_same_names _ _ _
       (alpha_equivalent_free_continuations e' variant Halpha)).
  reflexivity.
Qed.
