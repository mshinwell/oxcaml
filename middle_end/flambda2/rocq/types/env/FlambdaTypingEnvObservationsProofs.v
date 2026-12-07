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




(* Proofs of the statements of FlambdaTypingEnvObservationsSpec.v.
   Nothing here needs review.

   Each part of the observations is an equality, a comparison of two
   maps by lookup, or a permutation, and each of these is an
   equivalence; the proofs go part by part. *)

From Stdlib Require Import ZArith List Bool Permutation.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaCodeAgeRelation FlambdaEnvAliases
  FlambdaTypingEnv FlambdaTypingEnvObservationsSpec.
Import ListNotations.

(* ======================================================================== *)
(* Maps that answer the same                                                *)
(* ======================================================================== *)

(* Splits a goal [same_observations_on P t1 t2] into its eighteen
   parts. *)
Ltac split_same_observations :=
  unfold same_observations, same_observations_on; cbv zeta;
  repeat refine (conj _ _).

(* Unfolds a hypothesis [same_observations_on P t1 t2] into the
   conjunction of its eighteen parts. *)
Ltac unfold_same_observations_in Hobs :=
  unfold same_observations, same_observations_on in Hobs; cbv zeta in Hobs.

Lemma same_lookups_refl {K A : Type} (eqb : K -> K -> bool)
    (m : Keyed.finite_map K A) : same_lookups eqb m m.
Proof. intros k. reflexivity. Qed.

Lemma same_lookups_sym {K A : Type} (eqb : K -> K -> bool)
    (m1 m2 : Keyed.finite_map K A) :
  same_lookups eqb m1 m2 -> same_lookups eqb m2 m1.
Proof. intros Hsame k. symmetry. apply Hsame. Qed.

Lemma same_lookups_trans {K A : Type} (eqb : K -> K -> bool)
    (m1 m2 m3 : Keyed.finite_map K A) :
  same_lookups eqb m1 m2 -> same_lookups eqb m2 m3 ->
  same_lookups eqb m1 m3.
Proof. intros Hfirst Hsecond k. rewrite Hfirst. apply Hsecond. Qed.

Lemma same_alias_sets_refl {K : Type} (eqb : K -> K -> bool)
    (m : Keyed.finite_map K Aliases.Aliases_of_canonical_element.t) :
  same_alias_sets_by_key eqb m m.
Proof.
  intros k. destruct (Keyed.lookup eqb k m);
    [ apply same_lookups_refl | exact I ].
Qed.

Lemma same_alias_sets_sym {K : Type} (eqb : K -> K -> bool)
    (m1 m2 : Keyed.finite_map K Aliases.Aliases_of_canonical_element.t) :
  same_alias_sets_by_key eqb m1 m2 -> same_alias_sets_by_key eqb m2 m1.
Proof.
  intros Hsame k. specialize (Hsame k).
  destruct (Keyed.lookup eqb k m1), (Keyed.lookup eqb k m2);
    try contradiction; [ apply same_lookups_sym; exact Hsame | exact I ].
Qed.

Lemma same_alias_sets_trans {K : Type} (eqb : K -> K -> bool)
    (m1 m2 m3 : Keyed.finite_map K Aliases.Aliases_of_canonical_element.t) :
  same_alias_sets_by_key eqb m1 m2 -> same_alias_sets_by_key eqb m2 m3 ->
  same_alias_sets_by_key eqb m1 m3.
Proof.
  intros Hfirst Hsecond k. specialize (Hfirst k). specialize (Hsecond k).
  destruct (Keyed.lookup eqb k m1), (Keyed.lookup eqb k m2),
    (Keyed.lookup eqb k m3);
    try contradiction;
    [ exact (same_lookups_trans _ _ _ _ Hfirst Hsecond) | exact I ].
Qed.

(* ======================================================================== *)
(* An equivalence                                                           *)
(* ======================================================================== *)

Theorem same_observations_on_equivalence :
  same_observations_on_equivalence_statement.
Proof.
  intros P. split; [ | split ].
  - intros t. split_same_observations.
    all: try first [ intros; reflexivity | apply Permutation_refl
                   | apply same_lookups_refl | apply same_alias_sets_refl ].
    intros n _. apply same_lookups_refl.
  - intros t1 t2 Hsame.
    unfold_same_observations_in Hsame.
    destruct Hsame as (Hpart1 & Hpart2 & Hpart3 & Hpart4 & Hpart5 & Hpart6 &
      Hpart7 & Hpart8 & Hpart9 & Hpart10 & Hpart11 & Hpart12 & Hpart13 &
      Hpart14 & Hpart15 & Hpart16 & Hpart17 & Hpart18).
    split_same_observations.
    + intros n Hn. symmetry. apply Hpart1, Hn.
    + intros n Hn. symmetry. apply Hpart2, Hn.
    + intros n Hn. symmetry. apply Hpart3, Hn.
    + intros n Hn. symmetry. apply Hpart4, Hn.
    + intros n Hn. apply same_lookups_sym. apply Hpart5, Hn.
    + apply same_lookups_sym. exact Hpart6.
    + apply same_alias_sets_sym. exact Hpart7.
    + apply same_alias_sets_sym. exact Hpart8.
    + symmetry. exact Hpart9.
    + apply same_lookups_sym. exact Hpart10.
    + intros x. symmetry. apply Hpart11.
    + apply same_lookups_sym. exact Hpart12.
    + symmetry. exact Hpart13.
    + apply Permutation_sym. exact Hpart14.
    + symmetry. exact Hpart15.
    + symmetry. exact Hpart16.
    + symmetry. exact Hpart17.
    + symmetry. exact Hpart18.
  - intros t1 t2 t3 Hsame Gsame.
    unfold_same_observations_in Hsame. unfold_same_observations_in Gsame.
    destruct Hsame as (Hpart1 & Hpart2 & Hpart3 & Hpart4 & Hpart5 & Hpart6 &
      Hpart7 & Hpart8 & Hpart9 & Hpart10 & Hpart11 & Hpart12 & Hpart13 &
      Hpart14 & Hpart15 & Hpart16 & Hpart17 & Hpart18).
    destruct Gsame as (Gpart1 & Gpart2 & Gpart3 & Gpart4 & Gpart5 & Gpart6 &
      Gpart7 & Gpart8 & Gpart9 & Gpart10 & Gpart11 & Gpart12 & Gpart13 &
      Gpart14 & Gpart15 & Gpart16 & Gpart17 & Gpart18).
    split_same_observations.
    + intros n Hn. rewrite (Hpart1 n Hn). apply Gpart1, Hn.
    + intros n Hn. rewrite (Hpart2 n Hn). apply Gpart2, Hn.
    + intros n Hn. rewrite (Hpart3 n Hn). apply Gpart3, Hn.
    + intros n Hn. rewrite (Hpart4 n Hn). apply Gpart4, Hn.
    + intros n Hn.
      exact (same_lookups_trans _ _ _ _ (Hpart5 n Hn) (Gpart5 n Hn)).
    + exact (same_lookups_trans _ _ _ _ Hpart6 Gpart6).
    + exact (same_alias_sets_trans _ _ _ _ Hpart7 Gpart7).
    + exact (same_alias_sets_trans _ _ _ _ Hpart8 Gpart8).
    + rewrite Hpart9. exact Gpart9.
    + exact (same_lookups_trans _ _ _ _ Hpart10 Gpart10).
    + intros x. rewrite Hpart11. apply Gpart11.
    + exact (same_lookups_trans _ _ _ _ Hpart12 Gpart12).
    + rewrite Hpart13. exact Gpart13.
    + exact (Permutation_trans Hpart14 Gpart14).
    + rewrite Hpart15. exact Gpart15.
    + rewrite Hpart16. exact Gpart16.
    + rewrite Hpart17. exact Gpart17.
    + rewrite Hpart18. exact Gpart18.
Qed.

Theorem same_observations_on_fewer_names :
  same_observations_on_fewer_names_statement.
Proof.
  intros P Q t1 t2 Hfewer Hsame. unfold_same_observations_in Hsame.
  destruct Hsame as (Hpart1 & Hpart2 & Hpart3 & Hpart4 & Hpart5 & Hpart6 &
    Hpart7 & Hpart8 & Hpart9 & Hpart10 & Hpart11 & Hpart12 & Hpart13 & Hpart14
    & Hpart15 & Hpart16 & Hpart17 & Hpart18).
  split_same_observations; try assumption.
  - intros n Hn. apply Hpart1, Hfewer, Hn.
  - intros n Hn. apply Hpart2, Hfewer, Hn.
  - intros n Hn. apply Hpart3, Hfewer, Hn.
  - intros n Hn. apply Hpart4, Hfewer, Hn.
  - intros n Hn. apply Hpart5, Hfewer, Hn.
Qed.

(* The observations at every name give the observations at the names
   that have any property. *)
Lemma same_observations_on_any (P : name -> Prop) (t1 t2 : Typing_env.t) :
  same_observations t1 t2 -> same_observations_on P t1 t2.
Proof.
  apply same_observations_on_fewer_names. intros n _. exact I.
Qed.

