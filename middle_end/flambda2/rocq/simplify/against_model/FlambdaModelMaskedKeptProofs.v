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


(* The proof of the statement of FlambdaModelMaskedKeptSpec.v. *)

From Stdlib Require Import ZArith List Lia.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaExitWorldSpec FlambdaUnusedParamsSpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraMaskedSpec
  FlambdaModelMaskedKeptSpec.
Import ListNotations.

(* Places that are all those of kept elements, as many as they or more:
   the kept elements. *)
Lemma at_places_all_kept {A : Type} :
  forall (places : list bool) (kept : list A),
    (forall b : bool, In b places -> b = true) ->
    length kept <= length places ->
    at_places places kept [] = kept.
Proof.
  induction places as [ | b places IH]; intros kept Hall Hlen.
  - destruct kept; [reflexivity | cbn in Hlen; lia].
  - rewrite (Hall b (or_introl eq_refl)).
    destruct kept as [ | a kept]; [reflexivity | ].
    cbn. f_equal. apply IH.
    + intros b' Hb'. exact (Hall b' (or_intror Hb')).
    + cbn in Hlen. lia.
Qed.

Theorem masked_at_no_extra_kept_at : masked_at_no_extra_kept_at_statement.
Proof.
  intros k metadata mask places passes after vars w o Hall Hlen Hpass.
  unfold answers_masked_at, answers_kept_at.
  destruct (Pos.eqb (exit_cont w) k) eqn:Ek; [ | reflexivity].
  apply Pos.eqb_eq in Ek.
  assert (Hw :
            forall extras : list value,
              world_at_places mask places (keep_all_or (Some []) extras) w
              = world_kept mask w).
  { intros extras. unfold world_at_places, world_kept, world_with.
    cbn [keep_all_or keep].
    rewrite (at_places_all_kept places _ Hall Hlen). reflexivity. }
  split.
  - intros H Hacc. destruct (H Hacc) as (extras & _ & ->).
    rewrite Hw. reflexivity.
  - intros H Hacc. destruct (Hpass Ek Hacc) as (extras & Hp).
    exists extras. split; [exact Hp | ]. rewrite Hw. exact (H Hacc).
Qed.
