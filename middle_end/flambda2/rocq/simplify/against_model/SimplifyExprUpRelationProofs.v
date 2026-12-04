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


(* The proofs of SimplifyExprUpRelationSpec.v. Nothing is assumed in
   this file. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec FlambdaExitWorldSpec.
From SimplifyPortAgainstModel Require SimplifyExprContractsSpec
  FlambdaModelExitsSpec FlambdaModelExitsProofs.
From SimplifyPortAgainstModel Require Import SimplifyExprUpRelationSpec.

Theorem rebuilt_weaker : rebuilt_weaker_statement.
Proof.
  intros good tenv a b e e' Hab Hr.
  apply (FlambdaModelExitsProofs.rebuilt_answers_weaker good tenv a b e e');
    [| exact Hr].
  intros vars statics hp rd valuation w _ _ _ _.
  exact (Hab vars w).
Qed.

Lemma stays_exclusive :
  forall X uacc k, stays X uacc k -> unreachable X uacc k -> False.
Proof.
  intros X uacc k [_ [_ Hs]] [_ [_ Hu]].
  destruct (cont_in_env X uacc k) as [c |]; [destruct c |]; auto.
Qed.

(* The handler accepts the values, or not: the test is decided. *)
Lemma accepts_or_not :
  forall metadata w,
    FlambdaModelExitsSpec.accepts metadata w
    \/ ~ FlambdaModelExitsSpec.accepts metadata w.
Proof.
  intros metadata w. unfold FlambdaModelExitsSpec.accepts.
  lazymatch goal with
  | |- context [_ /\ ?b = true] => destruct b
  end;
    [| right; intros [_ H]; discriminate H].
  lazymatch goal with
  | |- (?a = ?b /\ _) \/ _ =>
      destruct (list_eq_dec FlambdaKindModel.kind_eq_dec a b) as [Hk | Hk]
  end.
  - left. split; [exact Hk | reflexivity].
  - right. intros [H _]. exact (Hk H).
Qed.

Theorem relates_answers : relates_answers_statement.
Proof.
  intros R X U W I handler_of uacc after Hmaps Hrel.
  exists (fun vars w o =>
            after vars w o
            /\ (forall k' : SimplifyPort.decl.Continuation.t,
                  FlambdaExitWorldSpec.exit_cont w = cont_of X k' ->
                  (stays X uacc k' -> o = FlambdaModelExitsSpec.Leaves w)
                  /\ (unreachable X uacc k' ->
                      o = FlambdaModelExitsSpec.Fails))).
  split.
  - intros k vars w o Hk.
    split.
    + intro Hs.
      split.
      * intros [_ H]. exact (proj1 (H k Hk) Hs).
      * intros ->. split.
        -- destruct (Hrel k vars w (FlambdaModelExitsSpec.Leaves w) Hk)
             as [Hso _].
           apply (proj2 (Hso Hs)). intros _. reflexivity.
        -- intros k' Hk'.
           assert (k' = k) as ->.
           { apply (SimplifyExprContractsSpec.cont_of_injective X Hmaps).
             rewrite <- Hk', <- Hk. reflexivity. }
           split; [intros _; reflexivity |].
           intro Hu. exfalso. exact (stays_exclusive X uacc k Hs Hu).
    + intro Hu.
      split.
      * intros [_ H]. exact (proj2 (H k Hk) Hu).
      * intros ->. split.
        -- destruct (Hrel k vars w FlambdaModelExitsSpec.Fails Hk)
             as [_ [Huo _]].
           exact (Huo Hu).
        -- intros k' Hk'.
           assert (k' = k) as ->.
           { apply (SimplifyExprContractsSpec.cont_of_injective X Hmaps).
             rewrite <- Hk', <- Hk. reflexivity. }
           split; [| intros _; reflexivity].
           intro Hs. exfalso. exact (stays_exclusive X uacc k Hs Hu).
  - intros vars w. split.
    + intros o [Ha _]. exact Ha.
    + intros [o Ho] Hnf. exists o. split; [exact Ho |].
      intros k' Hk'.
      destruct (Hrel k' vars w o Hk') as [Hso _].
      destruct (Hrel k' vars w FlambdaModelExitsSpec.Fails Hk')
        as [Hsf [Huf _]].
      split.
      * intro Hs.
        destruct (accepts_or_not (handler_metadata_of (handler_of k')) w)
          as [Ha | Hna].
        -- exact (proj1 (Hso Hs) Ho Ha).
        -- exfalso. apply Hnf. apply (proj2 (Hsf Hs)).
           intro Ha. contradiction (Hna Ha).
      * intro Hu. exfalso. exact (Hnf (Huf Hu)).
Qed.

Lemma dropping_exclusive :
  forall X W uacc k mask,
    stays_dropping X W uacc k mask ->
    unreachable_dropping X W uacc k mask -> False.
Proof.
  intros X W uacc k mask [_ [_ Hs]] [_ [_ Hu]].
  destruct (cont_in_env X uacc k) as [c |]; [destruct c |]; auto.
Qed.

Theorem relates_dropping : relates_dropping_statement.
Proof.
  intros R X U W I handler_of uacc after k mask Hrel Hcase.
  exists (fun vars w o =>
            if Pos.eqb (FlambdaExitWorldSpec.exit_cont w) (cont_of X k)
            then
              (stays_dropping X W uacc k mask ->
               o = FlambdaModelExitsSpec.Leaves w)
              /\ (unreachable_dropping X W uacc k mask ->
                  o = FlambdaModelExitsSpec.Fails)
            else after vars w o).
  split.
  - intros vars w o Hk.
    rewrite Hk, Pos.eqb_refl.
    split.
    + intro Hs. split.
      * intros [H _]. exact (H Hs).
      * intro Ho. split; [intros _; exact Ho |].
        intro Hu. exfalso. exact (dropping_exclusive X W uacc k mask Hs Hu).
    + intro Hu. split.
      * intros [_ H]. exact (H Hu).
      * intro Ho. split; [| intros _; exact Ho].
        intro Hs. exfalso. exact (dropping_exclusive X W uacc k mask Hs Hu).
  - intros vars w.
    unfold FlambdaModelExitsSpec.answers_dropping.
    destruct (Pos.eqb_spec (FlambdaExitWorldSpec.exit_cont w) (cont_of X k))
      as [Hk | Hk].
    + cbn [FlambdaModelExitsSpec.world_kept FlambdaExitWorldSpec.exit_cont].
      rewrite Hk, Pos.eqb_refl.
      destruct Hcase as [Hs | Hu].
      * split.
        -- intros o [H _].
           destruct (Hrel k vars w o Hk) as [_ [_ [Hd _]]].
           exact (proj2 (Hd mask Hs) (fun _ => H Hs)).
        -- intros _ _. eexists.
           split; [intros _; reflexivity |].
           intro Hu. exfalso.
           exact (dropping_exclusive X W uacc k mask Hs Hu).
      * split.
        -- intros o _.
           destruct (Hrel k vars w o Hk) as [_ [_ [_ [Hud _]]]].
           exact (Hud mask Hu).
        -- intros _ Hnf. exfalso. apply Hnf.
           destruct (Hrel k vars w FlambdaModelExitsSpec.Fails Hk)
             as [_ [_ [_ [Hud _]]]].
           exact (Hud mask Hu).
    + pose proof (proj2 (Pos.eqb_neq _ _) Hk) as Hne. cbv beta.
    rewrite ?Hne.
      split; [intros o Ho; exact Ho | intros Ho _; exact Ho].
Qed.

Theorem relates_forwarded : relates_forwarded_statement.
Proof.
  intros R X U W I handler_of uacc after k target Hrel Hrw Hsc vars w.
  destruct (Pos.eqb_spec (FlambdaExitWorldSpec.exit_cont w) (cont_of X k))
    as [Hk | Hk].
  - split.
    + intros o Ho.
      destruct (Hrel k vars w o Hk) as [_ [_ [_ [_ [Hf _]]]]].
      apply (proj2 (Hf target Hrw Hsc)). left. exact Ho.
    + intros [o Ho] Hnf.
      destruct (Hrel k vars w o Hk) as [_ [_ [_ [_ [Hf _]]]]].
      destruct (proj1 (Hf target Hrw Hsc) Ho) as [Ho' | Hfl].
      * exists o. exact Ho'.
      * exfalso. apply Hnf.
        destruct (Hrel k vars w FlambdaModelExitsSpec.Fails Hk)
          as [_ [_ [_ [_ [Hf' _]]]]].
        apply (proj2 (Hf' target Hrw Hsc)). left. exact Hfl.
  - unfold FlambdaModelExitsSpec.answers_forwarded.
    pose proof (proj2 (Pos.eqb_neq _ _) Hk) as Hne. cbv beta.
    rewrite ?Hne.
    split; [intros o Ho; exact Ho | intros Ho _; exact Ho].
Qed.

Theorem relates_through : relates_through_statement.
Proof.
  intros R X U W I handler_of uacc after k handler' Hrel Hsc Hrw Hin vars w.
  destruct (Pos.eqb_spec (FlambdaExitWorldSpec.exit_cont w) (cont_of X k))
    as [Hk | Hk].
  - split.
    + intros o Ho.
      destruct (Hrel k vars w o Hk) as [_ [_ [_ [_ [_ [Ht _]]]]]].
      exact (proj2 (Ht handler' Hsc Hrw Hin) Ho).
    + intros [o Ho] _. exists o.
      destruct (Hrel k vars w o Hk) as [_ [_ [_ [_ [_ [Ht _]]]]]].
      exact (proj1 (Ht handler' Hsc Hrw Hin) Ho).
  - unfold FlambdaModelExitsSpec.answers_through.
    pose proof (proj2 (Pos.eqb_neq _ _) Hk) as Hne. cbv beta.
    rewrite ?Hne.
    split; [intros o Ho; exact Ho | intros Ho _; exact Ho].
Qed.

Lemma world_kept_none :
  forall w, FlambdaModelExitsSpec.world_kept None w = w.
Proof. intros [c vs statics hp rd]. reflexivity. Qed.

Theorem relates_kept_at : relates_kept_at_statement.
Proof.
  intros R X U W I handler_of uacc after k after' Hrel Hs vars w o Hk.
  unfold FlambdaModelExitsSpec.answers_kept_at.
  rewrite Hk, Pos.eqb_refl, world_kept_none.
  destruct (Hrel k vars w o Hk) as [Hso _].
  exact (Hso Hs).
Qed.

Theorem relates_kept_at_dropping : relates_kept_at_dropping_statement.
Proof.
  intros R X U W I handler_of uacc after k mask after' Hrel Hs vars w o Hk.
  unfold FlambdaModelExitsSpec.answers_kept_at.
  rewrite Hk, Pos.eqb_refl.
  destruct (Hrel k vars w o Hk) as [_ [_ [Hd _]]].
  exact (Hd mask Hs).
Qed.
