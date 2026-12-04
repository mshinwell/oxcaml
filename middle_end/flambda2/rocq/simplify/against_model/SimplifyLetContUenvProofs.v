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

(* The proofs of SimplifyLetContUenvSpec.v. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Upwards_env SimplifyPort.env.Upwards_acc.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidProofs
  SimplifyApplyContProofs SimplifyExprContractsSpec
  SimplifyExprUpContractsSpec SimplifyExprUpRelationSpec
  SimplifyExprRewriteUnchangedSpec SimplifyLetContUenvSpec.

Module UE := SimplifyPort.env.Upwards_env.
Module UA := SimplifyPort.env.Upwards_acc.

(* Two environments of the text with the same three maps. *)
Definition same_maps (X : expr_readings) (t t' : UE.t) : Prop :=
  forall k',
    cmap_find X _ (UE.continuations t') k'
    = cmap_find X _ (UE.continuations t) k'
    /\ cmap_find X _ (UE.continuation_shortcuts t') k'
       = cmap_find X _ (UE.continuation_shortcuts t) k'
    /\ cmap_find X _ (UE.apply_cont_rewrites t') k'
       = cmap_find X _ (UE.apply_cont_rewrites t) k'.

Lemma same_maps_refl (X : expr_readings) (t : UE.t) : same_maps X t t.
Proof. intros k'. auto. Qed.

Lemma same_maps_trans (X : expr_readings) (t1 t2 t3 : UE.t) :
  same_maps X t1 t2 -> same_maps X t2 t3 -> same_maps X t1 t3.
Proof.
  intros H12 H23 k'.
  destruct (H12 k') as (A1 & B1 & C1). destruct (H23 k') as (A2 & B2 & C2).
  rewrite A2, B2, C2. auto.
Qed.

Theorem add_apply_cont_rewrite_correct : add_apply_cont_rewrite_correct_statement.
Proof.
  intros X UAD ue k rw.
  set (t0 := ue_text X ue).
  eapply if_returns_weaken; [ | intros ue' H; exact H ].
  apply (rat_if_returns _ (ue_text X) _
              (fun t' =>
                 cmap_find X _ (UE.apply_cont_rewrites t') k = Some rw
                 /\ (forall k', k' <> k ->
                       cmap_find X _ (UE.apply_cont_rewrites t') k'
                       = cmap_find X _ (UE.apply_cont_rewrites t0) k')
                 /\ (forall k', cmap_find X _ (UE.continuations t') k'
                                = cmap_find X _ (UE.continuations t0) k')
                 /\ (forall k',
                       cmap_find X _ (UE.continuation_shortcuts t') k'
                       = cmap_find X _ (UE.continuation_shortcuts t0) k'))
              (text_ue_add_apply_cont_rewrite X UAD ue k rw)).
  unfold UE.add_apply_cont_rewrite, seq.
  apply if_returns_bind_any. intros _.
  apply (if_returns_bind _ _
           (fun m' =>
              cmap_find X _ m' k = Some rw
              /\ forall k', k' <> k ->
                   cmap_find X _ m' k'
                   = cmap_find X _ (UE.apply_cont_rewrites t0) k')).
  - apply (cmap_add X UAD).
  - intros m' (Hk & Hk'). apply if_returns_ret. cbn.
    split; [ exact Hk | ]. split; [ exact Hk' | ]. auto.
Qed.

(* The steps of the text before the entry is added keep the three maps. *)
Lemma add_cold_continuation_same (X : expr_readings) (t : UE.t)
    (k : SimplifyPort.decl.Continuation.t) :
  if_returns (UE.add_cold_continuation t k) (fun t' => same_maps X t t').
Proof.
  unfold UE.add_cold_continuation. apply if_returns_bind_any. intros c.
  apply if_returns_ret. intros k'. cbn. auto.
Qed.

Lemma add_unique_continuation_handler_same (X : expr_readings)
    art (t : UE.t) k params e is_exn names :
  if_returns (UE.add_unique_continuation_handler art t k params e is_exn names)
    (fun t' => same_maps X t t').
Proof.
  unfold UE.add_unique_continuation_handler.
  apply if_returns_bind_any. intros b. destruct b.
  - apply if_returns_ret. apply same_maps_refl.
  - apply if_returns_bind_any. intros u.
    apply if_returns_ret. intros k'. cbn. auto.
Qed.

Lemma add_continuation0_entry (X : expr_readings) (UAD : uenv_adds X)
    (t : UE.t) (k : SimplifyPort.decl.Continuation.t)
    (c : SimplifyPort.decl.Continuation_in_env.t) :
  if_returns (UE.add_continuation0 t k c)
    (fun t' =>
       cmap_find X _ (UE.continuations t') k = Some c
       /\ (forall k', k' <> k ->
             cmap_find X _ (UE.continuations t') k'
             = cmap_find X _ (UE.continuations t) k')
       /\ (forall k', cmap_find X _ (UE.continuation_shortcuts t') k'
                      = cmap_find X _ (UE.continuation_shortcuts t) k')
       /\ (forall k', cmap_find X _ (UE.apply_cont_rewrites t') k'
                      = cmap_find X _ (UE.apply_cont_rewrites t) k')).
Proof.
  unfold UE.add_continuation0.
  apply (if_returns_bind _ _
           (fun m' =>
              cmap_find X _ m' k = Some c
              /\ forall k', k' <> k ->
                   cmap_find X _ m' k'
                   = cmap_find X _ (UE.continuations t) k')).
  - apply (cmap_add X UAD).
  - intros m' (Hk & Hk'). apply if_returns_ret. cbn. auto.
Qed.

Theorem add_non_inlinable_continuation_correct : add_non_inlinable_continuation_correct_statement.
Proof.
  intros X UAD art ue k is_cold params h.
  set (t0 := ue_text X ue).
  eapply if_returns_weaken; [ | intros ue' H; exact H ].
  apply (rat_if_returns _ (ue_text X) _
              (fun t' =>
                 match cmap_find X _ (UE.continuations t') k with
                 | Some (SimplifyPort.decl.Continuation_in_env
                           .Non_inlinable_zero_arity _)
                 | Some (SimplifyPort.decl.Continuation_in_env
                           .Non_inlinable_non_zero_arity _) => True
                 | _ => False
                 end
                 /\ (forall k', k' <> k ->
                       cmap_find X _ (UE.continuations t') k'
                       = cmap_find X _ (UE.continuations t0) k')
                 /\ (forall k', cmap_find X _ (UE.apply_cont_rewrites t') k'
                                = cmap_find X _ (UE.apply_cont_rewrites t0) k')
                 /\ (forall k',
                       cmap_find X _ (UE.continuation_shortcuts t') k'
                       = cmap_find X _ (UE.continuation_shortcuts t0) k'))
              (text_ue_add_non_inlinable_continuation X UAD art ue k is_cold
                 params h)).
  { unfold UE.add_non_inlinable_continuation.
    apply (if_returns_bind _ _ (fun t1 => same_maps X t0 t1)).
    { destruct is_cold.
      - apply add_cold_continuation_same.
      - apply if_returns_ret. apply same_maps_refl. }
    intros t1 H01.
    apply (if_returns_bind _ _ (fun p => same_maps X t0 (fst p))).
    { destruct (handler_text h) as [ [e is_exn names] | ].
      - destruct (negb is_cold).
        + apply (if_returns_bind _ _ (fun t2 => same_maps X t1 t2)).
          * apply add_unique_continuation_handler_same.
          * intros t2 H12. apply if_returns_ret. cbn.
            exact (same_maps_trans X _ _ _ H01 H12).
        + apply if_returns_ret. exact H01.
      - apply if_returns_ret. exact H01. }
    intros (t2, handler2) H02. cbn in H02.
    apply if_returns_bind_any. intros empty.
    assert (Hfinal :
              forall c : SimplifyPort.decl.Continuation_in_env.t,
                match c with
                | SimplifyPort.decl.Continuation_in_env
                    .Non_inlinable_zero_arity _
                | SimplifyPort.decl.Continuation_in_env
                    .Non_inlinable_non_zero_arity _ => True
                | _ => False
                end ->
                if_returns (UE.add_continuation0 t2 k c)
                  (fun t' =>
                     match cmap_find X _ (UE.continuations t') k with
                     | Some (SimplifyPort.decl.Continuation_in_env
                               .Non_inlinable_zero_arity _)
                     | Some (SimplifyPort.decl.Continuation_in_env
                               .Non_inlinable_non_zero_arity _) => True
                     | _ => False
                     end
                     /\ (forall k', k' <> k ->
                           cmap_find X _ (UE.continuations t') k'
                           = cmap_find X _ (UE.continuations t0) k')
                     /\ (forall k',
                           cmap_find X _ (UE.apply_cont_rewrites t') k'
                           = cmap_find X _ (UE.apply_cont_rewrites t0) k')
                     /\ (forall k',
                           cmap_find X _ (UE.continuation_shortcuts t') k'
                           = cmap_find X _ (UE.continuation_shortcuts t0) k'))).
    { intros c Hc.
      apply (if_returns_weaken _ _ _ (add_continuation0_entry X UAD t2 k c)).
      intros t' (Hk & Hk' & Hs & Hr).
      rewrite Hk. split; [ exact Hc | ].
      split; [ intros k' Hne; rewrite (Hk' k' Hne);
               exact (proj1 (H02 k')) | ].
      split; intros k'.
      - rewrite Hr. exact (proj2 (proj2 (H02 k'))).
      - rewrite Hs. exact (proj1 (proj2 (H02 k'))). }
    destruct empty.
    + apply Hfinal. exact I.
    + apply if_returns_bind_any. intros arity. apply Hfinal. exact I. }
Qed.

Theorem kept_handler_entry_correct : kept_handler_entry_correct_statement.
Proof.
  intros X W UT UAD uacc k rw art is_cold params h Hno_shortcut.
  set (ta := ua_text X uacc).
  set (ue0 := UA.uenv ta).
  (* 1. [UA.map_uenv] with the rewrite. *)
  apply (if_returns_bind _ _
           (fun uacc1 =>
              exists ue1 : SimplifyPort.decl.Upwards_env.t,
                ua_text X uacc1 = UA.update_uenv ta ue1
                /\ rewrite_at X ue1 k = Some rw
                /\ (forall k', k' <> k ->
                      rewrite_at X ue1 k' = rewrite_at X ue0 k')
                /\ (forall k', entry_at X ue1 k' = entry_at X ue0 k')
                /\ (forall k', shortcut_at X ue1 k' = shortcut_at X ue0 k'))).
  { eapply if_returns_weaken; [ | intros uacc1 H; exact H ].
    apply (rat_if_returns _ (ua_text X) _
                (fun ta1 =>
                   exists ue1 : SimplifyPort.decl.Upwards_env.t,
                     ta1 = UA.update_uenv ta ue1
                     /\ rewrite_at X ue1 k = Some rw
                     /\ (forall k', k' <> k ->
                           rewrite_at X ue1 k' = rewrite_at X ue0 k')
                     /\ (forall k', entry_at X ue1 k' = entry_at X ue0 k')
                     /\ (forall k',
                           shortcut_at X ue1 k' = shortcut_at X ue0 k'))
                (text_ua_map_uenv X UAD uacc _)).
    unfold UA.map_uenv.
    apply (if_returns_bind _ _ _ _
             (add_apply_cont_rewrite_correct X UAD ue0 k rw)).
    intros ue1 (H1 & H2 & H3 & H4). apply if_returns_ret.
    exists ue1. auto. }
  intros uacc1 (ue1 & Hta1 & Hr1 & Hr1' & He1 & Hs1).
  (* 2. [UA.uenv]. *)
  apply (if_returns_bind _ _ (fun ue => ue = ue1)).
  { eapply if_returns_weaken; [ | intros ue H; exact H ].
    apply (rat_if_returns _ (fun u => u) _ (fun u => u = ue1)
             (text_ua_uenv X UT uacc1)).
    apply if_returns_ret. rewrite Hta1. reflexivity. }
  intros ue Hue. subst ue.
  (* 3. [UE.add_non_inlinable_continuation]. *)
  apply (if_returns_bind _ _ _ _
           (add_non_inlinable_continuation_correct X UAD art ue1 k is_cold
              params (SimplifyPort.decl.Or_unknown.Known h))).
  intros ue2 (He2 & He2' & Hr2 & Hs2).
  (* 4. [UA.with_uenv]. *)
  eapply if_returns_weaken.
  { apply (rat_if_returns _ (ua_text X) _
             (fun ta2 => ta2 = UA.update_uenv (ua_text X uacc1) ue2)
             (text_ua_with_uenv X UAD uacc1 ue2)).
    unfold UA.with_uenv. apply if_returns_ret. reflexivity. }
  intros uacc' Hta2.
  assert (Hue : ue_of X uacc' = ue_text X ue2).
  { unfold ue_of. rewrite Hta2. reflexivity. }
  assert (Hue0 : ue_of X uacc = ue_text X ue0) by reflexivity.
  assert (Hshort : shortcut_of X uacc' k = None).
  { unfold shortcut_of. rewrite Hue. change (shortcut_at X ue2 k = None).
    rewrite Hs2, Hs1. exact Hno_shortcut. }
  assert (Hrw : rewrite_of X uacc' k = Some rw).
  { unfold rewrite_of. rewrite Hue. change (rewrite_at X ue2 k = Some rw).
    rewrite Hr2. exact Hr1. }
  assert (Hentry :
            match cont_in_env X uacc' k with
            | Some (SimplifyPort.decl.Continuation_in_env
                      .Non_inlinable_zero_arity _)
            | Some (SimplifyPort.decl.Continuation_in_env
                      .Non_inlinable_non_zero_arity _)
            | Some (SimplifyPort.decl.Continuation_in_env
                      .Toplevel_or_function_return_or_exn_continuation _) =>
              True
            | _ => False
            end).
  { unfold cont_in_env. rewrite Hue. change (entry_at X ue2 k) with
      (cmap_find X _ (UE.continuations (ue_text X ue2)) k) in He2.
    destruct (cmap_find X _ (UE.continuations (ue_text X ue2)) k)
      as [ [ ] | ]; cbn in He2 |- *; tauto. }
  split; [ | split ].
  - intros Hnothing. split; [ exact Hshort | ]. split; [ | exact Hentry ].
    exists rw. split; [ exact Hrw | exact Hnothing ].
  - intros mask Hmask. split; [ exact Hshort | ]. split; [ | exact Hentry ].
    exists rw. split; [ exact Hrw | exact Hmask ].
  - intros k' Hne.
    unfold cont_in_env, shortcut_of, rewrite_of. rewrite Hue, Hue0.
    change (entry_at X ue2 k' = entry_at X ue0 k'
            /\ shortcut_at X ue2 k' = shortcut_at X ue0 k'
            /\ rewrite_at X ue2 k' = rewrite_at X ue0 k').
    rewrite (He2' k' Hne), (Hs2 k'), (Hr2 k'), (He1 k'), (Hs1 k'),
      (Hr1' k' Hne).
    auto.
Qed.
