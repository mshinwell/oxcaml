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

(* The proof of the statement (K) of SimplifySwitchKeptSpec.v. Nothing
   here needs review but that the theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of the statement are premises of the
   theorem.

   THE ORDER. 1. The rebuilt [Apply_cont] of an arm with a mask.
   2. The state of the fold over the arms. 3. One arm of the fold.
   4. The arms of the model. 5. (K).

   NO PIECE OF THE TEXT IS WRITTEN OUT: each step of a text is taken
   from the goal as it comes, and a lemma about a function of the text
   names the function ([EB.apply_continuation_shortcuts] in [Hshort]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Sorting Lia.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_switch_expr Simplify.Expr_builder
  Simplify.Apply_cont_rewrite.
Require Simplify.env.Upwards_acc Simplify.env.Upwards_env.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyReadingsSpec
  SimplifyExprReadingsSpec SimplifyExprContractsSpec
  SimplifyExprUpReadingsSpec SimplifyExprUpContractsSpec
  SimplifyExprRewriteReadingsSpec SimplifyExprRewriteContractsSpec
  SimplifySwitchReadingsSpec SimplifySwitchContractsSpec
  SimplifySwitchUpContractsSpec SimplifySwitchUpSpec FlambdaModelExitsSpec
  FlambdaModelExitsProofs SimplifyApplyContProofs SimplifyApplyContUpProofs
  SimplifyApplyContDropProofs SimplifySwitchProofs SimplifySwitchUpProofs
  SimplifySimpleProofs SimplifySwitchMergeContractsSpec
  SimplifySwitchMergeSpec SimplifySwitchMergeProofs
  SimplifyExprUpRelationSpec SimplifyExprUpRelationProofs
  SimplifySwitchKeptContractsSpec
  SimplifySwitchKeptSpec.
Import ListNotations.

(* ======================================================================== *)
(* Part 1: the rebuilt [Apply_cont] of an arm with a mask                   *)
(* ======================================================================== *)

(* A mask of all [true], of the length of the list, keeps it. *)
Lemma keep_all_true {A : Type} :
  forall (mask : list bool) (l : list A),
    (forall x, In x mask -> x = true) -> length mask = length l ->
    keep mask l = l.
Proof.
  induction mask as [ | b mask IH]; intros [ | a l] Ht Hl;
    try discriminate; [reflexivity | ].
  rewrite (Ht b (or_introl eq_refl)). cbn. f_equal.
  apply IH; [intros x Hx; exact (Ht x (or_intror Hx)) | ].
  injection Hl as Hl. exact Hl.
Qed.

(* [does_nothing] of a rewrite whose reading is a mask answers [true] only
   where the mask keeps everything. *)
Lemma does_nothing_mask (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (SU : switch_up_readings)
    (W : rewrite_readings) :
  switches_up R X S U SU -> kepts W ->
  forall (rw : Simplify.decl.Apply_cont_rewrite.t) (mask : list bool),
    rewrite_reads W rw mask ->
    if_returns (Simplify.decl.Apply_cont_rewrite.does_nothing rw)
      (fun b => b = true -> forall x, In x mask -> x = true).
Proof.
  intros SWU KP rw mask (_ & _ & Hmask).
  refine (rat_if_returns _ _ _
            (fun b => b = true -> forall x, In x mask -> x = true)
            (text_acr_does_nothing W KP rw) _).
  unfold Simplify.Apply_cont_rewrite.does_nothing.
  eapply if_returns_bind; [apply (list_for_all R X S U SU SWU) | ].
  intros b1 Hb1. unfold and_then. destruct b1.
  - apply if_returns_any. intros b2 _ x Hx.
    specialize (Hb1 eq_refl).
    destruct (Forall2_in_r _ _ _ Hmask x Hx) as (u & Hu & Hub).
    destruct Hub as [(_ & ->) | (-> & ->)]; [reflexivity | ].
    apply Hb1 in Hu. apply answer_ret in Hu. discriminate Hu.
  - m_ret. intros E. discriminate E.
Qed.

(* [rewrite_apply_cont] of the text, of a rewrite whose reading is a mask,
   for an [Apply_cont] without a trap action whose continuation has no
   shortcut: the [Apply_cont] with the arguments kept. (The inside of
   [eb_rewrite_mask] of SimplifyApplyContDropProofs.v.) *)
Lemma text_rewrite_mask (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings) :
  cmaps X -> up_texts X -> up_terms R X U -> rewrites R X W ->
  forall (uacc : Simplify.decl.Upwards_acc.t)
    (rw : Simplify.decl.Apply_cont_rewrite.t) (mask : list bool)
    (id : Simplify.decl.Apply_cont_rewrite_id.t)
    (ac : Simplify.decl.Apply_cont_expr.t)
    (k : Simplify.decl.Continuation.t)
    (args : list Simplify.decl.Simple.t),
    rewrite_reads W rw mask ->
    ac_parts X ac = (k, args, None) ->
    shortcut_of X uacc k = None ->
    if_returns (Simplify.Expr_builder.rewrite_apply_cont uacc rw id ac)
      (fun r =>
         exists ac' : Simplify.decl.Apply_cont_expr.t,
           r = Simplify.Expr_builder.Apply_cont ac'
           /\ ac_parts X ac' = (k, keep mask args, None)).
Proof.
  intros C T TM RW uacc rw mask id ac k args Hrw Hp Hsc.
  unfold Simplify.Expr_builder.rewrite_apply_cont,
    Simplify.Expr_builder.rewrite_apply_cont0.
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (ac_import_args R X W RW ac)) | ].
  intros a Ha. cbv beta in Ha. rewrite Hp in Ha. cbn in Ha. subst a.
  repeat m_assoc. m_any u0. m_any mw.
  eapply if_returns_bind;
    [exact (make_rewrite_mask R X W RW rw mask mw id args Hrw) | ].
  intros r ->. cbv beta iota.
  eapply if_returns_bind;
    [exact (ac_import_update_args R X W RW ac (keep mask args)) | ].
  intros ac1 Hac1. rewrite Hp in Hac1. cbn in Hac1.
  repeat m_assoc.
  eapply if_returns_bind; [exact (rat_ret _ _ _ (text_ua_uenv X T uacc)) | ].
  intros uenv Hu. cbv beta in Hu. subst uenv.
  eapply if_returns_bind.
  { unfold Simplify.Expr_builder.apply_continuation_shortcuts.
    repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_import_continuation R X U TM ac1)) | ].
    intros c Hc. cbv beta in Hc. rewrite Hac1 in Hc. cbn in Hc. subst c.
    repeat m_assoc.
    eapply if_returns_bind.
    { refine (rat_if_returns _ _ _ (fun o => o = None)
                (text_ue_find_continuation_shortcut X T _ k) _).
      unfold Simplify.env.Upwards_env.find_continuation_shortcut.
      eapply if_returns_bind;
        [exact (rat_ret _ _ _ (cmap_find_or_null R X U TM _ k _)) | ].
      intros o Ho. cbv beta in Ho. unfold shortcut_of, ue_of in Hsc.
      rewrite Hsc in Ho. subst o. cbn. m_ret. reflexivity. }
    intros o Ho. cbv beta in Ho. subst o. cbv iota. m_pure.
    apply (if_returns_ret _ (fun a => a = ac1)). reflexivity. }
  intros ac2 ->. cbv iota. m_ret. exists ac1. split; [reflexivity | ].
  exact Hac1.
Qed.

(* The arguments that a rewrite keeps, said of a continuation. *)
Definition args_kept_at (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t)
    (args args' : list Simplify.decl.Simple.t) : Prop :=
  (rewrite_of X uacc k = None /\ args' = args)
  \/ exists mask, rewrite_mask X W uacc k mask /\ args' = keep mask args.

(* [EB.rewrite_switch_arm] of an arm whose continuation has no shortcut,
   no rewrite or one whose reading is a mask of the length of its
   arguments, and whose use is not specialised: the [Apply_cont] with
   the arguments kept. *)
Lemma rewrite_switch_arm_kept (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (SU : switch_up_readings)
    (W : rewrite_readings) :
  cmaps X -> up_texts X -> up_terms R X U -> switches_up R X S U SU ->
  rewrites R X W -> kepts W ->
  forall (uacc : Simplify.decl.Upwards_acc.t)
    (ac : Simplify.decl.Apply_cont_expr.t)
    (id : Simplify.decl.Apply_cont_rewrite_id.t)
    (arity : Simplify.decl.Flambda_arity.t_Unarized)
    (k : Simplify.decl.Continuation.t)
    (args : list Simplify.decl.Simple.t),
    ac_parts X ac = (k, args, None) ->
    specialised_to X U uacc k id = None ->
    shortcut_of X uacc k = None ->
    (rewrite_of X uacc k = None
     \/ exists mask, rewrite_mask X W uacc k mask) ->
    (forall mask, rewrite_mask X W uacc k mask ->
       length mask = length args) ->
    if_returns
      (Simplify.decl.Expr_builder.rewrite_switch_arm uacc ac id arity)
      (fun r =>
         exists (ac' : Simplify.decl.Apply_cont_expr.t) args',
           r = Simplify.decl.Expr_builder.Apply_cont_ ac'
           /\ args_kept_at X W uacc k args args'
           /\ ac_parts X ac' = (k, args', None)).
Proof.
  intros C T TM SW RW KP uacc ac id arity k args Hp Hspec Hsc Hrwk Hlen.
  eapply if_returns_weaken.
  { apply (runs_related_if_returns _ _ _
             (fun r_t =>
                exists (ac' : Simplify.decl.Apply_cont_expr.t) args',
                  r_t = Simplify.Expr_builder.Apply_cont___ ac'
                  /\ args_kept_at X W uacc k args args'
                  /\ ac_parts X ac' = (k, args', None))
             (text_eb_rewrite_switch_arm R X S U SU SW uacc ac id arity)).
    unfold Simplify.Expr_builder.rewrite_switch_arm,
      Simplify.Expr_builder.rewrite_fixed_arity_continuation0.
    repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (text_ua_uenv X T uacc)) | ].
    intros uenv Hu. cbv beta in Hu. subst uenv. cbv zeta.
    repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_import_continuation R X U TM ac)) | ].
    intros c Hc. cbv beta in Hc. rewrite Hp in Hc. cbn in Hc. subst c.
    eapply if_returns_bind.
    { refine (if_returns_try_with _ _ _ (fun c => c = k) _ _).
      - apply (if_returns_weaken _ (fun _ => False)); [ | intros a []].
        eapply if_returns_bind;
          [exact (rat_if_returns _ _ _ _ (text_ua_specialization_map X T uacc)
                    (rat_ret _ _ _ (text_da_specialization_map X T _))) | ].
        intros m Hm. cbv beta in Hm. subst m.
        exact (callsite_find_none R X U TM _ _ id Hspec).
      - intros u. m_ret. reflexivity. }
    intros c Hc. cbv beta in Hc. subst c.
    repeat m_assoc.
    eapply if_returns_bind;
      [exact (ac_with_continuation R X S U SU SW ac _) | ].
    intros ac2 Hac2. cbv beta in Hac2.
    assert (Hp2 : ac_parts X ac2 = (k, args, None)).
    { rewrite Hac2, Hp. reflexivity. }
    m_pure. repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_if_returns _ _ _ _
                (text_ue_find_apply_cont_rewrite X T _ _)
                (rat_ret _ _ _ (cmap_find_opt X C _ _ _))) | ].
    intros r Hr. cbv beta in Hr. unfold rewrite_of, ue_of in Hrwk, Hlen.
    (* With no shortcut, [EB.apply_continuation_shortcuts] answers [ac2]. *)
    assert (Hshort :
              if_returns
                (Simplify.Expr_builder.apply_continuation_shortcuts
                   (Simplify.env.Upwards_acc.uenv (ua_text X uacc)) ac2)
                (fun a => a = ac2)).
    { unfold Simplify.Expr_builder.apply_continuation_shortcuts.
      repeat m_assoc.
      eapply if_returns_bind;
        [exact (rat_ret _ _ _ (ac_import_continuation R X U TM ac2)) | ].
      intros c Hc. cbv beta in Hc. rewrite Hp2 in Hc. cbn in Hc. subst c.
      repeat m_assoc.
      eapply if_returns_bind.
      { refine (rat_if_returns _ _ _ (fun o => o = None)
                  (text_ue_find_continuation_shortcut X T _ _) _).
        unfold Simplify.env.Upwards_env.find_continuation_shortcut.
        eapply if_returns_bind;
          [exact (rat_ret _ _ _ (cmap_find_or_null R X U TM _ _ _)) | ].
        intros o Ho. cbv beta in Ho. unfold shortcut_of, ue_of in Hsc.
        rewrite Hsc in Ho. subst o. cbn. m_ret. reflexivity. }
      intros o Ho. cbv beta in Ho. subst o. cbv iota. try m_pure. m_ret.
      reflexivity. }
    destruct r as [rw | ].
    - (* A rewrite: its reading is a mask. *)
      destruct Hrwk as [Hn | (mask & rw' & Hrw' & Hmask)];
        [rewrite Hn in Hr; discriminate Hr | ].
      unfold rewrite_of, ue_of in Hrw'.
      rewrite Hrw' in Hr. injection Hr as <-.
      assert (Hl : length mask = length args).
      { apply Hlen. exists rw. split; [exact Hrw' | exact Hmask]. }
      cbv iota. repeat m_assoc.
      eapply if_returns_bind;
        [exact (does_nothing_mask R X S U SU W SW KP rw mask Hmask) | ].
      intros dn Hdn. destruct dn.
      + (* It does nothing: the mask keeps everything. *)
        specialize (Hdn eq_refl). cbv iota. repeat m_assoc.
        m_any ar. unfold seq. repeat m_assoc. m_any eqb.
        destruct eqb; cbn [negb].
        2:{ apply if_returns_never_bind. unfold fatal_errorf6.
            apply if_returns_fatal. }
        m_pure.
        m_assoc.
        eapply if_returns_bind; [exact Hshort | intros a2 ->]. try m_pure.
        cbv iota. m_ret. exists ac2, args.
        split; [reflexivity | split; [ | exact Hp2]].
        right. exists mask.
        split; [exists rw; split; [exact Hrw' | exact Hmask] | ].
        symmetry. exact (keep_all_true mask args Hdn Hl).
      + cbv iota zeta.
        repeat m_assoc.
        eapply if_returns_bind;
          [exact (ac_with_continuation R X S U SU SW ac2 _) | ].
        intros ac3 Hac3. cbv beta in Hac3.
        assert (Hp3 : ac_parts X ac3 = (k, args, None)).
        { rewrite Hac3, Hp2. reflexivity. }
        m_assoc.
        eapply if_returns_bind;
          [exact (text_rewrite_mask R X U W C T TM RW uacc rw mask id ac3 k
                    args Hmask Hp3 Hsc) | ].
        intros r (ac' & -> & Hp'). cbv iota. try m_pure. cbv iota. m_ret.
        exists ac', (keep mask args).
        split; [reflexivity | split; [ | exact Hp']].
        right. exists mask.
        split; [exists rw; split; [exact Hrw' | exact Hmask] | ].
        reflexivity.
    - (* No rewrite. *)
      cbv iota.
      m_assoc.
        eapply if_returns_bind; [exact Hshort | intros a2 ->]. try m_pure.
      cbv iota. m_ret. exists ac2, args.
      split; [reflexivity | split; [ | exact Hp2]].
      left. split; [ | reflexivity].
      unfold rewrite_of, ue_of. exact (eq_sym Hr). }
  intros r (r_t & Hrel & (ac' & args' & -> & Hk & Hp')).
  destruct r; cbn in Hrel; try contradiction. subst.
  exists ac', args'. auto.
Qed.

(* ======================================================================== *)
(* Part 2: the state of the fold over the arms                              *)
(* ======================================================================== *)

Lemma stays_kept_not_unreachable (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) :
  stays_kept X W uacc k -> unreachable_kept X W uacc k -> False.
Proof.
  unfold stays_kept, unreachable_kept, stays, unreachable, stays_dropping,
    unreachable_dropping.
  intros [(_ & _ & H) | (m1 & _ & _ & H)] [(_ & _ & H') | (m2 & _ & _ & H')];
    destruct (cont_in_env X uacc k) as [[] | ]; contradiction.
Qed.

(* A rewrite has at most one mask as its reading. *)
Lemma rewrite_reads_functional (W : rewrite_readings)
    (rw : Simplify.decl.Apply_cont_rewrite.t) (m1 m2 : list bool) :
  rewrite_reads W rw m1 -> rewrite_reads W rw m2 -> m1 = m2.
Proof.
  intros (_ & _ & H1) (_ & _ & H2).
  revert m2 H2. induction H1 as [ | u b l mask Hub H IH]; intros m2 H2;
    inversion H2 as [ | u' b' l' mask' Hub' H' ]; subst; [reflexivity | ].
  f_equal; [ | exact (IH _ H')].
  destruct Hub as [(-> & ->) | (-> & ->)];
    destruct Hub' as [(E & ->) | (E & ->)]; try reflexivity; discriminate E.
Qed.

Lemma rewrite_mask_functional (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) (m1 m2 : list bool) :
  rewrite_mask X W uacc k m1 -> rewrite_mask X W uacc k m2 -> m1 = m2.
Proof.
  intros (rw1 & E1 & H1) (rw2 & E2 & H2). rewrite E1 in E2.
  injection E2 as <-. exact (rewrite_reads_functional W rw1 m1 m2 H1 H2).
Qed.

(* The arguments kept are one list. *)
Lemma args_kept_functional (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t)
    (args a1 a2 : list Simplify.decl.Simple.t) :
  args_kept_at X W uacc k args a1 -> args_kept_at X W uacc k args a2 ->
  a1 = a2.
Proof.
  intros [(E1 & ->) | (m1 & H1 & ->)] [(E2 & ->) | (m2 & H2 & ->)];
    try reflexivity.
  - destruct H2 as (rw & E & _). rewrite E1 in E. discriminate E.
  - destruct H1 as (rw & E & _). rewrite E2 in E. discriminate E.
  - rewrite (rewrite_mask_functional X W uacc k m1 m2 H1 H2). reflexivity.
Qed.

Lemma arm_args_kept_at (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (a : Simplify.decl.Simplified_expr.arms_tuple)
    (args' : list Simplify.decl.Simple.t) :
  arm_args_kept X W uacc a args'
  <-> args_kept_at X W uacc (data_arm_continuation X a) (data_arm_args X a)
        args'.
Proof. reflexivity. Qed.

(* The parts that the rebuilt [Apply_cont] of an arm has: its
   continuation, the arguments kept, no trap action. *)
Definition kept_parts (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (a : Simplify.decl.Simplified_expr.arms_tuple)
    (p : ac_parts_type) : Prop :=
  exists args',
    arm_args_kept X W uacc a args'
    /\ p = (data_arm_continuation X a, args', None).

Definition merge_inv_k (X : expr_readings) (W : rewrite_readings)
    (S : switch_readings) (uacc : Simplify.decl.Upwards_acc.t)
    (seen : list (Simplify.decl.Target_ocaml_int.t
                  * Simplify.decl.Simplified_expr.arms_tuple))
    (ms : Simplify.Simplify_switch_expr.mergeable_arms) : Prop :=
  match ms with
  | Simplify.Simplify_switch_expr.No_arms =>
    forall b, In b seen ->
      ~ stays_kept X W uacc (data_arm_continuation X (snd b))
  | Simplify.Simplify_switch_expr.Mergeable c args =>
    (exists b, In b seen
               /\ stays_kept X W uacc (data_arm_continuation X (snd b)))
    /\ (forall b, In b seen ->
          stays_kept X W uacc (data_arm_continuation X (snd b)) ->
          data_arm_continuation X (snd b) = c)
    /\ exists sl, stays_kept_filtered X W uacc seen sl
                  /\ merge_args_kept X W S uacc sl args
  | Simplify.Simplify_switch_expr.Not_mergeable =>
    exists b1 b2,
      In b1 seen /\ In b2 seen
      /\ stays_kept X W uacc (data_arm_continuation X (snd b1))
      /\ stays_kept X W uacc (data_arm_continuation X (snd b2))
      /\ data_arm_continuation X (snd b1) <> data_arm_continuation X (snd b2)
  end.

Definition rebuilt_inv_k (X : expr_readings) (W : rewrite_readings)
    (S : switch_readings) (uacc : Simplify.decl.Upwards_acc.t)
    (seen : list (Simplify.decl.Target_ocaml_int.t
                  * Simplify.decl.Simplified_expr.arms_tuple))
    (st : tuple3 (list Simplify.decl.Expr_builder.new_let_cont)
            (Simplify.decl.Target_ocaml_int.Map.t
               Simplify.decl.Switch_arm.t)
            Simplify.Simplify_switch_expr.mergeable_arms) : Prop :=
  match st with
  | T3 nlc m ms =>
    nlc = []
    /\ (forall b', In b' (ti_bindings S _ m) ->
          exists b, In b seen /\ fst b = fst b'
                    /\ stays_kept X W uacc (data_arm_continuation X (snd b))
                    /\ kept_parts X W uacc (snd b)
                         (ac_parts X (arm_action S (snd b'))))
    /\ (forall b, In b seen ->
          stays_kept X W uacc (data_arm_continuation X (snd b)) ->
          exists b', In b' (ti_bindings S _ m) /\ fst b' = fst b
                     /\ kept_parts X W uacc (snd b)
                          (ac_parts X (arm_action S (snd b'))))
    /\ merge_inv_k X W S uacc seen ms
  end.

(* An arm that does not stay leaves the state as it is. *)
Lemma inv_skip_k (X : expr_readings) (W : rewrite_readings)
    (S : switch_readings) (uacc : Simplify.decl.Upwards_acc.t)
    seen e nlc m ms :
  rebuilt_inv_k X W S uacc seen (T3 nlc m ms) ->
  ~ stays_kept X W uacc (data_arm_continuation X (snd e)) ->
  rebuilt_inv_k X W S uacc (seen ++ [e]) (T3 nlc m ms).
Proof.
  intros (Hnlc & Hfrom & Hto & Hmerge) Hns. cbn.
  split; [exact Hnlc | split; [ | split]].
  - intros b' Hb'. destruct (Hfrom b' Hb') as (b & Hb & H).
    exists b. split; [apply in_seen_l; exact Hb | exact H].
  - intros b Hb Hst. destruct (in_seen_last seen e b Hb) as [Hb' | ->];
      [exact (Hto b Hb' Hst) | contradiction].
  - destruct ms as [ | c args | ]; cbn in Hmerge |- *.
    + intros b Hb. destruct (in_seen_last seen e b Hb) as [Hb' | ->];
        [exact (Hmerge b Hb') | exact Hns].
    + destruct Hmerge as ((b0 & Hb0 & Hs0) & Hall & sl & Hsl & Hma).
      split; [exists b0; split; [apply in_seen_l; exact Hb0 | exact Hs0] | ].
      split.
      * intros b Hb Hst. destruct (in_seen_last seen e b Hb) as [Hb' | ->];
          [exact (Hall b Hb' Hst) | contradiction].
      * exists sl. split; [ | exact Hma].
        destruct e as [i a].
        pose proof (filtered_snoc _ seen sl i a None Hsl
                      (or_intror (conj Hns eq_refl))) as H.
        rewrite app_nil_r in H. exact H.
    + destruct Hmerge as (b1 & b2 & H1 & H2 & H).
      exists b1, b2. split; [apply in_seen_l; exact H1 | ].
      split; [apply in_seen_l; exact H2 | exact H].
Qed.

(* An arm that stays is added last. *)
Lemma inv_add_k (X : expr_readings) (W : rewrite_readings)
    (S : switch_readings) (uacc : Simplify.decl.Upwards_acc.t)
    seen e m m' ms ms' (arm' : Simplify.decl.Switch_arm.t) :
  rebuilt_inv_k X W S uacc seen (T3 [] m ms) ->
  stays_kept X W uacc (data_arm_continuation X (snd e)) ->
  ti_bindings S _ m' = ti_bindings S _ m ++ [(fst e, arm')] ->
  kept_parts X W uacc (snd e) (ac_parts X (arm_action S arm')) ->
  merge_inv_k X W S uacc (seen ++ [e]) ms' ->
  rebuilt_inv_k X W S uacc (seen ++ [e]) (T3 [] m' ms').
Proof.
  intros (_ & Hfrom & Hto & _) Hst Hm' Hp Hmerge. cbn.
  split; [reflexivity | split; [ | split; [ | exact Hmerge]]].
  - intros b' Hb'. rewrite Hm' in Hb'.
    destruct (in_seen_last _ _ _ Hb') as [Hb | ->].
    + destruct (Hfrom b' Hb) as (b & Hb0 & H).
      exists b. split; [apply in_seen_l; exact Hb0 | exact H].
    + exists e. split; [apply in_seen_r | ].
      split; [reflexivity | split; [exact Hst | exact Hp]].
  - intros b Hb Hst'. rewrite Hm'.
    destruct (in_seen_last seen e b Hb) as [Hb' | ->].
    + destruct (Hto b Hb' Hst') as (b' & Hin & H).
      exists b'. split; [apply in_seen_l; exact Hin | exact H].
    + exists (fst e, arm'). split; [apply in_seen_r | ].
      split; [reflexivity | exact Hp].
Qed.

(* ======================================================================== *)
(* Part 3: one arm of the fold                                              *)
(* ======================================================================== *)

Lemma stays_kept_cie (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) :
  stays_kept X W uacc k ->
  shortcut_of X uacc k = None
  /\ match cont_in_env X uacc k with
     | Some (Simplify.decl.Continuation_in_env.Non_inlinable_zero_arity _)
     | Some (Simplify.decl.Continuation_in_env
               .Non_inlinable_non_zero_arity _)
     | Some (Simplify.decl.Continuation_in_env
               .Toplevel_or_function_return_or_exn_continuation _) =>
       True
     | _ => False
     end.
Proof. intros [(H1 & _ & H2) | (m & H1 & _ & H2)]; exact (conj H1 H2). Qed.

Lemma unreachable_kept_cie (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) :
  unreachable_kept X W uacc k ->
  shortcut_of X uacc k = None
  /\ match cont_in_env X uacc k with
     | Some (Simplify.decl.Continuation_in_env.Invalid _) => True
     | _ => False
     end.
Proof. intros [(H1 & _ & H2) | (m & H1 & _ & H2)]; exact (conj H1 H2). Qed.

Lemma kept_rewrite_cases (X : expr_readings) (W : rewrite_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) :
  stays_kept X W uacc k \/ unreachable_kept X W uacc k ->
  rewrite_of X uacc k = None \/ exists mask, rewrite_mask X W uacc k mask.
Proof.
  intros [[(_ & H & _) | (m & _ & H & _)] | [(_ & H & _) | (m & _ & H & _)]];
    [left | right; exists m | left | right; exists m]; exact H.
Qed.

(* ONE ARM OF THE FOLD: [rebuild_arm] keeps [rebuilt_inv_k]. *)
Lemma rebuild_arm_step_k (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (SU : switch_up_readings)
    (W : rewrite_readings) :
  cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
  switches R X S -> switches_up R X S U SU -> rewrites R X W -> kepts W ->
  forall (uacc : Simplify.decl.Upwards_acc.t)
    (l : list (Simplify.decl.Target_ocaml_int.t
               * Simplify.decl.Simplified_expr.arms_tuple)),
    StronglySorted
      (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l
    ->
    (forall b, In b l ->
       arm_up_kept_ok X U W uacc (snd b)
       /\ snd (ac_parts X (data_action (snd b))) = None) ->
    forall seen e rest st,
      l = seen ++ e :: rest -> rebuilt_inv_k X W S uacc seen st ->
      if_returns
        (Simplify.Simplify_switch_expr.rebuild_arm uacc (fst e) (snd e) st)
        (rebuilt_inv_k X W S uacc (seen ++ [e])).
Proof.
  intros C A T TM SW SWU RW KP uacc l Hs Hok seen [i a] rest st El Hinv.
  cbn [fst snd].
  assert (Hin : In (i, a) l).
  { rewrite El. apply in_or_app. right. left. reflexivity. }
  destruct (Hok _ Hin) as [Hup Htrap]. cbn [snd] in Hup, Htrap.
  assert (Hbefore : forall b, In b seen ->
                             (ti_value S (fst b) < ti_value S i)%Z).
  { intros b Hb. rewrite El in Hs.
    exact (sorted_before _ seen (i, a) rest Hs b Hb). }
  destruct a as [action ann id arity env]. cbn [data_action] in Htrap.
  unfold arm_up_kept_ok in Hup.
  destruct Hup as (Hspec & Hcase & Hmlen & Hhandler).
  destruct st as [nlc m ms].
  pose proof Hinv as Hinv0.
  destruct Hinv as (Hnlc & Hfrom & Hto & Hmerge). subst nlc.
  unfold Simplify.Simplify_switch_expr.rebuild_arm.
  m_pure. m_pure.
  m_with (clear_demoted_no_trap R X U TM uacc action Htrap) as action1 Hp1.
  cbv zeta.
  assert (Hsc : shortcut_of X uacc (fst (fst (ac_parts X action))) = None).
  { destruct Hcase as [Hst | Hun];
      [exact (proj1 (stays_kept_cie X W uacc _ Hst))
      | exact (proj1 (unreachable_kept_cie X W uacc _ Hun))]. }
  pose proof (kept_rewrite_cases X W uacc _ Hcase) as Hrwk.
  assert (Hpa1 : ac_parts X action1
                 = (fst (fst (ac_parts X action)),
                    snd (fst (ac_parts X action)), None)).
  { rewrite Hp1, <- Htrap. destruct (ac_parts X action) as [[? ?] ?].
    reflexivity. }
  m_with (rewrite_switch_arm_kept R X S U SU W C T TM SWU RW KP uacc action1
            id arity _ _ Hpa1 Hspec Hsc Hrwk Hmlen)
    as r (ac2 & kargs & -> & Hkept & Hp2).
  cbv iota.
  destruct (cont_in_env X uacc (fst (fst (ac_parts X action)))) as [cie | ]
    eqn:Ecie;
    [ | exfalso; destruct Hcase as [Hst | Hun];
        [ pose proof (proj2 (stays_kept_cie X W uacc _ Hst)) as H
        | pose proof (proj2 (unreachable_kept_cie X W uacc _ Hun)) as H ];
        rewrite Ecie in H; exact H].
  destruct Hcase as [Hst | Hun].
  - (* The arm stays. *)
    pose proof (proj2 (stays_kept_cie X W uacc _ Hst)) as Hcie.
    rewrite Ecie in Hcie.
    eapply if_returns_bind with (R := fun o => o = Some ac2).
    { m_with (rat_ret _ _ _ (ac_get_continuation X A ac2)) as c Hc.
      cbv beta in Hc. rewrite Hp2 in Hc. cbn [fst snd] in Hc. subst c.
      repeat m_assoc.
      m_with (rat_ret _ _ _ (text_ua_uenv X T uacc)) as u Hu.
      cbv beta in Hu. subst u.
      eapply if_returns_bind.
      { refine (rat_if_returns _ _ _ (fun c => c = cie)
                  (text_ue_find_continuation X T _ _) _).
        unfold Simplify.env.Upwards_env.find_continuation.
        refine (SimplifyApplyContProofs.if_returns_match_exn _ _ _ _
                  (fun c => c = cie) _ _ _ _).
        - exact (rat_ret _ _ _ (cmap_find_found R X U TM _ _ _ cie Ecie)).
        - intros u. apply if_returns_never. intros n s a0 s'.
          apply fatal_errorf_args_never_returns.
        - intros a0 Ha. m_ret. exact Ha. }
      intros c Hc. cbv beta in Hc. subst c.
      destruct cie as [ | o | | | ]; try contradiction; cbv iota;
        m_with (ac_is_goto R X S U SU SWU ac2) as g Hg;
        (destruct g; cbn [negb];
         [ | m_ret; reflexivity]);
        specialize (Hg eq_refl); cbv zeta.
      + destruct o as [handler | ]; cbv iota; [ | m_ret; reflexivity].
        m_with (Hhandler handler eq_refl) as o' Ho'. cbv beta in Ho'.
        subst o'.
        m_ret. reflexivity.
      + apply if_returns_never. intros n s a0 s'.
        apply fatal_errorf_args_never_returns.
      + m_ret. reflexivity. }
    intros o Ho. subst o. cbv beta iota.
    eapply if_returns_bind with
      (R := fun m' =>
              exists arm',
                ti_bindings S _ m' = ti_bindings S _ m ++ [(i, arm')]
                /\ arm_action S arm' = ac2).
    { eapply if_returns_bind with (R := fun arm' => arm_action S arm' = ac2).
      { cbv beta. apply if_returns_bind_any. intros ann'.
        exact (switch_arm_create R X S U SU SWU ann' ac2). }
      intros arm' Harm.
      assert (Hlt : forall b, In b (ti_bindings S _ m) ->
                      (ti_value S (fst b) < ti_value S i)%Z).
      { intros b Hb. destruct (Hfrom b Hb) as (b0 & Hb0 & Hfst & _).
        rewrite <- Hfst. exact (Hbefore b0 Hb0). }
      m_weaken (ti_add_last R X S SW _ i arm' m Hlt) as m' Hm'.
      exists arm'. split; [exact Hm' | exact Harm]. }
    intros m' (arm' & Hm' & Harm).
    assert (Hpa : kept_parts X W uacc
                    (Simplify.decl.Simplified_expr.Arms_tuple
                       action ann id arity env)
                    (ac_parts X (arm_action S arm'))).
    { exists kargs. split; [exact Hkept | rewrite Harm; exact Hp2]. }
    m_with (ac_trap_action R X S U SU SWU ac2) as t Ht.
    rewrite Hp2 in Ht. cbn [snd] in Ht. subst t.
    m_with (option_is_some R X S U SU SWU Simplify.decl.Trap_action.t None)
      as bq Hbq.
    cbn in Hbq. subst bq. cbv iota.
    pose proof (inv_add_k X W S uacc seen
                  (i, Simplify.decl.Simplified_expr.Arms_tuple action ann
                        id arity env)) as Hadd.
    destruct ms as [ | c args | ].
    + (* No_arms *)
      m_with (rat_ret _ _ _ (ac_get_continuation X A ac2)) as k Hk.
      cbv beta in Hk. rewrite Hp2 in Hk. cbn [fst snd] in Hk. subst k.
      repeat m_assoc.
      m_with (rat_ret _ _ _ (ac_get_args X A ac2)) as xs Hxs.
      cbv beta in Hxs. rewrite Hp2 in Hxs. cbn [fst snd] in Hxs. subst xs.
      eapply if_returns_bind;
        [apply (list_map_answers R X S U SU SWU) | intros args' Hargs'].
      m_ret.
      apply (Hadd m m' _ _ arm' Hinv0 Hst Hm' Hpa).
      cbn [merge_inv_k]. split; [ | split].
      * exists (i, Simplify.decl.Simplified_expr.Arms_tuple action ann id
                     arity env).
        split; [apply in_seen_r | exact Hst].
      * intros b Hb Hstb.
        destruct (in_seen_last _ _ _ Hb) as [Hb' | ->];
          [exfalso; exact (Hmerge b Hb' Hstb) | reflexivity].
      * exists [(i, Simplify.decl.Simplified_expr.Arms_tuple action ann id
                      arity env)].
        split.
        -- unfold stays_kept_filtered.
           apply (filtered_snoc _ seen [] i _
                    (Some (Simplify.decl.Simplified_expr.Arms_tuple
                             action ann id arity env))).
           ++ apply filtered_none. intros b Hb.
              right. split; [exact (Hmerge b Hb) | reflexivity].
           ++ left. split; [exact Hst | reflexivity].
        -- split.
           { intros b a1 [<- | []] Ha1. cbn [snd] in Ha1.
             rewrite (args_kept_functional X W uacc _ _ a1 kargs Ha1 Hkept).
             exact (Forall2_length Hargs'). }
           intros j m0 Hj.
           destruct (Forall2_nth_error_r _ _ _ Hargs' j m0 Hj)
             as (x & Hx & Hans).
           destruct (answer_bind _ _ _ Hans) as (a & Ha & Hsg).
           rewrite (answer_if_returns _ _ _ Hsg
                      (ti_singleton R X S U SU SWU _ i a)).
           constructor; [ | constructor].
           split; [reflexivity | ].
           exists kargs, x. split; [exact Hkept | split; [exact Hx | exact Ha]].
    + (* Mergeable *)
      m_with (rat_ret _ _ _ (ac_get_continuation X A ac2)) as k Hk.
      cbv beta in Hk. rewrite Hp2 in Hk. cbn [fst snd] in Hk. subst k.
      m_with (continuation_equal R X S U SU SWU c
                (fst (fst (ac_parts X action)))) as bq Hbq.
      destruct Hmerge as ((b0 & Hb0 & Hs0) & Hall & sl & Hsl & Hma).
      destruct bq; cbn [negb].
      * pose proof (proj1 Hbq eq_refl) as Ec.
        repeat m_assoc.
        m_with (rat_ret _ _ _ (ac_get_args X A ac2)) as xs Hxs.
        cbv beta in Hxs. rewrite Hp2 in Hxs. cbn [fst snd] in Hxs. subst xs.
        eapply if_returns_bind;
          [apply (list_map2_answers R X S U SU SWU) | intros args' Hargs'].
        m_ret.
        apply (Hadd m m' _ _ arm' Hinv0 Hst Hm' Hpa).
        cbn [merge_inv_k]. split; [ | split].
        -- exists b0. split; [apply in_seen_l; exact Hb0 | exact Hs0].
        -- intros b Hb Hstb.
           destruct (in_seen_last _ _ _ Hb) as [Hb' | ->];
             [exact (Hall b Hb' Hstb) | exact (eq_sym Ec)].
        -- exists (sl ++ [(i, Simplify.decl.Simplified_expr.Arms_tuple
                                action ann id arity env)]).
           split.
           ++ unfold stays_kept_filtered in Hsl |- *.
              apply (filtered_snoc _ seen sl i _
                       (Some (Simplify.decl.Simplified_expr.Arms_tuple
                                action ann id arity env)) Hsl).
              left. split; [exact Hst | reflexivity].
           ++ destruct Hma as [Hlen Hma].
              destruct Hargs' as (Hl1 & Hl2 & Hargs').
              split.
              { intros b a1 Hb Ha1. apply in_app_or in Hb.
                destruct Hb as [Hb | [<- | []]].
                - rewrite (Hlen b a1 Hb Ha1), Hl1. reflexivity.
                - cbn [snd] in Ha1.
                  rewrite (args_kept_functional X W uacc _ _ a1 kargs Ha1
                             Hkept).
                  exact (eq_sym Hl2). }
              intros j m1 Hj.
              destruct (Hargs' j m1 Hj) as (m0 & x & Hm0 & Hx & Hans).
              destruct (answer_bind _ _ _ Hans) as (a & Ha & Hadd').
              assert (Hlt : forall b, In b (ti_bindings S _ m0) ->
                              (ti_value S (fst b) < ti_value S i)%Z).
              { intros b Hb. pose proof (Hma j m0 Hm0) as HF.
                destruct (Forall2_in_l _ _ _ HF b Hb)
                  as ([i' a'] & Hb' & Hfst & _).
                cbn [fst] in Hfst. rewrite Hfst.
                destruct (filtered_from _ _ _ Hsl i' a' Hb')
                  as (a0 & Hin0 & _).
                exact (Hbefore (i', a0) Hin0). }
              rewrite (answer_if_returns _ _ _ Hadd'
                         (ti_add_last R X S SW _ i a m0 Hlt)).
              apply Forall2_app; [exact (Hma j m0 Hm0) | ].
              constructor; [ | constructor].
              split; [reflexivity | ].
              exists kargs, x.
              split; [exact Hkept | split; [exact Hx | exact Ha]].
      * m_ret.
        apply (Hadd m m' _ _ arm' Hinv0 Hst Hm' Hpa).
        cbn [merge_inv_k].
        exists b0, (i, Simplify.decl.Simplified_expr.Arms_tuple action ann
                         id arity env).
        split; [apply in_seen_l; exact Hb0 | ].
        split; [apply in_seen_r | ].
        split; [exact Hs0 | split; [exact Hst | ]].
        rewrite (Hall b0 Hb0 Hs0). cbn [snd data_arm_continuation].
        intros E. apply (proj2 Hbq) in E. discriminate E.
    + (* Not_mergeable *)
      m_ret.
      apply (Hadd m m' _ _ arm' Hinv0 Hst Hm' Hpa).
      cbn [merge_inv_k]. destruct Hmerge as (b1 & b2 & H1 & H2 & H).
      exists b1, b2. split; [apply in_seen_l; exact H1 | ].
      split; [apply in_seen_l; exact H2 | exact H].
  - (* The arm is unreachable. *)
    pose proof (proj2 (unreachable_kept_cie X W uacc _ Hun)) as Hcie.
    rewrite Ecie in Hcie.
    destruct cie as [ | | | | ar]; try contradiction.
    eapply if_returns_bind with (R := fun o => o = None).
    { m_with (rat_ret _ _ _ (ac_get_continuation X A ac2)) as c Hc.
      cbv beta in Hc. rewrite Hp2 in Hc. cbn [fst snd] in Hc. subst c.
      repeat m_assoc.
      m_with (rat_ret _ _ _ (text_ua_uenv X T uacc)) as u Hu.
      cbv beta in Hu. subst u.
      eapply if_returns_bind.
      { refine (rat_if_returns _ _ _
                  (fun c =>
                     c = Simplify.decl.Continuation_in_env.Invalid ar)
                  (text_ue_find_continuation X T _ _) _).
        unfold Simplify.env.Upwards_env.find_continuation.
        refine (SimplifyApplyContProofs.if_returns_match_exn _ _ _ _
                  (fun c =>
                     c = Simplify.decl.Continuation_in_env.Invalid ar)
                  _ _ _ _).
        - exact (rat_ret _ _ _ (cmap_find_found R X U TM _ _ _ _ Ecie)).
        - intros u. apply if_returns_never. intros n s a0 s'.
          apply fatal_errorf_args_never_returns.
        - intros a0 Ha. m_ret. exact Ha. }
      intros c Hc. cbv beta in Hc. subst c. cbv iota. m_ret. reflexivity. }
    intros o Ho. subst o. cbv iota. m_ret.
    apply inv_skip_k; [exact Hinv0 | ].
    intros Hst. exact (stays_kept_not_unreachable X W uacc _ Hst Hun).
Qed.

(* ======================================================================== *)
(* Part 4: the arms of the model                                            *)
(* ======================================================================== *)

(* OF THE MODEL: an [Apply_cont] whose continuation stays, with the
   values that a mask keeps or all of them ([None]), is rebuilt to the
   [Apply_cont] of the arguments kept, canonical, wherever [after]
   permits at its exits that the rebuilt term leaves with the values
   kept. *)
Lemma rebuilt_stays_kept (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (after : answers) (ac : apply_cont)
    (mask : option (list bool)) (args' : list simple) :
  Forall2 (canonical_in_terms tenv)
    (keep_all_or mask (FlambdaApplyContExpr.ac_args ac)) args' ->
  (forall (vars : env) (w : exit_world),
     exit_cont w = FlambdaApplyContExpr.ac_continuation ac ->
     after vars w (Leaves (world_kept mask w))) ->
  rebuilt_under good tenv after (FlambdaTermLanguage.Apply_cont ac)
    (FlambdaTermLanguage.Apply_cont
       (FlambdaApplyContExpr.Apply_cont_expr (FlambdaApplyContExpr.ac_continuation ac) args'
          (FlambdaApplyContExpr.ac_trap_action ac))).
Proof.
  intros Hcan Hk.
  set (c := FlambdaApplyContExpr.ac_continuation ac).
  set (after0 := fun (vars : env) (w : exit_world) (o : ending) =>
                   if Pos.eqb (exit_cont w) c then o = Leaves w
                   else after vars w o).
  apply (rebuilt_weaker good tenv (answers_dropping c mask after0) after).
  - intros vars w. unfold answers_dropping, after0.
    destruct (Pos.eqb (exit_cont w) c) eqn:E;
      cbn [world_kept exit_cont]; rewrite ?E.
    + split.
      * intros o ->. apply Hk. apply Pos.eqb_eq. exact E.
      * intros _ _. eexists. reflexivity.
    + split; [intros o H; exact H | ].
      intros (o & Ho) _. exists o. exact Ho.
  - apply (apply_cont_dropping_rebuilt good tenv after0 ac mask).
    apply (SimplifyApplyContUpProofs.rebuilt_stays good tenv after0
             (FlambdaApplyContExpr.Apply_cont_expr c
                (keep_all_or mask (FlambdaApplyContExpr.ac_args ac))
                (FlambdaApplyContExpr.ac_trap_action ac)) args' Hcan).
    intros vars w o Hw. cbn [FlambdaApplyContExpr.ac_continuation] in Hw.
    unfold after0. rewrite Hw, Pos.eqb_refl. reflexivity.
Qed.

(* WHAT THE RELATION PERMITS at an exit by a continuation that stays:
   that the rebuilt term leaves with the values, all of them or those
   that the mask keeps. *)
Lemma relates_stays_leaves (R : readings) (X : expr_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (handler_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.continuation_handler)
    (uacc : Simplify.decl.Upwards_acc.t) (after : answers)
    (k : Simplify.decl.Continuation.t) :
  uacc_relates R X U W I handler_of uacc after ->
  stays X uacc k ->
  forall (vars : env) (w : exit_world),
    exit_cont w = cont_of X k -> after vars w (Leaves (world_kept None w)).
Proof.
  intros Hrel Hst vars w Hw. destruct w as [k' vs st hp rd].
  cbn [world_kept keep_all_or exit_cont exit_values exit_statics exit_heap
       exit_reads] in Hw |- *.
  exact (proj2 (proj1 (Hrel k vars (Exit_world k' vs st hp rd) _ Hw) Hst)
           (fun _ => eq_refl)).
Qed.

Lemma relates_dropping_leaves (R : readings) (X : expr_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (handler_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.continuation_handler)
    (uacc : Simplify.decl.Upwards_acc.t) (after : answers)
    (k : Simplify.decl.Continuation.t) (mask : list bool) :
  uacc_relates R X U W I handler_of uacc after ->
  stays_dropping X W uacc k mask ->
  forall (vars : env) (w : exit_world),
    exit_cont w = cont_of X k ->
    after vars w (Leaves (world_kept (Some mask) w)).
Proof.
  intros Hrel Hsd vars w Hw.
  exact (proj2 (proj1 (proj2 (proj2 (Hrel k vars w _ Hw))) mask Hsd)
           (fun _ => eq_refl)).
Qed.

(* An arm kept whose continuation stays, with or without a mask: the
   model's arm is rebuilt to the reading of the rebuilt [Apply_cont]. *)
Lemma kept_arm_rebuilt (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (W : rewrite_readings)
    (I : inline_readings)
    (handler_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.continuation_handler)
    (uacc : Simplify.decl.Upwards_acc.t) (after : answers)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (b : Simplify.decl.Target_ocaml_int.t
         * Simplify.decl.Simplified_expr.arms_tuple)
    (d : Z) (ac : apply_cont) (tenv_d : Typing_env.t)
    (a2 : Simplify.decl.Apply_cont_expr.t) (ac'' : apply_cont) :
  data_arm_reads R X S b d ac tenv_d ->
  FlambdaApplyContExpr.ac_trap_action ac = None ->
  uacc_relates R X U W I handler_of uacc after ->
  stays_kept X W uacc (data_arm_continuation X (snd b)) ->
  kept_parts X W uacc (snd b) (ac_parts X a2) ->
  apply_cont_reads R X a2 ac'' ->
  rebuilt_under good tenv_d after (FlambdaTermLanguage.Apply_cont ac)
    (FlambdaTermLanguage.Apply_cont ac'').
Proof.
  intros Hrd Htr0 Hrel Hst (kargs & Hkargs & Hp2) Hr''.
  destruct (kept_arm_reads R X S b d ac tenv_d Hrd Htr0)
    as (_ & Htr & ac' & Hr & Hk & Hac' & Hcan).
  destruct b as [i [action ann id arity env]].
  cbn [snd fst data_arm_continuation data_action data_arm_args] in *.
  unfold arm_args_kept, data_arm_continuation, data_arm_args, data_action
    in Hkargs.
  pose proof Hr as Hr0. unfold apply_cont_reads in Hr0, Hr''.
  rewrite Hp2 in Hr''. destruct Hr'' as (Hk'' & Hargs'' & Ht'').
  destruct (ac_parts X action) as [[k0 args0] t0] eqn:Hp.
  cbn [fst snd] in *. destruct Hr0 as (_ & Hargs' & _).
  assert (Eac : ac'' = FlambdaApplyContExpr.Apply_cont_expr
                         (FlambdaApplyContExpr.ac_continuation ac)
                         (FlambdaApplyContExpr.ac_args ac'')
                         (FlambdaApplyContExpr.ac_trap_action ac)).
  { destruct ac'' as [k2 a2' t2]. cbn in Hk'', Ht'' |- *.
    destruct t2 as [t2 | ]; [destruct t2; contradiction | ].
    rewrite Htr0, <- Hk'', Hk. reflexivity. }
  rewrite Eac.
  destruct Hst as [Hst | (mask & Hsd)].
  - (* No rewrite: the arguments as they are. *)
    destruct Hkargs as [(_ & ->) | (m & (rw & E & _) & _)];
      [ | destruct Hst as (_ & Hn & _); rewrite Hn in E; discriminate E].
    rewrite (simples_read_functional R args0 _ _ Hargs'' Hargs').
    apply (rebuilt_stays_kept good tenv_d after ac None); [exact Hcan | ].
    intros vars w Hw. rewrite <- Hk in Hw.
    exact (relates_stays_leaves R X U W I handler_of uacc after k0 Hrel Hst
             vars w Hw).
  - (* A mask: the arguments that it keeps. *)
    destruct Hkargs as [(Hn & _) | (m & Hm & ->)];
      [destruct Hsd as (_ & (rw & E & _) & _); rewrite Hn in E;
       discriminate E | ].
    pose proof Hsd as (_ & Hm' & _).
    rewrite (rewrite_mask_functional X W uacc k0 m mask Hm Hm') in Hargs''.
    rewrite (simples_read_functional R (keep mask args0) _ _ Hargs''
               (Forall2_keep _ mask _ _ Hargs')).
    apply (rebuilt_stays_kept good tenv_d after ac (Some mask));
      [exact (Forall2_keep _ mask _ _ Hcan) | ].
    intros vars w Hw. rewrite <- Hk in Hw.
    exact (relates_dropping_leaves R X U W I handler_of uacc after k0 mask
             Hrel Hsd vars w Hw).
Qed.

(* An arm kept whose continuation is unreachable, with or without a mask:
   the model's arm is rebuilt to any term. *)
Lemma unreachable_arm_rebuilt (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (W : rewrite_readings)
    (I : inline_readings)
    (handler_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.continuation_handler)
    (uacc : Simplify.decl.Upwards_acc.t) (after : answers)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (b : Simplify.decl.Target_ocaml_int.t
         * Simplify.decl.Simplified_expr.arms_tuple)
    (d : Z) (ac : apply_cont) (tenv_d : Typing_env.t) (e' : expr) :
  data_arm_reads R X S b d ac tenv_d ->
  FlambdaApplyContExpr.ac_trap_action ac = None ->
  uacc_relates R X U W I handler_of uacc after ->
  unreachable_kept X W uacc (data_arm_continuation X (snd b)) ->
  rebuilt_under good tenv_d after (FlambdaTermLanguage.Apply_cont ac) e'.
Proof.
  intros Hrd Htr0 Hrel Hun.
  destruct (kept_arm_reads R X S b d ac tenv_d Hrd Htr0)
    as (_ & _ & ac' & _ & Hk & _).
  apply apply_cont_any_rebuilt. intros vars w o Hw. rewrite <- Hk in Hw.
  destruct Hun as [Hu | (mask & Hu)].
  - exact (proj1 (proj2 (Hrel _ vars w o Hw)) Hu).
  - exact (proj1 (proj2 (proj2 (proj2 (Hrel _ vars w o Hw)))) mask Hu).
Qed.

(* EACH ARM OF THE MODEL'S [Switch] is not taken, or is rebuilt under the
   environment of its arm to what the rebuilt arms [arms'_m] have at its
   number. *)
Lemma arms_rebuilt_k (R : readings) (X : expr_readings) (S : switch_readings)
    (U : up_readings) (W : rewrite_readings) (I : inline_readings)
    (handler_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.continuation_handler)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (after : FlambdaModelExitsSpec.answers) (s_m : FlambdaIdentifiers.simple)
    (arms_m : list (Z * FlambdaApplyContExpr.apply_cont))
    (kept : list (Z * FlambdaApplyContExpr.apply_cont
                  * FlambdaTypingEnv.Typing_env.t))
    (uacc : Simplify.decl.Upwards_acc.t)
    (l : list (Simplify.decl.Target_ocaml_int.t
               * Simplify.decl.Simplified_expr.arms_tuple))
    (bm : list (Simplify.decl.Target_ocaml_int.t
                * Simplify.decl.Switch_arm.t))
    (arms'_m : list (Z * FlambdaApplyContExpr.apply_cont)) :
  Forall2
    (fun arm kept_arm =>
       let '(i_m, ac_m, tenv_i) := kept_arm in
       data_arm_reads R X S arm i_m ac_m tenv_i) l kept ->
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l ->
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) bm ->
  (forall b, In b l ->
     stays_kept X W uacc (data_arm_continuation X (snd b))
     \/ unreachable_kept X W uacc (data_arm_continuation X (snd b))) ->
  (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont)
          (tenv_d : FlambdaTypingEnv.Typing_env.t),
     In (d, ac_m, tenv_d) kept ->
     FlambdaSemanticsSwitchSpec.find_arm d arms_m = Some ac_m
     /\ FlambdaModelExitsSpec.arm_starts good good tenv s_m d tenv_d) ->
  (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
     FlambdaSemanticsSwitchSpec.find_arm d arms_m = Some ac_m ->
     (forall a e, ~ In (d, a, e) kept) ->
     FlambdaModelExitsSpec.arm_not_taken good tenv s_m d) ->
  (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
     In (d, ac_m) arms_m -> FlambdaApplyContExpr.ac_trap_action ac_m = None) ->
  uacc_relates R X U W I handler_of uacc after ->
  (forall b', In b' bm ->
     exists b, In b l /\ fst b = fst b'
               /\ stays_kept X W uacc (data_arm_continuation X (snd b))
               /\ kept_parts X W uacc (snd b)
                    (ac_parts X (arm_action S (snd b')))) ->
  (forall b, In b l ->
     stays_kept X W uacc (data_arm_continuation X (snd b)) ->
     exists b', In b' bm /\ fst b' = fst b
                /\ kept_parts X W uacc (snd b)
                     (ac_parts X (arm_action S (snd b')))) ->
  arms_read R X S bm arms'_m ->
  forall (d : Z) (ac : FlambdaApplyContExpr.apply_cont),
    FlambdaSemanticsSwitchSpec.find_arm d arms_m = Some ac ->
    FlambdaModelExitsSpec.arm_not_taken good tenv s_m d
    \/ exists (good' : FlambdaTypingEnv.Typing_env.t ->
                       FlambdaValueSpec.static_env ->
                       FlambdaSemanticsStateSpec.env -> Prop)
         (tenv' : FlambdaTypingEnv.Typing_env.t),
         FlambdaModelExitsSpec.arm_starts good good' tenv s_m d tenv'
         /\ FlambdaModelExitsSpec.rebuilt_under good' tenv' after
              (FlambdaTermLanguage.Apply_cont ac)
              (FlambdaModelExitsSpec.arm_expr d arms'_m).
Proof.
  intros Hfa Hsl Hsm Hok Hkept Hothers Htraps Hrel Hfrom Hto Harms d ac Hfind.
  destruct (kept_dec d kept) as [(a & e & Hin) | Hnone];
    [ | left; exact (Hothers d ac Hfind Hnone)].
  right. destruct (Hkept d a e Hin) as [Hfa_d Hstart].
  rewrite Hfind in Hfa_d. injection Hfa_d as <-.
  exists good, e. split; [exact Hstart | ].
  destruct (Forall2_in_r _ _ _ Hfa _ Hin) as (b & Hb & Hrd).
  cbv beta iota in Hrd.
  pose proof (Htraps d ac (find_arm_in d arms_m ac Hfind)) as Htr0.
  destruct (kept_arm_reads R X S b d ac e Hrd Htr0) as (Hi & _).
  destruct (Hok b Hb) as [Hst | Hun].
  - (* The arm stays: it is in the rebuilt arms. *)
    destruct (Hto b Hb Hst) as (b' & Hb' & Hfst & Hp).
    destruct b' as [i' arm']. cbn [fst snd] in Hfst, Hp.
    destruct (arms_read_in R X S bm arms'_m Harms i' arm' Hb')
      as (ac'' & Hin'' & Hr'').
    rewrite Hfst, Hi in Hin''.
    unfold FlambdaModelExitsSpec.arm_expr.
    rewrite (find_arm_of_in R X S bm arms'_m Hsm Harms d ac'' Hin'').
    exact (kept_arm_rebuilt R X S U W I handler_of uacc after good b d ac e
             _ ac'' Hrd Htr0 Hrel Hst Hp Hr'').
  - (* The arm is unreachable: whatever the rebuilt arms have there. *)
    exact (unreachable_arm_rebuilt R X S U W I handler_of uacc after good b d
             ac e _ Hrd Htr0 Hrel Hun).
Qed.

(* Where the [Apply_cont] of every rebuilt arm has the parts of
   [action] ([ac_parts]), each arm of the model is not taken, or is
   rebuilt to the [Apply_cont] that is the reading of [action]. *)
Lemma collapse_rebuilt_k (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (W : rewrite_readings)
    (I : inline_readings)
    (handler_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.continuation_handler)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (after : FlambdaModelExitsSpec.answers) (s_m : FlambdaIdentifiers.simple)
    (arms_m : list (Z * FlambdaApplyContExpr.apply_cont))
    (kept : list (Z * FlambdaApplyContExpr.apply_cont
                  * FlambdaTypingEnv.Typing_env.t))
    (uacc : Simplify.decl.Upwards_acc.t)
    (l : list (Simplify.decl.Target_ocaml_int.t
               * Simplify.decl.Simplified_expr.arms_tuple))
    (bm : list (Simplify.decl.Target_ocaml_int.t
                * Simplify.decl.Switch_arm.t))
    (action : Simplify.decl.Apply_cont_expr.t)
    (ac'' : FlambdaApplyContExpr.apply_cont) :
  Forall2
    (fun arm kept_arm =>
       let '(i_m, ac_m, tenv_i) := kept_arm in
       data_arm_reads R X S arm i_m ac_m tenv_i) l kept ->
  (forall b, In b l ->
     stays_kept X W uacc (data_arm_continuation X (snd b))
     \/ unreachable_kept X W uacc (data_arm_continuation X (snd b))) ->
  (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont)
          (tenv_d : FlambdaTypingEnv.Typing_env.t),
     In (d, ac_m, tenv_d) kept ->
     FlambdaSemanticsSwitchSpec.find_arm d arms_m = Some ac_m
     /\ FlambdaModelExitsSpec.arm_starts good good tenv s_m d tenv_d) ->
  (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
     FlambdaSemanticsSwitchSpec.find_arm d arms_m = Some ac_m ->
     (forall a e, ~ In (d, a, e) kept) ->
     FlambdaModelExitsSpec.arm_not_taken good tenv s_m d) ->
  (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
     In (d, ac_m) arms_m -> FlambdaApplyContExpr.ac_trap_action ac_m = None) ->
  uacc_relates R X U W I handler_of uacc after ->
  (forall b, In b l ->
     stays_kept X W uacc (data_arm_continuation X (snd b)) ->
     exists b', In b' bm /\ fst b' = fst b
                /\ kept_parts X W uacc (snd b)
                     (ac_parts X (arm_action S (snd b')))) ->
  (forall b', In b' bm ->
     ac_parts X (arm_action S (snd b')) = ac_parts X action) ->
  apply_cont_reads R X action ac'' ->
  forall (d : Z) (ac : FlambdaApplyContExpr.apply_cont),
    FlambdaSemanticsSwitchSpec.find_arm d arms_m = Some ac ->
    FlambdaModelExitsSpec.arm_not_taken good tenv s_m d
    \/ exists (good' : FlambdaTypingEnv.Typing_env.t ->
                       FlambdaValueSpec.static_env ->
                       FlambdaSemanticsStateSpec.env -> Prop)
         (tenv' : FlambdaTypingEnv.Typing_env.t),
         FlambdaModelExitsSpec.arm_starts good good' tenv s_m d tenv'
         /\ FlambdaModelExitsSpec.rebuilt_under good' tenv' after
              (FlambdaTermLanguage.Apply_cont ac) (FlambdaTermLanguage.Apply_cont ac'').
Proof.
  intros Hfa Hok Hkept Hothers Htraps Hrel Hto Hact Hr'' d ac Hfind.
  destruct (kept_dec d kept) as [(a & e & Hin) | Hnone];
    [ | left; exact (Hothers d ac Hfind Hnone)].
  right. destruct (Hkept d a e Hin) as [Hfa_d Hstart].
  rewrite Hfind in Hfa_d. injection Hfa_d as <-.
  exists good, e. split; [exact Hstart | ].
  destruct (Forall2_in_r _ _ _ Hfa _ Hin) as (b & Hb & Hrd).
  cbv beta iota in Hrd.
  pose proof (Htraps d ac (find_arm_in d arms_m ac Hfind)) as Htr0.
  destruct (Hok b Hb) as [Hst | Hun].
  - destruct (Hto b Hb Hst) as (b' & Hb' & _ & Hp).
    rewrite (Hact b' Hb') in Hp.
    exact (kept_arm_rebuilt R X S U W I handler_of uacc after good b d ac e
             action ac'' Hrd Htr0 Hrel Hst Hp Hr'').
  - exact (unreachable_arm_rebuilt R X S U W I handler_of uacc after good b d
             ac e _ Hrd Htr0 Hrel Hun).
Qed.

(* ======================================================================== *)
(* Part 5: (K)                                                              *)
(* ======================================================================== *)

Lemma arm_up_kept_case (X : expr_readings) (U : up_readings)
    (W : rewrite_readings) (uacc : Simplify.decl.Upwards_acc.t)
    (a : Simplify.decl.Simplified_expr.arms_tuple) :
  arm_up_kept_ok X U W uacc a ->
  stays_kept X W uacc (data_arm_continuation X a)
  \/ unreachable_kept X W uacc (data_arm_continuation X a).
Proof. destruct a. intros H. exact (proj1 (proj2 H)). Qed.

(* The rebuilt [Apply_cont] of an arm, with the parts that its rewrite
   keeps, has as its reading an [Apply_cont] of the model. *)
Lemma kept_parts_reads (R : readings) (X : expr_readings)
    (W : rewrite_readings) (uacc : Simplify.decl.Upwards_acc.t)
    (a : Simplify.decl.Simplified_expr.arms_tuple)
    (a2 : Simplify.decl.Apply_cont_expr.t)
    (ac' : FlambdaApplyContExpr.apply_cont) :
  apply_cont_reads R X (data_action a) ac' ->
  snd (ac_parts X (data_action a)) = None ->
  kept_parts X W uacc a (ac_parts X a2) ->
  exists ac2 : FlambdaApplyContExpr.apply_cont, apply_cont_reads R X a2 ac2.
Proof.
  destruct a as [action ann id arity env].
  unfold kept_parts, arm_args_kept, data_arm_continuation, data_arm_args,
    data_action, apply_cont_reads.
  intros Hr Htr (kargs & Hk & Hp2). rewrite Hp2. revert Hr Htr Hk.
  destruct (ac_parts X action) as [[k0 args0] t0]. cbn [fst snd].
  intros (Hk0 & Hargs & _) -> Hk.
  destruct Hk as [(_ & ->) | (m & _ & ->)].
  - exists (FlambdaApplyContExpr.Apply_cont_expr (FlambdaApplyContExpr.ac_continuation ac')
              (FlambdaApplyContExpr.ac_args ac') None).
    split; [exact Hk0 | split; [exact Hargs | exact I]].
  - exists (FlambdaApplyContExpr.Apply_cont_expr (FlambdaApplyContExpr.ac_continuation ac')
              (keep m (FlambdaApplyContExpr.ac_args ac')) None).
    split; [exact Hk0 | split; [exact (Forall2_keep _ m _ _ Hargs) | ]].
    exact I.
Qed.

Theorem rebuild_switch_kept : rebuild_switch_kept_statement.
Proof.
  intros R X S U SU W I C A Ls T TM SW SWU MU RW KP good tenv after handler_of
    names s_m arms_m data uacc after_rebuild Q Hdesc Htraps Harms Hmf Hreb
    Hrel Hnames Hafter.
  destruct Hdesc as (c_m & kept & (Hscr & _ & Hfa) & Hcan & Hkept & Hothers).
  destruct data as [arms cdbg scr sty sh te cse].
  cbn [Simplify.decl.Simplified_expr.arms
       Simplify.decl.Simplified_expr.scrutinee] in Hscr, Hfa, Harms.
  unfold merge_fails_kept in Hmf.
  cbn [Simplify.decl.Simplified_expr.arms
       Simplify.decl.Simplified_expr.scrutinee
       Simplify.decl.Simplified_expr.condition_dbg
       Simplify.decl.Simplified_expr.typing_env_before_switch] in Hmf.
  set (l := ti_bindings S _ arms) in *.
  assert (Hsl : StronglySorted
                  (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z)
                  l) by exact (ti_sorted R X S SW _ arms).
  assert (Hok : forall b, In b l ->
                  arm_up_kept_ok X U W uacc (snd b)
                  /\ snd (ac_parts X (data_action (snd b))) = None).
  { intros b Hb. split; [exact (Harms b Hb) | ].
    destruct (Forall2_in_l _ _ _ Hfa b Hb) as ([[d ac] e] & Hin & Hrd).
    cbv beta iota in Hrd.
    destruct (Hkept d ac e Hin) as [Hfind _].
    exact (proj1 (proj2 (kept_arm_reads R X S b d ac e Hrd
                           (Htraps d ac (find_arm_in d arms_m ac Hfind))))). }
  assert (Hcase : forall b, In b l ->
                    stays_kept X W uacc (data_arm_continuation X (snd b))
                    \/ unreachable_kept X W uacc
                          (data_arm_continuation X (snd b))).
  { intros b Hb. exact (arm_up_kept_case X U W uacc _ (Harms b Hb)). }
  unfold Simplify.Simplify_switch_expr.rebuild_switch.
  m_pure.
  eapply if_returns_bind; [apply returns_answer | intros mw Hmw].
  eapply if_returns_bind with (R := rebuilt_inv_k X W S uacc l).
  { apply (if_returns_as_run _ _ _
             (fun n s => ti_fold R X S SW _ _ _ _ _ n s)).
    apply fold_bindings_inv.
    - intros seen e rest st El Hinv.
      exact (rebuild_arm_step_k R X S U SU W C A T TM SW SWU RW KP uacc l Hsl
               Hok seen e rest st El Hinv).
    - cbn. split; [reflexivity | split; [ | split]].
      + intros b'. rewrite (ti_empty R X S SW). intros [].
      + intros b [].
      + intros b []. }
  intros [nlc m ms] (-> & Hfrom & Hto & Hmerge). cbv beta iota.
  m_with (ti_cardinal R X S SW _ m) as n Hn.
  cbv beta in Hn. subst n.
  eapply if_returns_bind with
    (R := fun o : option (Simplify.decl.Continuation.t
                          * list Simplify.Simplify_switch_expr
                                   .mergeable_argument) => o = None).
  { destruct ms as [ | c args | ]; cbv iota;
      [m_ret; reflexivity | | m_ret; reflexivity].
    (* Mergeable: the merge fails. *)
    destruct Hmerge as ((b0 & Hb0 & Hs0) & Hallc & sl & Hsls & Hma).
    assert (Hsl_ne : sl <> []).
    { destruct b0 as [i0 a0].
      destruct (filtered_in _ _ _ Hsls i0 a0 Hb0)
        as [[(_ & E') | (Hn & _)] | (a' & Ha' & _)];
        [discriminate E' | contradiction | ].
      intros E'. rewrite E' in Ha'. destruct Ha'. }
    assert (Hsl_c : forall b, In b sl -> data_arm_continuation X (snd b) = c).
    { intros [i1 a1] Hb1.
      destruct (filtered_from _ _ _ Hsls i1 a1 Hb1)
        as (a0 & Hin0 & [(Hst0 & E') | (_ & E')]); [ | discriminate E'].
      injection E' as <-. exact (Hallc _ Hin0 Hst0). }
    m_with (length_answers Ls args) as na Hna. cbv beta in Hna. subst na.
    repeat m_assoc.
    eapply if_returns_bind; [apply returns_answer | intros r Hr].
    eapply if_returns_bind;
      [apply (filter_map_facts Ls) | intros margs (Hle & Heq & Hfrm)].
    eapply if_returns_bind;
      [apply (list_compare_length_with R X S U SU SWU) | intros cmp Hcmp].
    unfold and_then.
    destruct (cmp =? 0)%Z eqn:Ec; [ | m_pure; m_ret; reflexivity].
    apply Z.eqb_eq in Ec. specialize (Hcmp Ec). apply Nat2Z.inj in Hcmp.
    eapply if_returns_bind;
      [apply (list_for_all R X S U SU SWU) | intros bq Hbq].
    destruct bq; [ | m_ret; reflexivity].
    exfalso. specialize (Hbq eq_refl).
    pose proof (Hmf sl args mw r Hsls Hsl_ne
                  (fun b1 b2 H1 H2 =>
                     eq_trans (Hsl_c b1 H1) (eq_sym (Hsl_c b2 H2)))
                  Hma Hmw Hr) as Hmf'.
    cbv zeta in Hmf'.
    destruct Hmf' as [(arg & Harg & Hnone) | (Hlt3 & Hne0 & Hall3)].
    - destruct (Heq Hcmp arg Harg) as (y & Hy).
      pose proof (answer_if_returns _ _ _ Hy Hnone) as E'. discriminate E'.
    - destruct margs as [ | y margs'].
      { destruct args; [exact (Hne0 eq_refl) | discriminate Hcmp]. }
      destruct (Hfrm y (or_introl eq_refl)) as (arg & Harg & Hy).
      pose proof (answer_if_returns _ _ _ Hy (Hall3 arg Harg)) as Hk.
      cbv beta iota in Hk.
      pose proof (Hbq y (or_introl eq_refl)) as Htrue.
      assert (Hlen : (length (ti_bindings S _ m) <= length sl)%nat).
      { rewrite <- (length_map (fun b => ti_value S (fst b))
                      (ti_bindings S _ m)),
                <- (length_map (fun b => ti_value S (fst b)) sl).
        apply NoDup_incl_length.
        - exact (sorted_nodup S _ (ti_sorted R X S SW _ m)).
        - intros v Hv. apply in_map_iff in Hv.
          destruct Hv as (b' & <- & Hb').
          destruct (Hfrom b' Hb') as ([i a] & Hb & Hfst & Hst & _).
          destruct (filtered_in _ _ _ Hsls i a Hb)
            as [[(_ & E') | (Hns' & _)] | (a' & Ha' & _)];
            [discriminate E' | contradiction | ].
          apply in_map_iff. exists (i, a'). split; [ | exact Ha'].
          cbn [fst] in Hfst |- *. rewrite Hfst. reflexivity. }
      destruct y; try contradiction;
        unfold Simplify.Simplify_switch_expr.enough_arms in Htrue;
        apply answer_ret in Htrue; unfold i3 in Htrue;
        symmetry in Htrue; apply Z.geb_le in Htrue; lia. }
  intros o Ho. subst o. cbv beta iota.
  destruct (Z.of_nat (length (ti_bindings S _ m)) <? 1)%Z eqn:E.
  (* No arm rebuilt: [Invalid]. *)
  - cbv iota.
    assert (Em : ti_bindings S _ m = []).
    { apply Z.ltb_lt in E.
      destruct (ti_bindings S _ m); [reflexivity | cbn in E; lia]. }
    eapply if_returns_bind with
      (R := fun p => rebuilt_reads X (fst p) FlambdaTermLanguage.Invalid
                     /\ ua_keeps X uacc (snd p)).
    { m_with (notify_removed_keeps R X S U SU SWU
                Simplify.decl.Removed_operations.branch uacc) as u Hu.
      m_with (re_create_invalid R X U TM
                Simplify.decl.Flambda.Invalid.Zero_switch_arms) as re Hre.
      m_ret. split; [exact Hre | exact Hu]. }
    intros [re u] (Hre & Hu1 & Hu2 & Hu3). cbv beta iota.
    cbn [fst snd] in Hre, Hu1, Hu2, Hu3.
    m_with (eb_bind_let_conts_nil R X S U SU SWU u re) as p Hp.
    cbv beta in Hp. subst p. cbv beta iota.
    apply (Hafter re u FlambdaTermLanguage.Invalid Hre).
    + refine (switch_rebuilt_one good tenv after s_m arms_m
                FlambdaTermLanguage.Invalid _).
      intros d ac Hfind.
      assert (Har : arms_read R X S (ti_bindings S _ m) []).
      { rewrite Em. constructor. }
      exact (arms_rebuilt_k R X S U W I handler_of good tenv after s_m arms_m
               kept uacc l (ti_bindings S _ m) [] Hfa Hsl
               (ti_sorted R X S SW _ m) Hcase Hkept Hothers Htraps Hrel Hfrom
               Hto Har d ac Hfind).
    + unfold ue_of. rewrite Hu1. reflexivity.
    + exact Hu2.
    + unfold uacc_names, names_read in *. rewrite Hu3.
      cbn [FlambdaBindersSpec.free_variables_of_expr]. rewrite app_nil_r.
      exact Hnames.
  (* Arms rebuilt: a [Switch]. *)
  - cbv zeta beta iota.
    destruct (Forall2_of_exists
                (fun b' x =>
                   ti_value S (fst b') = fst x
                   /\ apply_cont_reads R X (arm_action S (snd b')) (snd x))
                (ti_bindings S _ m)) as (arms'_m & Har).
    { intros b' Hb'. destruct (Hfrom b' Hb') as (b & Hb & _ & _ & Hp).
      destruct (Forall2_in_l _ _ _ Hfa b Hb) as ([[d ac] e] & Hin & Hrd).
      cbv beta iota in Hrd.
      destruct (Hkept d ac e Hin) as [Hfind _].
      destruct (kept_arm_reads R X S b d ac e Hrd
                  (Htraps d ac (find_arm_in _ _ _ Hfind)))
        as (_ & Htr & ac' & Hr & _).
      destruct (kept_parts_reads R X W uacc (snd b) _ ac' Hr Htr Hp)
        as (ac2 & Hr2).
      exists (ti_value S (fst b'), ac2). split; [reflexivity | exact Hr2]. }
    change (arms_read R X S (ti_bindings S _ m) arms'_m) in Har.
    m_assoc.
    eapply if_returns_bind with
      (R := fun p => exists e',
              rebuilt_post X U uacc names e' p
              /\ FlambdaModelExitsSpec.rebuilt_under good tenv after
                   (FlambdaTermLanguage.Switch s_m arms_m) e').
    { refine (rat_if_returns _ _ _
                (fun p => exists e',
                   rebuilt_post X U uacc names e' p
                   /\ FlambdaModelExitsSpec.rebuilt_under good tenv after
                        (FlambdaTermLanguage.Switch s_m arms_m) e')
                (text_eb_create_switch R X S U SU SWU uacc cdbg scr m) _).
      unfold Simplify.Expr_builder.create_switch.
      m_with (ti_cardinal R X S SW _ m) as n Hn. cbv beta in Hn. subst n.
      rewrite E. cbv zeta iota.
      m_with (ti_get_singleton R X S SW _ m) as gs Hgs.
      destruct gs as [b | ]; cbv iota.
      { destruct b as [i0 arm0]. cbv iota.
        m_with (arm_get_action R X S SW arm0) as ac Hac.
        cbv beta in Hac. subst ac.
        (* One [Apply_cont]: the steps of the goal, one by one. *)
        assert (Hact : forall b', In b' (ti_bindings S _ m) ->
                         arm_action S (snd b') = arm_action S arm0).
        { intros b' Hb'. rewrite Hgs in Hb'. destruct Hb' as [<- | []].
          reflexivity. }
        destruct (arms_read_in R X S _ arms'_m Har i0 arm0
                    ltac:(rewrite Hgs; left; reflexivity))
          as (ac'' & _ & Hr'').
        repeat m_assoc.
        m_with (ac_import_free_names R X U MU (arm_action S arm0) ac'' Hr'')
          as no Hno.
        repeat m_assoc.
        m_with (add_free_names_adds R X U T TM uacc no)
          as u1 (Hu1a & Hu1b & Hu1c).
        repeat m_assoc. m_any size. repeat m_assoc.
        m_with (notify_added_keeps R X S U SU SWU size u1)
          as u2 (Hu2a & Hu2b & Hu2c).
        repeat m_assoc. m_any c0. repeat m_assoc. m_any ue. m_any is_cold.
        m_with (re_create_apply_cont R X U TM is_cold (arm_action S arm0) ac''
                  Hr'')
          as re Hre.
        m_ret. exists (FlambdaTermLanguage.Apply_cont ac''). split.
        - unfold rebuilt_post. cbn [fst snd]. split; [exact Hre | ].
          split; [rewrite Hu2a; exact Hu1a | ].
          split; [rewrite Hu2b; exact Hu1b | ].
          unfold uacc_names, names_read in *. intros x.
          rewrite Hu2c, Hu1c, in_app_iff, (Hnames x), (Hno x).
          reflexivity.
        - refine (switch_rebuilt_one good tenv after s_m arms_m _ _).
          intros d ac Hfind.
          exact (collapse_rebuilt_k R X S U W I handler_of good tenv after s_m
                   arms_m kept uacc l _ _ ac'' Hfa Hcase Hkept Hothers
                   Htraps Hrel Hto
                   (fun b' Hb' => f_equal (ac_parts X) (Hact b' Hb')) Hr'' d ac
                   Hfind).
      }
      eapply if_returns_bind with
        (R := fun s => forall b', In b' (ti_bindings S _ m) ->
                         set_has_parts X SU s (arm_action S (snd b'))).
      { apply (if_returns_as_run _ _ _
                 (fun n s => ti_fold R X S SW _ _ _ _ _ n s)).
        apply (fold_bindings_inv _
                 (fun seen s =>
                    forall b', In b' seen ->
                      set_has_parts X SU s (arm_action S (snd b')))).
        - intros seen e rest s0 El Hinv.
          m_with (arm_get_action R X S SW (snd e)) as ac Hac.
          cbv beta in Hac. subst ac.
          m_weaken (ac_set_add R X S U SU SWU (arm_action S (snd e)) s0)
            as s1 Hs1.
          intros b' Hb'.
          destruct (in_seen_last _ _ _ Hb') as [Hb | ->];
            [exact (set_has_parts_kept X SU s0 s1 _ (proj1 Hs1) (Hinv b' Hb))
            | exact (proj2 (proj2 Hs1))].
        - intros b' []. }
      intros s Hs.
      m_with (ac_set_get_singleton R X S U SU SWU s) as o Ho.
      destruct o as [a0 | ]; cbv iota.
      { (* One [Apply_cont]: the steps of the goal, one by one. *)
        assert (Hact : forall b', In b' (ti_bindings S _ m) ->
                         ac_parts X (arm_action S (snd b')) = ac_parts X a0)
          by (intros b' Hb'; exact (set_singleton_parts X SU s a0 _ Ho
                                      (Hs b' Hb'))).
        destruct (ti_bindings S _ m) as [ | [i' arm'] bm] eqn:Em;
          [cbn in E; discriminate E | ].
        destruct (arms_read_in R X S _ arms'_m Har i' arm' (or_introl eq_refl))
          as (ac'' & _ & Hr'').
        pose proof (Hact (i', arm') (or_introl eq_refl)) as Ha'.
        cbn [snd] in Ha'. apply (apply_cont_reads_parts R X _ _ _ Ha') in Hr''.
        repeat m_assoc.
        m_with (ac_import_free_names R X U MU a0 ac'' Hr'')
          as no Hno.
        repeat m_assoc.
        m_with (add_free_names_adds R X U T TM uacc no)
          as u1 (Hu1a & Hu1b & Hu1c).
        repeat m_assoc. m_any size. repeat m_assoc.
        m_with (notify_added_keeps R X S U SU SWU size u1)
          as u2 (Hu2a & Hu2b & Hu2c).
        repeat m_assoc. m_any c0. repeat m_assoc. m_any ue. m_any is_cold.
        m_with (re_create_apply_cont R X U TM is_cold a0 ac''
                  Hr'')
          as re Hre.
        m_ret. exists (FlambdaTermLanguage.Apply_cont ac''). split.
        - unfold rebuilt_post. cbn [fst snd]. split; [exact Hre | ].
          split; [rewrite Hu2a; exact Hu1a | ].
          split; [rewrite Hu2b; exact Hu1b | ].
          unfold uacc_names, names_read in *. intros x.
          rewrite Hu2c, Hu1c, in_app_iff, (Hnames x), (Hno x).
          reflexivity.
        - refine (switch_rebuilt_one good tenv after s_m arms_m _ _).
          intros d ac Hfind.
          exact (collapse_rebuilt_k R X S U W I handler_of good tenv after s_m
                   arms_m kept uacc l _ _ ac'' Hfa Hcase Hkept Hothers
                   Htraps Hrel Hto Hact Hr'' d ac Hfind).
      }
      m_with (switch_create R X S U SU SWU cdbg scr m) as sw Hsw.
      assert (Hswr : switch_reads R X S sw c_m arms'_m).
      { unfold switch_reads. rewrite Hsw. split; [exact Hscr | exact Har]. }
      repeat m_assoc.
      m_with (switch_free_names R X S U SU SWU sw c_m arms'_m Hswr) as no Hno.
      repeat m_assoc.
      m_with (add_free_names_adds R X U T TM uacc no)
        as u1 (Hu1a & Hu1b & Hu1c).
      repeat m_assoc.
      m_any size.
      repeat m_assoc.
      m_with (notify_added_keeps R X S U SU SWU size u1)
        as u2 (Hu2a & Hu2b & Hu2c).
      repeat m_assoc.
      m_any is_cold.
      assert (Hreb2 :
                if_returns
                  (Simplify.env.Upwards_acc.are_rebuilding_terms
                     (ua_text X u2))
                  (fun art =>
                     if_returns
                       (Simplify.decl.Are_rebuilding_terms.do_rebuild_terms
                          art)
                       (fun b => b = true))).
      { unfold rebuilds_terms in Hreb.
        unfold Simplify.env.Upwards_acc.are_rebuilding_terms in Hreb |- *.
        rewrite Hu2b, Hu1b. exact Hreb. }
      m_with (rat_if_returns _ _ _ _
                (text_ua_are_rebuilding_terms R X S U SU SWU u2) Hreb2)
        as art Hart.
      cbv beta in Hart.
      m_with (re_create_switch R X S U SU SWU art is_cold sw c_m arms'_m Hart
                Hswr) as re Hre.
      m_ret. exists (FlambdaTermLanguage.Switch c_m arms'_m). split.
      - unfold rebuilt_post. cbn [fst snd]. split; [exact Hre | ].
        split; [rewrite Hu2a; exact Hu1a | ].
        split; [rewrite Hu2b; exact Hu1b | ].
        unfold uacc_names, names_read in *. intros x.
        rewrite Hu2c, Hu1c, in_app_iff, (Hnames x), (Hno x). reflexivity.
      - refine (switch_rebuilt good tenv after s_m c_m arms_m arms'_m
                  (simple_as_canonical good tenv s_m c_m Hcan) _).
        intros d ac Hfind.
        exact (arms_rebuilt_k R X S U W I handler_of good tenv after s_m
                 arms_m kept uacc l (ti_bindings S _ m) arms'_m Hfa Hsl
                 (ti_sorted R X S SW _ m) Hcase Hkept Hothers Htraps Hrel
                 Hfrom Hto Har d ac Hfind). }
    intros [re u] (e' & (Hre & Hu1 & Hu2 & Hu3) & Hrb). cbv beta iota.
    cbn [fst snd] in Hre, Hu1, Hu2, Hu3.
    unfold seq. m_assoc. m_any v. m_pure.
    m_with (eb_bind_let_conts_nil R X S U SU SWU u re) as p Hp.
    cbv beta in Hp. subst p. cbv beta iota.
    apply (Hafter re u e' Hre Hrb).
    + unfold ue_of. rewrite Hu1. reflexivity.
    + exact Hu2.
    + exact Hu3.
Qed.
