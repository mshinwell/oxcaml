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


(* The proofs of the statements of SimplifySwitchUpCorrectSpec.v. The
   lemma [rebuild_switch_kept_acc] is the landed [rebuild_switch_kept]
   (SimplifySwitchKeptProofs.v), its statement and proof copied with
   [acc_same] given to [after_rebuild]; [notify_removed_keeps_acc],
   [notify_added_keeps_acc] and [add_free_names_adds_acc] are the landed
   [notify_removed_keeps], [notify_added_keeps] and [add_free_names_adds]
   (SimplifySwitchUpProofs.v) with the two fields. As its statement,
   it assumes [re_create_apply_cont] of [up_terms] and
   [re_create_switch] of [switches_up]. This file follows no file of the
   compiler. *)

From SimplifyPortAgainstModel Require Import SimplifyExprCorrectProofs
  SimplifyApplyContCorrectProofs SimplifySwitchUpCorrectSpec.
From SimplifyPortAgainstModel Require SimplifyLetContUpClausesSpec
  SimplifyLetContAnswersAtUseProofs SimplifyLetContAnswersUnchangedProofs
  SimplifyLetContAnswersExtraProofs.
From SimplifyPortAgainstModel Require Import SimplifyExprGeneralChoiceSpec.
From SimplifyPortAgainstModel Require SimplifyExprGeneralChoiceProofs.

(* The variables matched in the goal are taken apart. *)
Ltac take_apart :=
  repeat match goal with
         | |- context [match ?x with _ => _ end] => is_var x; destruct x
         end.
(* ======================================================================== *)
(* 4. The way up: the names of (K)                                          *)
(* ======================================================================== *)

From Stdlib Require Import ZArith List Sorting Lia.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsProofs FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_switch_expr SimplifyPort.Expr_builder
  SimplifyPort.Apply_cont_rewrite.
Require SimplifyPort.env.Upwards_acc SimplifyPort.env.Upwards_env.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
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
  SimplifySwitchKeptSpec SimplifySwitchKeptProofs.
Import ListNotations.

(* ======================================================================== *)
(* 4. The way up of (K), with what is kept of the accumulator               *)
(* ======================================================================== *)

(* THE TWO FIELDS THAT THE CHOICE'S [the_acc_ok] READS are those of the
   accumulator given. *)
Definition acc_same (X : expr_readings)
    (uacc uacc' : SimplifyPort.decl.Upwards_acc.t) : Prop :=
  SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc')
  = SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc)
  /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc')
     = SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc).

(* [ua_keeps] of SimplifySwitchUpProofs.v and the two fields. *)
Definition ua_keeps_acc (X : expr_readings)
    (uacc uacc' : SimplifyPort.decl.Upwards_acc.t) : Prop :=
  SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc')
  = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
  /\ SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
     = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc)
  /\ SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc')
     = SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc)
  /\ SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc')
     = SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc)
  /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc')
     = SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc).

Lemma notify_removed_keeps_acc (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (SU : switch_up_readings) :
  switches_up R X S U SU ->
  forall op uacc,
    if_returns (SimplifyPort.decl.Upwards_acc.notify_removed op uacc)
      (ua_keeps_acc X uacc).
Proof.
  intros SWU op uacc.
  refine (rat_if_returns _ _ _
            (fun t =>
               SimplifyPort.env.Upwards_acc.uenv t
               = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
               /\ SimplifyPort.env.Upwards_acc.creation_dacc t
                  = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc)
               /\ SimplifyPort.env.Upwards_acc.name_occurrences t
                  = SimplifyPort.env.Upwards_acc.name_occurrences
                      (ua_text X uacc)
               /\ SimplifyPort.env.Upwards_acc.lifted_constants t
                  = SimplifyPort.env.Upwards_acc.lifted_constants
                      (ua_text X uacc)
               /\ SimplifyPort.env.Upwards_acc.flow_result t
                  = SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc))
            (text_ua_notify_removed R X S U SU SWU op uacc) _).
  unfold SimplifyPort.env.Upwards_acc.notify_removed.
  m_any x. m_ret. cbn. auto.
Qed.

Lemma notify_added_keeps_acc (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (SU : switch_up_readings) :
  switches_up R X S U SU ->
  forall cs uacc,
    if_returns (SimplifyPort.decl.Upwards_acc.notify_added cs uacc)
      (ua_keeps_acc X uacc).
Proof.
  intros SWU cs uacc.
  refine (rat_if_returns _ _ _
            (fun t =>
               SimplifyPort.env.Upwards_acc.uenv t
               = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
               /\ SimplifyPort.env.Upwards_acc.creation_dacc t
                  = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc)
               /\ SimplifyPort.env.Upwards_acc.name_occurrences t
                  = SimplifyPort.env.Upwards_acc.name_occurrences
                      (ua_text X uacc)
               /\ SimplifyPort.env.Upwards_acc.lifted_constants t
                  = SimplifyPort.env.Upwards_acc.lifted_constants
                      (ua_text X uacc)
               /\ SimplifyPort.env.Upwards_acc.flow_result t
                  = SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc))
            (text_ua_notify_added R X S U SU SWU cs uacc) _).
  unfold SimplifyPort.env.Upwards_acc.notify_added.
  m_any x. m_ret. cbn. auto.
Qed.

Lemma add_free_names_adds_acc (R : readings) (X : expr_readings)
    (U : up_readings) :
  up_texts X -> up_terms R X U ->
  forall uacc no,
    if_returns (SimplifyPort.decl.Upwards_acc.add_free_names uacc no)
      (fun uacc' =>
         SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
         /\ SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
            = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc)
         /\ (forall x,
               In x (names_of U (SimplifyPort.env.Upwards_acc.name_occurrences
                                   (ua_text X uacc')))
               <-> In x (names_of U (SimplifyPort.env.Upwards_acc
                                       .name_occurrences (ua_text X uacc)))
                   \/ In x (names_of U no))
         /\ SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc')
            = SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc)
         /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc')
            = SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc)).
Proof.
  intros T TM uacc no.
  refine (rat_if_returns _ _ _
            (fun t =>
               SimplifyPort.env.Upwards_acc.uenv t
               = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
               /\ SimplifyPort.env.Upwards_acc.creation_dacc t
                  = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc)
               /\ (forall x,
                     In x (names_of U
                             (SimplifyPort.env.Upwards_acc.name_occurrences t))
                     <-> In x (names_of U (SimplifyPort.env.Upwards_acc
                                             .name_occurrences
                                             (ua_text X uacc)))
                         \/ In x (names_of U no))
               /\ SimplifyPort.env.Upwards_acc.lifted_constants t
                  = SimplifyPort.env.Upwards_acc.lifted_constants
                      (ua_text X uacc)
               /\ SimplifyPort.env.Upwards_acc.flow_result t
                  = SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc))
            (text_ua_add_free_names X T uacc no) _).
  unfold SimplifyPort.env.Upwards_acc.add_free_names.
  m_with (names_union R X U TM
            (SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc))
            no) as c Hc.
  m_ret. cbn.
  split; [reflexivity | split; [reflexivity | split; [exact Hc | ]]].
  split; reflexivity.
Qed.

(* [rebuilt_post] of SimplifySwitchUpProofs.v and the two fields. *)
Definition rebuilt_post_acc (X : expr_readings) (U : up_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (names : list FlambdaModel.variable) (e' : FlambdaModel.expr)
    (p : SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t)
    : Prop :=
  rebuilt_post X U uacc names e' p /\ acc_same X uacc (snd p).

(* (K) OF SimplifySwitchKeptProofs.v, ITS STATEMENT AND PROOF COPIED,
   with [acc_same] given to [after_rebuild]: each accumulator that the
   text makes from the one given ([UA.notify_removed],
   [UA.add_free_names], [UA.notify_added]) keeps the two fields. *)
Lemma rebuild_switch_kept_acc :
  forall (R : readings) (X : expr_readings) (S : switch_readings)
    (U : up_readings) (SU : switch_up_readings) (W : rewrite_readings)
    (I : inline_readings),
    cmaps X -> apply_conts X -> lists -> up_texts X -> up_terms R X U ->
    switches R X S -> switches_up R X S U SU -> merges_up R X U ->
    rewrites R X W -> kepts W ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (handler_of :
         SimplifyPort.decl.Continuation.t -> FlambdaModel.continuation_handler)
      (names : list FlambdaModel.variable) (s_m : FlambdaModel.simple)
      (arms_m : list (Z * FlambdaModel.apply_cont))
      (data : SimplifyPort.decl.Simplified_expr.simplified_switch_)
      (uacc : SimplifyPort.decl.Upwards_acc.t)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
      (Q : SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t
           -> Prop),
      switch_data_described R X S good tenv s_m arms_m data ->
      (forall (d : Z) (ac_m : FlambdaModel.apply_cont),
         In (d, ac_m) arms_m -> FlambdaModel.ac_trap_action ac_m = None) ->
      (forall arm,
         In arm (ti_bindings S _ (SimplifyPort.decl.Simplified_expr.arms data))
         -> arm_up_kept_ok X U W uacc (snd arm)) ->
      merge_fails_kept X W S uacc data ->
      rebuilds_terms X uacc ->
      uacc_relates R X U W I handler_of uacc after ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv after
           (FlambdaModel.Switch s_m arms_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         acc_same X uacc uacc' ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (SimplifyPort.Simplify_switch_expr.rebuild_switch data uacc
           after_rebuild)
        Q.
Proof.
  intros R X S U SU W I C A Ls T TM SW SWU MU RW KP good tenv after handler_of
    names s_m arms_m data uacc after_rebuild Q Hdesc Htraps Harms Hmf Hreb
    Hrel Hnames Hafter.
  destruct Hdesc as (c_m & kept & (Hscr & _ & Hfa) & Hcan & Hkept & Hothers).
  destruct data as [arms cdbg scr sty sh te cse].
  cbn [SimplifyPort.decl.Simplified_expr.arms
       SimplifyPort.decl.Simplified_expr.scrutinee] in Hscr, Hfa, Harms.
  unfold merge_fails_kept in Hmf.
  cbn [SimplifyPort.decl.Simplified_expr.arms
       SimplifyPort.decl.Simplified_expr.scrutinee
       SimplifyPort.decl.Simplified_expr.condition_dbg
       SimplifyPort.decl.Simplified_expr.typing_env_before_switch] in Hmf.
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
  unfold SimplifyPort.Simplify_switch_expr.rebuild_switch.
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
    (R := fun o : option (SimplifyPort.decl.Continuation.t
                          * list SimplifyPort.Simplify_switch_expr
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
        unfold SimplifyPort.Simplify_switch_expr.enough_arms in Htrue;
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
      (R := fun p => rebuilt_reads X (fst p) FlambdaModel.Invalid
                     /\ ua_keeps_acc X uacc (snd p)).
    { m_with (notify_removed_keeps_acc R X S U SU SWU
                SimplifyPort.decl.Removed_operations.branch uacc) as u Hu.
      m_with (re_create_invalid R X U TM
                SimplifyPort.decl.Flambda.Invalid.Zero_switch_arms) as re Hre.
      m_ret. split; [exact Hre | exact Hu]. }
    intros [re u] (Hre & Hu1 & Hu2 & Hu3 & Hu4 & Hu5). cbv beta iota.
    cbn [fst snd] in Hre, Hu1, Hu2, Hu3, Hu4, Hu5.
    m_with (eb_bind_let_conts_nil R X S U SU SWU u re) as p Hp.
    cbv beta in Hp. subst p. cbv beta iota.
    apply (Hafter re u FlambdaModel.Invalid Hre).
    + refine (switch_rebuilt_one good tenv after s_m arms_m
                FlambdaModel.Invalid _).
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
    + split; [exact Hu4 | exact Hu5].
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
              rebuilt_post_acc X U uacc names e' p
              /\ FlambdaModelExitsSpec.rebuilt_under good tenv after
                   (FlambdaModel.Switch s_m arms_m) e').
    { refine (rat_if_returns _ _ _
                (fun p => exists e',
                   rebuilt_post_acc X U uacc names e' p
                   /\ FlambdaModelExitsSpec.rebuilt_under good tenv after
                        (FlambdaModel.Switch s_m arms_m) e')
                (text_eb_create_switch R X S U SU SWU uacc cdbg scr m) _).
      unfold SimplifyPort.Expr_builder.create_switch.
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
        m_with (add_free_names_adds_acc R X U T TM uacc no)
          as u1 (Hu1a & Hu1b & Hu1c & Hu1d & Hu1e).
        repeat m_assoc. m_any size. repeat m_assoc.
        m_with (notify_added_keeps_acc R X S U SU SWU size u1)
          as u2 (Hu2a & Hu2b & Hu2c & Hu2d & Hu2e).
        repeat m_assoc. m_any c0. repeat m_assoc. m_any ue. m_any is_cold.
        m_with (re_create_apply_cont R X U TM is_cold (arm_action S arm0) ac''
                  Hr'')
          as re Hre.
        m_ret. exists (FlambdaModel.Apply_cont ac''). split.
        - unfold rebuilt_post_acc, rebuilt_post, acc_same. cbn [fst snd].
          split;
            [ | split; [rewrite Hu2d; exact Hu1d | rewrite Hu2e; exact Hu1e]].
          split; [exact Hre | ].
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
        m_with (add_free_names_adds_acc R X U T TM uacc no)
          as u1 (Hu1a & Hu1b & Hu1c & Hu1d & Hu1e).
        repeat m_assoc. m_any size. repeat m_assoc.
        m_with (notify_added_keeps_acc R X S U SU SWU size u1)
          as u2 (Hu2a & Hu2b & Hu2c & Hu2d & Hu2e).
        repeat m_assoc. m_any c0. repeat m_assoc. m_any ue. m_any is_cold.
        m_with (re_create_apply_cont R X U TM is_cold a0 ac''
                  Hr'')
          as re Hre.
        m_ret. exists (FlambdaModel.Apply_cont ac''). split.
        - unfold rebuilt_post_acc, rebuilt_post, acc_same. cbn [fst snd].
          split;
            [ | split; [rewrite Hu2d; exact Hu1d | rewrite Hu2e; exact Hu1e]].
          split; [exact Hre | ].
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
      m_with (add_free_names_adds_acc R X U T TM uacc no)
        as u1 (Hu1a & Hu1b & Hu1c & Hu1d & Hu1e).
      repeat m_assoc.
      m_any size.
      repeat m_assoc.
      m_with (notify_added_keeps_acc R X S U SU SWU size u1)
        as u2 (Hu2a & Hu2b & Hu2c & Hu2d & Hu2e).
      repeat m_assoc.
      m_any is_cold.
      assert (Hreb2 :
                if_returns
                  (SimplifyPort.env.Upwards_acc.are_rebuilding_terms
                     (ua_text X u2))
                  (fun art =>
                     if_returns
                       (SimplifyPort.decl.Are_rebuilding_terms.do_rebuild_terms
                          art)
                       (fun b => b = true))).
      { unfold rebuilds_terms in Hreb.
        unfold SimplifyPort.env.Upwards_acc.are_rebuilding_terms in Hreb |- *.
        rewrite Hu2b, Hu1b. exact Hreb. }
      m_with (rat_if_returns _ _ _ _
                (text_ua_are_rebuilding_terms R X S U SU SWU u2) Hreb2)
        as art Hart.
      cbv beta in Hart.
      m_with (re_create_switch R X S U SU SWU art is_cold sw c_m arms'_m Hart
                Hswr) as re Hre.
      m_ret. exists (FlambdaModel.Switch c_m arms'_m). split.
      - unfold rebuilt_post_acc, rebuilt_post, acc_same. cbn [fst snd].
        split;
          [ | split; [rewrite Hu2d; exact Hu1d | rewrite Hu2e; exact Hu1e]].
        split; [exact Hre | ].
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
    intros [re u] (e' & ((Hre & Hu1 & Hu2 & Hu3) & Hu4 & Hu5) & Hrb).
    cbv beta iota.
    cbn [fst snd] in Hre, Hu1, Hu2, Hu3, Hu4, Hu5.
    unfold seq. m_assoc. m_any v. m_pure.
    m_with (eb_bind_let_conts_nil R X S U SU SWU u re) as p Hp.
    cbv beta in Hp. subst p. cbv beta iota.
    apply (Hafter re u e' Hre Hrb).
    + unfold ue_of. rewrite Hu1. reflexivity.
    + exact Hu2.
    + exact Hu3.
    + split; [exact Hu4 | exact Hu5].
Qed.

(* ======================================================================== *)
(* 5. The way up: the case                                                  *)
(* ======================================================================== *)

(* The names of the monad, of the record of states and of the choice,
   over those imported for (K). *)
Import SimplifyPort.Port_monad SimplifyPort.Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyInvalidCorrectProofs.
Import SimplifyStatesSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyReachedSpec SimplifyReachedProofs SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs SimplifyDeclCallsSpec SimplifyTextCallsSpec
  SimplifyListTactics SimplifyStatesProofs SimplifyExprCorrectProofs
  SimplifyApplyContCorrectProofs SimplifyInvalidCorrectProofs
  SimplifySwitchUpCorrectSpec.

(* What the text of [notify_removed] keeps of the accumulator, by the
   field of [switches_up]: the text answered is the text before with
   other cost metrics. *)
Lemma notify_removed_text_sw (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (SU : switch_up_readings) :
  switches_up R X S U SU ->
  forall (op : SimplifyPort.decl.Removed_operations.t)
    (uacc uacc1 : SimplifyPort.decl.Upwards_acc.t) (n : nat)
    (s s1 : ocaml_state),
    run (SimplifyPort.decl.Upwards_acc.notify_removed op uacc) n s
    = Returned uacc1 s1 ->
    exists cm,
      ua_text X uacc1
      = SimplifyPort.env.Upwards_acc.update_cost_metrics (ua_text X uacc) cm.
Proof.
  intros SWU op uacc uacc1 n s s1 Hr.
  pose proof (text_ua_notify_removed R X S U SU SWU op uacc n s) as Ht.
  rewrite run_bind, Hr in Ht. rewrite run_ret in Ht.
  unfold SimplifyPort.env.Upwards_acc.notify_removed in Ht.
  rewrite run_bind in Ht.
  destruct (run (SimplifyPort.decl.Cost_metrics.notify_removed op
                   (SimplifyPort.env.Upwards_acc.cost_metrics
                      (ua_text X uacc))) n s) as [cm s2 | |];
    try discriminate.
  rewrite run_ret in Ht. inversion Ht as [[H0 H1]]. exists cm. exact H0.
Qed.

Ltac factor_up :=
  match goal with
  | |- run (bind ?m ?f) ?n ?s = run (bind (bind ?m ?f') ?g) ?n ?s =>
      rewrite (run_bind_assoc m f' g n s); apply run_bind_ext;
      let a := fresh "a" in
      intros a ? ?; take_apart; cbn beta iota zeta; factor_up
  | |- run _ ?n ?s = run (bind (ret ?p) ?g) ?n ?s =>
      rewrite run_bind, run_ret; reflexivity
  end.

(* The text of [rebuild_switch] calls [after_rebuild] at its end. *)
Lemma rebuild_switch_factor :
  forall (data : SimplifyPort.decl.Simplified_expr.simplified_switch_)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Simplify_common.after_rebuild) (n : nat)
    (s : ocaml_state),
    run (SimplifyPort.Simplify_switch_expr.rebuild_switch data uacc k) n s
    = run (bind
             (SimplifyPort.Simplify_switch_expr.rebuild_switch data uacc
                answer_pair_up)
             (fun p => k (fst p) (snd p))) n s.
Proof.
  intros data uacc k n s.
  unfold SimplifyPort.Simplify_switch_expr.rebuild_switch, answer_pair_up.
  factor_up.
Qed.

(* At every choice of the clauses at a direct call: the proof that
   the theorem below had, with the names of the choice at [D]. *)
Theorem simplify_switch_up_correct_gen : simplify_switch_up_correct_gen_statement.
Proof.
  unfold simplify_switch_up_correct_gen_statement, correct_up_case_gen, up_case,
    up_at.
  intros D starts R X S U W I SU Gs Iu Ps PRp PRt good C A Ls T TM SW SWU MU RW
    KP HE HI
    Htext HP Hkeeps f _ w se uacc ar n s out s' Hok Hpre Hrun.
  pose proof (inv_Lr starts) as Lr.
  unfold up_pre in Hpre.
  destruct Hpre as (Hh & [_ Hsw] & Hdata & Hasks & Hacc & Hans & _ & Hnames).
  destruct Hh as [Hhse Hhu].
  change (held (record_states starts) s se) in Hhse.
  change (held (record_states starts) s uacc) in Hhu.
  unfold is_switch in Hsw. destruct Hsw as (s_m & arms_m & Hem).
  rewrite Hem in Hdata, Hasks.
  change (switch_described R X S good (uw_tenv w) s_m arms_m se) in Hdata.
  unfold the_asks_up_gen in Hasks.
  apply (gfp_unfold _ _
    (SimplifyExprGeneralChoiceProofs.asks_up_step_gen_monotone _ _ _ _ _ _ _ _ _
      _ _ _ _ _))
    in Hasks.
  unfold asks_up_step_gen, asks_up_clause_gen, asks_up_switch in Hasks.
  cbv beta iota zeta in Hasks.
  destruct Hasks
    as (data & removed & cold & Hparts & Htraps & Harms & Hmf & Hreb).
  assert (Hdesc : switch_data_described R X S good (uw_tenv w) s_m arms_m
                    data).
  { destruct Hdata
      as [(data' & c_m & kept & Hsimp & Hrd & Hcan & Hk & Ho)
         | (d & ac_m & tenv_d & _ & _ & _ & ac & args & id & Hsac & _)].
    - destruct Hsimp as (rm & ic & Hp1). rewrite Hparts in Hp1.
      injection Hp1 as E1 E2 E3. subst data'.
      exists c_m, kept. split; [exact Hrd |].
      split; [exact Hcan |]. split; [exact Hk | exact Ho].
    - destruct Hsac as (sac & rm & ic & Hp2 & _).
      rewrite Hparts in Hp2. discriminate Hp2. }
  unfold the_answers_of in Hans.
  apply SimplifyLetContAnswersExtraProofs.answers_related_extra_gives in Hans.
  apply SimplifyLetContAnswersAtUseProofs.answers_related_at_use_gives
    in Hans.
  apply SimplifyLetContAnswersUnchangedProofs.answers_related_unchanged_gives
    in Hans.
  unfold SimplifyLetContUpClausesSpec.answers_related in Hans.
  destruct Hans as (handler_of & Hrel & _).
  destruct f as [| g].
  { cbn in Hrun. discriminate. }
  cbn [SimplifyPort.Simplify_expr.rebuild_expr] in Hrun.
  rewrite (match_t_parts _ HE) in Hrun. rewrite Hparts in Hrun.
  destruct g as [| g'].
  { cbn in Hrun. discriminate. }
  cbn beta iota zeta delta [SimplifyPort.Simplify_expr.rebuild_terminator]
    in Hrun.
  rewrite <- run_bind_ret in Hrun.
  rewrite (Htext data uacc _ n s) in Hrun.
  rewrite rebuild_switch_factor, run_bind in Hrun.
  destruct (HP s se _ data removed cold Hok Hhse Hparts) as [Hhd Hhr].
  pose proof (Hkeeps data uacc n s Hok (conj Hhd Hhu)) as Kt.
  assert (Hrest :
            forall (re : SimplifyPort.decl.Rebuilt_expr.t)
              (uacc' : SimplifyPort.decl.Upwards_acc.t)
              (e' : FlambdaModel.expr),
              rebuilt_reads X re e' ->
              FlambdaModelExitsSpec.rebuilt_under good (uw_tenv w)
                (uw_after w) (FlambdaModel.Switch s_m arms_m) e' ->
              ue_of X uacc' = ue_of X uacc ->
              SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
              = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc)
              ->
              uacc_names X U uacc'
                (uw_names w ++ FlambdaBindersSpec.free_variables_of_expr e')
              ->
              acc_same X uacc uacc' ->
              if_returns (answer_pair_up re uacc')
                (fun p =>
                   exists e'' : FlambdaModel.expr,
                     rebuilt_reads X (fst p) e''
                     /\ FlambdaModelExitsSpec.rebuilt_under good (uw_tenv w)
                          (uw_after w) (FlambdaModel.Switch s_m arms_m) e''
                     /\ ue_of X (snd p) = ue_of X uacc
                     /\ SimplifyPort.env.Upwards_acc.creation_dacc
                          (ua_text X (snd p))
                        = SimplifyPort.env.Upwards_acc.creation_dacc
                            (ua_text X uacc)
                     /\ uacc_names X U (snd p)
                          (uw_names w
                           ++ FlambdaBindersSpec.free_variables_of_expr e'')
                     /\ acc_same X uacc (snd p))).
  { intros re uacc' e' H1 H2 H3 H4 H5 H6 n0 s0.
    unfold answer_pair_up, wp, ends. rewrite run_ret.
    exists e'. cbn [fst snd]. auto 7. }
  pose proof
    (rebuild_switch_kept_acc R X S U SU W I C A Ls T TM SW SWU MU RW KP good
       (uw_tenv w) (uw_after w) handler_of (uw_names w) s_m arms_m data uacc
       answer_pair_up _ Hdesc Htraps Harms Hmf Hreb Hrel Hnames Hrest n s)
    as Hc.
  unfold wp, ends in Hc, Kt.
  destruct (run (SimplifyPort.Simplify_switch_expr.rebuild_switch data uacc
                   answer_pair_up) n s)
    as [[re u] sA | eA sA |] eqn:Et; try discriminate.
  destruct Kt as (HokA & [HreA HuA] & GA & StA).
  change (held (record_states starts) sA re) in HreA.
  change (held (record_states starts) sA u) in HuA.
  destruct Hc as (e' & Hre' & Hrb & Hue & Hcr & Hnm & Hsame).
  cbn [fst snd] in *.
  cbv beta in Hrun. rewrite run_bind in Hrun.
  assert (HhA : held (record_states starts) sA (removed, u))
    by (split; [exact (held_later _ s sA _ Hhr GA) | exact HuA]).
  pose proof (inv_keeps_notify_removed starts removed u n sA HokA HhA) as Kn.
  unfold wp, ends in Kn.
  destruct (run (SimplifyPort.decl.Upwards_acc.notify_removed removed u)
              n sA) as [uacc1 sB | |] eqn:En; try discriminate.
  destruct Kn as (HokB & Hu1 & GB & StB).
  rewrite run_bind in Hrun.
  assert (Hc : exists (re' : SimplifyPort.decl.Rebuilt_expr.t)
                 (sC : ocaml_state),
             ok (record_states starts) sC
             /\ SimplifyStatesSpec.stays (record_states starts) sB sC
             /\ grows (record_states starts) sB sC
             /\ held (record_states starts) sC re'
             /\ (rebuilt_reads X re e' -> rebuilt_reads X re' e')
             /\ run (ar re' uacc1) n sC = Returned out s').
  { destruct cold.
    - pose proof (inv_keeps_mark_as_cold starts re n sB HokB
                    (held_later _ sA sB _ HreA GB)) as Km.
      pose proof (fun H =>
                    SimplifyExprInlineContractsSpec.re_mark_as_cold _ _ _ _
                      HI re e' H n sB) as Hmc.
      unfold wp, ends in Km, Hmc.
      destruct (run (SimplifyPort.decl.Rebuilt_expr.mark_as_cold re) n sB)
        as [re' sC | |] eqn:Em; try discriminate.
      destruct Km as (HokC & HreC & GC & StC).
      exists re', sC. split; [exact HokC |]. split; [exact StC |].
      split; [exact GC |]. split; [exact HreC |].
      split; [exact Hmc | exact Hrun].
    - rewrite run_ret in Hrun.
      exists re, sB. split; [exact HokB |].
      split; [exact (stays_refl _ Lr sB) |].
      split; [exact (grows_refl _ sB) |].
      split; [exact (held_later _ sA sB _ HreA GB) |].
      split; [exact (fun H => H) | exact Hrun]. }
  destruct Hc as (re' & sC & HokC & StC & GC & HreC & Hreads & HrunC).
  assert (St0C : SimplifyStatesSpec.stays (record_states starts) s sC)
    by exact (stays_trans _ Lr s sB sC
                (stays_trans _ Lr s sA sB StA StB) StC).
  destruct (notify_removed_text_sw R X S U SU SWU removed u uacc1 n sA sB En)
    as [cm Hcm].
  exists sC, re', uacc1.
  split; [exact HokC |]. split; [exact St0C |].
  split; [| exact HrunC].
  unfold up_post.
  split; [split; [exact HreC | exact (held_later _ sB sC _ Hu1 GC)] |].
  split.
  { rewrite <- Hue. unfold ue_of. rewrite Hcm. reflexivity. }
  split.
  { rewrite <- Hcr. rewrite Hcm. reflexivity. }
  split.
  { rewrite Hcm. exact (proj2 Hsame). }
  exists e'. rewrite Hem.
  split; [exact (Hreads Hre') |].
  split; [exact Hrb |].
  split.
  { unfold the_acc_ok in Hacc |- *. destruct Hsame as [Hl Hf].
    rewrite <- Hl, <- Hf in Hacc. rewrite Hcm. exact Hacc. }
  unfold uacc_names in *. rewrite Hcm. exact Hnm.
Qed.

(* At [D_none], the theorem above. *)
Theorem simplify_switch_up_correct : simplify_switch_up_correct_statement.
Proof. exact (simplify_switch_up_correct_gen D_none). Qed.
