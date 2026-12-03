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


(* The proofs of the statements of SimplifySwitchCorrectSpec.v. The
   lemmas [switch_inv_wide], [simplify_arm_step_wide] and
   [simplify_switch_down_within_wide] are [switch_inv_w],
   [simplify_arm_step_w] and the proof of [simplify_switch_down_within]
   (SimplifySwitchWithinProofs.v), their statements and proofs copied
   with the old uses read by [uses_read_wide] ([uses_read_same_wide] is
   [uses_read_same] of SimplifySwitchProofs.v so read); they apply the
   wide copies of SimplifyApplyContCorrectProofs.v. The other lemmas of
   the walk are the landed ones, by name. This file follows no file of
   the compiler. *)

From Stdlib Require Import ZArith List Sorting Lia.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaBindingTime.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_switch_expr SimplifyPort.Simplify_expr.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env.
From SimplifyPort.decl Require Are_lifting_conts Continuation_use_kind
  Flambda_arity Flow.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyReadingsSpec
  SimplifyExprReadingsSpec SimplifyExprContractsSpec SimplifyApplyContSpec
  SimplifyApplyContProofs SimplifySwitchReadingsSpec
  SimplifySwitchContractsSpec.
Import ListNotations.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaMeetSpec
  FlambdaSimplifySwitchProofs FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelSwitchArmSpec FlambdaModelSwitchArmProofs
  SimplifyTypingEnvContractsSpec SimplifySwitchSpec.
From SimplifyPortAgainstModel Require Import SimplifyApplyContProofs
  FlambdaModelExitsProofs.
From SimplifyPortAgainstModel Require Import SimplifySimpleProofs
  SimplifySwitchProofs SimplifyApplyContWithinProofs SimplifySwitchWithinSpec
  SimplifySwitchWithinProofs.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyReachedSpec
  SimplifyReachedProofs SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyDeclCallsSpec SimplifyTextCallsSpec SimplifyListTactics
  SimplifyStatesProofs SimplifyExprCorrectProofs
  SimplifyApplyContCorrectProofs SimplifySwitchCorrectSpec.
From SimplifyPortAgainstModel Require SimplifyApplyClausesSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprGeneralChoiceSpec.
From SimplifyPortAgainstModel Require SimplifyExprGeneralChoiceProofs.

Local Abbreviation URW := SimplifyApplyClausesSpec.uses_read_wide.

(* ======================================================================== *)
(* 1. The walk of the way down, with the old uses read widely               *)
(* ======================================================================== *)

Lemma uses_read_same_wide (R : readings) (X : expr_readings)
    (dacc dacc' : DA.t) (k : SimplifyPort.decl.Continuation.t)
    (uses : list (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple)) :
  cue_of X dacc' = cue_of X dacc ->
  URW R X dacc k uses -> URW R X dacc' k uses.
Proof.
  intros E. unfold URW, SimplifyApplyClausesSpec.uses_read_wide. rewrite E.
  exact (fun H => H).
Qed.

Definition switch_inv_wide (R : readings) (X : expr_readings)
    (S : switch_readings) (good : good_type) (tenv : Typing_env.t)
    (s_m : simple) (arms_m : list (Z * apply_cont))
    (old : SimplifyPort.decl.Continuation.t ->
           list (Typing_env.t * list simple))
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (dacc0 : DA.t)
    (seen : list (SimplifyPort.decl.Target_ocaml_int.t
                  * (SimplifyPort.decl.Switch_arm.t * T.Typing_env.t)))
    (p : SimplifyPort.decl.Target_ocaml_int.Map.t
           SimplifyPort.decl.Simplified_expr.arms_tuple * DA.t) : Prop :=
  exists (kept : list (Z * apply_cont * Typing_env.t))
    (newf : SimplifyPort.decl.Continuation.t ->
            list (Typing_env.t * list simple)),
    Forall2
      (fun b kb => data_arm_reads R X S b (fst (fst kb)) (snd (fst kb))
                     (snd kb))
      (ti_bindings S _ (fst p)) kept
    /\ Forall2 (arm_kept_data_w S good tenv s_m arms_m) seen kept
    /\ map fst (ti_bindings S _ (fst p)) = map fst seen
    /\ arities X (snd p) = arities X dacc0
    /\ (exists (cue : SimplifyPort.decl.Continuation_uses_env.t)
         (fa : SimplifyPort.decl.Flow.Acc.t),
         da_text X (snd p)
         = SimplifyPort.env.Downwards_acc.update_flow_acc
             (SimplifyPort.env.Downwards_acc.update_continuation_uses_env
                (da_text X dacc0) cue)
             fa)
    /\ forall k : SimplifyPort.decl.Continuation.t,
         URW R X (snd p) k (newf k ++ old k)
         /\ (forall kb, In kb kept ->
              forall outers : list (Typing_env.t * env),
                outers_known (snd kb) outers ->
                exits_shown (within_all good outers) (snd kb)
                  (Apply_cont (snd (fst kb))) (cont_of X k) (metadata_of k)
                  (newf k))
         /\ SimplifyExprFormsSpec.uses_know tenv (newf k).

Lemma simplify_arm_step_wide (R : readings) (X : expr_readings)
    (S : switch_readings) (good : good_type) (tenv : Typing_env.t)
    (s_m : simple) (arms_m : list (Z * apply_cont))
    (old : SimplifyPort.decl.Continuation.t ->
           list (Typing_env.t * list simple))
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (dacc0 : DA.t)
    (l : list (SimplifyPort.decl.Target_ocaml_int.t
               * SimplifyPort.decl.Switch_arm.t))
    (l' : list (SimplifyPort.decl.Target_ocaml_int.t
                * (SimplifyPort.decl.Switch_arm.t * T.Typing_env.t))) :
  forall name_of : SimplifyPort.decl.Name.t -> option name,
  texts X -> cmaps X -> apply_conts X -> accumulator R -> simples R ->
  library -> switches R X S -> environments R name_of (subkind_of X) ->
  good_meet_valued good -> good_kept_by_meets good ->
  arms_read R X S l arms_m ->
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l ->
  filtered_as (arm_kept_w R X S good tenv s_m dacc0 metadata_of) l l' ->
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l' ->
  (forall (d : Z) (ac_m : apply_cont),
     In (d, ac_m) arms_m ->
     Forall
       (fun arg_m =>
          Typing_env.mem_simple (Some Name_mode.normal) tenv arg_m = true)
       (ac_args ac_m)) ->
  (forall arm,
     In arm l ->
     arity_recorded_as X dacc0 (arm_continuation X S (snd arm))
       (metadata_of (arm_continuation X S (snd arm)))) ->
  forall seen e rest p,
    l' = seen ++ e :: rest ->
    switch_inv_wide R X S good tenv s_m arms_m old metadata_of dacc0 seen p ->
    if_returns
      (SimplifyPort.Simplify_switch_expr.simplify_arm (fst e) (snd e) p)
      (switch_inv_wide R X S good tenv s_m arms_m old metadata_of dacc0
         (seen ++ [e])).
Proof.
  intros name_of T C A AC SM L W E Hval Hkept Harms Hsorted Hf Hsorted'
    Hargs Harity seen e rest p Heq
    (kept & newf & Hdata & Hkd & Hkeys & Har & (cue0 & fa0 & Hdt) & Huses).
  destruct e as [i [arm env]]. destruct p as [arms_c dacc_c].
  cbn [fst snd] in *.
  assert (Hin' : In (i, (arm, env)) l')
    by (rewrite Heq; apply in_or_app; right; left; reflexivity).
  destruct (filtered_from _ l l' Hf i (arm, env) Hin')
    as (a & Hin & Ea & tenv_d & Henv & Hstarts & Hmemd & Hfits_d & Hkept_d
        & Hw & Hak & Hfmk).
  cbn [fst snd] in Ea, Henv, Hw, Hak, Hfmk. subst a.
  destruct (arms_read_in R X S l arms_m Harms i arm Hin)
    as (ac_m & Hin_m & Hac).
  pose proof (Hak tenv_d ac_m Henv Hac) as Hks.
  pose proof (find_arm_of_in R X S l arms_m Hsorted Harms _ _ Hin_m)
    as Hfind.
  destruct (Harity (i, arm) Hin) as (kinds & Hkinds & Hmk & Hms).
  unfold arm_continuation in Hkinds, Hmk, Hms, Hks.
  cbn [snd] in Hkinds, Hmk, Hms.
  assert (Hmem_d :
            Forall
              (fun arg_m =>
                 Typing_env.mem_simple (Some Name_mode.normal) tenv_d arg_m
                 = true)
              (ac_args ac_m)).
  { eapply Forall_impl; [ | exact (Hargs _ _ Hin_m)].
    intros x Hx. rewrite Hmemd. exact Hx. }
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X (arm_action S arm)) as [[cont args0] trap]
    eqn:Hparts.
  destruct Hac as (Hk & Hargs0 & Htrap).
  cbn [fst snd] in Hkinds, Hmk, Hms, Hks, Hfmk.
  assert (Hkinds_c : arity_recorded X dacc_c cont kinds)
    by exact (arity_recorded_same X dacc0 dacc_c cont kinds Har Hkinds).
  pose proof Hkinds_c as (arity0 & Hfind0 & _).
  unfold SimplifyPort.Simplify_switch_expr.simplify_arm.
  m_pure. m_pure.
  m_with (arm_get_action R X S W arm) as ac Hac0. cbv beta in Hac0.
  subst ac.
  m_any annotations.
  eapply if_returns_bind.
  { eapply if_returns_bind;
      [exact (rat_ret _ _ _ (text_da_denv X T dacc_c)) | ].
    intros d0 Hd0. cbv beta in Hd0. subst d0.
    exact (if_returns_conj _ _ _ (de_with_typing_env_text X T _ env)
             (de_with_typing_env_record X T _ env)). }
  intros denv1 (Hdenv1 & Hdt1).
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (ac_get_args X A (arm_action S arm))) | ].
  intros a0 Ha0. cbv beta in Ha0. rewrite Hparts in Ha0. cbn in Ha0.
  subst a0.
  m_any use_kind.
  eapply if_returns_bind.
  { eapply if_returns_bind;
      [exact (if_returns_conj _ _ _ (da_with_denv_text R X S W dacc_c denv1)
                (da_with_denv_record R X S W dacc_c denv1)) | ].
    intros dacc_u ((Hcu & Hdu) & Hdut).
    assert (Haccu : accumulator_reads R dacc_u tenv_d).
    { apply (accumulator_reads_of_text R X T). rewrite Hdu, Hdenv1.
      exact Henv. }
    unfold da_denv in Hdu.
    assert (Haru :
              SimplifyPort.env.Continuation_uses_env.continuation_arities
                (cue_of X dacc_u)
              = SimplifyPort.env.Continuation_uses_env.continuation_arities
                  (cue_of X dacc0))
      by (rewrite Hcu; exact Har).
    assert (Hra : run_accumulator X dacc0 dacc_u env).
    { exists denv1, cue0, fa0.
      split; [rewrite Hdt1, Hdt; reflexivity | ].
      split; [ | rewrite Hdut, Hdt; reflexivity].
      unfold arities in Har. rewrite <- Har. unfold cue_of. rewrite Hdt.
      reflexivity. }
    pose proof (Hfmk dacc_u Hra arity0
                  ltac:(rewrite Hcu, Hparts; exact Hfind0))
      as Hsub.
    rewrite Hdu, Hdenv1, Hparts in Hsub. cbn [fst snd] in Hsub.
    exact (if_returns_conj _ _ _
             (simplify_simples_read R X T AC SM dacc_u tenv_d args0 _ _ Haccu
                Hargs0 Hmem_d Hks)
             Hsub). }
  intros [args tys] ((args_m' & Hargs' & Hcan & Htys & Hfk & Hmemc) & Hsub).
  cbn in Hargs', Htys, Hfk, Hsub. cbv beta iota.
  apply (if_returns_bind _ _
           (fun d => denv_typing_env X d = denv_typing_env X denv1)).
  { m_any cold. destruct cold;
      [exact (de_mark_as_cold_text R X S W denv1) | m_ret; reflexivity]. }
  intros denv2 Hdenv2.
  assert (Hte2 : env_reads R (denv_typing_env X denv2) tenv_d)
    by (rewrite Hdenv2, Hdenv1; exact Henv).
  assert (Hw2 :
            if_returns (T.Typing_env.machine_width (denv_typing_env X denv2))
              (fun w =>
                 w = SimplifyPort.decl.Target_system.Machine_width
                       .mk_Sixty_four))
    by (rewrite Hdenv2, Hdenv1; exact Hw).
  rewrite Hmk in Hfk.
  assert (Hmk2 :
            forall arity : SimplifyPort.decl.Flambda_arity.t_Unarized,
              cmap_find X _
                (SimplifyPort.env.Continuation_uses_env.continuation_arities
                   (cue_of X dacc_c)) cont
              = Some arity ->
              if_returns
                (SimplifyPort.decl.Flambda_arity.unarized_components arity)
                (fun kss =>
                   subkind_meets_keep R (denv_typing_env X denv2) tys kss)).
  { intros arity Hfa. rewrite Hfind0 in Hfa. injection Hfa as <-.
    rewrite Hdenv2, Hdenv1. exact Hsub. }
  eapply if_returns_bind.
  { eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_get_continuation X A (arm_action S arm))) | ].
    intros k0 Hk0. cbv beta in Hk0. rewrite Hparts in Hk0. cbn in Hk0.
    subst k0.
    exact (if_returns_conj _ _ _
             (da_record_continuation_use R X name_of good T C L E Hval Hkept
                dacc_c cont use_kind denv2 tys tenv_d args_m' kinds Hte2 Hw2
                Hfits_d Htys Hfk Hmemc Hkinds_c Hmk2)
             (if_returns_conj _ _ _
                (da_record_arities X T dacc_c cont use_kind denv2 tys)
                (da_record_record X T dacc_c cont use_kind denv2 tys))). }
  intros [dacc1 id]
    ((Helse & cu' & u & tenv_u & Hhere & Huses1 & Hu & Hchain) & Har1
     & (cue1 & Hd1)).
  cbn [fst snd] in *. cbv beta iota.
  m_any arity.
  m_with (ac_update_args R X S W (arm_action S arm) args) as ac1 Hac1.
  cbv beta in Hac1. rewrite Hparts in Hac1. cbn in Hac1.
  m_any dbg. m_any dbg2.
  m_with (ac_with_debuginfo X A ac1 dbg2) as ac2 Hac2. cbv beta in Hac2.
  eapply if_returns_bind.
  { m_any c. m_any f.
    exact (if_returns_conj _ _ _ (da_map_flow_acc_cue X T dacc1 f)
             (da_map_flow_acc_record X T dacc1 f)). }
  intros dacc2 (Hcue2 & (fa2 & Hd2)).
  assert (Hlast :
            forall b,
              In b (ti_bindings S _ arms_c) ->
              (ti_value S (fst b) < ti_value S i)%Z).
  { intros b Hb.
    assert (Hfb : In (fst b) (map fst seen))
      by (rewrite <- Hkeys; apply in_map; exact Hb).
    apply in_map_iff in Hfb as (x & Ex & Hx).
    rewrite Heq in Hsorted'.
    pose proof (sorted_before _ seen (i, (arm, env)) rest Hsorted' x Hx)
      as Hlt.
    cbn [fst] in Hlt. rewrite <- Ex. exact Hlt. }
  m_with (ti_add_last R X S W _ i
            (SimplifyPort.decl.Simplified_expr.Arms_tuple ac2 annotations id
               arity env)
            arms_c Hlast)
    as arms2 Harms2.
  cbv beta in Harms2. m_ret.
  assert (Hcuses2 : cuses X dacc2 = cuses X dacc1)
    by (unfold cuses; rewrite Hcue2; reflexivity).
  assert (Helse2 : forall k', k' <> cont ->
            cmap_find X _ (cuses X dacc2) k'
            = cmap_find X _ (cuses X dacc_c) k')
    by (intros k' Hk'; rewrite Hcuses2; exact (Helse k' Hk')).
  assert (Hhere2 : cmap_find X _ (cuses X dacc2) cont = Some cu')
    by (rewrite Hcuses2; exact Hhere).
  pose (newf' := fun k =>
                   if cont_eq_dec X C k cont
                   then (tenv_u, args_m') :: newf k
                   else newf k).
  exists (kept ++ [(ti_value S i, ac_m, tenv_d)]), newf'.
  cbn [fst snd].
  split.
  { rewrite Harms2. apply Forall2_app; [exact Hdata | ].
    constructor; [ | constructor].
    unfold data_arm_reads. cbn [fst snd].
    split; [reflexivity | split; [exact Henv | ]].
    exists (Apply_cont_expr (ac_continuation ac_m) args_m'
              (ac_trap_action ac_m)).
    split; [ | split; [reflexivity | split; [reflexivity | exact Hcan]]].
    unfold apply_cont_reads. rewrite Hac2, Hac1. cbn.
    split; [exact Hk | split; [exact Hargs' | exact Htrap]]. }
  split.
  { apply Forall2_app; [exact Hkd | ]. constructor; [ | constructor].
    unfold arm_kept_data_w. cbn [fst snd].
    split; [reflexivity | split; [exact Hfind | ]].
    split; [exact Hstarts | exact Hkept_d]. }
  split.
  { rewrite Harms2, !map_app, Hkeys. reflexivity. }
  split.
  { unfold arities. rewrite Hcue2. exact (eq_trans Har1 Har). }
  split.
  { exists cue1, fa2. rewrite Hd2, Hd1, Hdt. reflexivity. }
  intros k.
  destruct (uses_after_wide R X C dacc_c dacc2 cont cu' u (tenv_u, args_m')
              (fun k => newf k ++ old k) Helse2 Hhere2 Huses1 Hu
              (fun k => proj1 (Huses k)) k)
    as (new' & Hnew' & Hne & Heq').
  unfold newf'. destruct (cont_eq_dec X C k cont) as [-> | Hkne].
  - rewrite (Heq' eq_refl) in Hnew'. split; [exact Hnew' | split].
    + intros kb Hkb outers Hknown.
      apply in_app_or in Hkb as [Hkb | [Ekb | []]].
      * apply (exits_shown_included (within_all good outers) _ _ _ _
                 (newf cont)); [intros use Hu0; right; exact Hu0 | ].
        exact (proj1 (proj2 (Huses cont)) kb Hkb outers Hknown).
      * subst kb. cbn [fst snd] in Hknown |- *.
        apply (exits_shown_included (within_all good outers) _ _ _ _
                 [(tenv_u, args_m')]);
          [intros use [<- | []]; left; reflexivity | ].
        rewrite Hk.
        exact (apply_cont_recorded_use_shown (within_all good outers) tenv_d
                 tenv_u ac_m args_m' kinds _ Hcan
                 (met_chain_within_all good tenv_d tenv_u outers _ _ Hknown
                    Hchain)
                 Hmk Hms).
    + unfold SimplifyExprFormsSpec.uses_know.
      constructor; [ | exact (proj2 (proj2 (Huses cont)))].
      cbn [fst]. split.
      * exact (typing_env_kept_trans _ _ _ Hkept_d (proj1 (proj1 Hchain))).
      * intros s Hs. rewrite (proj2 (proj1 Hchain) s), Hmemd. exact Hs.
  - rewrite (Hne Hkne) in Hnew'. split; [exact Hnew' | split].
    + intros kb Hkb outers Hknown.
      apply in_app_or in Hkb as [Hkb | [Ekb | []]].
      * exact (proj1 (proj2 (Huses k)) kb Hkb outers Hknown).
      * subst kb. cbn [fst snd].
        apply (exits_shown_included (within_all good outers) _ _ _ _ []);
          [intros use [] | ].
        apply apply_cont_exits_shown_other. rewrite <- Hk.
        intros E'. apply Hkne. exact (cont_of_injective X C _ _ E').
    + exact (proj2 (proj2 (Huses k))).
Qed.

Lemma simplify_switch_down_within_wide :
  forall (R : readings) (X : expr_readings) (S : switch_readings),
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    simples R -> library -> switches R X S ->
    forall name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name,
      environments R name_of (subkind_of X) ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop),
      good_meet_valued good -> good_kept_by_meets good ->
      forall (Q : SimplifyPort.decl.Simplified_expr.t * DA.t -> Prop)
        (dacc : DA.t) (sw : SimplifyPort.decl.Flambda.Switch.t)
        (s_m : FlambdaModel.simple)
        (arms_m : list (Z * FlambdaModel.apply_cont))
        (tenv : FlambdaTypingEnv.Typing_env.t)
        (old : SimplifyPort.decl.Continuation.t ->
               list (FlambdaTypingEnv.Typing_env.t
                     * list FlambdaModel.simple))
        (metadata_of :
           SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
        (down_to_up :
           SimplifyPort.decl.Simplify_common.down_to_up
             SimplifyPort.decl.Simplified_expr.t)
        (kept : DA.t -> DA.t -> Prop),
        (forall d : DA.t, kept d d) ->
        (forall d1 d2 d3 : DA.t, kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
        (forall (d : DA.t) (cont : SimplifyPort.decl.Continuation.t)
           (kind : SimplifyPort.decl.Continuation_use_kind.t)
           (denv : SimplifyPort.decl.Downwards_env.t)
           (tys : list SimplifyPort.decl.Flambda2_types.t),
           if_returns
             (SimplifyPort.decl.Downwards_acc.record_continuation_use d cont
                kind denv tys)
             (fun r => kept d (fst r))) ->
        (forall (d : DA.t)
           (f : SimplifyPort.decl.Flow.Acc.t ->
                M SimplifyPort.decl.Flow.Acc.t),
           if_returns (SimplifyPort.decl.Downwards_acc.map_flow_acc d f)
             (fun d' => kept d d')) ->
        arm_env_kept R X S dacc sw kept ->
        specialized_kept R X S dacc sw kept ->
        accumulator_reads R dacc tenv ->
        FlambdaMeetSpec.typing_env_fits tenv ->
        no_extensions tenv ->
        switch_reads R X S sw s_m arms_m ->
        FlambdaTypingEnv.Typing_env.mem_simple
          (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
        = true ->
        FlambdaTypingEnvKindedSpec.simple_of_kind tenv s_m
          (FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate)
        ->
        (forall (d : Z) (ac_m : FlambdaModel.apply_cont),
           In (d, ac_m) arms_m ->
           Forall
             (fun arg_m =>
                FlambdaTypingEnv.Typing_env.mem_simple
                  (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                = true)
             (FlambdaModel.ac_args ac_m)) ->
        (forall k, URW R X dacc k (old k)) ->
        (forall arm,
           In arm (ti_bindings S _ (snd (switch_parts S sw))) ->
           arity_recorded_as X dacc (arm_continuation X S (snd arm))
             (metadata_of (arm_continuation X S (snd arm)))) ->
        arms_run_ok R X S dacc sw metadata_of ->
        (forall (dacc' : DA.t) (se : SimplifyPort.decl.Simplified_expr.t),
           (forall k : SimplifyPort.decl.Continuation.t,
              exists new,
                URW R X dacc' k (new ++ old k)
                /\ FlambdaModelExitsSpec.exits_shown_all good tenv
                     (FlambdaModel.Switch s_m arms_m) (cont_of X k)
                     (metadata_of k) new
                /\ SimplifyExprFormsSpec.uses_know tenv new) ->
           kept dacc dacc' ->
           switch_described R X S good tenv s_m arms_m se ->
           if_returns (down_to_up dacc' se) Q) ->
        if_returns
          (SimplifyPort.Simplify_switch_expr.simplify_switch dacc sw
             down_to_up)
          Q.
Proof.
  intros R X S T C A SI AC SM L W name_of E good Hval Hkept Q dacc sw s_m
    arms_m tenv old metadata_of down_to_up kp Hrefl Htrans Hrec Hmap Hwd Hspec
    Hacc Hfits Hnoext Hsw Hmem Hkind Hargs Hold Harity Hrun Hdown.
  unfold switch_reads in Hsw.
  destruct (switch_parts S sw) as [scr arms_map] eqn:Hparts.
  destruct Hsw as (Hscr & Harms).
  cbn [snd] in Harity.
  pose proof (ti_sorted R X S W _ arms_map) as Hsorted.
  unfold SimplifyPort.Simplify_switch_expr.simplify_switch.
  m_with (sw_get_scrutinee R X S W sw) as scr0 Hscr0. cbv beta in Hscr0.
  rewrite Hparts in Hscr0. cbn in Hscr0. subst scr0.
  unfold arms_run_ok in Hrun. rewrite Hparts in Hrun. cbn [fst snd] in Hrun.
  unfold specialized_kept in Hspec. rewrite Hparts in Hspec.
  cbn [fst snd] in Hspec.
  unfold arm_env_kept in Hwd. rewrite Hparts in Hwd. cbn [fst snd] in Hwd.
  eapply if_returns_bind.
  { exact (if_returns_conj _ _ _
             (if_returns_conj _ _ _
                (rat_if_returns _ _ _ _
                   (text_simplify_simple R X S W dacc scr
                      SimplifyPort.decl.Name_mode.normal)
                   (simplify_simple_correct R AC SM dacc scr
                      SimplifyPort.decl.Name_mode.normal tenv s_m Hacc Hscr
                      (mem_normal_mem_none tenv s_m Hmem)))
                Hrun)
             (if_returns_conj _ _ _ Hspec Hwd)). }
  intros [sty scr']
    (((ty_m & c_m & Hsty & Hscr' & Htsit & Hnorm) & Hrun1) & Hspec1 & Hwd1).
  cbn [fst snd] in *.
  destruct (Hnorm eq_refl Hmem) as (_ & Hcan).
  rewrite (normal_is_normal R SM) in Htsit. cbn [name_mode_of] in Htsit.
  cbv beta iota zeta.
  m_with (if_returns_conj _ _ _
            (if_returns_conj _ _ _
               (typing_env_of_accumulator R AC dacc tenv Hacc) Hrun1)
            Hwd1)
    as te ((Hte & Hrun2) & Hwd2).
  repeat m_assoc.
  m_with (sw_get_arms R X S W sw) as am Ham. cbv beta in Ham.
  rewrite Hparts in Ham. cbn in Ham. subst am.
  eapply if_returns_bind.
  { apply (ti_filter_map R X S W _ _ _ arms_map
             (fun i a o =>
                arm_kept_w R X S good tenv s_m dacc metadata_of i a o
                /\ match o with
                   | Some p => env_given_kept dacc (snd p) kp
                   | None => True
                   end)).
    intros i a Hin.
    m_with (if_returns_conj _ _ _
              (if_returns_conj _ _ _ (type_this_naked_immediate R X S W i)
                 (Hrun2 (i, a) Hin))
              (Hwd2 (i, a) Hin))
      as shape ((Hshape & Hrun3) & Hwd3).
    eapply if_returns_bind;
      [exact (if_returns_conj _ _ _
                (if_returns_conj _ _ _
                   (arm_meet_w R name_of (subkind_of X) good E Hval Hkept te
                      sty shape tenv s_m c_m ty_m (ti_value S i) Hte Hfits
                      Hnoext Hmem Hkind Htsit Hsty Hshape)
                   Hrun3)
                Hwd3) | ].
    intros r ((Hr & Hr3) & Hr4). destruct r as [[mty env] | ]; m_ret; cbn.
    - split; [ | exact Hr4].
      split; [reflexivity | ].
      destruct Hr as (tenv_d & Henv & Hst & Hmd & Hfd & Hkd).
      exists tenv_d. cbn [snd] in Hr3.
      split; [exact Henv | split; [exact Hst | split; [exact Hmd | ]]].
      split; [exact Hfd | split; [exact Hkd | exact Hr3]].
    - split; [exact Hr | exact I]. }
  intros arms' Hfilt'. cbv beta in Hfilt'.
  pose proof (filtered_weaken _ _ _ _
                (fun i a o (H : _ /\ _) => proj1 H) Hfilt') as Hfilt.
  m_with (ti_get_singleton R X S W _ arms') as g Hg.
  destruct g as [[i [arm env]] | ]; cbv beta iota in Hg.
  - (* ONE ARM LEFT: the [Apply_cont] of that arm. *)
    rewrite Hg in Hfilt, Hfilt'.
    destruct (filtered_from _ _ _ Hfilt' i (arm, env) (or_introl eq_refl))
      as (a1 & _ & _ & Hwe). cbn [snd] in Hwe.
    destruct (filtered_from _ _ _ Hfilt i (arm, env) (or_introl eq_refl))
      as (a & Hin & Ea & tenv_d & Henv & Hstarts & Hmemd & Hfits_d & Hkept_d
          & Hw & Hak & Hfmk).
    cbn [fst snd] in Ea, Henv, Hw, Hak, Hfmk. subst a.
    destruct (arms_read_in R X S _ _ Harms i arm Hin)
      as (ac_m & Hin_m & Hac).
    pose proof (find_arm_of_in R X S _ _ Hsorted Harms _ _ Hin_m) as Hfind.
    pose proof (others_not_taken_w R X S good tenv s_m dacc metadata_of _ arms_m
                  i (arm, env) Harms Hfilt) as Hothers.
    eapply if_returns_bind.
    { eapply if_returns_bind;
        [exact (if_returns_conj _ _ _
                  (rat_ret _ _ _ (text_da_denv X T dacc)) Hwe) | ].
      intros d0 (Hd0 & Hwe0). cbv beta in Hd0. subst d0.
      exact (if_returns_conj _ _ _
               (if_returns_conj _ _ _ (de_with_typing_env_text X T _ env)
                  (de_with_typing_env_record X T _ env))
               Hwe0). }
    intros denv1 ((Hdenv1 & Hdt1) & Hwe1).
    eapply if_returns_bind;
      [exact (if_returns_conj _ _ _
                (if_returns_conj _ _ _ (da_with_denv_text R X S W dacc denv1)
                   (da_with_denv_record R X S W dacc denv1))
                Hwe1) | ].
    intros dacc1 (((Hcue1 & Hdd1) & Hd1t) & Hk1).
    m_with (arm_get_action R X S W arm) as ac0 Hac0. cbv beta in Hac0.
    subst ac0.
    refine (rat_if_returns _ (fun p => p) _ Q
              (text_simplify_apply_cont R X S W dacc1 _ _) _).
    apply (simplify_apply_cont_within_wide R X name_of T C A SI AC SM L E
             good Hval Hkept Q dacc1 (arm_action S arm) ac_m tenv_d old
             metadata_of _ kp
             Htrans Hrec Hmap).
    + apply (accumulator_reads_of_text R X T). rewrite Hdd1, Hdenv1.
      exact Henv.
    + unfold use_width_is_64.
      change (SimplifyPort.env.Downwards_acc.denv (da_text X dacc1))
        with (da_denv X dacc1).
      rewrite Hdd1, Hdenv1. exact Hw.
    + exact Hfits_d.
    + exact Hac.
    + eapply Forall_impl; [ | exact (Hargs _ _ Hin_m)].
      intros x Hx. rewrite Hmemd. exact Hx.
    + intros k. exact (uses_read_same_wide R X dacc dacc1 k (old k) Hcue1
                         (Hold k)).
    + destruct (Harity (i, arm) Hin) as (kinds & Hkinds & Hmk & Hms).
      exists kinds.
      split; [ | split; [exact Hmk | exact Hms]].
      apply (arity_recorded_same X dacc dacc1); [ | exact Hkinds].
      unfold arities. rewrite Hcue1. reflexivity.
    + exact (Hak tenv_d ac_m Henv Hac).
    + apply Hfmk.
      exists denv1,
        (SimplifyPort.env.Downwards_acc.continuation_uses_env
           (da_text X dacc)),
        (SimplifyPort.env.Downwards_acc.flow_acc (da_text X dacc)).
      split; [exact Hdt1 | split; [reflexivity | ]].
      rewrite Hd1t. destruct (da_text X dacc); reflexivity.
    + intros dacc' se Huses Hk' Hdata. cbv beta.
      m_with (se_notify_removed R X S W
                SimplifyPort.decl.Removed_operations.branch se)
        as se2 Hse2.
      apply Hdown.
      * intros k. destruct (Huses k) as (new & Hnew & Hex & Hknow).
        exists new. split; [exact Hnew | split].
        -- intros outers Hknown.
           apply switch_exits_shown. intros d' ac' Hfind'.
           destruct (Z.eq_dec d' (ti_value S i)) as [-> | Hne].
           ++ right. rewrite Hfind in Hfind'. injection Hfind' as <-.
              exists tenv_d, new.
              split; [exact (Hstarts outers Hknown) | split; [ | auto]].
              apply Hex.
              exact (outers_known_more tenv tenv_d outers
                       (fun x H => proj2 (proj2 (proj2 Hkept_d)) (Name_var x) H)
                       Hknown).
           ++ left. exact (not_taken_within_all good outers tenv s_m d'
                             (Hothers d' ac' Hfind' Hne)).
        -- unfold SimplifyExprFormsSpec.uses_know in Hknow |- *.
           eapply Forall_impl; [ | exact Hknow].
           intros use (Hku & Hmu). split.
           ++ exact (typing_env_kept_trans _ _ _ Hkept_d Hku).
           ++ intros s Hs. apply Hmu. rewrite Hmemd. exact Hs.
      * exact (Htrans _ _ _ Hk1 Hk').
      * right. exists (ti_value S i), ac_m, tenv_d.
        split; [exact Hfind | split; [exact (Hstarts [] (outers_known_nil tenv))
                                      | split]].
        -- intros d' ac' Hfind' Hne. exact (Hothers d' ac' Hfind' Hne).
        -- destruct Hdata as (ac' & args & id & Hsimp & Hdesc).
           exists ac', args, id. split; [ | exact Hdesc].
           destruct Hsimp as (sac & removed & is_cold & Hp & Hsac).
           cbv beta in Hse2. rewrite Hp in Hse2. cbv beta iota in Hse2.
           destruct Hse2 as (removed' & Hp2).
           exists sac, removed', is_cold. exact (conj Hp2 Hsac).
  - (* SEVERAL ARMS, OR NONE: the fold of [simplify_arm]. *)
    pose proof (filtered_sorted _ (fun i j => (ti_value S i < ti_value S j)%Z)
                  _ _ Hfilt Hsorted) as Hsorted'.
    eapply if_returns_bind.
    { eapply if_returns_as_run; [intros n s; apply (ti_fold R X S W) | ].
      apply (fold_bindings_inv _
               (fun seen p =>
                  switch_inv_wide R X S good tenv s_m arms_m old metadata_of
                    dacc seen p
                  /\ kp dacc (snd p))).
      - intros seen e rest p Heq [Hinv Hkp].
        apply if_returns_conj;
          [ | exact (simplify_arm_kept kp dacc Htrans Hrec Hmap _ _ p Hkp)].
        exact (simplify_arm_step_wide R X S good tenv s_m arms_m old metadata_of
                 dacc _ _ name_of T C A AC SM L W E Hval Hkept Harms Hsorted
                 Hfilt Hsorted' Hargs Harity seen e rest p Heq Hinv).
      - split; [ | exact (Hrefl dacc)].
        exists [], (fun _ => []). cbn [fst snd]. rewrite (ti_empty R X S W).
        split; [constructor | split; [constructor | split; [reflexivity | ]]].
        split; [reflexivity | ].
        split.
        { exists (SimplifyPort.env.Downwards_acc.continuation_uses_env
                    (da_text X dacc)),
            (SimplifyPort.env.Downwards_acc.flow_acc (da_text X dacc)).
          destruct (da_text X dacc); reflexivity. }
        intros k. split; [exact (Hold k) | split; [intros kb [] | ]].
        unfold SimplifyExprFormsSpec.uses_know. constructor.
        }
    intros [arms_f dacc_f]
      ((kept & newf & Hdata & Hkd & Hkeys & Har_f & (cue_f & fa_f & Hdt_f)
        & Huses_f) & Hkf).
    cbn [fst snd] in *. cbv beta iota.
    pose proof (choosing_of_inv X dacc dacc_f cue_f fa_f Har_f Hdt_f) as Hch_f.
    apply (if_returns_bind _ _
             (fun d => cue_of X d = cue_of X dacc_f /\ kp dacc d
                       /\ choosing_accumulator X dacc d)).
    { m_any c.
      match goal with |- if_returns (if ?b then _ else _) _ => destruct b end;
        [m_ret; split; [reflexivity | split; [exact Hkf | exact Hch_f]] | ].
      m_any fn. m_any f3.
      eapply if_returns_weaken;
        [exact (if_returns_conj _ _ _ (da_map_flow_acc_cue X T dacc_f f3)
                  (if_returns_conj _ _ _ (da_map_flow_acc_record X T dacc_f f3)
                     (Hmap dacc_f f3))) | ].
      intros d (Hc & (fa & Hd) & Hk).
      split; [exact Hc | split; [exact (Htrans _ _ _ Hkf Hk) | ]].
      exact (choosing_flow X dacc dacc_f d fa Hch_f Hd). }
    intros dacc3 (Hcue3 & Hk3 & Hch3).
    m_any condition_dbg.
    apply (if_returns_bind _ _
             (fun d => cue_of X d = cue_of X dacc3 /\ kp dacc d)).
    { eapply if_returns_bind; [exact (Hspec1 dacc3 Hch3) | ].
      intros r Hr.
      destruct r as [ | | | | | | | | | | | | kc cost];
        try (m_ret; split; [reflexivity | exact Hk3]).
      destruct Hr as (Hdec & Hlift & Hadd).
      m_with (if_returns_conj _ _ _ (da_decrease_cue R X S W dacc3 cost)
                (Hdec dacc3 cost))
        as d1 (H1 & Hk1).
      eapply if_returns_bind.
      { m_any lift.
        exact (if_returns_conj _ _ _
                 (da_with_are_lifting_conts_cue R X S W d1 lift)
                 (Hlift d1 lift)). }
      intros d2 (H2 & Hk2).
      m_with (if_returns_conj _ _ _
                (da_add_continuation_to_specialize_cue R X S W d2 kc)
                (Hadd d2 kc))
        as d3 (H3 & Hk4).
      m_ret. split; [rewrite H3, H2; exact H1 | ].
      exact (Htrans _ _ _ (Htrans _ _ _ (Htrans _ _ _ Hk3 Hk1) Hk2) Hk4). }
    intros dacc4 (Hcue4 & Hk_4).
    m_any shareable.
    m_with (typing_env_of_accumulator R AC dacc tenv Hacc) as te0 Hte0.
    m_any cse.
    m_with (se_simplified_switch R X S W arms_f condition_dbg scr' sty
              shareable te0 cse)
      as se Hse.
    assert (Hcue_f : cue_of X dacc4 = cue_of X dacc_f)
      by (rewrite Hcue4; exact Hcue3).
    assert (Hkept_of :
              forall (d : Z) (ac : apply_cont),
                find_arm d arms_m = Some ac ->
                arm_not_taken good tenv s_m d
                \/ exists tenv_d : Typing_env.t,
                     In (d, ac, tenv_d) kept
                     /\ (forall outers : list (Typing_env.t * env),
                           outers_known tenv outers ->
                           arm_starts (within_all good outers)
                             (within_all good outers) tenv s_m d tenv_d)
                     /\ typing_env_kept tenv tenv_d).
    { intros d ac Hfind'.
      destruct (arms_read_from R X S _ _ Harms d ac
                  (FlambdaSemanticsProofs.find_arm_in d arms_m ac Hfind'))
        as (i' & a' & Hin' & Hi' & _).
      destruct (filtered_in _ _ _ Hfilt i' a' Hin')
        as [Hnone | (b & Hinb & _)].
      - left. rewrite <- Hi'. exact Hnone.
      - right.
        destruct (Forall2_in_l _ _ _ Hkd (i', b) Hinb)
          as ([[d0 ac0] tenv0] & Hinkb & Hd0 & Hfind0 & Hstarts0 & Hkt0).
        cbn [fst snd] in Hd0, Hfind0, Hstarts0, Hkt0. subst d0.
        rewrite Hi' in Hfind0, Hstarts0. rewrite Hfind' in Hfind0.
        injection Hfind0 as <-. rewrite Hi' in Hinkb.
        exists tenv0.
        split; [exact Hinkb | split; [exact Hstarts0 | exact Hkt0]]. }
    apply Hdown.
    + intros k. exists (newf k).
      split; [exact (uses_read_same_wide R X dacc_f dacc4 k _ Hcue_f
                       (proj1 (Huses_f k))) | split].
      * intros outers Hknown.
        apply switch_exits_shown. intros d ac Hfind'.
        destruct (Hkept_of d ac Hfind')
          as [Hnot | (tenv_d & Hinkb & Hst & Hkt)];
          [left; exact (not_taken_within_all good outers tenv s_m d Hnot)
          | right].
        exists tenv_d, (newf k).
        split; [exact (Hst outers Hknown) | split; [ | auto]].
        apply (proj1 (proj2 (Huses_f k)) _ Hinkb).
        exact (outers_known_more tenv tenv_d outers
                 (fun x H => proj2 (proj2 (proj2 Hkt)) (Name_var x) H)
                 Hknown).
      * exact (proj2 (proj2 (Huses_f k))).
    + exact Hk_4.
    + left. eexists. exists c_m, kept.
      split; [exact Hse | ].
      split.
      { unfold switch_data_reads. cbn.
        split; [exact Hscr' | split; [exact Hte0 | ]].
        eapply Forall2_impl; [ | exact Hdata].
        intros b [[d ac] tenv_d] H. exact H. }
      split; [exact Hcan | ].
      split.
      * intros d ac tenv_d Hin.
        destruct (Forall2_in_r _ _ _ Hkd _ Hin)
          as (e & _ & Hd & Hfind0 & Hstarts0 & _).
        cbn [fst snd] in Hd, Hfind0, Hstarts0.
        split; [exact Hfind0 | exact (Hstarts0 [] (outers_known_nil tenv))].
      * intros d ac Hfind' Hnot.
        destruct (Hkept_of d ac Hfind') as [H | (tenv_d & Hinkb & _ & _)];
          [exact H | ].
        destruct (Hnot ac tenv_d Hinkb).
Qed.

(* ======================================================================== *)
(* 2. The text calls [down_to_up] at its end                                *)
(* ======================================================================== *)

(* The names of the monad and of the record of states, over those of
   the model imported above. *)
Import SimplifyPort.Port_monad SimplifyPort.Kit_laws.
Import SimplifyStatesSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyReachedSpec SimplifyReachedProofs SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs SimplifyDeclCallsSpec SimplifyTextCallsSpec
  SimplifyListTactics SimplifyStatesProofs SimplifyExprCorrectProofs
  SimplifyApplyContCorrectProofs SimplifySwitchCorrectSpec.

Lemma run_bind_same {A B : Type} (m m' : M A) (g : A -> M B) (n : nat)
    (s : ocaml_state) :
  (forall (n' : nat) (s' : ocaml_state), run m n' s' = run m' n' s') ->
  run (bind m g) n s = run (bind m' g) n s.
Proof. intros H. rewrite !run_bind, H. reflexivity. Qed.

(* The variables matched in the goal are taken apart. *)
Ltac take_apart :=
  repeat match goal with
         | |- context [match ?x with _ => _ end] => is_var x; destruct x
         end.

Ltac factor_switch Hac :=
  match goal with
  | |- run (bind ?m ?f) ?n ?s = run (bind (bind ?m ?f') ?g) ?n ?s =>
      rewrite (run_bind_assoc m f' g n s); apply run_bind_ext;
      let a := fresh "a" in
      intros a ? ?; take_apart; cbn beta iota zeta; factor_switch Hac
  | |- run (SimplifyPort.decl.Simplify_apply_cont_expr.simplify_apply_cont
              ?d ?ac ?k1) ?n ?s
       = run (bind
                (SimplifyPort.decl.Simplify_apply_cont_expr
                   .simplify_apply_cont ?d ?ac ?k2) ?g) ?n ?s =>
      rewrite (Hac d ac k1 n s), (run_bind_same _ _ g n s (Hac d ac k2)),
        (apply_cont_text_factor d ac k1 n s),
        (run_bind_same _ _ g n s (apply_cont_text_factor d ac k2));
      factor_switch Hac
  | |- run _ ?n ?s = run (bind (ret ?p) ?g) ?n ?s =>
      rewrite run_bind, run_ret; reflexivity
  end.

Lemma switch_text_factor :
  (forall (dacc : DA.t) (ac : SimplifyPort.decl.Apply_cont_expr.t)
     (k : SimplifyPort.decl.Simplify_common.down_to_up
            SimplifyPort.decl.Simplified_expr.t) (n : nat) (s : ocaml_state),
     run (SimplifyPort.decl.Simplify_apply_cont_expr.simplify_apply_cont dacc
            ac k) n s
     = run (SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont dacc ac
              k) n s) ->
  forall (dacc : DA.t) (sw : SimplifyPort.decl.Flambda.Switch.t)
    (k : SimplifyPort.decl.Simplify_common.down_to_up
           SimplifyPort.decl.Simplified_expr.t) (n : nat) (s : ocaml_state),
    run (SimplifyPort.Simplify_switch_expr.simplify_switch dacc sw k) n s
    = run (bind
             (SimplifyPort.Simplify_switch_expr.simplify_switch dacc sw
                answer_pair)
             (fun p => k (snd p) (fst p))) n s.
Proof.
  intros Hac dacc sw k n s.
  unfold SimplifyPort.Simplify_switch_expr.simplify_switch, answer_pair.
  factor_switch Hac.
Qed.

(* ======================================================================== *)
(* 3. The case                                                              *)
(* ======================================================================== *)

Lemma h_switch_of_descr (starts : run_start -> Prop) (s : ocaml_state)
    (sw : SimplifyPort.decl.Flambda.Switch.t) :
  ok (record_states starts) s ->
  held (record_states starts) s (SimplifyPort.decl.Flambda.Switch sw) ->
  held (record_states starts) s sw.
Proof.
  intros Hok Hh.
  exact
    (held_of_inverse list_of_record (simplify_start starts)
       (simplify_seed starts)
       (dcode_of SimplifyPort.decl.Flambda.expr_descr)
       (dcode_of SimplifyPort.decl.Flambda.Switch.t)
       (fun r =>
          match r with
          | SimplifyPort.decl.Flambda.Switch x1 => Some x1
          | _ => None
          end)
       (SimplifyPort.decl.Flambda.Switch sw) sw s
       ltac:(in_values values_Flambda) Hok Hh eq_refl).
Qed.

(* At every choice of the clauses at a direct call: the proof that
   the theorem below had, with the names of the choice at [D]. *)
Theorem simplify_switch_down_correct_gen : simplify_switch_down_correct_gen_statement.
Proof.
  unfold simplify_switch_down_correct_gen_statement, correct_down_case_gen,
    down_case, down_at.
  intros D starts R X S Gs Us Ws Is Iu Ps PRp PRt good name_of T C Ap Sd Acc Sim
    L Sw Ev Hsv
    Hkept Htext Hkeeps f _ w dacc expr k n s out s' Hok Hpre Hrun.
  pose proof (ac_Lr starts) as Lr.
  unfold down_pre in Hpre.
  destruct Hpre as (Hh & [_ Hsw] & Hreads & Hacc & Hfit & Huses & Hasks).
  destruct Hh as [Hhd Hhe].
  change (held (record_states starts) s dacc) in Hhd.
  change (held (record_states starts) s expr) in Hhe.
  unfold is_switch in Hsw. destruct Hsw as (s_m & arms_m & Hem).
  unfold the_reads_gen in Hreads.
  apply (gfp_unfold _ _ (SimplifyExprGeneralChoiceProofs.reads_step_gen_monotone
    _ _ _ _ _ _)) in Hreads.
  rewrite Hem in Hreads.
  unfold reads_step_gen, reads_clause_gen in Hreads. cbn beta iota zeta in
    Hreads.
  unfold the_asks_gen in Hasks.
  apply (gfp_unfold _ _ (SimplifyExprGeneralChoiceProofs.asks_step_gen_monotone
    _ _ _ _ _ _ _)) in Hasks.
  rewrite Hem in Hasks.
  unfold asks_step_gen, asks_clause_gen, asks_switch in Hasks.
  cbn beta iota zeta in Hasks.
  unfold descr_then, later_ok, if_returns_okp in Hreads, Hasks.
  destruct f as [| f0].
  { cbn in Hrun. discriminate. }
  cbn [SimplifyPort.Simplify_expr.simplify_expr] in Hrun.
  rewrite run_bind in Hrun.
  pose proof (Hreads n s Hok (stays_refl _ Lr s) Hhe) as Hd.
  pose proof (Hasks n s Hok (stays_refl _ Lr s) Hhe) as Ha.
  pose proof (k_descr starts expr n s Hok Hhe) as Kd.
  unfold wp, ends in Hd, Ha, Kd.
  destruct (run (SimplifyPort.decl.Flambda.Expr.descr expr) n s)
    as [d s1 | e1 s1 |] eqn:Ed; try discriminate.
  destruct Hd as (sw & -> & Hswr).
  destruct (Ha sw eq_refl)
    as (Hnoext & Hmem & Hkind & Hargs & Harity & Hrunok).
  destruct Kd as (Hok1 & Hdh & G1 & St1).
  pose proof (h_switch_of_descr starts s1 sw Hok1 Hdh) as Hswh.
  pose proof (held_later _ s s1 dacc Hhd G1) as Hhd1.
  cbn beta iota in Hrun.
  rewrite <- run_bind_ret in Hrun.
  rewrite (Htext dacc sw k n s1) in Hrun.
  assert (Hac :
            forall (d0 : DA.t) (ac : SimplifyPort.decl.Apply_cont_expr.t)
              (k0 : SimplifyPort.decl.Simplify_common.down_to_up
                      SimplifyPort.decl.Simplified_expr.t)
              (n0 : nat) (s0 : ocaml_state),
              run (SimplifyPort.decl.Simplify_apply_cont_expr
                     .simplify_apply_cont d0 ac k0) n0 s0
              = run (SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont
                       d0 ac k0) n0 s0).
  { intros d0 ac k0 n0 s0. rewrite <- run_bind_ret.
    exact (SimplifySwitchContractsSpec.text_simplify_apply_cont _ _ _ Sw
             d0 ac k0 n0 s0). }
  rewrite (switch_text_factor Hac dacc sw k n s1), run_bind in Hrun.
  pose proof (Hkeeps dacc sw n s1 Hok1 (conj Hhd1 Hswh)) as Kt.
  destruct (kept_true_has_premises R X S dacc sw)
    as (Hrefl & Htrans & Hrec & Hmap & Hwd & Hspec).
  pose proof
    (simplify_switch_down_within_wide R X S T C Ap Sd Acc Sim L Sw name_of Ev
       good Hsv Hkept
       (fun p =>
          (forall k0 : SimplifyPort.decl.Continuation.t,
             exists new,
               URW R X (snd p) k0 (new ++ dw_old w k0)
               /\ FlambdaModelExitsSpec.exits_shown_all good (dw_tenv w)
                    (FlambdaModel.Switch s_m arms_m) (cont_of X k0)
                    (dw_metadata_of w k0) new
               /\ SimplifyExprFormsSpec.uses_know (dw_tenv w) new)
          /\ switch_described R X S good (dw_tenv w) s_m arms_m (fst p))
       dacc sw s_m arms_m (dw_tenv w) (dw_old w) (dw_metadata_of w)
       answer_pair (fun _ _ => True) Hrefl Htrans Hrec Hmap Hwd Hspec
       Hacc Hfit Hnoext Hswr Hmem Hkind Hargs Huses Harity Hrunok) as Hc.
  assert (Hrest :
            forall (dacc' : DA.t) (se : SimplifyPort.decl.Simplified_expr.t),
              (forall k0 : SimplifyPort.decl.Continuation.t,
                 exists new,
                   URW R X dacc' k0 (new ++ dw_old w k0)
                   /\ FlambdaModelExitsSpec.exits_shown_all good (dw_tenv w)
                        (FlambdaModel.Switch s_m arms_m) (cont_of X k0)
                        (dw_metadata_of w k0) new
                   /\ SimplifyExprFormsSpec.uses_know (dw_tenv w) new) ->
              True ->
              switch_described R X S good (dw_tenv w) s_m arms_m se ->
              if_returns (answer_pair dacc' se)
                (fun p =>
                   (forall k0 : SimplifyPort.decl.Continuation.t,
                      exists new,
                        URW R X (snd p) k0 (new ++ dw_old w k0)
                        /\ FlambdaModelExitsSpec.exits_shown_all good
                             (dw_tenv w) (FlambdaModel.Switch s_m arms_m)
                             (cont_of X k0) (dw_metadata_of w k0) new
                        /\ SimplifyExprFormsSpec.uses_know (dw_tenv w) new)
                   /\ switch_described R X S good (dw_tenv w) s_m arms_m
                        (fst p))).
  { intros dacc' se Hu _ Hdat n0 s0. unfold answer_pair, wp, ends.
    rewrite run_ret. split; [exact Hu | exact Hdat]. }
  specialize (Hc Hrest n s1).
  unfold wp, ends in Hc, Kt.
  destruct (run (SimplifyPort.Simplify_switch_expr.simplify_switch dacc sw
                   answer_pair) n s1)
    as [[se dacc1] s2 | e2 s2 |] eqn:Et; try discriminate.
  destruct Kt as (Hok2 & Hh2 & St12).
  destruct Hc as [Hcu Hcd].
  cbn [fst snd] in Hcu, Hcd, Hh2, Hrun.
  exists s2, dacc1, se.
  split; [exact Hok2 |].
  split; [exact (stays_trans _ Lr s s1 s2 St1 St12) |].
  split; [| exact Hrun].
  unfold down_post. split; [exact Hh2 |].
  exists (FlambdaModel.Switch s_m arms_m). rewrite Hem.
  split; [exact (FlambdaAlphaSpec.Alpha_refl _) |].
  split; [| split; [exact I | exact Hcd]].
  intros k0 _. exact (Hcu k0).
Qed.

(* At [D_none], the theorem above. *)
Theorem simplify_switch_down_correct : simplify_switch_down_correct_statement.
Proof. exact (simplify_switch_down_correct_gen D_none). Qed.
