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


(* The proofs of SimplifyApplyContWithinSpec.v. Nothing is assumed in
   this file. The proof of [simplify_apply_cont_within] is that of
   [simplify_apply_cont_down] (SimplifyApplyContProofs.v), its steps
   up to the case on the continuation copied, with its two cases
   changed: the chain of meets is carried from [good] to
   [within_all good outers] by the model's [within_all_extended]
   ([met_chain_within_all]), and the names come from the chain. The
   lemma that it applies, [simplify_apply_cont_core_kept], is
   [simplify_apply_cont_core] of SimplifyApplyContProofs.v, its
   statement and proof copied, with [kept] carried through the two
   calls on the accumulator. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaMeetSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env SimplifyPort.env.Continuation_uses
  SimplifyPort.env.One_continuation_use.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifySimpleSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyApplyContSpec SimplifyApplyContProofs
  FlambdaModelExitsSpec FlambdaModelExitsProofs
  SimplifyApplyContWithinSpec SimplifyExprFormsSpec.
Import ListNotations.

(* The meets carry [within_all good outers] where they carry [good]:
   the valuation that they give extends that of the start, which kept
   what each outer place knew. *)
Lemma met_chain_within_all (good : good_type) (tenv tenv_u : Typing_env.t)
    (outers : list (Typing_env.t * env)) (args : list simple)
    (kinds : list (FlambdaKindModel.flambda_kind
                   * FlambdaKindModel.param_subkind)) :
  outers_known tenv outers ->
  met_chain good tenv tenv_u args kinds ->
  met_chain (within_all good outers) tenv tenv_u args kinds.
Proof.
  intros Hknown [Hkept Hmain].
  split; [exact Hkept | ].
  intros statics vars valuation Hbound Hsat Hagree Hwithin Hfit.
  destruct (Hmain statics vars valuation Hbound Hsat Hagree
              (proj1 (proj1 (within_all_parts good outers tenv statics
                               valuation) Hwithin)) Hfit)
    as (valuation' & Hsat' & Hext' & Hgood').
  exists valuation'.
  split; [exact Hsat' | split; [exact Hext' | ]].
  exact (within_all_extended good good outers tenv tenv_u statics
           valuation valuation' Hknown Hext' Hwithin Hgood').
Qed.

(* [simplify_apply_cont_core] of SimplifyApplyContProofs.v, its
   statement and its proof copied, with [kept] carried: the
   continuation is told that [kept] holds from the accumulator given to
   the one that it gets, from what each of the two calls on the
   accumulator keeps. *)
Lemma simplify_apply_cont_core_kept (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (good : good_type)
    (Q : SimplifyPort.decl.Simplified_expr.t * DA.t -> Prop) :
  texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
  simples R -> library -> environments R name_of (subkind_of X) ->
  good_meet_valued good -> good_kept_by_meets good ->
  forall (dacc : DA.t) (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (ac_m : FlambdaModel.apply_cont) (tenv : FlambdaTypingEnv.Typing_env.t)
    (old : SimplifyPort.decl.Continuation.t ->
           list (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple))
    (kinds : list (FlambdaKindModel.flambda_kind
                   * FlambdaKindModel.param_subkind))
    (down_to_up :
       SimplifyPort.decl.Simplify_common.down_to_up
         SimplifyPort.decl.Simplified_expr.t)
    (kept : DA.t -> DA.t -> Prop),
    (forall d1 d2 d3 : DA.t, kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
    (forall (d : DA.t) (cont : SimplifyPort.decl.Continuation.t)
       (kind : SimplifyPort.decl.Continuation_use_kind.t)
       (denv : SimplifyPort.decl.Downwards_env.t)
       (tys : list SimplifyPort.decl.Flambda2_types.t),
       if_returns
         (SimplifyPort.decl.Downwards_acc.record_continuation_use d cont kind
            denv tys)
         (fun r => kept d (fst r))) ->
    (forall (d : DA.t)
       (f : SimplifyPort.decl.Flow.Acc.t -> M SimplifyPort.decl.Flow.Acc.t),
       if_returns (SimplifyPort.decl.Downwards_acc.map_flow_acc d f)
         (fun d' => kept d d')) ->
    accumulator_reads R dacc tenv ->
    use_width_is_64 X dacc ->
    FlambdaMeetSpec.typing_env_fits tenv ->
    apply_cont_reads R X ac ac_m ->
    Forall
      (fun arg_m =>
         FlambdaTypingEnv.Typing_env.mem_simple
           (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
         = true)
      (FlambdaModel.ac_args ac_m) ->
    (forall k, uses_read R X dacc k (old k)) ->
    arity_recorded X dacc (fst (fst (ac_parts X ac))) kinds ->
    args_of_kinds tenv (FlambdaModel.ac_args ac_m) (map fst kinds) ->
    fold_meets_keep R X dacc ac ->
    (forall (dacc' : DA.t) (se : SimplifyPort.decl.Simplified_expr.t),
       (forall k,
          exists new,
            uses_read R X dacc' k (new ++ old k)
            /\ (k <> fst (fst (ac_parts X ac)) -> new = [])
            /\ (k = fst (fst (ac_parts X ac)) ->
                exists tenv_u args_m',
                  new = [(tenv_u, args_m')]
                  /\ Forall2
                       (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
                       (FlambdaModel.ac_args ac_m) args_m'
                  /\ met_chain good tenv tenv_u args_m' kinds)) ->
       kept dacc dacc' ->
       (exists ac' args id,
          is_simplified_apply_cont X se ac' args id
          /\ apply_cont_described R X tenv ac_m ac' args) ->
       if_returns (down_to_up dacc' se) Q) ->
    if_returns
      (SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont dacc ac
         down_to_up) Q.
Proof.
  intros T C A S AC SI L Ev Hsv Hkept dacc ac ac_m tenv old kinds down_to_up
    kept Htrans Hkrec Hkflow Hacc W Hfits Hac Hmem Hold Harity Hak Hfmk Hdown.
  destruct Harity as (arity & Hcmap & Hkinds).
  specialize (Hfmk arity Hcmap).
  apply if_returns_from_state. intros st.
  pose proof (accumulator_text_env R X T dacc tenv st Hacc) as Henv.
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X ac) as [[cont args0] trap] eqn:Hparts.
  destruct Hac as (Hk & Hargs0 & Htrap).
  cbn [fst snd] in Hcmap, Hfmk, Hdown.
  unfold SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont.
  repeat m_assoc.
  eapply if_returns_bind; [exact (rat_ret _ _ _ (ac_get_args X A ac)) | ].
  intros a Ha. cbv beta in Ha. rewrite Hparts in Ha. cbn in Ha. subst a.
  eapply if_returns_bind;
    [exact (if_returns_conj _ _ _
              (simplify_simples_read R X T AC SI dacc tenv args0 _
                 (map fst kinds) Hacc Hargs0 Hmem Hak)
              Hfmk) | ].
  intros [args tys] [(args_m' & Hargs & Hcan & Htys & Hfk & Hmemc) Hmk].
  cbn in Hargs, Htys, Hfk, Hmk.
  cbv beta iota.
  repeat m_assoc. m_any use_kind.
  repeat m_assoc.
  eapply if_returns_bind; [exact (rat_ret _ _ _ (text_da_denv X T dacc)) | ].
  intros denv Hd. cbv beta in Hd. subst denv.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (ac_get_continuation X A ac)) | ].
  intros k0 Hk0. cbv beta in Hk0. rewrite Hparts in Hk0. cbn in Hk0.
  subst k0.
  assert (Hmk' :
            forall arity' : SimplifyPort.decl.Flambda_arity.t_Unarized,
              cmap_find X _
                (SimplifyPort.env.Continuation_uses_env.continuation_arities
                   (cue_of X dacc)) cont
              = Some arity' ->
              if_returns
                (SimplifyPort.decl.Flambda_arity.unarized_components arity')
                (fun kss =>
                   subkind_meets_keep R
                     (denv_typing_env X
                        (SimplifyPort.env.Downwards_acc.denv (da_text X dacc)))
                     tys kss)).
  { intros arity' Hc'. rewrite Hcmap in Hc'. injection Hc' as <-.
    exact Hmk. }
  eapply if_returns_bind;
    [exact (if_returns_conj _ _ _
              (da_record_continuation_use R X name_of good T C L Ev Hsv
                 Hkept dacc cont use_kind _ tys tenv args_m' kinds Henv W
                 Hfits Htys Hfk Hmemc (ex_intro _ arity (conj Hcmap Hkinds))
                 Hmk')
              (Hkrec dacc cont use_kind _ tys))
    | ].
  intros [dacc1 id]
    [(Helse & cu' & u & tenv_u & Hhere & Huses & Hu & Hchain) Hk1].
  cbn [fst snd] in *. cbv beta iota.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (if_returns_conj _ _ _ (da_map_flow_acc X T dacc1 _)
              (Hkflow dacc1 _)) | ].
  intros dacc2 [Hcu2 Hk2].
  repeat m_assoc. m_any dbg. repeat m_assoc. m_any denv2. m_any dbg2.
  eapply if_returns_bind; [exact (ac_with_debuginfo X A ac dbg2) | ].
  intros ac' Hac'.
  eapply if_returns_bind;
    [exact (se_simplified_apply_cont X S ac' args id) | ].
  intros se Hse.
  apply Hdown.
  - intros k.
    assert (Helse2 : forall k', k' <> cont ->
              cmap_find X _ (cuses X dacc2) k'
              = cmap_find X _ (cuses X dacc) k').
    { intros k' Hk'. rewrite Hcu2. exact (Helse k' Hk'). }
    rewrite <- Hcu2 in Hhere.
    destruct (uses_after R X C dacc dacc2 cont cu' u (tenv_u, args_m') old
                Helse2 Hhere Huses Hu Hold k) as (new & Hnew & Hne & Heq).
    exists new. split; [exact Hnew | split; [exact Hne | ]].
    intros E. exists tenv_u, args_m'. split; [exact (Heq E) | ].
    split; [exact Hcan | exact Hchain].
  - exact (Htrans dacc dacc1 dacc2 Hk1 Hk2).
  - exists ac', args, id. split; [exact Hse | ].
    split.
    + unfold apply_cont_reads. rewrite Hac', Hparts. auto.
    + exists args_m'. auto.
Qed.

Theorem simplify_apply_cont_within : simplify_apply_cont_within_statement.
Proof.
  intros R X name_of T C A S AC SI L Ev good Hsv Hkept Q dacc ac ac_m tenv
    old metadata_of down_to_up kept Htrans Hkrec Hkflow Hacc W Hfits Hac Hmem
    Hold Harity Hak Hfmk Hdown.
  destruct Harity as (kinds & Harity & Hmk & Hms).
  rewrite Hmk in Hak.
  apply (simplify_apply_cont_core_kept R X name_of good Q T C A S AC SI L Ev
           Hsv Hkept dacc ac ac_m tenv old kinds down_to_up kept Htrans Hkrec
           Hkflow Hacc W Hfits Hac Hmem Hold Harity Hak Hfmk).
  intros dacc' se Huses Hkd Hdata. apply Hdown; [ | exact Hkd | exact Hdata].
  intros k. destruct (Huses k) as (new & Hnew & Hne & Heq).
  exists new. split; [exact Hnew | ].
  assert (Hk : cont_of X (fst (fst (ac_parts X ac)))
               = FlambdaModel.ac_continuation ac_m).
  { unfold apply_cont_reads in Hac.
    destruct (ac_parts X ac) as [[c a] t]. exact (proj1 Hac). }
  destruct (cont_eq_dec X C k (fst (fst (ac_parts X ac)))) as [E | E].
  - destruct (Heq E) as (tenv_u & args' & -> & Hcan & Hchain).
    subst k. split.
    + intros outers Hknown. rewrite Hk.
      exact (apply_cont_recorded_use_shown (within_all good outers) tenv
               tenv_u ac_m args' kinds _ Hcan
               (met_chain_within_all good tenv tenv_u outers args' kinds
                  Hknown Hchain)
               Hmk Hms).
    + constructor; [ | constructor].
      destruct Hchain as [[Hkept_u Hmem_u] _].
      split; [exact Hkept_u | ].
      intros s Hs. rewrite Hmem_u. exact Hs.
  - rewrite (Hne E). split; [ | constructor].
    intros outers _. apply apply_cont_exits_shown_other.
    rewrite <- Hk. intros E'. apply E.
    exact (cont_of_injective X C _ _ E').
Qed.
