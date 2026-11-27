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

(* The proof of the statement of SimplifyJoinHandlerNoJoinSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. Nothing is assumed in this file: the readings, the groups
   of contracts and the premises of the statement are premises of the
   theorem.

   THE ORDER. 1. The parameters bound over two environments, in the
   model. 2. The handler is shown. 3. Two texts. 4. The statement. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaMapProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaPrimitiveSpec FlambdaClosuresSpec FlambdaSubkindSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec FlambdaJoinSpec
  FlambdaJoinProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_parameters
  Continuation_extra_params_and_args Downwards_env Flambda_features
  Lifted_constant_state List One_continuation_use Replay_history Scope
  Target_system.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics SimplifyJoinEquationsProofs SimplifyJoinDefineProofs
  FlambdaModelExitsSpec SimplifyJoinUseEnvProofs
  SimplifyJoinUnknownTypesProofs SimplifyJoinHandlerNoJoinSpec.
Import ListNotations.

Module DEt := SimplifyPort.env.Downwards_env.

(* ======================================================================== *)
(* 1. The parameters bound over two environments                            *)
(* ======================================================================== *)

(* A parameter, or a variable that the two environments give one
   value, has one value after the parameters are bound to the same
   values over each. *)
Lemma bind_params_same (params : list variable) :
  forall (vs : list value) (vars vars' bound bound' : env) (x : variable),
    bind_params params vs vars = Some bound ->
    bind_params params vs vars' = Some bound' ->
    In x params \/ lookup x vars = lookup x vars' ->
    lookup x bound = lookup x bound'.
Proof.
  induction params as [ | p params IH];
    intros [ | v vs] vars vars' bound bound' x H H' Hx; simpl in H, H';
    try discriminate H.
  - injection H as <-. injection H' as <-. destruct Hx as [[] | Hx].
    exact Hx.
  - apply (IH vs _ _ bound bound' x H H').
    destruct Hx as [[-> | Hin] | Heq].
    + right. rewrite !lookup_head. reflexivity.
    + left. exact Hin.
    + right. rewrite !lookup_cons, Heq. reflexivity.
Qed.

(* ======================================================================== *)
(* 2. The handler is shown                                                  *)
(* ======================================================================== *)

(* After the parameters, no parameter more. *)
Lemma params_typed_then_none (tenv tenv1 tenv2 : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind)) :
  params_typed tenv params kinds tenv1 ->
  params_typed tenv1 [] [] tenv2 ->
  params_typed tenv params kinds tenv2.
Proof.
  intros (Hkept & Hnames & Hterms & Hsem) (Hkept' & Hnames' & Hterms' & Hsem').
  split; [exact (kept_trans tenv tenv1 tenv2 Hkept Hkept') | ].
  split; [ | split].
  - intro n. split.
    + intro H. apply (proj1 (Hnames' n)) in H.
      destruct H as [(x & [] & _) | H]. exact (proj1 (Hnames n) H).
    + intro H. apply (proj2 (Hnames' n)). right. exact (proj2 (Hnames n) H).
  - intro s. split.
    + intro H. apply (proj1 (Hterms' s)) in H.
      destruct H as [(x & [] & _) | H]. exact (proj1 (Hterms s) H).
    + intro H. apply (proj2 (Hterms' s)). right. exact (proj2 (Hterms s) H).
  - intros statics valuation valuation' vs Hvalid Hsat Htags Hkinds Hsub Hbind.
    destruct (Hsem statics valuation valuation' vs Hvalid Hsat Htags Hkinds
                Hsub Hbind)
      as (valuation1 & Hext1 & Hsat1 & Htags1).
    destruct (Hsem' statics valuation1 valuation1 [] Hvalid Hsat1 Htags1
                eq_refl eq_refl eq_refl)
      as (valuation2 & Hext2 & Hsat2 & Htags2).
    exists valuation2. split; [ | split; [exact Hsat2 | exact Htags2]].
    intros x Hx. rewrite (Hext2 x Hx). apply Hext1.
    apply (proj1 (Hnames' (Name_var x))) in Hx.
    destruct Hx as [(y & [] & _) | Hx]. exact Hx.
Qed.

(* An environment in which the parameters are typed is shown as a
   target, from the valuations that are in range where the environment
   of the fork knows to those that are in range where it knows. *)
Lemma handler_shown (tenv target : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) :
  NoDup params ->
  params_typed tenv params kinds target ->
  handler_made tenv params kinds target.
Proof.
  intros Hnodup (Hkept & Hnames & Hterms & Hsem).
  split; [exact Hkept | split; [exact Hnames | split; [exact Hterms | ]]].
  intros metadata Hmk Hmsk statics vars valuation vs handler_vars valuation'
    Hbound Hsat Hagrees Hgood Hkinds Hsubkinds Hrange Hbind_vars Hbind.
  destruct Hgood as (Hvalid & Htags & Hkr).
  rewrite Hmk in Hkinds. rewrite Hmsk in Hsubkinds.
  destruct (Hsem statics valuation valuation' vs Hvalid Hsat Htags Hkinds
              Hsubkinds Hbind)
    as (valuation_t & Hext & Hsat_t & Htags_t).
  assert
    (Hterm :
       forall x : variable,
         in_scope_in_terms target x ->
         In x params \/ in_scope_in_terms tenv x).
  { intros x Hx.
    change
      (Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) target
         (Var x)
       = true)
      in Hx.
    apply (proj1 (Hterms (Var x))) in Hx.
    destruct Hx as [(y & Hy & Heq) | Hx]; [left | right; exact Hx].
    injection Heq as ->. exact Hy. }
  split.
  - intros x Hx. destruct (in_dec Pos.eq_dec x params) as [Hin | Hout].
    + destruct
        (Forall2_in_left _ params vs x
           (bind_params_in params vs vars handler_vars Hnodup Hbind_vars) Hin)
        as (v & _ & Hv).
      exists v. exact Hv.
    + destruct (Hterm x Hx) as [Hin | Hx']; [contradiction (Hout Hin) | ].
      destruct (Hbound x Hx') as [v Hv]. exists v.
      rewrite (bind_params_out params vs vars handler_vars x Hout Hbind_vars).
      exact Hv.
  - exists valuation_t. split; [ | split; [exact Hsat_t | split]].
    + intros x Hx. apply Hext. apply (proj2 (Hnames (Name_var x))).
      destruct Hx as [Hx | Hx]; [right; exact Hx | left].
      exists x. split; [exact (proj1 (among_In x params) Hx) | reflexivity].
    + intros x Hx. rewrite (Hext x (in_scope_in_terms_knows target x Hx)).
      apply
        (bind_params_same params vs valuation vars valuation' handler_vars x
           Hbind Hbind_vars).
      destruct (Hterm x Hx) as [Hin | Hx'];
        [left; exact Hin | right; exact (Hagrees x Hx')].
    + split; [exact Hvalid | split; [exact Htags_t | ]].
      pose proof
        (range_params_defined tenv target params statics valuation valuation'
           vs Hnames Hnodup Hbind Hrange Hkr)
        as [Hstatics Hk1].
      split; [exact Hstatics | ]. intros x Hx.
      destruct (Hk1 x Hx) as (v & Hv & Hr). exists v.
      split; [ | exact Hr]. rewrite (Hext x Hx). exact Hv.
Qed.

(* ======================================================================== *)
(* 3. Two texts                                                             *)
(* ======================================================================== *)

(* Each returns a record with the typing environment of the record
   given. *)
Lemma with_join_analysis_typing_env
    (join_analysis :
       option
         (SimplifyPort.decl.Flambda2_types.Join_analysis.t
            SimplifyPort.decl.Apply_cont_rewrite_id.t))
    (t : DEt.t) :
  if_returns (DEt.with_join_analysis join_analysis t)
    (fun t' => DEt.typing_env t' = DEt.typing_env t).
Proof. unfold DEt.with_join_analysis. m_ret. reflexivity. Qed.

Lemma mark_as_cold_typing_env (t : DEt.t) :
  if_returns (DEt.mark_as_cold t)
    (fun t' => DEt.typing_env t' = DEt.typing_env t).
Proof.
  unfold DEt.mark_as_cold. destruct (DEt.is_cold t); m_ret; reflexivity.
Qed.

(* ======================================================================== *)
(* 4. The statement                                                         *)
(* ======================================================================== *)

Theorem compute_handler_env_no_join : compute_handler_env_no_join_statement.
Proof.
  intros R X J HE HP HD HV HT HL HUD HH HM replay cut_after uses is_recursive
    env_at_fork lifted params' extra tenv params kinds Hread Hparams Hfits
    Hnodup Hfresh Huses Hflag Hextra Hasks.
  unfold join_flag_off in Hflag. unfold no_extra_params in Hextra.
  unfold no_join_asks in Hasks.
  unfold SimplifyPort.Join_points.compute_handler_env.
  destruct uses as [ | use1 [ | use2 uses]];
    [exfalso; simpl in Huses; lia | exfalso; simpl in Huses; lia | ].
  cbv beta iota zeta.
  (* The environments of the uses: as many as the uses. *)
  eapply if_returns_bind;
    [apply (map_inv HM) with (holds := fun _ _ => True); intros a _;
     apply if_returns_any; intro; exact I
    | intros use_envs Hlen].
  inversion Hlen as [ | u e us es _ Hlen']; subst.
  inversion Hlen' as [ | u' e' us' es' _ _]; subst.
  (* The replay history and the lifted constants. *)
  m_with
    (if_returns_both _ _ _
       (via_text _ (de_text X) _
          (fun t' => DEt.typing_env t' = DEt.typing_env (de_text X env_at_fork))
          (text_de_with_replay_history X HUD replay env_at_fork)
          (with_replay_history_typing_env replay _))
       Hasks)
    as denv1 [Hte1 Hasks1].
  cbv beta in Hte1.
  m_with Hasks1 as denv2 (Hsame & Hwidth & Hasks2).
  assert (Hread2 : env_reads R (denv_typing_env X denv2) tenv).
  { apply Hsame. unfold denv_typing_env. rewrite Hte1. exact Hread. }
  assert
    (Hwidth' :
       params <> [] ->
       DEt.machine_width (de_text X denv2)
       = SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four).
  { intro Hne. apply Hwidth. intro Hnil. apply Hne.
    rewrite (proj1 Hparams), Hnil. reflexivity. }
  (* The flag: no join is made. *)
  m_assoc. m_with Hflag as flag Hflag'. cbv beta in Hflag'. subst flag.
  m_pure. cbn [orb]. cbv beta iota.
  (* The parameters, then the extra parameters, which are none. *)
  m_assoc.
  m_with
    (add_parameters_unknown_types R X J HE HP HD HV HT HL false denv2 params'
       tenv params kinds Hread2 Hparams Hfits Hnodup Hfresh Hwidth' Hasks2)
    as denv3 (tenv3 & Hte3 & Htyped3).
  m_assoc. m_assoc.
  m_with Hextra as extra_params Hnone. cbv beta in Hnone.
  assert (Hread_none : params_read X J extra_params [] []).
  { split; rewrite Hnone; [reflexivity | constructor]. }
  assert (Hasks_none : unknown_types_asks R X J denv3 extra_params).
  { unfold unknown_types_asks. rewrite Hnone.
    apply if_returns_any. intros [ | mode modes]; exact I. }
  m_with
    (add_parameters_unknown_types R X J HE HP HD HV HT HL true denv3
       extra_params tenv3 [] [] Hte3 Hread_none (proj1 (proj1 Htyped3))
       (NoDup_nil _) (Forall_nil _) (fun H => False_ind _ (H eq_refl))
       Hasks_none)
    as denv4 (tenv4 & Hte4 & Htyped4).
  m_pure.
  (* The join analysis and the mark of a cold handler. *)
  m_with
    (via_text _ (de_text X) _
       (fun t' => DEt.typing_env t' = DEt.typing_env (de_text X denv4))
       (text_de_with_join_analysis X HH None denv4)
       (with_join_analysis_typing_env None _))
    as denv5 Hte5.
  cbv beta in Hte5.
  m_any only_cold_uses.
  apply
    (if_returns_bind _ _
       (fun denv6 : SimplifyPort.decl.Downwards_env.t =>
          DEt.typing_env (de_text X denv6) = DEt.typing_env (de_text X denv5))).
  { destruct only_cold_uses; [ | m_ret; reflexivity].
    exact
      (via_text _ (de_text X) _
         (fun t' => DEt.typing_env t' = DEt.typing_env (de_text X denv5))
         (text_de_mark_as_cold X HH denv5) (mark_as_cold_typing_env _)). }
  intros denv6 Hte6.
  m_any escapes. m_ret.
  cbn [SimplifyPort.Join_points.handler_env
       SimplifyPort.Join_points.is_single_inlinable_use
       SimplifyPort.Join_points.extra_params_and_args].
  split; [reflexivity | split; [reflexivity | ]].
  exists tenv4. split.
  - unfold denv_typing_env. rewrite Hte6, Hte5. exact Hte4.
  - apply (handler_shown tenv tenv4 params kinds Hnodup).
    exact
      (params_typed_then_none tenv tenv3 tenv4 params kinds Htyped3 Htyped4).
Qed.
