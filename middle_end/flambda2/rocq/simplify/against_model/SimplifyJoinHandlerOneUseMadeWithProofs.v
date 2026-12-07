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

(* The proof of the statement of SimplifyJoinHandlerOneUseMadeWithSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. Nothing is assumed in this file: the readings, the groups
   of contracts and the premises of the statement are premises of the
   theorem.

   IT IS THE PROOF OF [handler_env_made_of_one_use]
   (SimplifyJoinHandlerOneUseMadeProofs.v) WRITTEN AGAIN, STEP FOR
   STEP, WITH ANOTHER LAST STEP: after DE.add_lifted_constant_state,
   the environment has a reading [tenv''], which is a reading [tenv']
   of the environment of the use with the symbols added, and
   [use_made_with_symbols] takes [use_made] of [tenv'] to
   [use_made_with] of [tenv'']. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaInlineProofs FlambdaPrimitiveSpec FlambdaClosuresSpec
  FlambdaSubkindSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvRefinementProofs FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaMeetEnvProofs FlambdaJoinSpec FlambdaJoinProofs.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points Simplify.env.Downwards_env
  Simplify.env.One_continuation_use.
From Simplify.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Flambda2_types Inlining_history Inlining_state Lifted_constant_state List
  One_continuation_use Or_invalid Replay_history Scope.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics SimplifyApplyContProofs SimplifyJoinEquationsProofs
  SimplifyJoinDefineProofs FlambdaModelExitsSpec FlambdaModelJoinExitsSpec
  FlambdaModelTagsSpec SimplifyJoinUseEnvSpec SimplifyJoinUseEnvProofs
  SimplifyJoinUnknownTypesProofs SimplifyJoinHandlerNoJoinProofs
  SimplifyJoinHandlerOneUseProofs SimplifyJoinHandlerOneUseMadeSpec
  SimplifyJoinHandlerOneUseMadeWithSpec.
Import ListNotations.

(* If [typing_env_fits] holds of an environment, every name that has a
   type in it is bound. *)
Lemma lookup_mem (tenv : Typing_env.t) (n : name) (ty : flambda_type)
    (bt : Binding_time.With_name_mode.t) :
  typing_env_fits tenv ->
  Keyed.lookup name_eqb n (Typing_env.names_to_types tenv) = Some (ty, bt) ->
  Typing_env.mem None tenv n = true.
Proof.
  intros Hfits Hl.
  destruct (invariant_names tenv (proj1 Hfits)) as (_ & Hsymbols & _).
  destruct n as [x | s].
  - apply mem_var_lookup. exists ty, bt. exact Hl.
  - exact (Hsymbols s ty bt Hl).
Qed.

(* The last step: the environment of the use with the symbols added. *)
Lemma use_made_with_symbols
    (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv_use : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (symbols : list (symbol * flambda_type)) (tenv' tenv'' : Typing_env.t) :
  use_made good tenv_use params kinds args tenv' ->
  symbols_added tenv' tenv'' symbols ->
  (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
     good tenv statics valuation ->
     forall valuation' : env, symbols_hold symbols statics valuation') ->
  use_made_with good tenv_use params [] kinds args symbols tenv''.
Proof.
  intros (Hkept & Hnames & Hsimples & Hshown)
    (Hkept2 & Hsame & Hnames2 & Hnew & Haliases & Hbottom & Hsimples2) Hhold.
  unfold use_made_with. rewrite app_nil_r.
  split; [exact (typing_env_kept_trans _ _ _ Hkept Hkept2) | ].
  split; [intros n; rewrite Hnames2, Hnames; tauto | ].
  split; [intros s; rewrite Hsimples2, Hsimples; tauto | ].
  intros metadata Hk Hs statics vars_use valuation vs valuation' Hstart
    Heval Hkinds Hsub Hrange Hbind.
  destruct (Hshown metadata Hk Hs statics vars_use valuation vs valuation'
              Hstart Heval Hkinds Hsub Hrange Hbind)
    as (valuation_use & Hagree & Hsat & Hgood_use).
  assert (Hsym : symbols_hold symbols statics valuation_use).
  { destruct Hstart as (_ & _ & _ & Hgood).
    exact (Hhold _ _ _ Hgood valuation_use). }
  (* What a name has in the new environment. *)
  assert (Hlook :
    forall (n : name) (ty : flambda_type)
      (bt : Binding_time.With_name_mode.t),
      Keyed.lookup name_eqb n (Typing_env.names_to_types tenv'')
      = Some (ty, bt) ->
      Keyed.lookup name_eqb n (Typing_env.names_to_types tenv')
      = Some (ty, bt)
      \/ exists s : symbol, n = Name_symbol s /\ In (s, ty) symbols).
  { intros n ty bt Hl.
    destruct (Typing_env.mem None tenv' n) eqn:Hm.
    - left. rewrite <- (Hsame n Hm). exact Hl.
    - right.
      assert (Hm2 := lookup_mem _ _ _ _ (proj1 Hkept2) Hl).
      apply Hnames2 in Hm2.
      destruct Hm2 as [Hm2 | (s & ty' & Hin & ->)]; [congruence | ].
      exists s. destruct (Hnew s ty' Hin Hm) as (bt' & Hl').
      rewrite Hl in Hl'. injection Hl' as -> _.
      split; [reflexivity | exact Hin]. }
  exists valuation_use. split; [exact Hagree | split].
  - unfold typing_env_satisfied_strictly, typing_env_satisfied_but in *.
    destruct Hsat as (Hb & Htypes & Hal).
    split; [rewrite Hbottom; exact Hb | split].
    + intros n ty bt v Hl Hv.
      destruct (Hlook n ty bt Hl) as [Hl' | (s & -> & Hin)].
      * exact (Htypes n ty bt v Hl' Hv).
      * unfold has_type_unless. right.
        destruct (Hsym s ty Hin) as ((v' & Hv' & Hty) & _).
        rewrite Hv in Hv'. injection Hv' as <-. exact Hty.
    + rewrite Haliases. exact Hal.
  - unfold use_good in *.
    destruct Hgood_use as (Hstatics & Htags & Hstatics_range & Hvars).
    split; [exact Hstatics | split].
    + intros n ty bt Hl.
      destruct (Hlook n ty bt Hl) as [Hl' | (s & -> & Hin)].
      * exact (Htags n ty bt Hl').
      * exact (proj2 (Hsym s ty Hin)).
    + split; [exact Hstatics_range | ].
      intros x Hx. apply Hvars. apply Hnames2 in Hx.
      destruct Hx as [Hx | (s & ty & _ & Heq)]; [exact Hx | discriminate].
Qed.

Theorem handler_env_made_of_one_use_with_symbols : handler_env_made_of_one_use_with_symbols_statement.
Proof.
  intros R X J HE HP HD HV HT HF HU HUD HL HTE HS HPD good Hgood symbols
    Hhold replay cut_after use env_at_fork lifted params' extra tenv_use args
    params kinds Huse Hparams Hinputs Hasks Hinl Hextra Hone.
  unfold use_inlinable in Hinl. unfold one_use_asks_symbols in Hone.
  unfold Simplify.Join_points.compute_handler_env.
  cbv beta iota zeta. unfold and_then. cbn [negb]. cbv beta iota.
  (* The guard: the use is inlinable. *)
  m_assoc. m_with Hinl as use_kind Hkind. cbv beta in Hkind. subst use_kind.
  cbv beta iota. m_pure.
  (* The environment of the use. *)
  m_with
    (if_returns_both _ _ _
       (compute_use_env_with_ids R X J HE HP HD HV HT HF HU HUD good Hgood
          replay false params' use tenv_use args params kinds Huse Hparams
          Hinputs Hasks)
       Hone)
    as made [Hmade Hone1].
  destruct made as [denv1 use_id use_kind]. cbv beta iota in Hmade, Hone1.
  destruct Hmade as (tenv' & Hte' & Hmade).
  m_pure.
  (* The extra parameters, which are none. *)
  m_assoc.
  m_with
    (no_extra_params_introduced R X J HP HTE HL HPD extra denv1 use_id
       use_kind Hextra)
    as answer Hanswer.
  destruct answer as [[te id' kind'] | ];
    [ | eapply if_returns_bind;
        [apply (if_returns_never _ (fun _ => False)); intros n s a s';
         apply fatal_errorf_args_never_returns
        | intros u []]].
  cbv beta iota in Hanswer. subst te. cbv beta iota. m_pure.
  (* The typing environment set, and the lifted constants. *)
  m_with
    (if_returns_both _ _ _
       (via_text _ (de_text X) _
          (fun t' => DEt.typing_env t' = denv_typing_env X denv1)
          (text_de_with_typing_env X HTE denv1 _)
          (with_typing_env_typing_env _ _))
       Hone1)
    as denv2 [Hte2 Hone2].
  cbv beta in Hte2.
  m_with Hone2 as denv3 Hadds.
  destruct (Hadds tenv') as (tenv'' & Hread3 & Hadded).
  { unfold denv_typing_env. rewrite Hte2. exact Hte'. }
  (* The four fields taken from the environment of the fork. *)
  m_assoc. m_any inlining_state.
  m_with
    (via_text _ (de_text X) _
       (fun t' => DEt.typing_env t' = DEt.typing_env (de_text X denv3))
       (text_de_set_inlining_state X HS denv3 inlining_state)
       (set_inlining_state_typing_env _ _))
    as denv4 Hte4.
  cbv beta in Hte4.
  m_assoc. m_any tracker.
  m_with
    (via_text _ (de_text X) _
       (fun t' => DEt.typing_env t' = DEt.typing_env (de_text X denv4))
       (text_de_set_inlining_history_tracker X HS tracker denv4)
       (set_inlining_history_tracker_typing_env _ _))
    as denv5 Hte5.
  cbv beta in Hte5.
  m_with
    (via_text _ (de_text X) _
       (fun t' => DEt.typing_env t' = DEt.typing_env (de_text X denv5))
       (text_de_set_inlined_debuginfo X HS denv5 env_at_fork)
       (set_inlined_debuginfo_typing_env _ _))
    as denv6 Hte6.
  cbv beta in Hte6.
  m_assoc. m_any at_unit_toplevel.
  m_with
    (via_text _ (de_text X) _
       (fun t' => DEt.typing_env t' = DEt.typing_env (de_text X denv6))
       (text_de_set_at_unit_toplevel_state X HS denv6 at_unit_toplevel)
       (set_at_unit_toplevel_state_typing_env _ _))
    as denv7 Hte7.
  cbv beta in Hte7.
  m_ret.
  cbn [Simplify.Join_points.handler_env
       Simplify.Join_points.is_single_inlinable_use
       Simplify.Join_points.extra_params_and_args].
  split; [reflexivity | split; [reflexivity | ]].
  exists tenv''. split.
  - unfold denv_typing_env. rewrite Hte7, Hte6, Hte5, Hte4. exact Hread3.
  - exact (use_made_with_symbols good tenv_use params kinds args symbols
             tenv' tenv'' Hmade Hadded Hhold).
Qed.
