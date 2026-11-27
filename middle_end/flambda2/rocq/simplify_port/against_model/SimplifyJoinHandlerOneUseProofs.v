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

(* The proof of the statement of SimplifyJoinHandlerOneUseSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. Nothing is assumed in this file: the readings, the groups
   of contracts and the premises of the statement are premises of the
   theorem.

   THE ORDER. 1. The application starts the handler, in the model. 2.
   Texts: the setters. 3. The extra parameters, which are none. 4. The
   statement. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaMapProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaApplyProofs FlambdaPrimitiveSpec FlambdaClosuresSpec
  FlambdaSubkindSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvRefinementProofs FlambdaMeetSpec
  FlambdaMeetKeepsSpec FlambdaJoinSpec FlambdaJoinProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env
  SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Flambda2_types Inlining_history Inlining_state Lifted_constant_state List
  One_continuation_use Or_invalid Replay_history Scope.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics SimplifyApplyContProofs SimplifyJoinEquationsProofs
  SimplifyJoinDefineProofs FlambdaModelExitsSpec SimplifyJoinUseEnvProofs
  SimplifyJoinUnknownTypesProofs SimplifyJoinHandlerNoJoinProofs
  SimplifyJoinHandlerOneUseSpec.
Import ListNotations.

Module DEt := SimplifyPort.env.Downwards_env.

(* ======================================================================== *)
(* 1. The application starts the handler                                    *)
(* ======================================================================== *)

(* An environment that is shown of a use, with the names and the
   simples in terms of the use and the parameters, is one under which
   the application starts the handler. *)
Lemma application_shown (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv_use target : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple) :
  NoDup params ->
  use_made good tenv_use params kinds args target ->
  one_use_made good tenv_use params kinds args target.
Proof.
  intros Hnodup (Hkept & Hnames & Hterms & Hshown).
  split; [exact Hkept | split; [exact Hnames | split; [exact Hterms | ]]].
  intros metadata Hmk Hmsk statics vars valuation vs handler_vars Hstarts
    Heval Hkinds Hsub Hrange Hbind_vars.
  pose proof Hstarts as (Hbound & Hsat & Hagrees & Hg).
  destruct (bind_params_some params vs valuation) as [valuation' Hbind].
  { symmetry.
    exact (bind_params_length params vs vars handler_vars Hbind_vars). }
  destruct
    (Hshown metadata Hmk Hmsk statics vars valuation vs valuation' Hstarts
       Heval Hkinds Hsub Hrange Hbind)
    as (valuation_use & Hagree & Hsat_u & Hgood_u).
  cbn [fst snd] in Hagree.
  assert
    (Hterm :
       forall x : variable,
         in_scope_in_terms target x ->
         In x params \/ in_scope_in_terms tenv_use x).
  { intros x Hx.
    change
      (Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) target
         (Var x)
       = true)
      in Hx.
    apply (proj1 (Hterms (Var x))) in Hx.
    destruct Hx as [(y & Hy & Heq) | Hx]; [left | right; exact Hx].
    injection Heq as ->. exact Hy. }
  exists valuation_use. split; [ | split; [exact Hsat_u | split]].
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
  - intros x Hx.
    assert (Hk : knows tenv_use x \/ among x params = true).
    { destruct (Hterm x Hx) as [Hin | Hx'].
      - right. exact (proj2 (among_In x params) Hin).
      - left. exact (in_scope_in_terms_knows tenv_use x Hx'). }
    rewrite (Hagree x Hk).
    apply
      (bind_params_same params vs valuation vars valuation' handler_vars x
         Hbind Hbind_vars).
    destruct (Hterm x Hx) as [Hin | Hx'];
      [left; exact Hin | right; exact (Hagrees x Hx')].
  - exact Hgood_u.
Qed.

(* ======================================================================== *)
(* 2. Texts                                                                 *)
(* ======================================================================== *)

(* The setting of a typing environment returns a record with it. *)
Lemma with_typing_env_typing_env (t : DEt.t) (te : T.Typing_env.t) :
  if_returns (DEt.with_typing_env t te) (fun t' => DEt.typing_env t' = te).
Proof. unfold DEt.with_typing_env. m_ret. reflexivity. Qed.

(* Each of the four setters returns a record with the typing
   environment of the record given. *)
Lemma set_inlining_state_typing_env (t : DEt.t)
    (inlining_state : SimplifyPort.decl.Inlining_state.t) :
  if_returns (DEt.set_inlining_state t inlining_state)
    (fun t' => DEt.typing_env t' = DEt.typing_env t).
Proof. unfold DEt.set_inlining_state. m_ret. reflexivity. Qed.

Lemma set_inlining_history_tracker_typing_env
    (tracker : SimplifyPort.decl.Inlining_history.Tracker.t) (t : DEt.t) :
  if_returns (DEt.set_inlining_history_tracker tracker t)
    (fun t' => DEt.typing_env t' = DEt.typing_env t).
Proof. unfold DEt.set_inlining_history_tracker. m_ret. reflexivity. Qed.

Lemma set_inlined_debuginfo_typing_env (t from : DEt.t) :
  if_returns (DEt.set_inlined_debuginfo t from)
    (fun t' => DEt.typing_env t' = DEt.typing_env t).
Proof. unfold DEt.set_inlined_debuginfo. m_ret. reflexivity. Qed.

Lemma set_at_unit_toplevel_state_typing_env (t : DEt.t)
    (at_unit_toplevel : bool) :
  if_returns (DEt.set_at_unit_toplevel_state t at_unit_toplevel)
    (fun t' => DEt.typing_env t' = DEt.typing_env t).
Proof. unfold DEt.set_at_unit_toplevel_state. m_ret. reflexivity. Qed.

(* ======================================================================== *)
(* 3. The extra parameters, which are none                                  *)
(* ======================================================================== *)

(* Where the extra parameters are none, the function that brings them
   into the environment of a use, if it returns an environment,
   returns the typing environment of that use. *)
Lemma no_extra_params_introduced (R : readings) (X : expr_readings)
    (J : join_readings) (HP : parameters R X J) (HTE : typing_env_texts X)
    (HL : two_lists) (HPD : param_definitions J)
    (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (use_id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (kind : SimplifyPort.decl.Continuation_use_kind.t) :
  no_extra_params J extra ->
  if_returns
    (SimplifyPort.Join_points.introduce_extra_params_in_use_env extra
       (T3 denv use_id kind))
    (fun answer =>
       match answer with
       | Some (T3 te _ _) => te = denv_typing_env X denv
       | None => True
       end).
Proof.
  intros Hextra. unfold no_extra_params in Hextra.
  unfold SimplifyPort.Join_points.introduce_extra_params_in_use_env.
  cbv beta iota.
  m_with
    (via_text _ (fun te => te) _ (fun te => te = denv_typing_env X denv)
       (text_de_typing_env X HTE denv) (if_returns_ret _ _ eq_refl))
    as te Hte.
  cbv beta in Hte. subst te.
  m_assoc. m_with Hextra as extra_params Hnone. cbv beta in Hnone.
  m_with
    (definitions_of_no_param J HPD (denv_typing_env X denv) extra_params
       Hnone)
    as te1 Hte1.
  cbv beta in Hte1. subst te1.
  refine (if_returns_match_exn _ _ _ _ (fun _ => True) _ _ _ _).
  - apply if_returns_any. intro. exact I.
  - intro u. apply if_returns_never. intros n s a s'.
    apply fatal_errorf_args_never_returns.
  - intros extra_args _. destruct extra_args as [extra_args | ].
    + m_assoc. m_with Hextra as extra_params' Hnone'. cbv beta in Hnone'.
      m_assoc.
      m_with (params_to_list R X J HP extra_params') as l Hl.
      cbv beta in Hl. subst l. rewrite Hnone'.
      eapply if_returns_bind;
        [apply
           (fold_left2_inv HL _ _ _ _ (denv_typing_env X denv) [] extra_args
              (fun _ _ te => te = denv_typing_env X denv) eq_refl)
        | intros te [_ Hte]; cbv beta in Hte; subst te; m_ret; reflexivity].
      intros pa ra pb rb a b acc' Hsplit. destruct pa; discriminate Hsplit.
    + m_ret. exact I.
Qed.

(* ======================================================================== *)
(* 4. The statement                                                         *)
(* ======================================================================== *)

Theorem compute_handler_env_one_use : compute_handler_env_one_use_statement.
Proof.
  intros R X J HE HP HD HV HT HF HU HUD HL HTE HS HPD good Hgood replay
    cut_after use env_at_fork lifted params' extra tenv_use args params kinds
    Huse Hparams Hinputs Hasks Hinl Hextra Hone.
  unfold use_inlinable in Hinl. unfold one_use_asks in Hone.
  unfold SimplifyPort.Join_points.compute_handler_env.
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
  m_with Hone2 as denv3 Hsame.
  assert (Hread3 : env_reads R (denv_typing_env X denv3) tenv').
  { apply Hsame. unfold denv_typing_env. rewrite Hte2. exact Hte'. }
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
  cbn [SimplifyPort.Join_points.handler_env
       SimplifyPort.Join_points.is_single_inlinable_use
       SimplifyPort.Join_points.extra_params_and_args].
  split; [reflexivity | split; [reflexivity | ]].
  exists tenv'. split.
  - unfold denv_typing_env. rewrite Hte7, Hte6, Hte5, Hte4. exact Hread3.
  - destruct Hinputs as (_ & Hnodup & _).
    exact
      (application_shown good tenv_use tenv' params kinds args Hnodup Hmade).
Qed.
