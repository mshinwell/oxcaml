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

(* The proof of the statement of SimplifyJoinHandlerOneUseMadeSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. Nothing is assumed in this file: the readings, the groups
   of contracts and the premises of the statement are premises of the
   theorem.

   IT IS THE PROOF OF [compute_handler_env_one_use]
   (SimplifyJoinHandlerOneUseProofs.v) WRITTEN AGAIN, STEP FOR STEP,
   WITH ANOTHER LAST STEP: there the environment of the use, which
   has [use_made], is taken to [one_use_made] by a lemma; here
   [use_made] is the conclusion. The lemmas of that file about the
   setters and about the extra parameters are used by their names. *)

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
  SimplifyJoinHandlerOneUseProofs SimplifyJoinHandlerOneUseMadeSpec.
Import ListNotations.

Theorem handler_env_made_of_one_use : handler_env_made_of_one_use_statement.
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
  - exact Hmade.
Qed.
