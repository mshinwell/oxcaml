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

(* The proof of the statement of SimplifyJoinPointsJoinSpec.v. Nothing
   here needs review but that the theorem has the statement of its
   name. Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of the statement are premises of the
   theorem.

   THE ORDER. 1. Lists. 2. The definition of no parameter. 3. The
   extra parameters, which are none, in the environment of a use and
   in those of all the uses. 4. The statement. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Common_subexpression_elimination Continuation_extra_params_and_args
  Continuation_use_kind Downwards_env Flambda2_types Lifted_constant_state
  List Name_occurrences Option Or_invalid Scope Symbol.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics SimplifyApplyContProofs SimplifyJoinEquationsProofs
  SimplifyJoinDefineProofs SimplifyJoinUseEnvProofs
  SimplifyJoinUnknownTypesProofs SimplifyJoinHandlerNoJoinProofs
  SimplifyJoinHandlerOneUseProofs SimplifyJoinPointsJoinSpec.
Import ListNotations.

Module DEt := SimplifyPort.env.Downwards_env.

(* ======================================================================== *)
(* 1. Lists                                                                 *)
(* ======================================================================== *)

(* A list whose element at each place is a function of the element at
   that place of another is the image of that other. *)
Lemma Forall2_image {A B : Type} (f : A -> B) (l : list A) (l' : list B) :
  Forall2 (fun a b => b = f a) l l' -> l' = map f l.
Proof.
  intro H. induction H as [ | a b l l' Hab _ IH]; [reflexivity | ].
  cbn [map]. rewrite Hab, IH. reflexivity.
Qed.

(* ======================================================================== *)
(* 2. The definition of no parameter                                        *)
(* ======================================================================== *)

(* [DE.define_parameters] of parameters that are none returns an
   environment with the typing environment of the one given. *)
Lemma define_no_parameter (R : readings) (X : expr_readings)
    (J : join_readings) (HP : parameters R X J) (HT : denv_texts X)
    (HF : folds) (extra : bool) (denv : SimplifyPort.decl.Downwards_env.t)
    (params' : SimplifyPort.decl.Bound_parameters.t) :
  params_of J params' = [] ->
  if_returns
    (SimplifyPort.decl.Downwards_env.define_parameters extra denv params')
    (fun denv' => denv_typing_env X denv' = denv_typing_env X denv).
Proof.
  intros Hnone. unfold denv_typing_env.
  apply
    (via_text _ (de_text X) _
       (fun t' => DEt.typing_env t' = DEt.typing_env (de_text X denv))
       (text_de_define_parameters X HT extra denv params')).
  unfold DEt.define_parameters.
  m_with (params_to_list R X J HP params') as bps Hbps.
  cbv beta in Hbps. subst bps. rewrite Hnone.
  apply (if_returns_weaken _ (fun t' => t' = de_text X denv) _);
    [ | intros t' ->; reflexivity].
  apply
    (fold_left_inv HF _ _ _ (de_text X denv) []
       (fun _ t' => t' = de_text X denv) eq_refl).
  intros pre rest a acc' Hsplit. destruct pre; discriminate Hsplit.
Qed.

(* ======================================================================== *)
(* 3. The extra parameters, which are none                                  *)
(* ======================================================================== *)

(* Where the extra parameters are none and the extra arguments answer
   "Ok" for the use, the function that brings them into the
   environment of a use returns the typing environment of that use,
   with its id and its kind. *)
Lemma no_extra_params_introduced_ok (R : readings) (X : expr_readings)
    (J : join_readings) (HP : parameters R X J) (HTE : typing_env_texts X)
    (HL : two_lists) (HPD : param_definitions J)
    (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (use_id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (kind : SimplifyPort.decl.Continuation_use_kind.t) :
  no_extra_params J extra ->
  if_returns
    (SimplifyPort.decl.Continuation_extra_params_and_args.extra_args extra)
    (fun args =>
       if_returns
         (SimplifyPort.decl.Apply_cont_rewrite_id.Map.find use_id args)
         (fun answer =>
            exists l, answer = SimplifyPort.decl.Or_invalid.Ok l)) ->
  if_returns
    (SimplifyPort.Join_points.introduce_extra_params_in_use_env extra
       (T3 denv use_id kind))
    (fun answer => answer = Some (T3 (denv_typing_env X denv) use_id kind)).
Proof.
  intros Hextra Hok. unfold no_extra_params in Hextra.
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
  refine
    (if_returns_match_exn _ _ _ _
       (fun answer => exists l, answer = SimplifyPort.decl.Or_invalid.Ok l) _
       (if_returns_bind _ _ _ _ Hok (fun args H => H)) _ _).
  - intro u. apply if_returns_never. intros n s a s'.
    apply fatal_errorf_args_never_returns.
  - intros extra_args [l ->].
    m_assoc. m_with Hextra as extra_params' Hnone'. cbv beta in Hnone'.
    m_assoc.
    m_with (params_to_list R X J HP extra_params') as bps Hbps.
    cbv beta in Hbps. subst bps. rewrite Hnone'.
    eapply if_returns_bind;
      [apply
         (fold_left2_inv HL _ _ _ _ (denv_typing_env X denv) [] l
            (fun _ _ te => te = denv_typing_env X denv) eq_refl)
      | intros te [_ Hte]; cbv beta in Hte; subst te; m_ret; reflexivity].
    intros pa ra pb rb a b acc' Hsplit. destruct pa; discriminate Hsplit.
Qed.

(* So the function that brings them into the fork's environment and
   into the environments of all the uses returns an environment with
   the typing environment of the fork's, and the typing environments
   of the uses. *)
Lemma no_extra_params_for_join (R : readings) (X : expr_readings)
    (J : join_readings) (HP : parameters R X J) (HT : denv_texts X)
    (HF : folds) (HL : two_lists) (HM : maps) (HTE : typing_env_texts X)
    (HPD : param_definitions J) (HJ : join_calls)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t
            SimplifyPort.decl.Apply_cont_rewrite_id.t
            SimplifyPort.decl.Continuation_use_kind.t))
    (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t) :
  no_extra_params J extra ->
  extra_args_ok extra use_envs ->
  if_returns
    (SimplifyPort.Join_points.introduce_extra_params_for_join denv use_envs
       extra)
    (fun answer =>
       denv_typing_env X (fst answer) = denv_typing_env X denv
       /\ snd answer = use_tes X use_envs).
Proof.
  intros Hextra Hok.
  unfold SimplifyPort.Join_points.introduce_extra_params_for_join.
  m_any none. destruct none.
  - (* No extra parameter and no extra argument at all. *)
    eapply if_returns_bind.
    + apply
        (map_inv HM _ _ _ use_envs
           (fun u t =>
              t
              = match u with
                | T3 denv_use id kind =>
                  T3 (denv_typing_env X denv_use) id kind
                end)).
      intros [denv_use id kind] _. cbv beta iota.
      m_with
        (via_text _ (fun te => te) _
           (fun te => te = denv_typing_env X denv_use)
           (text_de_typing_env X HTE denv_use) (if_returns_ret _ _ eq_refl))
        as te Hte.
      cbv beta in Hte. subst te. m_ret. reflexivity.
    + intros tes Htes. cbv beta in Htes. m_ret.
      split; [reflexivity | exact (Forall2_image _ _ _ Htes)].
  - (* The extra parameters, which are none, defined; then each use. *)
    m_with Hextra as extra_params Hnone. cbv beta in Hnone.
    m_with (define_no_parameter R X J HP HT HF true denv extra_params Hnone)
      as denv' Hdenv'.
    cbv beta in Hdenv'.
    eapply if_returns_bind.
    + apply
        (filter_map_inv HJ _ _ _ use_envs
           (fun u t =>
              t
              = match u with
                | T3 denv_use id kind =>
                  T3 (denv_typing_env X denv_use) id kind
                end)).
      intros [denv_use id kind] Hin.
      eapply if_returns_weaken;
        [exact
           (no_extra_params_introduced_ok R X J HP HTE HL HPD extra denv_use
              id kind Hextra (Hok denv_use id kind Hin))
        | ].
      intros r Hr. exists (T3 (denv_typing_env X denv_use) id kind).
      split; [exact Hr | reflexivity].
    + intros tes Htes. cbv beta in Htes. m_ret.
      split; [exact Hdenv' | exact (Forall2_image _ _ _ Htes)].
Qed.

(* ======================================================================== *)
(* 4. The statement                                                         *)
(* ======================================================================== *)

Theorem join_points_join : join_points_join_statement.
Proof.
  intros R X J HP HT HF HL HM HTE HPD HJ shown cut_after denv params' lifted
    use_envs extra Hextra Hok Hcse Hjoin.
  unfold cse_join_nothing in Hcse.
  destruct Hcse as (get_te & get_id & get_cse & Hgetters & Hcse).
  unfold join_answers in Hjoin.
  unfold SimplifyPort.Join_points.join.
  m_with Hjoin as definition_scope Hjoin1.
  m_with Hjoin1 as consts Hjoin2.
  (* The join of the equations of common subexpressions. *)
  m_assoc.
  m_with
    (via_text _ (fun te => te) _ (fun te => te = denv_typing_env X denv)
       (text_de_typing_env X HTE denv) (if_returns_ret _ _ eq_refl))
    as te Hte.
  cbv beta in Hte. subst te.
  unfold seq. m_assoc. m_assoc. m_any scope. m_assoc. m_any same.
  m_any asserted.
  m_assoc. m_with Hcse as cse Hcse1. cbv beta in Hcse1.
  (* The three getters of the text do on the uses what the three of
     the premise do: the claim takes the premise to the text's call. *)
  eapply if_returns_bind;
    [eapply (cse_join_getters HJ); [ | | | exact Hcse1]
    | intros cse_result Hnone].
  { intros [denv_use id kind] Hin.
    exact (proj1 (Hgetters denv_use id kind Hin)). }
  { intros [denv_use id kind] Hin n s.
    exact (proj1 (proj2 (Hgetters denv_use id kind Hin)) n s). }
  { intros [denv_use id kind] Hin.
    exact (proj2 (proj2 (Hgetters denv_use id kind Hin))). }
  cbv beta in Hnone. subst cse_result. cbv beta iota.
  m_pure.
  (* The extra parameters, which are none. *)
  m_with
    (no_extra_params_for_join R X J HP HT HF HL HM HTE HPD HJ denv use_envs
       extra Hextra Hok)
    as introduced Hintroduced.
  destruct introduced as [denv' tes]. cbn [fst snd] in Hintroduced.
  destruct Hintroduced as [Hdenv' Htes]. subst tes. cbv beta iota.
  m_pure.
  (* The join of typing environments. *)
  m_with Hjoin2 as cut Hjoin3. unfold join_answers_from in Hjoin3.
  m_assoc. m_with Hjoin3 as extra_params Hjoin4.
  m_assoc. m_with Hjoin4 as params2 Hjoin5.
  unfold join_call_answers in Hjoin5.
  m_assoc.
  m_with
    (via_text _ (fun te => te) _ (fun te => te = denv_typing_env X denv')
       (text_de_typing_env X HTE denv') (if_returns_ret _ _ eq_refl))
    as te Hte.
  cbv beta in Hte. subst te. rewrite Hdenv'.
  m_with Hjoin5 as answer Hanswer.
  destruct answer as [handler_te analysis]. cbn [fst snd] in Hanswer.
  destruct Hanswer as (Hno & target & Hreads & Hshown). subst analysis.
  cbv beta iota. m_pure.
  (* The answer, set as the typing environment. *)
  m_assoc.
  m_with
    (via_text _ (de_text X) _ (fun t' => DEt.typing_env t' = handler_te)
       (text_de_with_typing_env X HTE denv' handler_te)
       (with_typing_env_typing_env _ _))
    as denv4 Hte4.
  cbv beta in Hte4. m_pure. m_pure. m_ret.
  split; [reflexivity | split; [reflexivity | ]].
  exists target. split; [ | exact Hshown].
  unfold denv_typing_env. rewrite Hte4. exact Hreads.
Qed.
