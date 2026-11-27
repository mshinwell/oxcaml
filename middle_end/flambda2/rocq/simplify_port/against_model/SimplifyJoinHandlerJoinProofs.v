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

(* The proof of the statement of SimplifyJoinHandlerJoinSpec.v.
   Nothing here needs review but that the theorem has the statement
   of its name. Nothing is assumed in this file: the readings, the
   groups of contracts and the premises of the statement are premises
   of the theorem.

   THE ORDER. 1. A property for every value of another thing. 2. The
   environments made for the uses, and those that the function of the
   text may return. 3. The statement: the case that starts from the
   environment of the fork, once, for any uses, BY CASES ON WHAT THE
   FLAG READS AS (a join; no join); then the three forms of the list
   of the uses. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env
  SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Flambda_features Lifted_constant_state List One_continuation_use
  Replay_history Scope Target_system.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics SimplifyJoinEquationsProofs SimplifyJoinDefineProofs
  SimplifyJoinUseEnvProofs SimplifyJoinUnknownTypesProofs
  SimplifyJoinHandlerNoJoinProofs SimplifyJoinHandlerOneUseProofs
  SimplifyJoinPointsJoinProofs SimplifyJoinHandlerJoinSpec.
Import ListNotations.

Module DEt := SimplifyPort.env.Downwards_env.

(* ======================================================================== *)
(* 1. A property for every value of another thing                           *)
(* ======================================================================== *)

(* What holds of what a computation returns, for each value of another
   thing, holds of it for all of them together. *)
Lemma if_returns_forall {A B : Type} (m : M A) (Q : B -> A -> Prop) :
  (forall b : B, if_returns m (Q b)) ->
  if_returns m (fun a => forall b : B, Q b a).
Proof.
  intros H n s. unfold wp, ends.
  destruct (run m n s) as [a s' | e s' | ] eqn:E; [ | exact I | exact I].
  intro b. specialize (H b n s). unfold wp, ends in H. rewrite E in H.
  exact H.
Qed.

(* ======================================================================== *)
(* 2. The environments made for the uses                                    *)
(* ======================================================================== *)

(* What the environment made for one use has: of every application
   that the use reads as and whose inputs fit, IF THE CALLS FOR THE
   USE ARE ASKED WHAT THE STATEMENT OF THE ENVIRONMENT OF A USE ASKS,
   it reads as an environment made of that application. (The premise
   about the calls is under the property, so that it is needed only
   where the join is made.) *)
Definition use_env_made (R : readings) (X : expr_readings)
    (J : join_readings)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (use : SimplifyPort.decl.One_continuation_use.t)
    (u :
       tuple3 SimplifyPort.decl.Downwards_env.t
         SimplifyPort.decl.Apply_cont_rewrite_id.t
         SimplifyPort.decl.Continuation_use_kind.t)
    : Prop :=
  forall application : Typing_env.t * list simple,
    use_reads R X use application ->
    use_inputs_fit R (fst application) params kinds (snd application)
      (SimplifyPort.env.One_continuation_use.arg_types (ocu_text X use)) ->
    use_asks R X J None params' use ->
    exists use_m : Typing_env.t,
      match u with
      | T3 denv_use _ _ => env_reads R (denv_typing_env X denv_use) use_m
      end
      /\ use_made good (fst application) params kinds (snd application) use_m.

(* The theorem of the environment of a use gives it. *)
Lemma use_env_made_shown (R : readings) (X : expr_readings)
    (J : join_readings) (HE : environments R (name_of J) (subkind_of X))
    (HP : parameters R X J)
    (HD : definitions R (name_of J) (var_of J) kind_of)
    (HV : parameter_variables J) (HT : denv_texts X) (HF : folds)
    (HU : use_texts X) (HUD : use_denv_texts X)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (Hgood :
       forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
         good tenv statics valuation -> use_good tenv statics valuation)
    (is_recursive : bool) (params' : SimplifyPort.decl.Bound_parameters.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (use : SimplifyPort.decl.One_continuation_use.t) :
  params_read X J params' params kinds ->
  if_returns
    (SimplifyPort.Join_points.compute_use_env_with_ids None is_recursive
       params' use)
    (use_env_made R X J good params' params kinds use).
Proof.
  intros Hparams. unfold use_env_made.
  apply if_returns_forall. intros [tenv_use args]. cbn [fst snd].
  apply if_returns_under. intro Hreads.
  apply if_returns_under. intro Hfit.
  apply if_returns_under. intro Hasks.
  m_weaken
    (compute_use_env_with_ids R X J HE HP HD HV HT HF HU HUD good Hgood None
       is_recursive params' use tenv_use args params kinds Hreads Hparams
       Hfit Hasks)
    as u Hu.
  destruct u as [denv' id kind]. exact Hu.
Qed.

(* The environments made for all the uses, with their applications. *)
Lemma use_envs_made (R : readings) (X : expr_readings) (J : join_readings)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind)) :
  forall (uses : list SimplifyPort.decl.One_continuation_use.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t
            SimplifyPort.decl.Apply_cont_rewrite_id.t
            SimplifyPort.decl.Continuation_use_kind.t))
    (applications : list (Typing_env.t * list simple)),
    Forall2 (use_env_made R X J good params' params kinds) uses use_envs ->
    uses_fit R X J params' params kinds uses applications ->
    exists use_ms : list Typing_env.t,
      use_envs_read R X use_envs use_ms
      /\ Forall2
           (fun application use_m =>
              use_made good (fst application) params kinds (snd application)
                use_m)
           applications use_ms.
Proof.
  intros uses use_envs applications H. revert applications.
  unfold use_envs_read, uses_fit.
  induction H as [ | use u uses use_envs Hmade _ IH];
    intros applications Hfit.
  - inversion Hfit; subst. exists []. split; constructor.
  - inversion Hfit
      as [ | use0 application uses0 applications0 (Hreads & Hinputs & Hask)
             Hrest];
      subst.
    destruct (Hmade application Hreads Hinputs Hask)
      as (use_m & Hread & Hm).
    destruct (IH applications0 Hrest) as (use_ms & Hreads' & Hms).
    exists (use_m :: use_ms).
    split; constructor; assumption.
Qed.

(* AN ENVIRONMENT THAT THE FUNCTION OF THE TEXT MAY RETURN FOR A USE:
   it has every property that holds of what the function returns,
   wherever it returns. *)
Definition use_env_answered (is_recursive : bool)
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (use : SimplifyPort.decl.One_continuation_use.t)
    (u :
       tuple3 SimplifyPort.decl.Downwards_env.t
         SimplifyPort.decl.Apply_cont_rewrite_id.t
         SimplifyPort.decl.Continuation_use_kind.t)
    : Prop :=
  forall
    Q :
      tuple3 SimplifyPort.decl.Downwards_env.t
        SimplifyPort.decl.Apply_cont_rewrite_id.t
        SimplifyPort.decl.Continuation_use_kind.t ->
      Prop,
    if_returns
      (SimplifyPort.Join_points.compute_use_env_with_ids None is_recursive
         params' use)
      Q ->
    Q u.

(* What is asked of the environments made for the uses
   ([use_envs_ask]) holds of environments that the function may
   return, use by use. *)
Lemma use_envs_asked (is_recursive : bool)
    (params' : SimplifyPort.decl.Bound_parameters.t) :
  forall (uses : list SimplifyPort.decl.One_continuation_use.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t
            SimplifyPort.decl.Apply_cont_rewrite_id.t
            SimplifyPort.decl.Continuation_use_kind.t))
    (asked :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t
            SimplifyPort.decl.Apply_cont_rewrite_id.t
            SimplifyPort.decl.Continuation_use_kind.t) ->
       Prop),
    Forall2 (use_env_answered is_recursive params') uses use_envs ->
    use_envs_ask is_recursive params' uses asked -> asked use_envs.
Proof.
  induction uses as [ | use uses IH]; intros use_envs asked H Hask.
  - inversion H; subst. exact Hask.
  - inversion H as [ | use0 u uses0 us Hu Hrest]; subst.
    cbn [use_envs_ask] in Hask.
    exact (IH us (fun us' => asked (u :: us')) Hrest (Hu _ Hask)).
Qed.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

Theorem compute_handler_env_at_fork : compute_handler_env_at_fork_statement.
Proof.
  intros R X J HE HP HD HV HT HF HU HUD HL HM HH HTE HPD HJ HC HUT good Hgood
    joined replay cut_after uses is_recursive env_at_fork lifted params'
    extra tenv params kinds applications Hread Hparams Hfits Hnodup Hfresh
    Hnot Hextra Hasks.
  unfold handler_asks in Hasks. unfold no_extra_params in Hextra.
  unfold SimplifyPort.Join_points.compute_handler_env.
  (* THE CASE THAT STARTS FROM THE ENVIRONMENT OF THE FORK, for any
     uses: the text has it once, as a local function; it is taken here
     from the branch of no use. *)
  match goal with
  | |- if_returns (match uses with | [] => ?general | _ :: _ => _ end) ?Q0 =>
    assert (Hgeneral : if_returns general Q0)
  end.
  {
    (* The environments of the uses. *)
    eapply if_returns_bind;
      [apply
         (map_inv HM _ _ _ uses
            (fun use u =>
               use_env_made R X J good params' params kinds use u
               /\ use_env_answered is_recursive params' use u))
      | intros use_envs Hall].
    { intros use _. cbv beta. unfold use_env_answered.
      apply if_returns_both;
        [exact
           (use_env_made_shown R X J HE HP HD HV HT HF HU HUD good Hgood
              is_recursive params' params kinds use Hparams)
        | apply if_returns_every]. }
    assert
      (Henvs :
         Forall2 (use_env_made R X J good params' params kinds) uses
           use_envs).
    { revert Hall. apply Forall2_impl. intros use u H. exact (proj1 H). }
    assert
      (Hanswered :
         Forall2 (use_env_answered is_recursive params') uses use_envs).
    { revert Hall. apply Forall2_impl. intros use u H. exact (proj2 H). }
    assert (Hlen : Datatypes.length uses = Datatypes.length use_envs).
    { exact (Forall2_length Hall). }
    pose proof
      (use_envs_asked is_recursive params' uses use_envs _ Hanswered Hasks)
      as Hasks1.
    cbv beta in Hasks1.
    (* The replay history and the lifted constants. *)
    m_with
      (if_returns_both _ _ _
         (via_text _ (de_text X) _
            (fun t' =>
               DEt.typing_env t' = DEt.typing_env (de_text X env_at_fork))
            (text_de_with_replay_history X HUD replay env_at_fork)
            (with_replay_history_typing_env replay _))
         Hasks1)
      as denv1 [Hte1 Hasks2].
    cbv beta in Hte1.
    m_with Hasks2 as denv2 (Hsame & Hfew & Hmany).
    assert (Hread2 : env_reads R (denv_typing_env X denv2) tenv).
    { apply Hsame. unfold denv_typing_env. rewrite Hte1. exact Hread. }
    (* THE FLAG, or the number of the uses: what is asked on the side
       that is taken. *)
    apply
      (if_returns_bind _ _
         (fun should : bool =>
            (should = true ->
             join_side R X J cut_after denv2 lifted params' extra uses
               use_envs params kinds applications joined)
            /\ (should = false ->
                2 <= Datatypes.length uses
                /\ no_join_side R X J denv2 params'))).
    { destruct use_envs as [ | e1 [ | e2 es]].
      - m_any flag. m_ret. cbv beta iota. rewrite orb_true_r.
        split; [intros _; apply Hfew; rewrite Hlen; cbn; lia | ].
        intro Hf. discriminate Hf.
      - m_any flag. m_ret. cbv beta iota. rewrite orb_true_r.
        split; [intros _; apply Hfew; rewrite Hlen; cbn; lia | ].
        intro Hf. discriminate Hf.
      - assert (Hmore : 2 <= Datatypes.length uses).
        { rewrite Hlen. cbn. lia. }
        m_with (Hmany Hmore) as flag [Hon Hoff]. m_ret. cbv beta iota.
        rewrite orb_false_r.
        split; [exact Hon | intro Hf; exact (conj Hmore (Hoff Hf))]. }
    intros should [Hon Hoff]. destruct should; cbv beta iota.
    - (* A JOIN IS MADE. The parameters defined at the fork, then the
         join. *)
      destruct (Hon eq_refl) as [Huses Hasks3].
      destruct
        (use_envs_made R X J good params' params kinds uses use_envs
           applications Henvs Huses)
        as (use_ms & Hread_ms & Hmade_ms).
      m_assoc.
      m_with
        (if_returns_both _ _ _
           (define_parameters R X J HD HP HV HT HF false denv2 params' tenv
              params kinds Hread2 Hparams Hfits Hnodup Hfresh)
           Hasks3)
        as denv3 [(source & Hsource & Hdefined) (Hok & Hcse & Hjoin)].
      eapply if_returns_bind;
        [apply (record_call_returns HC);
         exact
           (join_points_join R X J HP HT HF HL HM HTE HPD HJ _ cut_after
              denv3 params' lifted use_envs extra Hextra Hok Hcse Hjoin)
        | intros result Hresult].
      destruct result as [handler_denv analysis extra'].
      cbv beta iota in Hresult.
      destruct Hresult as (Hno & Hextra' & target & Htarget & Hjoined).
      subst analysis extra'. cbv beta iota.
      (* The join analysis and the mark of a cold handler. *)
      m_with
        (via_text _ (de_text X) _
           (fun t' =>
              DEt.typing_env t' = DEt.typing_env (de_text X handler_denv))
           (text_de_with_join_analysis X HH None handler_denv)
           (with_join_analysis_typing_env None _))
        as denv5 Hte5.
      cbv beta in Hte5.
      m_any only_cold_uses.
      apply
        (if_returns_bind _ _
           (fun denv6 : SimplifyPort.decl.Downwards_env.t =>
              DEt.typing_env (de_text X denv6)
              = DEt.typing_env (de_text X denv5))).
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
      exists target. split.
      + unfold denv_typing_env. rewrite Hte6, Hte5. exact Htarget.
      + right. exists source, use_ms.
        split; [exact Hdefined | split; [exact Hmade_ms | ]].
        exact (Hjoined source use_ms Hsource Hread_ms).
    - (* NO JOIN IS MADE. The parameters at the unknown types, then
         the extra parameters, which are none. *)
      destruct (Hoff eq_refl) as [Hmore [Hwidth Hasks3]].
      assert
        (Hwidth' :
           params <> [] ->
           DEt.machine_width (de_text X denv2)
           = SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four).
      { intro Hne. apply Hwidth. intro Hnil. apply Hne.
        rewrite (proj1 Hparams), Hnil. reflexivity. }
      m_assoc.
      m_with
        (add_parameters_unknown_types R X J HE HP HD HV HUT HL false denv2
           params' tenv params kinds Hread2 Hparams Hfits Hnodup Hfresh
           Hwidth' Hasks3)
        as denv3 (tenv3 & Hte3 & Htyped3).
      m_assoc. m_assoc.
      m_with Hextra as extra_params Hnone. cbv beta in Hnone.
      assert (Hread_none : params_read X J extra_params [] []).
      { split; rewrite Hnone; [reflexivity | constructor]. }
      assert (Hasks_none : unknown_types_asks R X J denv3 extra_params).
      { unfold unknown_types_asks. rewrite Hnone.
        apply if_returns_any. intros [ | mode modes]; exact I. }
      m_with
        (add_parameters_unknown_types R X J HE HP HD HV HUT HL true denv3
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
              DEt.typing_env (de_text X denv6)
              = DEt.typing_env (de_text X denv5))).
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
      + unfold denv_typing_env. rewrite Hte6, Hte5. exact Hte4.
      + left. split; [exact Hmore | ].
        apply (handler_shown tenv tenv4 params kinds Hnodup).
        exact
          (params_typed_then_none tenv tenv3 tenv4 params kinds Htyped3
             Htyped4). }
  (* THE THREE FORMS OF THE LIST OF THE USES: each goes to that case. *)
  destruct uses as [ | use [ | use2 uses]].
  - exact Hgeneral.
  - specialize (Hnot use eq_refl).
    apply (if_returns_bind _ _ (fun inlined : bool => inlined = false));
      [ | intros inlined ->; exact Hgeneral].
    destruct Hnot as [-> | Hkind].
    + unfold and_then. cbn [negb]. m_ret. reflexivity.
    + destruct is_recursive; unfold and_then; cbn [negb];
        [m_ret; reflexivity | ].
      m_with Hkind as kind Hkind'. destruct Hkind' as [escapes ->].
      cbv beta iota. m_ret. reflexivity.
  - exact Hgeneral.
Qed.
