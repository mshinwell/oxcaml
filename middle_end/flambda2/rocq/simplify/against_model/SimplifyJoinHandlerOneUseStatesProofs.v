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


(* THE STATEMENT OF THE ENVIRONMENT
   OF A HANDLER FOR ONE INLINABLE USE ([handler_one_use_statement],
   SimplifyJoinHandlerOneUseStatesSpec.v), PROVED AT THE STATES OF
   RECORD. Nothing here needs review but that the theorem
   [handler_one_use] has the statement of its name. NOTHING IS ASSUMED
   IN THIS FILE.

   THE PROOF goes through the text of the case (Join_points.v 547 to
   611), call by call.
   - EACH DECLARED CALL THAT THE WALK STEPS OVER IS IN THE LIST OF
     RECORD (the fourteen of section 2; the kind of a use and the
     list of the parameters, shown so in
     SimplifyJoinUseEnvPortProofs.v and
     SimplifyJoinDefineStatesProofs.v), BUT THE FOLD OF THE EXTRA
     ARGUMENTS, which is given a function: so each keeps the states
     of record, and the state after it has [ok], comes after the
     state before and holds what that held. Of the fold, the eighth
     claim says that the state after is the state of the call. The
     environment of a use is no declared call: it is a function of
     the text, and that it keeps the states is a theorem of its
     unit ([use_env_keeps]).
   - THE GUARD: the getter of the kind of the use answers the
     inlinable kind (the first condition on the caller), so the text
     takes this case.
   - THE ENVIRONMENT OF THE USE is called at the state after the
     guard. Its premise is asked at the state of this call: it holds
     at that later state, by the new law of the reading (the
     statement over a machine of
     SimplifyJoinHandlerOneUsePremiseLemmas.v, at the machine of the
     text: [port_use_env_premise_later]). Its theorem
     ([use_env_with_definition],
     SimplifyJoinUseEnvDefinePortProofs.v) gives that the typing
     environment of the text of the environment answered reads, at
     the state after, as an environment of the model that has
     [use_made]; that it keeps the states ([use_env_keeps],
     SimplifyJoinUseEnvPortProofs.v) gives what the state after has
     and holds; the third condition on the caller is opened one
     level.
   - THE EXTRA PARAMETERS, WHICH ARE NONE ([introduce_walk]): where
     the function that brings them into the environment of the use
     returns a typing environment, it is the typing environment of
     the text of the environment given (the one that the environment
     of a use answered), read at the state of the call, and it is
     held at the state after. By the first, the seventh and the
     eighth claim, the second condition on the caller, and the claim
     of the list of the parameters (of the group of the parameters,
     which the equations take). That the state holds the extra
     arguments that the lookup answered under a constructor is by
     the kit's law of a constructor taken apart ([held_of_inverse]).
     The handler of [Not_found] calls a fatal error, which never
     returns; where the function answers nothing, the text of the
     case calls a fatal error, which never returns.
   - THE TYPING ENVIRONMENT IS SET AGAIN (the second claim), and the
     third condition on the caller is opened two levels more: it is
     asked with the typing environment of the text of the
     environment, read at the state of the setting, which is the one
     read before (the law that it follows the states). THE LIFTED
     CONSTANTS ARE ADDED: the condition gives that the reading is
     not lost. (The reading of before is carried to the state of the
     addition by the law of the readings of an environment, of a
     typing environment that a law of the texts says is held.)
   - THE FOUR SETTERS (the third to the sixth claim) keep the typing
     environment of the text; between them the three getters of the
     fork run, and the typing environment of the text of an
     environment held is the same at the states after (the same
     law). The reading is carried to the last state by the law of
     the readings of an environment.
   - THE MODEL'S SIDE: [one_use_made] from [use_made], by the landed
     lemma [application_shown] (SimplifyJoinHandlerOneUseProofs.v),
     with the premise that the parameters are distinct.

   This file follows no file of the compiler. *)

(* THE FIRST PART OF THIS FILE, FROM HERE TO THE LINE OF EQUALS SIGNS
   AFTER THE PROOF OF [port_handler_one_use_premise_parts], WAS WRITTEN
   AS A FILE OF ITS OWN: it has its head comment, the files that it
   requires, and its text. Where its head comment says "this file", it
   speaks of this part. *)

(* THE THREE STATEMENTS "THE
   INSTANCE IS THE FORM OF THE STATES" OF
   SimplifyJoinHandlerOneUseStatesSpec.v, PROVED: of the eight claims
   ([port_one_use_claims_iff]), of the three conditions on the caller
   ([port_one_use_conditions_iff]) and of the whole premise, part by
   part ([port_handler_one_use_premise_parts]). Each is by the kit's
   statements that the forms over a machine, at the machine of the
   text, are the forms over the monad ([port_if_returns_ok_iff],
   [port_later_ok_iff], SimplifyStatesProofs.v), level by level.
   NOTHING IS ASSUMED IN THIS FILE. Nothing here needs review but
   that each theorem has the statement of its name.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Continuation_extra_params_and_args
  Continuation_use_kind Downwards_env Flambda2_types Inlining_history
  Inlining_state Lifted_constant_state One_continuation_use.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyJoinUseEnvDefinePortSpec SimplifyJoinHandlerOneUseMachineSpec
  SimplifyJoinHandlerOneUseStatesSpec.
Import ListNotations.

Theorem port_one_use_claims_iff : port_one_use_claims_iff_statement.
Proof.
  intros St Xs J. split.
  - intros [H1 H2 H3 H4 H5 H6 H7 H8]. constructor.
    + intro denv.
      exact
        (proj2
           (port_if_returns_ok_iff St (dcode_of DEd.t) _ denv _ _ _
              (fun s a s' => iff_refl _))
           (H1 denv)).
    + intros denv te.
      exact
        (proj2
           (port_if_returns_ok_iff St (dcode_of (DEd.t * TEd.t)) _
              (denv, te) _ _ _ (fun s a s' => iff_refl _))
           (H2 denv te)).
    + intros denv ist.
      exact
        (proj2
           (port_if_returns_ok_iff St
              (dcode_of (DEd.t * SimplifyPort.decl.Inlining_state.t)) _
              (denv, ist) _ _ _ (fun s a s' => iff_refl _))
           (H3 denv ist)).
    + intros tracker denv.
      exact
        (proj2
           (port_if_returns_ok_iff St
              (dcode_of
                 (SimplifyPort.decl.Inlining_history.Tracker.t * DEd.t))
              _ (tracker, denv) _ _ _ (fun s a s' => iff_refl _))
           (H4 tracker denv)).
    + intros denv from.
      exact
        (proj2
           (port_if_returns_ok_iff St (dcode_of (DEd.t * DEd.t)) _
              (denv, from) _ _ _ (fun s a s' => iff_refl _))
           (H5 denv from)).
    + intros denv b.
      exact
        (proj2
           (port_if_returns_ok_iff St (dcode_of (DEd.t * bool)) _ (denv, b)
              _ _ _ (fun s a s' => iff_refl _))
           (H6 denv b)).
    + intros te params' Hnone.
      exact
        (proj2
           (port_if_returns_ok_iff St (dcode_of (TEd.t * BPsd.t)) _
              (te, params') _ _ _ (fun s a s' => iff_refl _))
           (H7 te params' Hnone)).
    + intros te extra_args.
      exact
        (proj2
           (port_if_returns_ok_iff St
              (dcode_of (TEd.t * list EPA.Extra_arg.t)) _ (te, extra_args) _
              _ _ (fun s a s' => iff_refl _))
           (H8 te extra_args)).
  - intros [H1 H2 H3 H4 H5 H6 H7 H8]. constructor.
    + intro denv.
      exact
        (proj1
           (port_if_returns_ok_iff St (dcode_of DEd.t) _ denv _ _ _
              (fun s a s' => iff_refl _))
           (H1 denv)).
    + intros denv te.
      exact
        (proj1
           (port_if_returns_ok_iff St (dcode_of (DEd.t * TEd.t)) _
              (denv, te) _ _ _ (fun s a s' => iff_refl _))
           (H2 denv te)).
    + intros denv ist.
      exact
        (proj1
           (port_if_returns_ok_iff St
              (dcode_of (DEd.t * SimplifyPort.decl.Inlining_state.t)) _
              (denv, ist) _ _ _ (fun s a s' => iff_refl _))
           (H3 denv ist)).
    + intros tracker denv.
      exact
        (proj1
           (port_if_returns_ok_iff St
              (dcode_of
                 (SimplifyPort.decl.Inlining_history.Tracker.t * DEd.t))
              _ (tracker, denv) _ _ _ (fun s a s' => iff_refl _))
           (H4 tracker denv)).
    + intros denv from.
      exact
        (proj1
           (port_if_returns_ok_iff St (dcode_of (DEd.t * DEd.t)) _
              (denv, from) _ _ _ (fun s a s' => iff_refl _))
           (H5 denv from)).
    + intros denv b.
      exact
        (proj1
           (port_if_returns_ok_iff St (dcode_of (DEd.t * bool)) _ (denv, b)
              _ _ _ (fun s a s' => iff_refl _))
           (H6 denv b)).
    + intros te params' Hnone.
      exact
        (proj1
           (port_if_returns_ok_iff St (dcode_of (TEd.t * BPsd.t)) _
              (te, params') _ _ _ (fun s a s' => iff_refl _))
           (H7 te params' Hnone)).
    + intros te extra_args.
      exact
        (proj1
           (port_if_returns_ok_iff St
              (dcode_of (TEd.t * list EPA.Extra_arg.t)) _ (te, extra_args) _
              _ _ (fun s a s' => iff_refl _))
           (H8 te extra_args)).
Qed.

Theorem port_one_use_conditions_iff : port_one_use_conditions_iff_statement.
Proof.
  intros St Rs Xs J replay params' use lifted extra s0.
  split; [ | split].
  - apply iff_sym.
    exact
      (port_later_ok_iff St s0 (dcode_of Ud.t) _ use _ _ _
         (fun s a s' => iff_refl _)).
  - apply iff_sym.
    exact
      (port_later_ok_iff St s0 (dcode_of EPA.t) _ extra _ _ _
         (fun s a s' => iff_refl _)).
  - apply iff_sym.
    unfold one_use_asks_calls, port_one_use_asks_calls, gone_use_asks_calls.
    pose
      (c1 :=
        dcode_of
          (option (SimplifyPort.decl.Replay_history.t * bool) * BPsd.t * Ud.t
           * LCS.t)).
    pose (c2 := dcode_of (DEd.t * TEd.t * LCS.t)).
    pose (c3 := dcode_of (DEd.t * LCS.t)).
    apply (port_later_ok_iff St s0 c1 _ (replay, params', use, lifted)).
    intros _ answer s1.
    assert
      (Hinner :
        forall (te : TEd.t) (s : ocaml_state) (denv2 : DEd.t)
          (s2 : ocaml_state),
          (te = port_de_te Xs s (use3_env answer) ->
           later_ok St s2 (denv2, lifted)
             (DEd.add_lifted_constant_state (Some tt) denv2 lifted)
             (fun s3 denv3 s' =>
                forall tenv : Typing_env.t,
                  env_reads (Rs s3) (port_de_te Xs s3 denv2) tenv ->
                  env_reads (Rs s') (port_de_te Xs s' denv3) tenv))
          <-> (te = port_de_te Xs s (use3_env answer) ->
               glater_ok St s2 (denv2, lifted)
                 (DEd.add_lifted_constant_state (Some tt) denv2 lifted)
                 (fun s3 denv3 s' =>
                    forall tenv : Typing_env.t,
                      env_reads (Rs s3) (port_de_te Xs s3 denv2) tenv ->
                      env_reads (Rs s') (port_de_te Xs s' denv3) tenv))).
    { intros te s denv2 s2.
      pose proof
        (port_later_ok_iff St s2 c3 _ (denv2, lifted)
           (DEd.add_lifted_constant_state (Some tt) denv2 lifted)
           (fun s3 denv3 s' =>
              forall tenv : Typing_env.t,
                env_reads (Rs s3) (port_de_te Xs s3 denv2) tenv ->
                env_reads (Rs s') (port_de_te Xs s' denv3) tenv)
           _ (fun s3 denv3 s' => iff_refl _))
        as H3.
      split; intros H E; [exact (proj1 H3 (H E)) | exact (proj2 H3 (H E))]. }
    split; intros H te.
    + exact
        (proj1
           (port_later_ok_iff St s1 c2 _ (use3_env answer, te, lifted) _ _ _
              (Hinner te))
           (H te)).
    + exact
        (proj2
           (port_later_ok_iff St s1 c2 _ (use3_env answer, te, lifted) _ _ _
              (Hinner te))
           (H te)).
Qed.

Theorem port_handler_one_use_premise_parts : port_handler_one_use_premise_parts_statement.
Proof.
  intros St Rs X Xs J Dv Dn tv vr tnm nmr Vs replay params' use env_at_fork
    lifted extra tenv_use args params kinds s.
  destruct
    (port_one_use_conditions_iff St Rs Xs J replay params' use lifted extra s)
    as (Ci & Ce & Ca).
  split.
  - intros (HM & HP & HC & HF & HH & Hi & He & Ha).
    split; [exact (conj HM HP) | ].
    split; [exact (proj1 (port_one_use_claims_iff St Xs J) HC) | ].
    split; [exact HF | ].
    split; [exact HH | split; [exact (proj1 Ci Hi) | ]].
    split; [exact (proj1 Ce He) | exact (proj1 Ca Ha)].
  - intros ([HM HP] & HC & HF & HH & Hi & He & Ha).
    split; [exact HM | split; [exact HP | ]].
    split; [exact (proj2 (port_one_use_claims_iff St Xs J) HC) | ].
    split; [exact HF | ].
    split; [exact HH | split; [exact (proj2 Ci Hi) | ]].
    split; [exact (proj2 Ce He) | exact (proj2 Ca Ha)].
Qed.

(* ====================================================================== *)
(* THE PART FROM HERE TO THE END IS THIS FILE AS IT WAS BEFORE THE PART
   ABOVE WAS PUT IN IT. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env
  SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Alloc_mode Apply_cont_rewrite_id Bound_name
  Bound_parameter Bound_parameters Bound_var
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Flambda2_types Flambda_debug_uid Flambda_kind Inlining_history
  Inlining_state Int_ids Lifted_constant_state List Name Name_mode
  One_continuation_use Or_bottom Or_invalid Replay_history Scope Simple
  Target_system Variable_.
From SimplifyPortAgainstModel Require Import SimplifyJoinHandlerOneUseSpec
  SimplifyJoinHandlerOneUseProofs SimplifyMachineSpec SimplifyMachineProofs
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyCallSites SimplifyTextCallsSpec
  SimplifyListTactics SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyStateLawsMachineSpec SimplifyExprStateLawsSpec
  SimplifyJoinParametersMachineSpec SimplifyJoinParametersPortSpec
  SimplifyJoinParametersPortProofs SimplifyJoinEquationsPremiseSpec
  SimplifyJoinUseEnvPremiseSpec SimplifyJoinUseEnvTextsSpec
  SimplifyJoinUseEnvPortSpec SimplifyJoinUseEnvPortProofs
  SimplifyJoinDefineMachineSpec SimplifyJoinDefineStatesSpec
  SimplifyJoinDefineStatesProofs SimplifyJoinUseEnvDefinePremiseSpec
  SimplifyJoinUseEnvDefinePortSpec SimplifyJoinUseEnvDefinePortProofs
  SimplifyJoinHandlerOneUseMachineSpec
  SimplifyJoinHandlerOneUsePremiseLemmas SimplifyJoinHandlerOneUseStatesSpec.
Import ListNotations.

Module OI := SimplifyPort.decl.Or_invalid.

(* ======================================================================== *)
(* 1. A handler that never returns                                          *)
(* ======================================================================== *)

(* Where the handler of the exception never returns, what holds of the
   end of the body and then the rest, where nothing is said of an
   exception, holds of the end of the whole. *)
Lemma wp_match_exn_never {P A B : Type} {C : Carried P} (body : unit -> M A)
    (e : exception P) (handler : P -> M B) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  (forall (p : P) (n' : nat) (s' : ocaml_state) (b : B) (s'' : ocaml_state),
     Port_monad.run (handler p) n' s' <> Returned b s'') ->
  wp (bind (body tt) k) Q any_exn n s ->
  wp (match_exn body e handler k) Q any_exn n s.
Proof.
  intros Hnever H. unfold wp in *. rewrite run_match_exn.
  rewrite run_bind in H.
  destruct (Port_monad.run (body tt) n s) as [a s' | x s' | ];
    [exact H | | exact I].
  destruct (exn_match e x) as [p | ]; [ | exact I].
  destruct (Port_monad.run (handler p) n s') as [b s'' | x' s'' | ] eqn:R;
    [exact (False_ind _ (Hnever p n s' b s'' R)) | exact I | exact I].
Qed.

(* ======================================================================== *)
(* 2. The calls of the text are in the list of record                       *)
(* ======================================================================== *)

Section The_one_use.

  Context (starts : run_start -> Prop).

  Local Abbreviation St := (record_states starts).

  Lemma keeps_de_typing_env (denv : DEd.t) :
    call_keeps St denv (DEd.typing_env denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DEd.typing_env p)) denv
      using (in_list calls_Downwards_env).
  Qed.

  Lemma keeps_extra_params (extra : EPA.t) :
    call_keeps St extra (EPA.extra_params extra).
  Proof.
    keeps_by (mk_call _ _ (fun p => EPA.extra_params p)) extra
      using (in_list calls_Continuation_extra_params_and_args).
  Qed.

  Lemma keeps_extra_args (extra : EPA.t) :
    call_keeps St extra (EPA.extra_args extra).
  Proof.
    keeps_by (mk_call _ _ (fun p => EPA.extra_args p)) extra
      using (in_list calls_Continuation_extra_params_and_args).
  Qed.

  Lemma keeps_add_definitions_of_params (te : TEd.t) (params' : BPsd.t) :
    call_keeps St (te, params') (TEd.add_definitions_of_params te params').
  Proof.
    keeps_by
      (mk_call _ _ (fun p => TEd.add_definitions_of_params (F p) (S p)))
      (te, params') using (in_list calls_Flambda2_types).
  Qed.

  (* The lookup of a use in the extra arguments. *)
  Lemma keeps_rewrite_find (use_id : ARI.t)
      (map : ARI.Map.t (OI.t (list EPA.Extra_arg.t))) :
    call_keeps St (use_id, map) (ARI.Map.find use_id map).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p =>
            @ARI.Map.find (OI.t (list EPA.Extra_arg.t)) (F p) (S p)))
      (use_id, map) using (in_list calls_Apply_cont_rewrite_id).
  Qed.

  Lemma keeps_with_typing_env (denv : DEd.t) (te : TEd.t) :
    call_keeps St (denv, te) (DEd.with_typing_env denv te).
  Proof.
    keeps_by (mk_call _ _ (fun p => DEd.with_typing_env (F p) (S p)))
      (denv, te) using (in_list calls_Downwards_env).
  Qed.

  Lemma keeps_add_lifted (defined : option unit) (denv : DEd.t)
      (lifted : LCS.t) :
    call_keeps St (defined, denv, lifted)
      (DEd.add_lifted_constant_state defined denv lifted).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p =>
            DEd.add_lifted_constant_state (F (F p)) (S (F p)) (S p)))
      (defined, denv, lifted) using (in_list calls_Downwards_env).
  Qed.

  Lemma keeps_get_inlining_state (denv : DEd.t) :
    call_keeps St denv (DEd.get_inlining_state denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DEd.get_inlining_state p)) denv
      using (in_list calls_Downwards_env).
  Qed.

  Lemma keeps_set_inlining_state (denv : DEd.t)
      (inlining_state : SimplifyPort.decl.Inlining_state.t) :
    call_keeps St (denv, inlining_state)
      (DEd.set_inlining_state denv inlining_state).
  Proof.
    keeps_by (mk_call _ _ (fun p => DEd.set_inlining_state (F p) (S p)))
      (denv, inlining_state) using (in_list calls_Downwards_env).
  Qed.

  Lemma keeps_inlining_history_tracker (denv : DEd.t) :
    call_keeps St denv (DEd.inlining_history_tracker denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DEd.inlining_history_tracker p)) denv
      using (in_list calls_Downwards_env).
  Qed.

  Lemma keeps_set_inlining_history_tracker
      (tracker : SimplifyPort.decl.Inlining_history.Tracker.t)
      (denv : DEd.t) :
    call_keeps St (tracker, denv)
      (DEd.set_inlining_history_tracker tracker denv).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => DEd.set_inlining_history_tracker (F p) (S p)))
      (tracker, denv) using (in_list calls_Downwards_env).
  Qed.

  Lemma keeps_set_inlined_debuginfo (denv from : DEd.t) :
    call_keeps St (denv, from) (DEd.set_inlined_debuginfo denv from).
  Proof.
    keeps_by (mk_call _ _ (fun p => DEd.set_inlined_debuginfo (F p) (S p)))
      (denv, from) using (in_list calls_Downwards_env).
  Qed.

  Lemma keeps_at_unit_toplevel (denv : DEd.t) :
    call_keeps St denv (DEd.at_unit_toplevel denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DEd.at_unit_toplevel p)) denv
      using (in_list calls_Downwards_env).
  Qed.

  Lemma keeps_set_at_unit_toplevel_state (denv : DEd.t)
      (at_unit_toplevel : bool) :
    call_keeps St (denv, at_unit_toplevel)
      (DEd.set_at_unit_toplevel_state denv at_unit_toplevel).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => DEd.set_at_unit_toplevel_state (F p) (S p)))
      (denv, at_unit_toplevel) using (in_list calls_Downwards_env).
  Qed.

  (* ====================================================================== *)
  (* 3. The extra parameters, which are none                                *)
  (* ====================================================================== *)

  (* THE FUNCTION THAT BRINGS THE EXTRA PARAMETERS INTO THE ENVIRONMENT OF A
     USE, where there is none, from a state after [s0] that holds what
     was given, the environment and the identifier of the use: the
     state after has [ok], holds what the state before held and
     comes after it; and where an environment is answered, it is the
     typing environment of the text of the environment given, read
     at the state of the call, and the state after holds it. *)
  Lemma introduce_walk (Xs : ocaml_state -> expr_readings)
      (J : join_readings) (extra : EPA.t) (denv : DEd.t) (use_id : ARI.t)
      (kind : CUK.t) (s0 : ocaml_state) (n : nat) (s : ocaml_state) :
    one_use_claims St Xs J ->
    (forall params' : BPsd.t,
       if_returns_ok St params' (BPsd.to_list params')
         (fun _ l _ => l = SimplifyJoinReadingsSpec.params_of J params')) ->
    no_extra_params_from St J extra s0 ->
    ok St s -> stays St s0 s -> held St s extra -> held St s denv ->
    held St s use_id ->
    wp
      (SimplifyPort.Join_points.introduce_extra_params_in_use_env extra
         (T3 denv use_id kind))
      (fun answer s' =>
         ok St s' /\ grows St s s' /\ stays St s s'
         /\ match answer with
            | Some (T3 te _ _) => te = port_de_te Xs s denv /\ held St s' te
            | None => True
            end)
      any_exn n s.
  Proof.
    intros [Cte _ _ _ _ _ Cdef Cfold] Clist Hextra Hok Hst0 Hhextra Hdenv
      Hid.
    pose proof (Lb starts) as L. unfold no_extra_params_from in Hextra.
    unfold SimplifyPort.Join_points.introduce_extra_params_in_use_env.
    cbv beta iota.
    walk L (keeps_de_typing_env denv) with (Cte denv) as te s1 Hte.
    subst te.
    walk L (keeps_extra_params extra) with Hextra as ep s2 Hnone.
    walk L (keeps_add_definitions_of_params (port_de_te Xs s denv) ep)
      with (Cdef (port_de_te Xs s denv) ep Hnone) as te1 s3 Hte1.
    subst te1.
    apply wp_match_exn_never;
      [intros p n' s' b s''; apply fatal_errorf_args_never_returns | ].
    cbv beta.
    walk L (keeps_extra_args extra) as map s4.
    walk L (keeps_rewrite_find use_id map) as found s5.
    destruct found as [extra_args | ]; cbv beta iota.
    - assert (Hargs : held St s5 extra_args).
      { exact
          (held_of_inverse list_of_record (simplify_start starts)
             (simplify_seed starts)
             (dcode_of (OI.t (list EPA.Extra_arg.t)))
             (dcode_of (list EPA.Extra_arg.t))
             (fun r => match r with OI.Ok x1 => Some x1 | _ => None end)
             (OI.Ok extra_args) extra_args s5
             ltac:(in_values values_Or_invalid) ltac:(assumption)
             ltac:(assumption) eq_refl). }
      walk L (keeps_extra_params extra) with Hextra as ep' s6 Hnone'.
      walk L (keeps_to_list starts ep') with (Clist ep') as l s7 Hl.
      subst l. rewrite Hnone'.
      eapply wp_then.
      { apply (Cfold (port_de_te Xs s denv) extra_args n s7);
          [assumption | held_solve L]. }
      intros te2 s8 [Hte2 Hs8]. subst te2 s8.
      apply wp_ret.
      split; [assumption | split; [grows_chain | split; [stays_chain L | ]]].
      split; [reflexivity | held_solve L].
    - apply wp_ret.
      split; [assumption | split; [grows_chain | split; [stays_chain L | ]]].
      exact I.
  Qed.

End The_one_use.

(* ======================================================================== *)
(* 4. What the environment of a use takes, at a later state                 *)
(* ======================================================================== *)

(* The statement over a machine, at the machine of the text and the
   states of record. *)
Lemma port_use_env_premise_later (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (params' : BPsd.t) (use : Ud.t) (tenv_use : Typing_env.t)
    (args : list simple) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s s' : ocaml_state) :
  port_u_env_follows (record_states starts) Xs ->
  port_use_env_premise_with_definition (record_states starts) Rs X Xs J tv
    vr tnm nmr Vs replay params' use tenv_use args params kinds s ->
  stays (record_states starts) s s' ->
  ok (record_states starts) s' ->
  held (record_states starts) s' (replay, params', use) ->
  port_use_env_premise_with_definition (record_states starts) Rs X Xs J tv
    vr tnm nmr Vs replay params' use tenv_use args params kinds s'.
Proof.
  intros Fu H Hst Hok Hh.
  pose proof
    (creached_stays_laws _ _ _ _ port_machine list_of_record
       (simplify_start starts) (simplify_seed starts)) as Lc.
  change (cstays_laws (record_states starts)) in Lc.
  unfold port_use_env_premise_with_definition in *.
  eapply guse_env_premise_later;
    [exact Lc | exact Fu | exact H | exact Hst | exact Hok | exact Hh].
Qed.

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

Theorem handler_one_use : handler_one_use_statement.
Proof.
  intros starts Rs X Xs J Dv Dn tv vr tnm nmr Vs good Hgood replay cut_after
    use env_at_fork lifted params' extra tenv_use args params kinds n s
    Hprem.
  pose proof (Lb starts) as L.
  apply
    (proj1
       (port_handler_one_use_premise_parts (record_states starts) Rs X Xs J
          Dv Dn tv vr tnm nmr Vs replay params' use env_at_fork lifted extra
          tenv_use args params kinds s))
    in Hprem.
  destruct Hprem
    as ([HM Hue] & Claims & Fuenv & Hheld0 & Hinl & Hextra & Hone).
  pose proof Hue as (G & Hok0 & Hheld1 & Hstart).
  pose proof G as (Geq & _ & [Fte0 _ Hte0 _ _] & _ & _).
  pose proof Geq as ([_ Fenvr0] & _ & _ & _ & _ & _ & Gpar).
  pose proof Hstart as (_ & _ & _ & (_ & Hnodup & _) & _).
  (* The laws of the texts and of the readings, in the form of the
     states. *)
  assert
    (Fte :
      forall (s1 s2 : ocaml_state) (denv : DEd.t),
        stays (record_states starts) s1 s2 ->
        held (record_states starts) s1 denv ->
        port_de_te Xs s2 denv = port_de_te Xs s1 denv)
    by exact Fte0.
  assert
    (Hte :
      forall (s1 : ocaml_state) (denv : DEd.t),
        ok (record_states starts) s1 ->
        held (record_states starts) s1 denv ->
        held (record_states starts) s1 (port_de_te Xs s1 denv))
    by exact Hte0.
  assert
    (Fenvr :
      forall (s1 s2 : ocaml_state) (te : TEd.t) (tenv : Typing_env.t),
        stays (record_states starts) s1 s2 ->
        held (record_states starts) s1 te ->
        (env_reads (Rs s2) te tenv <-> env_reads (Rs s1) te tenv))
    by exact Fenvr0.
  pose proof
    (proj1
       (port_parameter_claims_iff (record_states starts) Rs X J Dv Dn tv vr
          tnm nmr)
       Gpar) as HP.
  pose proof (params_to_list_ok (record_states starts) Rs X J tv vr tnm nmr HP)
    as Clist.
  pose proof Claims as [_ Cwith Cs1 Cs2 Cs3 Cs4 _ _].
  assert (Hok : ok (record_states starts) s) by exact Hok0.
  assert (Hh1 : held (record_states starts) s (replay, params', use))
    by exact Hheld1.
  held_split L.
  unfold use_inlinable_from in Hinl.
  unfold SimplifyPort.Join_points.compute_handler_env.
  cbv beta iota zeta. unfold and_then. cbn [negb]. cbv beta iota.
  (* The guard: the use is inlinable. *)
  walk L (keeps_use_kind starts use) with Hinl as ukind s1 Hkind.
  subst ukind. cbv beta iota.
  apply wp_bind, wp_ret. cbv beta iota.
  (* The environment of the use, whose premise holds at this state. *)
  assert
    (Hue1 :
      port_use_env_premise_with_definition (record_states starts) Rs X Xs J
        tv vr tnm nmr Vs replay params' use tenv_use args params kinds s1).
  { apply
      (port_use_env_premise_later starts Rs X Xs J Dv Dn tv vr tnm nmr Vs
         replay params' use tenv_use args params kinds s s1 Fuenv Hue);
      [stays_chain L | assumption | held_solve L]. }
  unfold one_use_asks_calls in Hone.
  eapply wp_then.
  { eapply wp_and; [eapply wp_and | ].
    - apply (use_env_keeps starts replay false params' use n s1);
        [assumption | held_solve L].
    - exact
        (use_env_with_definition starts Rs X Xs J Dv Dn tv vr tnm nmr Vs
           good Hgood replay false params' use tenv_use args params kinds n
           s1 (conj HM Hue1)).
    - apply (Hone n s1); [assumption | stays_chain L | held_solve L]. }
  intros [denv1 use_id ukind] s2 [[Hkeep Hmade] Hone1].
  destruct Hkeep as (Hok2 & Hg12 & Hst12 & Hdenv1 & Hid & Hukind).
  unfold use_env_answer in Hmade.
  destruct Hmade as (tenv' & Hread2 & Hmade).
  cbn [use3_env] in Hone1.
  apply wp_bind, wp_ret. cbv beta iota.
  (* The extra parameters, which are none. *)
  walk_assoc.
  eapply wp_then.
  { apply
      (introduce_walk starts Xs J extra denv1 use_id ukind s n s2 Claims
         Clist Hextra);
      [assumption | stays_chain L | held_solve L | assumption | assumption]. }
  intros answer s3 (Hok3 & Hg23 & Hst23 & Hans).
  destruct answer as [[te id' kind'] | ]; cbv beta iota.
  2: { apply wp_bind. apply wp_never. intros a s'.
       apply fatal_errorf_args_never_returns. }
  destruct Hans as [Hte1 Hhte]. subst te.
  apply wp_bind, wp_ret. cbv beta iota.
  (* The typing environment set again, and the lifted constants. *)
  walk2 L (keeps_with_typing_env starts denv1 (port_de_te Xs s2 denv1))
    with (Cwith denv1 (port_de_te Xs s2 denv1))
    and (Hone1 (port_de_te Xs s2 denv1)) as denv2 s4 Hte2 Hone2.
  assert (E23 : port_de_te Xs s3 denv1 = port_de_te Xs s2 denv1).
  { apply Fte; [stays_chain L | assumption]. }
  specialize (Hone2 (eq_sym E23)).
  walk L (keeps_add_lifted starts (Some tt) denv2 lifted) with Hone2
    as denv3 s5 Hsame.
  assert (Hread5 : env_reads (Rs s5) (port_de_te Xs s5 denv3) tenv').
  { apply Hsame. rewrite Hte2.
    assert (Hst24 : stays (record_states starts) s2 s4) by stays_chain L.
    exact
      (proj2 (Fenvr s2 s4 _ tenv' Hst24 (Hte s2 denv1 Hok2 Hdenv1)) Hread2). }
  (* The four fields taken from the environment of the fork. *)
  walk L (keeps_get_inlining_state starts env_at_fork) as ist s6.
  walk L (keeps_set_inlining_state starts denv3 ist) with (Cs1 denv3 ist)
    as denv4 s7 Hte4.
  walk L (keeps_inlining_history_tracker starts env_at_fork) as tracker s8.
  walk L (keeps_set_inlining_history_tracker starts tracker denv4)
    with (Cs2 tracker denv4) as denv5 s9 Hte5.
  walk L (keeps_set_inlined_debuginfo starts denv5 env_at_fork)
    with (Cs3 denv5 env_at_fork) as denv6 s10 Hte6.
  walk L (keeps_at_unit_toplevel starts env_at_fork) as toplevel s11.
  walk L (keeps_set_at_unit_toplevel_state starts denv6 toplevel)
    with (Cs4 denv6 toplevel) as denv7 s12 Hte7.
  apply wp_ret.
  cbn [SimplifyPort.Join_points.handler_env
       SimplifyPort.Join_points.is_single_inlinable_use
       SimplifyPort.Join_points.extra_params_and_args].
  split; [reflexivity | split; [reflexivity | ]].
  exists tenv'. split.
  - assert (E56 : port_de_te Xs s6 denv3 = port_de_te Xs s5 denv3).
    { apply Fte; [stays_chain L | assumption]. }
    assert (E78 : port_de_te Xs s8 denv4 = port_de_te Xs s7 denv4).
    { apply Fte; [stays_chain L | assumption]. }
    assert (E1011 : port_de_te Xs s11 denv6 = port_de_te Xs s10 denv6).
    { apply Fte; [stays_chain L | assumption]. }
    rewrite Hte7, E1011, Hte6, Hte5, E78, Hte4, E56.
    assert (Hst512 : stays (record_states starts) s5 s12) by stays_chain L.
    assert (Hte5' : held (record_states starts) s5 (port_de_te Xs s5 denv3)).
    { apply Hte; assumption. }
    exact (proj2 (Fenvr s5 s12 _ tenv' Hst512 Hte5') Hread5).
  - exact
      (application_shown good tenv_use tenv' params kinds args Hnodup Hmade).
Qed.
