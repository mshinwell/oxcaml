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


(* THE SECOND STATEMENT OF THE
   ENVIRONMENT OF A HANDLER FOR ONE INLINABLE USE
   ([handler_one_use_made_statement],
   SimplifyJoinHandlerOneUseMadeStatesSpec.v), PROVED AT THE STATES OF
   RECORD. Nothing here needs review but that each of the two
   theorems has the statement of its name. NOTHING IS ASSUMED IN THIS
   FILE.

   [handler_one_use_made] IS THE PROOF OF [handler_one_use]
   (SimplifyJoinHandlerOneUseStatesProofs.v) WRITTEN AGAIN, STEP FOR
   STEP, WITHOUT ITS LAST STEP: there the environment of the use,
   which has [use_made], is taken to [one_use_made] by the landed
   lemma [application_shown], with the premise that the parameters
   are distinct; here [use_made] is the conclusion, and the line
   that takes that part out of the premise is not here. (The
   premise is still given whole to the theorem of the environment
   of a use.) (The landed proof of this statement,
   SimplifyJoinHandlerOneUseMadeProofs.v, is the landed proof of the
   first written again in the same way.) The lemmas of that file
   (the calls of the text that are in the list of record, the extra
   parameters, which are none, what the environment of a use takes
   at a later state) are used by their names. THAT FILE IS NOT
   CHANGED.

   [handler_one_use_of_made]: THE FIRST STATEMENT
   ([handler_one_use_statement]) FROM THIS ONE, by that last step:
   the premise says that the parameters are distinct. So the second
   statement, under the same premises, says no less than the first.

   This file follows no file of the compiler. *)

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
  SimplifyJoinHandlerOneUsePremiseLemmas SimplifyJoinHandlerOneUseStatesSpec
 SimplifyJoinHandlerOneUseStatesProofs
  SimplifyJoinHandlerOneUseMadeStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The second statement                                                  *)
(* ======================================================================== *)

Theorem handler_one_use_made : handler_one_use_made_statement.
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
  pose proof Hue as (G & Hok0 & Hheld1 & _).
  pose proof G as (Geq & _ & [Fte0 _ Hte0 _ _] & _ & _).
  pose proof Geq as ([_ Fenvr0] & _ & _ & _ & _ & _ & Gpar).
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
  - exact Hmade.
Qed.

(* ======================================================================== *)
(* 2. The first statement, from the second                                  *)
(* ======================================================================== *)

Lemma handler_one_use_of_made : handler_one_use_statement.
Proof.
  intros starts Rs X Xs J Dv Dn tv vr tnm nmr Vs good Hgood replay cut_after
    use env_at_fork lifted params' extra tenv_use args params kinds n s
    Hprem.
  assert (Hnodup : NoDup params).
  { pose proof
      (proj1
         (port_handler_one_use_premise_parts (record_states starts) Rs X Xs
            J Dv Dn tv vr tnm nmr Vs replay params' use env_at_fork lifted
            extra tenv_use args params kinds s)
         Hprem) as ([_ Hue] & _).
    pose proof Hue as (_ & _ & _ & Hstart).
    pose proof Hstart as (_ & _ & _ & (_ & Hnodup & _) & _).
    exact Hnodup. }
  eapply wp_weaken;
    [exact
       (handler_one_use_made starts Rs X Xs J Dv Dn tv vr tnm nmr Vs good
          Hgood replay cut_after use env_at_fork lifted params' extra
          tenv_use args params kinds n s Hprem)
    | | intros e s' H; exact H].
  intros result s' (Hflag & Hextra & target & Hread & Hmade).
  split; [exact Hflag | split; [exact Hextra | ]].
  exists target. split; [exact Hread | ].
  exact
    (application_shown good tenv_use target params kinds args Hnodup Hmade).
Qed.
