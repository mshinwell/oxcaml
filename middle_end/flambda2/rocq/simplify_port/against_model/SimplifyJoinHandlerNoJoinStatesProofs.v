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

(* CR mshinwell: the lemmas [keeps_only_cold_uses] (lines 385 to 392 at
   9e0849ea41) and [keeps_escapes] (lines 394 to 407) write out the
   callbacks given to [for_all] and [exists] of Join_points.v, line 521 and
   lines 529 to 535 (join_points.ml, line 425 and lines 431 to 435). That
   text is Join_points.v of the Rocq text, which follows
   middle_end/flambda2/simplify/join_points.ml (Git blob
   dc788b485510b01a33423d68b383ec7f2e63c6f4), a file under the compiler's
   licence. The words of its head that this file follows no file of the
   compiler, or writes out no function of it, are of the file as a whole,
   and not of these parts. It is written for these proofs, and is not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits owed? *)


(* THE ENVIRONMENT OF A HANDLER,
   WHERE NO JOIN IS MADE: THE PROOF OF THE STATEMENT
   ([handler_no_join_machine] has the statement
   [handler_no_join_machine_statement],
   SimplifyJoinHandlerNoJoinStatesSpec.v), WITH THE PREMISE AS IT
   WAS WRITTEN BEFORE THE PROOF: no definition of that file or of
   SimplifyJoinHandlerNoJoinMachineSpec.v was changed for the
   proof; two definitions that the premise names were changed
   after the proof was first made (the head of
   SimplifyJoinHandlerNoJoinMachineSpec.v), and the text of this
   proof is the one that it was. NOTHING IS ASSUMED IN THIS FILE:
   what the theorem takes is its one premise.

   THE WALK ([no_join_walk]).
   - The premise is taken part by part in the form of the states
     ([port_handler_no_join_premise_parts]).
   - Of two uses or more the text is its general case: the map that
     makes the environments of the uses (as many as the uses, by the
     claim; nothing else of them is read); the setting of the replay
     history; the addition of the lifted constants; the flag, which
     is off by the condition, so that, of two environments or more,
     no join is made; the parameters given the unknown types; the
     getter of the extra parameters; the extra parameters given the
     unknown types; the setting of no analysis of a join; the
     question whether every use is cold, and the mark where it is
     so ([marked_walk], either answer); the question whether a use
     escapes.
   - EACH CALL KEEPS THE STATES OF RECORD: seven by the lemmas of
     section 2 (three of them at their call sites of the text, the
     kit's [Handler_sites], SimplifyCallSites.v), three by lemmas of
     the units before ([keeps_with_replay_history],
     SimplifyJoinUseEnvPortProofs.v; [keeps_add_lifted] and
     [keeps_extra_params], SimplifyJoinHandlerOneUseStatesProofs.v).
   - THE READING OF THE TYPING ENVIRONMENT OF THE TEXT IS CARRIED from
     the state of the call to the state after the last call:
     * through a call that answers an environment and keeps the
       typing environment of its text ([text_reads_set]): the
       setting of the replay history (the claim of the unit of the
       environment of a use), the setting of no analysis and the
       cold mark (the two claims of this unit);
     * through a call that does not answer the environment
       ([text_reads_later], BY THE LAW THAT THE TEXT FOLLOWS THE
       STATES): the map, the flag, the getter of the extra
       parameters, the two questions on the uses;
     * through the addition of the lifted constants, by the nest
       (no reading is lost);
     * through each of the two calls on the parameters, by THE
       THEOREM OF THE UNIT OF THE PARAMETERS GIVEN THE UNKNOWN TYPES
       ([unknown_types_machine],
       SimplifyJoinUnknownTypesStatesProofs.v).
   - The two answers of that theorem give [handler_made] by two
     landed lemmas of the model alone ([params_typed_then_none],
     [handler_shown], SimplifyJoinHandlerNoJoinProofs.v).

   THE THEOREM OF THE PARAMETERS GIVEN THE UNKNOWN TYPES IS USED TWICE,
   EACH TIME WITH ITS WHOLE PREMISE MADE AT THE STATE OF THE CALL
   ([unknown_types_premise_made]: its eleven laws and claims as this
   unit takes them; [ok] and what is held, from the walk; its
   start).
   - FOR THE PARAMETERS, at the state after the flag is read. The
     reading of the environment is carried there from the state
     after the addition. The parameters read there as at the state
     of the call of the function (the view of the variables follows
     the states). That the environment read fits, that the
     parameters are distinct and that it knows none of them are of
     the start of this unit. The width is the one that the nest
     gives after the addition: the record of the text is the same
     at the two states (the law of the text). THE NEST IS THE ONE
     ASKED AFTER THE ADDITION, ASKED AFTER THE LATER STATE BY THE
     LEMMA OWED ([unknown_types_asks_later], section 1).
   - FOR THE EXTRA PARAMETERS, at the state after their getter. They
     read as none (the condition on the caller), so the parameters
     read as none, of no kind. The environment is the one that the
     first call on the parameters answered, with the reading that
     the theorem gives of it, carried over the getter; that reading
     fits because what the theorem shows of it says so. Of no
     parameter the three other parts of the start hold, and THE NEST
     OF NO PARAMETER ASKS NOTHING (by computation).

   THE LEMMA OWED BY THE FIRST STOP ([unknown_types_asks_later]): the
   nest of the parameters given the unknown types, asked after a
   state that holds the environment, is asked after every later
   state. It reads the record of the text of the environment at its
   state: that record is the same at the later state (the law of the
   text). What it asks of its first call after a state is asked
   after a later one ([later_ok_later], of the kit); of no parameter
   it asks nothing.

   THE FLAG. The condition is asked from the states after the state
   of the call of the function ([join_flag_off_from]); the walk
   reads the flag at the state after the addition of the lifted
   constants, which comes after the state of the call because the
   three calls before it keep the states. (The landed
   [join_flag_off] asks it of every state.)

   NOT USED: [cut_after] and whether the continuation is recursive,
   but as inputs of the text; anything of what the map answers but
   how many; what the two questions answer (the mark is walked for
   either answer; the field [escapes] is not in the conclusion).

   This file follows no file of the compiler. *)

(* THE FIRST PART OF THIS FILE, FROM HERE TO THE LINE OF EQUALS SIGNS
   AFTER THE PROOF OF [port_handler_no_join_premise_parts], WAS WRITTEN
   AS A FILE OF ITS OWN: it has its head comment, the files that it
   requires, and its text. Where its head comment says "this file", it
   speaks of this part. *)

(* THE ENVIRONMENT
   OF A HANDLER, WHERE NO JOIN IS MADE: THE INSTANCES OVER A MACHINE
   ARE THE FORMS OF THE STATES, AND THE MAP WRITTEN IN THE SPEC FILE IS
   THE FIRST CALL OF THE TEXT. Nothing here needs review but that
   each of the four theorems has the statement of its name
   (SimplifyJoinHandlerNoJoinStatesSpec.v). NOTHING IS ASSUMED IN THIS
   FILE. THE STATEMENT OF THE UNIT ([handler_no_join_machine_statement])
   IS NOT PROVED HERE: it is proved in
   SimplifyJoinHandlerNoJoinStatesProofs.v.

   - [no_join_text_begins]: by computation. What follows the map in
     the text is found by Rocq.
   - [port_no_join_claims_iff]: by the kit's theorem that the form
     of a claim over a machine, at the machine of the text, is the
     form of the states ([port_if_returns_ok_iff]), three times.
   - [port_no_join_conditions_iff]: by the kit's theorem that the
     form of a call after another over a machine is the form of the
     states ([port_later_ok_iff]); for the nest, twice, and then
     the theorem that the instance of the nest of the parameters
     given the unknown types is that nest
     ([port_unknown_types_asks_calls_iff],
     SimplifyJoinUnknownTypesStatesProofs.v).
   - [port_handler_no_join_premise_parts]: by unfolding, and the two
     theorems before it.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List String.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Alloc_mode Apply_cont_rewrite_id Bound_name
  Bound_parameter Bound_parameters Bound_var
  Continuation_extra_params_and_args Continuation_use_kind Downwards_acc
  Downwards_env Flambda2_types Flambda_debug_uid Flambda_features
  Flambda_kind Lifted_constant_state List ListLabels Name Name_mode
  One_continuation_use Replay_history Scope Simple Target_system Variable_.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyMachineReadingsSpec SimplifyJoinEquationsStatesProofs
  SimplifyJoinUseEnvTextsSpec SimplifyJoinHandlerOneUseStatesSpec
  SimplifyJoinUnknownTypesMachineSpec SimplifyJoinUnknownTypesStatesSpec
  SimplifyJoinUnknownTypesStatesProofs SimplifyJoinHandlerNoJoinMachineSpec
  SimplifyJoinHandlerNoJoinStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The function of the Spec file is that of the text                     *)
(* ======================================================================== *)

Theorem no_join_text_begins : no_join_text_begins_statement.
Proof.
  intros replay cut_after use1 use2 rest is_recursive env_at_fork lifted
    params' extra.
  eexists. reflexivity.
Qed.

(* ======================================================================== *)
(* 2. The three claims                                                      *)
(* ======================================================================== *)

Theorem port_no_join_claims_iff : port_no_join_claims_iff_statement.
Proof.
  intros St Xs.
  pose (c_de := dcode_of DEd.t).
  pose (c_in := dcode_of (bool * BPsd.t * list Ud.t)).
  split.
  - intros [H1 H2 H3]. constructor.
    + intro denv.
      exact (proj2
               (port_if_returns_ok_iff St c_de _ denv _ _ _
                  (fun _ _ _ => iff_refl _))
               (H1 denv)).
    + intro denv.
      exact (proj2
               (port_if_returns_ok_iff St c_de _ denv _ _ _
                  (fun _ _ _ => iff_refl _))
               (H2 denv)).
    + intros is_recursive params' uses.
      exact (proj2
               (port_if_returns_ok_iff St c_in _ (is_recursive, params', uses)
                  _ _ _ (fun _ _ _ => iff_refl _))
               (H3 is_recursive params' uses)).
  - intros [H1 H2 H3]. constructor.
    + intro denv.
      exact (proj1
               (port_if_returns_ok_iff St c_de _ denv _ _ _
                  (fun _ _ _ => iff_refl _))
               (H1 denv)).
    + intro denv.
      exact (proj1
               (port_if_returns_ok_iff St c_de _ denv _ _ _
                  (fun _ _ _ => iff_refl _))
               (H2 denv)).
    + intros is_recursive params' uses.
      exact (proj1
               (port_if_returns_ok_iff St c_in _ (is_recursive, params', uses)
                  _ _ _ (fun _ _ _ => iff_refl _))
               (H3 is_recursive params' uses)).
Qed.

(* ======================================================================== *)
(* 3. The conditions on the caller                                          *)
(* ======================================================================== *)

Theorem port_no_join_conditions_iff : port_no_join_conditions_iff_statement.
Proof.
  intros St Rs Xs J replay env_at_fork lifted params' extra s0.
  split; [ | split].
  - apply iff_sym. pose (cu := dcode_of unit).
    exact (port_later_ok_iff St s0 cu _ tt _ _ _ (fun _ _ _ => iff_refl _)).
  - apply iff_sym. pose (ce := dcode_of EPA.t).
    exact
      (port_later_ok_iff St s0 ce _ extra _ _ _ (fun _ _ _ => iff_refl _)).
  - apply iff_sym.
    unfold port_no_join_asks_calls, gno_join_asks_calls, no_join_asks_calls.
    pose (c1 := dcode_of (option (RHd.t * bool) * DEd.t)).
    apply (port_later_ok_iff St s0 c1 _ (replay, env_at_fork)).
    intros _ denv1 s1.
    pose (c2 := dcode_of (DEd.t * LCS.t)).
    apply (port_later_ok_iff St s1 c2 _ (denv1, lifted)).
    intros s denv2 s'.
    apply and_iff2; [apply iff_refl | ].
    apply and_iff2; [apply iff_refl | ].
    exact
      (iff_sym
         (port_unknown_types_asks_calls_iff St Rs Xs J denv2 params' s')).
Qed.

(* ======================================================================== *)
(* 4. The whole premise, part by part                                       *)
(* ======================================================================== *)

Theorem port_handler_no_join_premise_parts : port_handler_no_join_premise_parts_statement.
Proof.
  intros St Rs X Xs J Dv Dn tv vr tnm nmr Vs replay uses env_at_fork lifted
    params' extra tenv params kinds s.
  destruct
    (port_no_join_conditions_iff St Rs Xs J replay env_at_fork lifted params'
       extra s)
    as (Hf & He & Ha).
  pose proof (port_no_join_claims_iff St Xs) as Hc.
  split.
  - intros ((G1 & G2 & G3 & G4) & Hok & Hh & H2 & H3 & H4 & H5 & H6).
    split;
      [split;
         [exact G1
         | split; [exact G2 | split; [exact G3 | exact (proj1 Hc G4)]]]
      | ].
    split; [exact Hok | split; [exact Hh | split; [exact H2 | ]]].
    split; [exact (proj1 Hf H3) | split; [exact (proj1 He H4) | ]].
    split; [exact (proj1 Ha H5) | exact H6].
  - intros ((G1 & G2 & G3 & G4) & Hok & Hh & H2 & H3 & H4 & H5 & H6).
    split;
      [split;
         [exact G1
         | split; [exact G2 | split; [exact G3 | exact (proj2 Hc G4)]]]
      | ].
    split; [exact Hok | split; [exact Hh | split; [exact H2 | ]]].
    split; [exact (proj2 Hf H3) | split; [exact (proj2 He H4) | ]].
    split; [exact (proj2 Ha H5) | exact H6].
Qed.

(* ====================================================================== *)
(* THE PART FROM HERE TO THE END IS THIS FILE AS IT WAS BEFORE THE PART
   ABOVE WAS PUT IN IT. *)

From Stdlib Require Import ZArith Bool List String Lia.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Alloc_mode Apply_cont_rewrite_id Bound_name
  Bound_parameter Bound_parameters Bound_var
  Continuation_extra_params_and_args Continuation_use_kind Downwards_acc
  Downwards_env Flambda2_types Flambda_debug_uid Flambda_features
  Flambda_kind Lifted_constant_state List ListLabels Name Name_mode
  One_continuation_use Replay_history Scope Simple Target_system Variable_.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyJoinEquationsProofs
  SimplifyJoinDefineProofs SimplifyJoinUnknownTypesProofs
  SimplifyJoinHandlerNoJoinProofs SimplifyMachineSpec SimplifyMachineProofs
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyCallSites SimplifyTextCallsSpec
  SimplifyListTactics SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyStateLawsMachineSpec SimplifyStateLawsMachineProofs
  SimplifyExprStateLawsSpec SimplifyMachineReadingsSpec
  SimplifyEnvironmentsPortSpec SimplifyEnvironmentsPortProofs
  SimplifyJoinUseEnvTextsSpec SimplifyJoinUseEnvPortProofs
  SimplifyJoinDefineStatesSpec SimplifyJoinDefineStatesProofs
  SimplifyJoinUnknownTypesStatesSpec
  SimplifyJoinUnknownTypesStatesProofs SimplifyJoinHandlerOneUseStatesSpec
  SimplifyJoinHandlerOneUseStatesProofs SimplifyJoinHandlerNoJoinMachineSpec
  SimplifyJoinHandlerNoJoinStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The nest of the parameters, asked after a later state                 *)
(* ======================================================================== *)

(* THE LEMMA OWED BY THE FIRST STOP. The nest of the parameters given
   the unknown types, asked after a state that holds the environment,
   is asked after every state that comes after it: the record of the
   text of the environment, which the nest reads at its state, is the
   same at the later state (the law that it follows the states); and
   what is asked of a call after a state is asked of it after a later
   one ([later_ok_later], of the kit). Where there is no parameter
   the nest asks nothing. *)
Lemma unknown_types_asks_later (St : states) (L : stays_laws St)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (denv : DEd.t) (params' : BPsd.t)
    (s s' : ocaml_state) :
  port_de_text_follows St Xs ->
  stays St s s' -> held St s denv ->
  unknown_types_asks_calls St Rs Xs J denv params' s ->
  unknown_types_asks_calls St Rs Xs J denv params' s'.
Proof.
  intros FT Hst Hd H.
  assert (E : port_de_text Xs s' denv = port_de_text Xs s denv)
    by exact (FT s s' denv Hst Hd).
  assert (E' : port_de_te Xs s' denv = port_de_te Xs s denv)
    by exact (f_equal DEt.typing_env E).
  unfold unknown_types_asks_calls in *. rewrite E, E'.
  destruct (SimplifyJoinReadingsSpec.params_of J params') as [ | p l];
    [exact I | ].
  cbn [unknown_modes_made_calls] in *.
  exact (later_ok_later St s s' (dcode_of unit) _ tt _ _ L Hst H).
Qed.

(* ======================================================================== *)
(* 2. The calls of the text are in the list of record                       *)
(* ======================================================================== *)

Section The_calls.

  Context (starts : run_start -> Prop).

  Local Abbreviation St := (record_states starts).

  Lemma keeps_use_envs_map (is_recursive : bool) (params' : BPsd.t)
      (uses : list Ud.t) :
    call_keeps St (is_recursive, params', uses)
      (use_envs_map is_recursive params' uses).
  Proof.
    keeps_by Handler_sites.site_map_use_envs (is_recursive, params', uses)
      using (in_text Handler_sites.text_calls_handler).
  Qed.

  Lemma keeps_only_cold_uses (l : list (tuple3 DEd.t ARI.t CUK.t)) :
    call_keeps St l
      (SimplifyPort.decl.List.for_all
         (fun '(T3 use_env _ _) => DEd.is_cold use_env) l).
  Proof.
    keeps_by Handler_sites.site_only_cold_uses l
      using (in_text Handler_sites.text_calls_handler).
  Qed.

  Lemma keeps_escapes (l : list (tuple3 DEd.t ARI.t CUK.t)) :
    call_keeps St l
      (SimplifyPort.decl.List.exists_
         (fun '(T3 _ _ cont_use_kind) =>
            match (cont_use_kind : CUK.t) with
            | CUK.Inlinable | CUK.Non_inlinable false => ret false
            | CUK.Non_inlinable true => ret true
            end)
         l).
  Proof.
    keeps_by Handler_sites.site_escapes l
      using (in_text Handler_sites.text_calls_handler).
  Qed.

  Lemma keeps_join_points :
    call_keeps St tt (SimplifyPort.decl.Flambda_features.join_points tt).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => SimplifyPort.decl.Flambda_features.join_points p))
      tt using (in_list calls_Flambda_features).
  Qed.

  Lemma keeps_add_unknown (extra : bool) (denv : DEd.t) (params' : BPsd.t) :
    call_keeps St
      (extra, @None (list SimplifyPort.decl.Alloc_mode.For_types.t),
       @None SimplifyPort.decl.Name_mode.t, denv, params')
      (DEd.add_parameters_with_unknown_types extra None None denv params').
  Proof.
    keeps_by
      (mk_call _ _
         (fun p =>
            DEd.add_parameters_with_unknown_types (F (F (F (F p))))
              (S (F (F (F p)))) (S (F (F p))) (S (F p)) (S p)))
      (extra, @None (list SimplifyPort.decl.Alloc_mode.For_types.t),
       @None SimplifyPort.decl.Name_mode.t, denv, params')
      using (in_list calls_Downwards_env).
  Qed.

  Lemma keeps_no_join_analysis (denv : DEd.t) :
    call_keeps St (@None (T.Join_analysis.t ARI.t), denv)
      (DEd.with_join_analysis None denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DEd.with_join_analysis (F p) (S p)))
      (@None (T.Join_analysis.t ARI.t), denv)
      using (in_list calls_Downwards_env).
  Qed.

  Lemma keeps_mark_as_cold (denv : DEd.t) :
    call_keeps St denv (DEd.mark_as_cold denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DEd.mark_as_cold p)) denv
      using (in_list calls_Downwards_env).
  Qed.

  (* ====================================================================== *)
  (* 3. The mark of a cold handler                                          *)
  (* ====================================================================== *)

  (* THE STEP that marks the environment as cold where every use is
     cold, from a state with [ok] that holds the environment: the
     state after has [ok], comes after it and holds the answer, and
     the typing environment of the text of the answer, read at the
     state after, is that of the environment given, read at the state
     of the step (by the claim, where the call is made; the
     environment itself and the same state, where it is not). *)
  Lemma marked_walk (Xs : ocaml_state -> expr_readings) (cold : bool)
      (denv : DEd.t) (n : nat) (s : ocaml_state) :
    (forall d : DEd.t,
       if_returns_ok St d (DEd.mark_as_cold d)
         (fun s0 d' s' => port_de_te Xs s' d' = port_de_te Xs s0 d)) ->
    ok St s -> held St s denv ->
    wp (if cold then DEd.mark_as_cold denv else ret denv)
      (fun denv' s' =>
         ok St s' /\ grows St s s' /\ stays St s s' /\ held St s' denv'
         /\ port_de_te Xs s' denv' = port_de_te Xs s denv)
      any_exn n s.
  Proof.
    intros C Hok Hd. pose proof (Lb starts) as L. destruct cold.
    - walk_end L (keeps_mark_as_cold denv) with (C denv) as denv' s' Hte.
      split; [assumption | split; [assumption | split; [assumption | ]]].
      split; [assumption | exact Hte].
    - apply wp_ret.
      split; [exact Hok | split; [apply grows_refl | split]].
      + apply (stays_refl St L).
      + split; [exact Hd | reflexivity].
  Qed.

End The_calls.

(* ======================================================================== *)
(* 4. The walk                                                              *)
(* ======================================================================== *)

Section The_walk.

  Context (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv Dn : Type} (tv : table_view VS.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> VS.t -> variable).

  Local Abbreviation St := (record_states starts).

  Context (GU : unknown_types_groups St Rs X Xs J tv vr tnm nmr Vs)
    (FT : port_de_text_follows St Xs).

  (* THE READING OF AN ENVIRONMENT THAT A CALL ANSWERS WITH THE TYPING
     ENVIRONMENT OF ITS TEXT KEPT: where the typing environment of the
     text of [denv'], read at a later state [s'], is that of [denv],
     read at [s], what the second reads as at [s] the first reads as
     at [s']. By the law that the reading of a typing environment
     held follows the states; the typing environment of the text of
     an environment held is held (the law of the text, and its
     projection, which is in the list). *)
  Lemma text_reads_set (s s' : ocaml_state) (denv denv' : DEd.t)
      (tenv : Typing_env.t) :
    ok St s -> held St s denv -> stays St s s' ->
    port_de_te Xs s' denv' = port_de_te Xs s denv ->
    env_reads (Rs s) (port_de_te Xs s denv) tenv ->
    env_reads (Rs s') (port_de_te Xs s' denv') tenv.
  Proof.
    intros Hok Hd Hst E Hr.
    destruct GU as (TEF & TH & _).
    pose proof (proj2 (type_env_follow_iff St Rs) TEF) as TF.
    assert (Ht : held St s (port_de_text Xs s denv))
      by exact (TH s denv Hok Hd).
    destruct (held_text_fields starts s _ Hok Ht) as (Hte & _).
    rewrite E.
    exact (env_later St Rs TF s s' _ tenv Hr Hst Hte).
  Qed.

  (* THE READING OF AN ENVIRONMENT HELD, AT A LATER STATE: the same,
     where the environment is the same; the record of its text is the
     same at the later state by THE LAW THAT THE TEXT FOLLOWS THE
     STATES. *)
  Lemma text_reads_later (s s' : ocaml_state) (denv : DEd.t)
      (tenv : Typing_env.t) :
    ok St s -> held St s denv -> stays St s s' ->
    env_reads (Rs s) (port_de_te Xs s denv) tenv ->
    env_reads (Rs s') (port_de_te Xs s' denv) tenv.
  Proof.
    intros Hok Hd Hst Hr.
    assert (E : port_de_text Xs s' denv = port_de_text Xs s denv)
      by exact (FT s s' denv Hst Hd).
    exact
      (text_reads_set s s' denv denv tenv Hok Hd Hst
         (f_equal DEt.typing_env E) Hr).
  Qed.

  (* THE WHOLE PREMISE OF THE PARAMETERS GIVEN THE UNKNOWN TYPES, MADE AT
     THE STATE OF A CALL, from its parts: the eleven laws and claims
     (taken as they are), that the state has [ok] and holds the
     environment and the parameters, and the start at that state. *)
  Lemma unknown_types_premise_made (denv : DEd.t) (params' : BPsd.t)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state) :
    ok St s -> held St s (denv, params') ->
    unknown_types_start St Rs X Xs J tv vr denv params' tenv params kinds s ->
    port_unknown_types_premise St Rs X Xs J tv vr tnm nmr Vs denv params'
      tenv params kinds s.
  Proof.
    intros Hok Hh Hstart.
    exact
      (proj2
         (port_unknown_types_premise_parts St Rs X Xs J Dv Dn tv vr tnm nmr
            Vs denv params' tenv params kinds s)
         (conj GU (conj Hok (conj Hh Hstart)))).
  Qed.

  Context (KR : port_with_replay_keeps_te St Xs)
    (HC : no_join_claims St Xs).

  (* THE CASE, from a state with [ok] that holds the inputs and at
     which the conditions on the caller and the start hold. *)
  Lemma no_join_walk (replay : option (RHd.t * bool))
      (cut_after : option SimplifyPort.decl.Scope.t) (uses : list Ud.t)
      (is_recursive : bool) (env_at_fork : DEd.t) (lifted : LCS.t)
      (params' : BPsd.t) (extra : EPA.t) (tenv : Typing_env.t)
      (params : list variable) (kinds : list (flambda_kind * param_subkind))
      (n : nat) (s : ocaml_state) :
    ok St s ->
    held St s (replay, uses, env_at_fork, lifted, params', extra) ->
    2 <= Datatypes.length uses ->
    join_flag_off_from St s ->
    no_extra_params_from St J extra s ->
    no_join_asks_calls St Rs Xs J replay env_at_fork lifted params' s ->
    no_join_start Rs X Xs J tv vr env_at_fork params' tenv params kinds s ->
    wp
      (SimplifyPort.Join_points.compute_handler_env replay cut_after uses
         is_recursive env_at_fork lifted params' extra)
      (fun result s' =>
         SimplifyPort.Join_points.is_single_inlinable_use result = false
         /\ SimplifyPort.Join_points.extra_params_and_args result = extra
         /\ exists target : Typing_env.t,
              env_reads (Rs s')
                (port_de_te Xs s'
                   (SimplifyPort.Join_points.handler_env result))
                target
              /\ handler_made tenv params kinds target)
      any_exn n s.
  Proof.
    intros Hok Hheld Huses Hflag Hextra Hasks
      (Hread & [Hparams Hkinds] & Hfits & Hnodup & Hfresh).
    pose proof (Lb starts) as L.
    pose proof GU as (_ & _ & FV & _).
    pose proof HC as [Canalysis Ccold Cmany].
    assert
      (Creplay :
        forall (r : option (RHd.t * bool)) (d : DEd.t),
          if_returns_ok St (r, d) (DEd.with_replay_history r d)
            (fun s0 d' s' => port_de_te Xs s' d' = port_de_te Xs s0 d)).
    { intros r d. pose (c := dcode_of (option (RHd.t * bool) * DEd.t)).
      exact
        (proj2
           (port_if_returns_ok_iff St c _ (r, d) _ _ _
              (fun _ _ _ => iff_refl _))
           (KR r d)). }
    held_split L.
    unfold join_flag_off_from in Hflag.
    unfold no_extra_params_from in Hextra.
    unfold no_join_asks_calls in Hasks.
    destruct uses as [ | use1 [ | use2 uses]];
      [exfalso; cbn in Huses; lia | exfalso; cbn in Huses; lia | ].
    unfold SimplifyPort.Join_points.compute_handler_env.
    cbv beta iota zeta.
    (* The environments of the uses: as many as the uses. *)
    walk L (keeps_use_envs_map starts is_recursive params'
              (use1 :: use2 :: uses))
      with (Cmany is_recursive params' (use1 :: use2 :: uses))
      as use_envs s1 Hlen.
    destruct use_envs as [ | e1 [ | e2 es]];
      [discriminate Hlen | discriminate Hlen | ].
    clear Hlen.
    assert (Hok1 : ok St s1) by assumption.
    assert (Hst01 : stays St s s1) by stays_chain L.
    assert (Hfork1 : held St s1 env_at_fork) by held_solve L.
    pose proof
      (text_reads_later s s1 env_at_fork tenv Hok ltac:(assumption) Hst01
         Hread)
      as Hread1.
    (* The replay history, which keeps the typing environment of the
       text; the lifted constants, which lose no reading. *)
    walk2 L (keeps_with_replay_history starts replay env_at_fork) with Hasks
      and (Creplay replay env_at_fork) as denv1 s2 Hasks1 Hte1.
    assert (Hst12 : stays St s1 s2) by stays_chain L.
    pose proof
      (text_reads_set s1 s2 env_at_fork denv1 tenv Hok1 Hfork1 Hst12 Hte1
         Hread1)
      as Hread2.
    walk L (keeps_add_lifted starts None denv1 lifted) with Hasks1
      as denv2 s3 Hasks2.
    destruct Hasks2 as (Hsame & Hwidth & Hnest3).
    assert (Hok3 : ok St s3) by assumption.
    assert (Hd2 : held St s3 denv2) by assumption.
    pose proof (Hsame tenv Hread2) as Hread3.
    (* The flag: no join is made. *)
    walk L (keeps_join_points starts) with Hflag as flag s4 Hoff.
    subst flag. apply wp_bind. apply wp_ret. cbn [orb]. cbv beta iota.
    (* THE PARAMETERS: the whole premise of the parameters given the
       unknown types, made at the state of the call. *)
    assert (Hok4 : ok St s4) by assumption.
    assert (Hst34 : stays St s3 s4) by stays_chain L.
    assert (Hst04 : stays St s s4) by stays_chain L.
    assert (E34 : port_de_text Xs s4 denv2 = port_de_text Xs s3 denv2)
      by exact (FT s3 s4 denv2 Hst34 Hd2).
    assert
      (Hstart4 :
        unknown_types_start St Rs X Xs J tv vr denv2 params' tenv params
          kinds s4).
    { split;
        [exact (text_reads_later s3 s4 denv2 tenv Hok3 Hd2 Hst34 Hread3) | ].
      split.
      { split; [ | exact Hkinds].
        exact
          (ids_read_later St tv vr (fun p => fst (param_parts J p)) s s4 _
             params FV Hst04 Hparams). }
      split; [exact Hfits | split; [exact Hnodup | split; [exact Hfresh | ]]].
      split.
      - intro Hne. rewrite E34. apply Hwidth. intro Hnil. apply Hne.
        rewrite Hnil in Hparams. inversion Hparams. reflexivity.
      - exact
          (unknown_types_asks_later St L Rs Xs J denv2 params' s3 s4 FT Hst34
             Hd2 Hnest3). }
    assert (Hheld4 : held St s4 (denv2, params')) by held_solve L.
    walk L (keeps_add_unknown starts false denv2 params')
      with
        (unknown_types_machine starts Rs X Xs J Dv Dn tv vr tnm nmr Vs false
           denv2 params' tenv params kinds n s4
           (unknown_types_premise_made denv2 params' tenv params kinds s4
              Hok4 Hheld4 Hstart4))
      as denv3 s5 Hmade3.
    destruct Hmade3 as (tenv3 & Hte3 & Htyped3).
    cbv beta.
    (* THE EXTRA PARAMETERS, which are none: the same premise, of no
       parameter, from the environment that the parameters gave. *)
    assert (Hok5 : ok St s5) by assumption.
    assert (Hd3 : held St s5 denv3) by assumption.
    walk L (keeps_extra_params starts extra) with Hextra
      as extra_params s6 Hnone.
    assert (Hok6 : ok St s6) by assumption.
    assert (Hst56 : stays St s5 s6) by stays_chain L.
    assert
      (Hstart6 :
        unknown_types_start St Rs X Xs J tv vr denv3 extra_params tenv3 [] []
          s6).
    { split;
        [exact (text_reads_later s5 s6 denv3 tenv3 Hok5 Hd3 Hst56 Hte3) | ].
      split; [unfold params_read_at; rewrite Hnone; split; constructor | ].
      split; [exact (proj1 (proj1 Htyped3)) | ].
      split; [exact (NoDup_nil _) | split; [exact (Forall_nil _) | ]].
      split; [intro Hne; exfalso; exact (Hne eq_refl) | ].
      unfold unknown_types_asks_calls. rewrite Hnone. exact I. }
    assert (Hheld6 : held St s6 (denv3, extra_params)) by held_solve L.
    walk L (keeps_add_unknown starts true denv3 extra_params)
      with
        (unknown_types_machine starts Rs X Xs J Dv Dn tv vr tnm nmr Vs true
           denv3 extra_params tenv3 [] [] n s6
           (unknown_types_premise_made denv3 extra_params tenv3 [] [] s6 Hok6
              Hheld6 Hstart6))
      as denv4 s7 Hmade4.
    destruct Hmade4 as (tenv4 & Hte4 & Htyped4).
    apply wp_bind. apply wp_ret. cbv beta iota.
    (* No analysis of a join, and the mark of a cold handler: each
       keeps the typing environment of the text. *)
    assert (Hok7 : ok St s7) by assumption.
    assert (Hd4 : held St s7 denv4) by assumption.
    walk L (keeps_no_join_analysis starts denv4) with (Canalysis denv4)
      as denv5 s8 Hte5.
    assert (Hok8 : ok St s8) by assumption.
    assert (Hd5 : held St s8 denv5) by assumption.
    assert (Hst78 : stays St s7 s8) by stays_chain L.
    pose proof
      (text_reads_set s7 s8 denv4 denv5 tenv4 Hok7 Hd4 Hst78 Hte5 Hte4)
      as Hread8.
    walk L (keeps_only_cold_uses starts (e1 :: e2 :: es)) as cold s9.
    cbv beta.
    assert (Hok9 : ok St s9) by assumption.
    assert (Hd5' : held St s9 denv5) by held_solve L.
    assert (Hst89 : stays St s8 s9) by stays_chain L.
    pose proof (text_reads_later s8 s9 denv5 tenv4 Hok8 Hd5 Hst89 Hread8)
      as Hread9.
    eapply wp_then;
      [exact (marked_walk starts Xs cold denv5 n s9 Ccold Hok9 Hd5') | ].
    intros denv6 s10 (Hok10 & Hg10 & Hst910 & Hd6 & Hte6). cbv beta.
    pose proof
      (text_reads_set s9 s10 denv5 denv6 tenv4 Hok9 Hd5' Hst910 Hte6 Hread9)
      as Hread10.
    walk L (keeps_escapes starts (e1 :: e2 :: es)) as escapes s11.
    assert (Hst1011 : stays St s10 s11) by stays_chain L.
    pose proof
      (text_reads_later s10 s11 denv6 tenv4 Hok10 Hd6 Hst1011 Hread10)
      as Hread11.
    apply wp_ret.
    cbn [SimplifyPort.Join_points.handler_env
         SimplifyPort.Join_points.is_single_inlinable_use
         SimplifyPort.Join_points.extra_params_and_args].
    split; [reflexivity | split; [reflexivity | ]].
    exists tenv4. split; [exact Hread11 | ].
    apply (handler_shown tenv tenv4 params kinds Hnodup).
    exact
      (params_typed_then_none tenv tenv3 tenv4 params kinds Htyped3 Htyped4).
  Qed.

End The_walk.

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

Theorem handler_no_join_machine : handler_no_join_machine_statement.
Proof.
  intros starts Rs X Xs J Dv Dn tv vr tnm nmr Vs replay cut_after uses
    is_recursive env_at_fork lifted params' extra tenv params kinds n s
    Hprem.
  destruct
    (proj1
       (port_handler_no_join_premise_parts (record_states starts) Rs X Xs J
          Dv Dn tv vr tnm nmr Vs replay uses env_at_fork lifted params' extra
          tenv params kinds s)
       Hprem)
    as (G & Hok & Hheld & Huses & Hflag & Hextra & Hasks & Hstart).
  destruct G as (GU & FT & KR & HC).
  exact
    (no_join_walk starts Rs X Xs J tv vr tnm nmr Vs GU FT KR HC replay
       cut_after uses is_recursive env_at_fork lifted params' extra tenv
       params kinds n s Hok Hheld Huses Hflag Hextra Hasks Hstart).
Qed.
