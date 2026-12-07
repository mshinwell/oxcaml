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


(* Proofs of the statements of FlambdaSimulationModuloSpec.v. Nothing
   here needs review.

   The way by rounds is proved first, as FlambdaRoundsProofs.v proves
   it for [refines]: an exit of the source is followed round by round,
   and a run of the target that has ended bounds the rounds of the
   source. The other three ways make rounds: a step answered in step
   or by steps is a round of one step, and a step that the target does
   not answer is put in the round of the next step that it answers.
   The way up to a renaming is the way in step, of the relation that
   holds of a state where it holds of the state moved by some
   permutation (FlambdaLocationsMachineSpec.step_permuted_statement). *)

From Stdlib Require Import ZArith List Bool Arith Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaHeapSpec
  FlambdaNominalSpec FlambdaNameAbstractionSpec FlambdaLocationsSpec
  FlambdaLocationsProofs FlambdaLocationsMachineSpec
  FlambdaLocationsMachineProofs FlambdaExitWorldSpec FlambdaExitWorldProofs
  FlambdaRefinesModuloRenamingSpec FlambdaRefinesModuloRenamingProofs
  FlambdaRefinesModuloProofs FlambdaSimulationModuloSpec.
Import ListNotations.

(* ======================================================================== *)
(* Runs and worlds                                                          *)
(* ======================================================================== *)

Lemma run_one (s : state) : run 1 s = step s.
Proof. rewrite run_succ. destruct (step s); reflexivity. Qed.

Lemma run_step_succ (n : nat) (s t : state) :
  step s = Step t -> run (S n) s = run n t.
Proof. intros Hstep. rewrite run_succ, Hstep. reflexivity. Qed.

(* A state and a state that a run of it comes to leave the same
   worlds. *)
Lemma exits_world_run (n : nat) :
  ∀ (s t : state) (w : exit_world),
    run n s = Step t -> exits_world s w <-> exits_world t w.
Proof.
  induction n as [ | n IH]; intros s t w Hrun.
  - simpl in Hrun. injection Hrun as <-. reflexivity.
  - rewrite run_succ in Hrun.
    destruct (step s) as [s1 | k vs hp rd | ] eqn:Hstep;
      [ | discriminate Hrun | discriminate Hrun ].
    split; intros Hw.
    + apply (IH s1 t w Hrun), (exits_world_step s s1 w Hstep), Hw.
    + apply (exits_world_step s s1 w Hstep), (IH s1 t w Hrun), Hw.
Qed.

(* A state whose step is an exit leaves the world of that exit, with
   its own static environment. *)
Lemma exits_world_now (s : state) (k : continuation) (vs : list value)
    (hp : heap) (rd : read_record) :
  step s = Exit k vs hp rd ->
  exits_world s (Exit_world k vs (state_statics s) hp rd).
Proof.
  intros Hstep. exists 0, s.
  split; [ reflexivity | split; [ exact Hstep | reflexivity ] ].
Qed.

(* No run of a state that leaves a world is undefined. *)
Lemma exits_world_not_undefined (n : nat) (s : state) (w : exit_world) :
  exits_world s w -> run n s = Undefined -> False.
Proof.
  intros Hw Hrun.
  pose proof (behaviour_unique s Goes_wrong _ (ex_intro _ n Hrun)
    (exits_world_exits s w Hw)) as Hsame.
  discriminate Hsame.
Qed.

(* ======================================================================== *)
(* Some steps answered by some steps                                        *)
(* ======================================================================== *)

Section Rounds_world.

Variable related : state -> state -> Prop.
Variable W : exit_world -> exit_world -> Prop.

Hypothesis Hround :
  ∀ s s' : state, related s s' -> ∃ n : nat, round_answered related W n s s'.

(* An exit of the source, reached by a run of [n] steps, is answered by
   an exit of the target with a related world. *)
Lemma rounds_world_exit (n : nat) :
  ∀ (s s' last : state) (w : exit_world),
    related s s' ->
    run n s = Step last ->
    step last
    = Exit (exit_cont w) (exit_values w) (exit_heap w) (exit_reads w) ->
    state_statics last = exit_statics w ->
    ∃ w' : exit_world, exits_world s' w' ∧ W w w'.
Proof.
  induction n as [n IH] using (well_founded_induction lt_wf).
  intros s s' last w Hrel Hrun Hlast Hstatics.
  assert (Hw : exits_world s w)
    by (exists n, last; split; [ exact Hrun | split; assumption ]).
  destruct (Hround s s' Hrel) as [j Hanswer].
  unfold round_answered in Hanswer.
  destruct (run (S j) s) as [t | k vs hp rd | ] eqn:Hj.
  - destruct Hanswer as (m & t' & Hrun' & Hrel').
    destruct (Nat.le_gt_cases (S j) n) as [Hle | Hlt].
    + (* The run to the exit goes through the state of the round. *)
      pose proof (run_step_prefix (S j) n s t last Hle Hj Hrun) as Hrest.
      assert (Hless : n - S j < n) by lia.
      destruct (IH (n - S j) Hless t t' last w Hrel' Hrest Hlast Hstatics)
        as (w' & Hw' & Hrelated).
      exists w'. split; [ | exact Hrelated ].
      apply (exits_world_run (S m) s' t' w' Hrun'), Hw'.
    + (* The round is longer than the run to the exit, and so ends at
         the exit. *)
      exfalso.
      pose proof (last_run_exit n s last _ _ _ _ Hrun Hlast) as Hexit.
      replace (S j) with (n + 1 + (S j - (n + 1))) in Hj by lia.
      rewrite run_add, Hexit in Hj. discriminate Hj.
  - destruct Hanswer as (w0 & w0' & Hw0 & Hw0' & Hrelated).
    rewrite (exits_world_unique s w w0 Hw Hw0).
    exists w0'. split; [ exact Hw0' | exact Hrelated ].
  - exfalso. exact (exits_world_not_undefined (S j) s w Hw Hj).
Qed.

(* If the run of the target has ended, the source goes wrong or exits:
   each round uses up at least one step of the target. *)
Lemma rounds_world_ends (m : nat) :
  ∀ (s s' : state) (b : behaviour),
    related s s' ->
    ended (run m s') b ->
    behaves s Goes_wrong ∨ ∃ w : exit_world, exits_world s w.
Proof.
  induction m as [m IH] using (well_founded_induction lt_wf).
  intros s s' b Hrel Hended.
  destruct (Hround s s' Hrel) as [j Hanswer].
  unfold round_answered in Hanswer.
  destruct (run (S j) s) as [t | k vs hp rd | ] eqn:Hj.
  - destruct Hanswer as (i & t' & Hrun & Hrel').
    destruct (Nat.lt_ge_cases m (S i)) as [Hshort | Hlong].
    + exfalso. replace (S i) with (m + (S i - m)) in Hrun by lia.
      rewrite (ended_stable m _ s' b Hended) in Hrun.
      rewrite Hrun in Hended. destruct b; contradiction.
    + replace m with (S i + (m - S i)) in Hended by lia.
      rewrite run_add, Hrun in Hended.
      assert (Hless : m - S i < m) by lia.
      destruct (IH (m - S i) Hless t t' b Hrel' Hended)
        as [[n Hwrong] | [w Hw]].
      * left. exists (S j + n). rewrite run_add, Hj. exact Hwrong.
      * right. exists w. apply (exits_world_run (S j) s t w Hj), Hw.
  - right. destruct Hanswer as (w & _ & Hw & _). exists w. exact Hw.
  - left. exists (S j). exact Hj.
Qed.

Lemma rounds_world_refines (s s' : state) :
  related s s' -> refines_world W s s'.
Proof.
  intros Hrel. split.
  - intros w (n & last & Hrun & Hlast & Hstatics).
    exact (rounds_world_exit n s s' last w Hrel Hrun Hlast Hstatics).
  - intros b Hnot Hb. destruct (behaves_ended s' b Hnot Hb) as [m Hended].
    exact (rounds_world_ends m s s' b Hrel Hended).
Qed.

End Rounds_world.

Theorem rounds_refines_world : rounds_refines_world_statement.
Proof.
  intros related W Hround s s' Hrel.
  exact (rounds_world_refines related W Hround s s' Hrel).
Qed.

(* ======================================================================== *)
(* In step, and one step answered by one or more                            *)
(* ======================================================================== *)

(* Two states that step together make a round of one step. *)
Lemma round_of_in_step (related : state -> state -> Prop)
    (W : exit_world -> exit_world -> Prop) (s s' : state) :
  answered_in_step related W s s' -> round_answered related W 0 s s'.
Proof.
  unfold answered_in_step, round_answered. rewrite run_one.
  destruct (step s) as [t | k vs hp rd | ] eqn:Hstep,
    (step s') as [t' | k' vs' hp' rd' | ] eqn:Hstep';
    try contradiction; try (intros _; exact I).
  - intros Hrel. exists 0, t'.
    split; [ rewrite run_one; exact Hstep' | exact Hrel ].
  - intros Hrelated.
    exists (Exit_world k vs (state_statics s) hp rd),
      (Exit_world k' vs' (state_statics s') hp' rd').
    split; [ exact (exits_world_now s k vs hp rd Hstep) | ].
    split; [ exact (exits_world_now s' k' vs' hp' rd' Hstep') | ].
    exact Hrelated.
Qed.

(* A step answered by one or more steps makes a round of one step of
   the source. *)
Lemma round_of_steps (related : state -> state -> Prop)
    (W : exit_world -> exit_world -> Prop) (s s' : state) :
  answered_by_steps related W s s' -> round_answered related W 0 s s'.
Proof.
  unfold answered_by_steps, round_answered. rewrite run_one.
  destruct (step s) as [t | k vs hp rd | ] eqn:Hstep.
  - intros Hanswer. exact Hanswer.
  - intros (k' & vs' & hp' & rd' & Hstep' & Hrelated).
    exists (Exit_world k vs (state_statics s) hp rd),
      (Exit_world k' vs' (state_statics s') hp' rd').
    split; [ exact (exits_world_now s k vs hp rd Hstep) | ].
    split; [ exact (exits_world_now s' k' vs' hp' rd' Hstep') | ].
    exact Hrelated.
  - intros _. exact I.
Qed.

Theorem simulation_refines_world : simulation_refines_world_statement.
Proof.
  intros related W Hstep s s' Hrel.
  apply (rounds_refines_world related W); [ | exact Hrel ].
  intros t t' Hrel'. exists 0. apply round_of_in_step, Hstep, Hrel'.
Qed.

Theorem stuttering_refines_world : stuttering_refines_world_statement.
Proof.
  intros related W Hsteps s s' Hrel.
  apply (rounds_refines_world related W); [ | exact Hrel ].
  intros t t' Hrel'. exists 0. apply round_of_steps, Hsteps, Hrel'.
Qed.

(* ======================================================================== *)
(* A step that the target may not answer                                    *)
(* ======================================================================== *)

(* Where the source steps alone, the round of the state that it steps to
   is made one step longer. The number of the relation decreases at each
   step that the target does not answer, so a round is found by
   induction on it. *)
Lemma lagging_round (related : nat -> state -> state -> Prop)
    (W : exit_world -> exit_world -> Prop)
    (Hlag :
      ∀ (n : nat) (s s' : state),
        related n s s' -> answered_or_lags related W n s s')
    (n : nat) :
  ∀ s s' : state,
    related n s s' ->
    ∃ j : nat,
      round_answered (fun t t' => ∃ m : nat, related m t t') W j s s'.
Proof.
  induction n as [n IH] using (well_founded_induction lt_wf).
  intros s s' Hrel. pose proof (Hlag n s s' Hrel) as Hanswer.
  unfold answered_or_lags in Hanswer.
  destruct (step s) as [t | k vs hp rd | ] eqn:Hstep.
  - destruct Hanswer as [(m & t' & Hstep' & Hrel') | (m & Hless & Hrel')].
    + exists 0. unfold round_answered. rewrite run_one, Hstep.
      exists 0, t'.
      split; [ rewrite run_one; exact Hstep' | exists m; exact Hrel' ].
    + destruct (IH m Hless t s' Hrel') as [j Hround].
      exists (S j). unfold round_answered in Hround |- *.
      rewrite (run_step_succ (S j) s t Hstep).
      destruct (run (S j) t); [ exact Hround | | exact I ].
      destruct Hround as (w & w' & Hw & Hw' & Hrelated).
      exists w, w'. split; [ apply (exits_world_step s t w Hstep), Hw | ].
      split; [ exact Hw' | exact Hrelated ].
  - destruct Hanswer as (k' & vs' & hp' & rd' & Hstep' & Hrelated).
    exists 0. unfold round_answered. rewrite run_one, Hstep.
    exists (Exit_world k vs (state_statics s) hp rd),
      (Exit_world k' vs' (state_statics s') hp' rd').
    split; [ exact (exits_world_now s k vs hp rd Hstep) | ].
    split; [ exact (exits_world_now s' k' vs' hp' rd' Hstep') | ].
    exact Hrelated.
  - exists 0. unfold round_answered. rewrite run_one, Hstep. exact I.
Qed.

Theorem lagging_refines_world : lagging_refines_world_statement.
Proof.
  intros related W Hlag n s s' Hrel.
  apply (rounds_refines_world (fun t t' => ∃ m : nat, related m t t') W);
    [ | exists n; exact Hrel ].
  intros t t' [m Hrel']. exact (lagging_round related W Hlag m t t' Hrel').
Qed.

(* ======================================================================== *)
(* In step, up to a renaming of locations                                   *)
(* ======================================================================== *)

(* The relation holds of a state where it holds of the state moved by
   some permutation. *)
Definition related_up_to_renaming (related : state -> state -> Prop)
    (s s' : state) : Prop :=
  ∃ p : permutation, related (permute_state p s) s'.

(* Where the state moved by a permutation has its heap bind every
   location that it holds, so does the state. *)
Lemma unpermuted_locations_bound (p : permutation) (s : state) :
  state_locations_bound (permute_state p s) -> state_locations_bound s.
Proof.
  intros Hbound.
  pose proof (permute_state_locations_bound (inverse_permutation p) _ Hbound)
    as Hback.
  rewrite (proj1 (permute_state_inverse p s)) in Hback. exact Hback.
Qed.

(* The relation up to a permutation is kept in step, and two exits that
   it relates leave worlds that are the same modulo a renaming. *)
Lemma up_to_renaming_in_step (related : state -> state -> Prop)
    (Hbound : ∀ s s' : state, related s s' -> state_locations_bound s)
    (Hanswered :
      ∀ s s' : state, related s s' -> answered_up_to_renaming related s s')
    (s s' : state) :
  related_up_to_renaming related s s' ->
  answered_in_step (related_up_to_renaming related) worlds_modulo_renaming
    s s'.
Proof.
  intros [p Hrel].
  pose proof (unpermuted_locations_bound p s (Hbound _ _ Hrel)) as Hs.
  destruct (step_permuted p s Hs) as (p' & _ & Hstep_permuted).
  pose proof (Hanswered _ _ Hrel) as Hanswer.
  unfold answered_up_to_renaming in Hanswer.
  rewrite Hstep_permuted in Hanswer. unfold answered_in_step.
  destruct (step s) as [t | k vs hp rd | ],
    (step s') as [t' | k' vs' hp' rd' | ];
    cbn [permute_result] in Hanswer |- *; try contradiction; try exact I.
  - (* The two steps: the permutation of the premise after that of the
       step. *)
    destruct Hanswer as [q Hrel']. exists (compose_permutation q p').
    rewrite (act_compose _ _ state_laws). exact Hrel'.
  - (* The two exits: the exit of the source, moved, is the same modulo a
       renaming as the exit of the source and as that of the target. *)
    destruct Hanswer as [Hcont Hexits].
    unfold worlds_modulo_renaming. cbn [exit_cont exit_values exit_heap].
    split; [ exact Hcont | ].
    apply (exits_modulo_renaming_trans vs hp (map (permute_value p') vs)
      (permute_heap p' hp) vs' hp'); [ | exact Hexits ].
    apply location_names_not_seen.
Qed.

Theorem simulation_up_to_renaming_refines :
  simulation_up_to_renaming_refines_statement.
Proof.
  intros related Hbound Hanswered s s' Hrel. unfold refines_modulo_renaming.
  apply (simulation_refines_world (related_up_to_renaming related)
    worlds_modulo_renaming).
  - intros t t' Hrel'.
    exact (up_to_renaming_in_step related Hbound Hanswered t t' Hrel').
  - exists identity_permutation. rewrite (act_identity _ _ state_laws).
    exact Hrel.
Qed.
