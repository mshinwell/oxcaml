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


(* Proofs of the statements of FlambdaRefinesModuloSpec.v. Nothing here
   needs review.

   The laws of a relation between states are carried from the laws of
   the relation between worlds through FlambdaExitWorldProofs.v: a world
   that a state leaves is unique, and is that of the exit by which the
   state behaves. The four relations modulo a renaming, and the
   refinement up to locations, are those of their files by unfolding,
   and the laws of one step follow from the same worlds being left by a
   state and by the state that it steps to. *)

From Stdlib Require Import List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaExitWorldSpec
  FlambdaExitWorldProofs FlambdaUpToLocationsSpec FlambdaUpToLocationsProofs
  FlambdaRefinesModuloRenamingSpec FlambdaRefinesModuloRenamingProofs
  FlambdaImportsSpec FlambdaRefinesModuloSpec.
Import ListNotations.

(* ======================================================================== *)
(* Modulo a comparison of exits                                             *)
(* ======================================================================== *)

Theorem worlds_modulo_properties : worlds_modulo_properties_statement.
Proof.
  intros E. split; [ | split; [ | split ] ].
  - intros Hrefl w. split; [ reflexivity | apply Hrefl ].
  - intros Hsym w w' (Hcont & Hcompared).
    split; [ symmetry; exact Hcont | apply Hsym, Hcompared ].
  - intros Htrans w1 w2 w3 (Hcont12 & Hcompared12) (Hcont23 & Hcompared23).
    split; [ rewrite Hcont12; exact Hcont23 | ].
    exact (Htrans _ _ _ _ _ _ Hcompared12 Hcompared23).
  - intros Hrefl w w' (Hcont & Hvalues & Hheap).
    split; [ exact Hcont | ]. rewrite <- Hvalues, <- Hheap. apply Hrefl.
Qed.

(* ======================================================================== *)
(* Laws used at every relation between worlds                               *)
(* ======================================================================== *)

(* The equivalence is kept where the relation is made larger. *)
Lemma equivalent_world_weaken (R R' : exit_world -> exit_world -> Prop)
    (s s' : state) :
  (∀ w w' : exit_world, R w w' -> R' w w') ->
  equivalent_world R s s' -> equivalent_world R' s s'.
Proof.
  intros Himpl (Hwrong & Hdiverges & Hforward & Hbackward).
  split; [ exact Hwrong | ]. split; [ exact Hdiverges | ]. split.
  - intros w Hw. destruct (Hforward w Hw) as (w' & Hw' & Hrelated).
    exists w'. split; [ exact Hw' | apply Himpl, Hrelated ].
  - intros w' Hw'. destruct (Hbackward w' Hw') as (w & Hw & Hrelated).
    exists w. split; [ exact Hw | apply Himpl, Hrelated ].
Qed.

(* Two states that are equivalent with their worlds related by [R] are,
   in the other order, equivalent with their worlds related by [R] read
   the other way. *)
Lemma equivalent_world_flip (R : exit_world -> exit_world -> Prop)
    (s s' : state) :
  equivalent_world R s s' -> equivalent_world (fun w w' => R w' w) s' s.
Proof.
  intros (Hwrong & Hdiverges & Hforward & Hbackward).
  split; [ symmetry; exact Hwrong | ].
  split; [ symmetry; exact Hdiverges | ].
  split; [ exact Hbackward | exact Hforward ].
Qed.

(* Of two states that are equivalent with their worlds related, the
   second refines the first: an exit of the first is answered by one of
   the second, and the second ends only where the first goes wrong or
   exits. *)
Lemma equivalent_world_refines_one (R : exit_world -> exit_world -> Prop)
    (s s' : state) :
  equivalent_world R s s' -> refines_world R s s'.
Proof.
  intros (Hwrong & _ & Hforward & Hbackward). split; [ exact Hforward | ].
  intros b Hnot Hb. destruct b as [k vs hp | | ].
  - right. apply exits_world_behaves in Hb.
    destruct Hb as (statics & rd & Hw').
    destruct (Hbackward _ Hw') as (w & Hw & _). exists w. exact Hw.
  - left. apply Hwrong, Hb.
  - contradiction Hnot. reflexivity.
Qed.

(* Of two states that exit alike, a world that the first leaves is
   answered by a world that the second leaves, which [R] relates to it
   where [R] relates two worlds that [refines] takes for the same. *)
Lemma exits_world_answered (R : exit_world -> exit_world -> Prop)
    (s s' : state) (w : exit_world) :
  (∀ w1 w2 : exit_world, same_exit w1 w2 -> R w1 w2) ->
  (∀ (k : continuation) (vs : list value) (hp : heap),
     behaves s (Exits k vs hp) -> behaves s' (Exits k vs hp)) ->
  exits_world s w ->
  ∃ w' : exit_world, exits_world s' w' ∧ R w w'.
Proof.
  intros Hsame Hexits Hw.
  pose proof (Hexits _ _ _ (exits_world_exits s w Hw)) as Hexit.
  apply exits_world_behaves in Hexit. destruct Hexit as (statics & rd & Hw').
  eexists. split; [ exact Hw' | ]. apply Hsame. repeat split.
Qed.

(* Two states that are equivalent are equivalent with their worlds
   related, at every relation that relates two worlds which [refines]
   takes for the same. *)
Lemma equivalent_world_of_same_exit (R : exit_world -> exit_world -> Prop)
    (s s' : state) :
  (∀ w w' : exit_world, same_exit w w' -> R w w') ->
  equivalent s s' -> equivalent_world R s s'.
Proof.
  intros Hsame Hequivalent. split; [ apply Hequivalent | ].
  split; [ apply Hequivalent | ]. split.
  - intros w. apply exits_world_answered; [ exact Hsame | ].
    intros k vs hp. apply Hequivalent.
  - intros w' Hw'.
    assert (Hflipped : ∀ w1 w2 : exit_world, same_exit w1 w2 -> R w2 w1).
    { intros w1 w2 (Hcont & Hvalues & Hheap). apply Hsame.
      split; [ symmetry; exact Hcont | split; symmetry; assumption ]. }
    assert (Hback :
      ∀ (k : continuation) (vs : list value) (hp : heap),
        behaves s' (Exits k vs hp) -> behaves s (Exits k vs hp)).
    { intros k vs hp. apply Hequivalent. }
    destruct
      (exits_world_answered (fun w1 w2 => R w2 w1) s' s w' Hflipped Hback
         Hw')
      as (w & Hw & Hrelated).
    exists w. split; [ exact Hw | exact Hrelated ].
Qed.

(* ======================================================================== *)
(* The relations that compare exits in one way are these                    *)
(* ======================================================================== *)

Theorem refines_modulo_equal : refines_modulo_equal_statement.
Proof.
  intros source target. unfold refines_modulo. split; intros Hrefines.
  - apply refines_world_same.
    apply (refines_world_weaken (worlds_modulo exits_equal));
      [ intros w w' Hw; exact Hw | exact Hrefines ].
  - apply (refines_world_weaken same_exit); [ intros w w' Hw; exact Hw | ].
    apply refines_world_same, Hrefines.
Qed.

(* Each of the two states refines the other at [same_exit], which is
   [refines]. *)
Theorem equivalent_modulo_equal : equivalent_modulo_equal_statement.
Proof.
  intros s s'. unfold equivalent_modulo. split; intros Hequivalent.
  - apply refines_antisymmetric; apply refines_world_same.
    + apply (refines_world_weaken (worlds_modulo exits_equal));
        [ intros w w' Hw; exact Hw | ].
      apply equivalent_world_refines_one, Hequivalent.
    + apply (refines_world_weaken
               (fun w w' => worlds_modulo exits_equal w' w)).
      * intros w w' (Hcont & Hvalues & Hheap).
        split; [ symmetry; exact Hcont | split; symmetry; assumption ].
      * apply equivalent_world_refines_one, equivalent_world_flip.
        exact Hequivalent.
  - apply equivalent_world_of_same_exit; [ | exact Hequivalent ].
    intros w w' Hw. exact Hw.
Qed.

Theorem refines_modulo_renaming_modulo :
  refines_modulo_renaming_modulo_statement.
Proof. intros source target. reflexivity. Qed.

Theorem expr_refines_modulo_renaming_modulo :
  expr_refines_modulo_renaming_modulo_statement.
Proof. intros source target. reflexivity. Qed.

Theorem equivalent_modulo_renaming_modulo :
  equivalent_modulo_renaming_modulo_statement.
Proof. intros s s'. reflexivity. Qed.

Theorem expr_equivalent_modulo_renaming_modulo :
  expr_equivalent_modulo_renaming_modulo_statement.
Proof. intros e e'. reflexivity. Qed.

Theorem refines_up_to_locations_modulo :
  refines_up_to_locations_modulo_statement.
Proof. intros source target. reflexivity. Qed.

Theorem expr_refines_up_to_locations_modulo :
  expr_refines_up_to_locations_modulo_statement.
Proof. intros source target. reflexivity. Qed.

Theorem comparisons_are_equivalences :
  comparisons_are_equivalences_statement.
Proof.
  split; [ | split ].
  - split; [ | split ].
    + intros vs hp. split; reflexivity.
    + intros vs hp vs' hp' (Hvalues & Hheap). split; symmetry; assumption.
    + intros vs1 hp1 vs2 hp2 vs3 hp3 (Hvalues12 & Hheap12)
        (Hvalues23 & Hheap23).
      split; [ rewrite Hvalues12; exact Hvalues23 | ].
      rewrite Hheap12. exact Hheap23.
  - split; [ exact exits_modulo_renaming_refl | ].
    split; [ exact exits_modulo_renaming_sym | ].
    exact exits_modulo_renaming_trans.
  - split; [ exact exits_up_to_locations_refl | ].
    split; [ exact exits_up_to_locations_sym | ].
    exact exits_up_to_locations_trans.
Qed.

(* ======================================================================== *)
(* Refinement is a preorder where the relation between worlds is            *)
(* ======================================================================== *)

(* A world that the state leaves answers itself, and a state that ends
   either goes wrong or exits. *)
Theorem refines_world_refl : refines_world_refl_statement.
Proof.
  intros R s Hrefl. split.
  - intros w Hw. exists w. split; [ exact Hw | apply Hrefl ].
  - intros b Hnot Hb. destruct b as [k vs hp | | ].
    + right. apply exits_world_behaves in Hb.
      destruct Hb as (statics & rd & Hw).
      exists (Exit_world k vs statics hp rd). exact Hw.
    + left. exact Hb.
    + contradiction Hnot. reflexivity.
Qed.

Theorem refines_world_transitive : refines_world_transitive_statement.
Proof.
  intros R s1 s2 s3 Htrans H12 H23.
  apply (refines_world_weaken
           (fun w w'' => ∃ w' : exit_world, R w w' ∧ R w' w'')).
  - intros w w'' (w' & Hrelated & Hrelated').
    exact (Htrans w w' w'' Hrelated Hrelated').
  - exact (refines_world_trans _ _ _ _ _ H12 H23).
Qed.

Theorem expr_refines_world_refl : expr_refines_world_refl_statement.
Proof.
  intros R e Hrefl vars conts statics hp rd _.
  apply refines_world_refl, Hrefl.
Qed.

(* The premise of the relation for expressions does not read the
   expression of the state, so the premise for the first expression is
   that for the second. *)
Theorem expr_refines_world_trans : expr_refines_world_trans_statement.
Proof.
  intros R e1 e2 e3 Htrans H12 H23 vars conts statics hp rd Hbound.
  apply (refines_world_transitive R _ (State e2 vars conts statics hp rd));
    [ exact Htrans | apply H12, Hbound | apply H23, Hbound ].
Qed.

Theorem refines_world_of_refines : refines_world_of_refines_statement.
Proof.
  intros R source target Hsame Hrefines.
  apply (refines_world_weaken same_exit); [ exact Hsame | ].
  apply refines_world_same, Hrefines.
Qed.

Theorem expr_refines_world_of_expr_refines :
  expr_refines_world_of_expr_refines_statement.
Proof.
  intros R source target Hsame Hrefines vars conts statics hp rd _.
  apply refines_world_of_refines; [ exact Hsame | apply Hrefines ].
Qed.

(* ======================================================================== *)
(* The equivalence                                                          *)
(* ======================================================================== *)

Theorem equivalent_world_refl : equivalent_world_refl_statement.
Proof.
  intros R s Hrefl. split; [ reflexivity | ]. split; [ reflexivity | ].
  split; intros w Hw; exists w; split; try exact Hw; apply Hrefl.
Qed.

Theorem equivalent_world_sym : equivalent_world_sym_statement.
Proof.
  intros R s s' Hsym Hequivalent.
  apply (equivalent_world_weaken (fun w w' => R w' w)).
  - intros w w' Hrelated. apply Hsym, Hrelated.
  - apply equivalent_world_flip, Hequivalent.
Qed.

Theorem equivalent_world_trans : equivalent_world_trans_statement.
Proof.
  intros R s1 s2 s3 Htrans
    (Hwrong12 & Hdiverges12 & Hforward12 & Hbackward12)
    (Hwrong23 & Hdiverges23 & Hforward23 & Hbackward23).
  split; [ rewrite Hwrong12; exact Hwrong23 | ].
  split; [ rewrite Hdiverges12; exact Hdiverges23 | ]. split.
  - intros w1 Hw1. destruct (Hforward12 w1 Hw1) as (w2 & Hw2 & H12).
    destruct (Hforward23 w2 Hw2) as (w3 & Hw3 & H23).
    exists w3. split; [ exact Hw3 | exact (Htrans _ _ _ H12 H23) ].
  - intros w3 Hw3. destruct (Hbackward23 w3 Hw3) as (w2 & Hw2 & H23).
    destruct (Hbackward12 w2 Hw2) as (w1 & Hw1 & H12).
    exists w1. split; [ exact Hw1 | exact (Htrans _ _ _ H12 H23) ].
Qed.

Theorem equivalent_world_of_equivalent :
  equivalent_world_of_equivalent_statement.
Proof.
  intros R s s' Hsame Hequivalent.
  exact (equivalent_world_of_same_exit R s s' Hsame Hequivalent).
Qed.

Theorem equivalent_world_refines : equivalent_world_refines_statement.
Proof.
  intros R s s' Hequivalent.
  split; [ apply equivalent_world_refines_one, Hequivalent | ].
  intros Hsym. apply equivalent_world_refines_one.
  apply equivalent_world_sym; [ exact Hsym | exact Hequivalent ].
Qed.

(* A state that leaves a world behaves by the exit of that world, and by
   no other behaviour. *)
Lemma exits_world_behaviour (s : state) (w : exit_world) (b : behaviour) :
  exits_world s w ->
  behaves s b ->
  b = Exits (exit_cont w) (exit_values w) (exit_heap w).
Proof.
  intros Hw Hb. exact (behaviour_unique _ _ _ Hb (exits_world_exits s w Hw)).
Qed.

(* Each refinement says that where one state ends the other goes wrong
   or exits; an exit is answered by an exit of the other, and a state
   leaves one world at most. *)
Theorem refines_world_antisymmetric :
  refines_world_antisymmetric_statement.
Proof.
  intros R s s' [Hexits Hends] [Hexits' Hends'].
  split; [ | split; [ | split ] ].
  - split; intros Hwrong.
    + destruct (Hends' Goes_wrong ltac:(discriminate) Hwrong)
        as [Hwrong' | [w' Hw']]; [ exact Hwrong' | ].
      destruct (Hexits' w' Hw') as (w & Hw & _).
      discriminate (exits_world_behaviour s w _ Hw Hwrong).
    + destruct (Hends Goes_wrong ltac:(discriminate) Hwrong)
        as [Hwrong' | [w Hw]]; [ exact Hwrong' | ].
      destruct (Hexits w Hw) as (w' & Hw' & _).
      discriminate (exits_world_behaviour s' w' _ Hw' Hwrong).
  - split; intros Hdiverges.
    + apply (diverges_of_terminating s s'); [ | exact Hdiverges ].
      intros b Hnot Hb. exfalso.
      destruct (Hends b Hnot Hb) as [Hwrong | [w Hw]].
      * discriminate (behaviour_unique _ _ _ Hdiverges Hwrong).
      * discriminate (exits_world_behaviour s w _ Hw Hdiverges).
    + apply (diverges_of_terminating s' s); [ | exact Hdiverges ].
      intros b Hnot Hb. exfalso.
      destruct (Hends' b Hnot Hb) as [Hwrong | [w' Hw']].
      * discriminate (behaviour_unique _ _ _ Hdiverges Hwrong).
      * discriminate (exits_world_behaviour s' w' _ Hw' Hdiverges).
  - exact Hexits.
  - intros w' Hw'.
    destruct
      (Hends (Exits (exit_cont w') (exit_values w') (exit_heap w'))
         ltac:(discriminate) (exits_world_exits s' w' Hw'))
      as [Hwrong | [w Hw]].
    + (* The world of the second state is answered by an exit of the
         first, which goes wrong. *)
      destruct (Hexits' w' Hw') as (w & Hw & _).
      discriminate (exits_world_behaviour s w _ Hw Hwrong).
    + destruct (Hexits w Hw) as (w'' & Hw'' & Hrelated).
      rewrite (exits_world_unique s' w'' w' Hw'' Hw') in Hrelated.
      exists w. split; [ exact Hw | exact Hrelated ].
Qed.

(* ======================================================================== *)
(* One step                                                                 *)
(* ======================================================================== *)

(* A state and the state that it steps to leave the same worlds: a run
   of the first is one step and a run of the second. *)
Lemma exits_world_step (s s' : state) (w : exit_world) :
  step s = Step s' -> exits_world s w <-> exits_world s' w.
Proof.
  intros Hstep. split.
  - intros ([ | n] & last & Hrun & Hlast & Hstatics).
    + (* The last state is the first, whose step is not an exit. *)
      simpl in Hrun. injection Hrun as <-. rewrite Hstep in Hlast.
      discriminate Hlast.
    + rewrite run_succ, Hstep in Hrun. exists n, last.
      split; [ exact Hrun | split; [ exact Hlast | exact Hstatics ] ].
  - intros (n & last & Hrun & Hlast & Hstatics).
    exists (S n), last. rewrite run_succ, Hstep.
    split; [ exact Hrun | split; [ exact Hlast | exact Hstatics ] ].
Qed.

Theorem step_equivalent_world : step_equivalent_world_statement.
Proof.
  intros R s s' Hrefl Hstep.
  pose proof (step_equivalent s s' Hstep) as Hequivalent.
  split; [ apply Hequivalent | ]. split; [ apply Hequivalent | ]. split.
  - intros w Hw. exists w.
    split; [ apply (exits_world_step s s' w Hstep), Hw | apply Hrefl ].
  - intros w' Hw'. exists w'.
    split; [ apply (exits_world_step s s' w' Hstep), Hw' | apply Hrefl ].
Qed.

Theorem refines_world_source_steps : refines_world_source_steps_statement.
Proof.
  intros R source source' target Hstep.
  pose proof (step_equivalent source source' Hstep) as Hequivalent.
  split; intros [Hexits Hends]; split.
  - intros w Hw. apply Hexits.
    apply (exits_world_step source source' w Hstep), Hw.
  - intros b Hnot Hb. destruct (Hends b Hnot Hb) as [Hwrong | [w Hw]].
    + left. apply Hequivalent, Hwrong.
    + right. exists w. apply (exits_world_step source source' w Hstep), Hw.
  - intros w Hw. apply Hexits.
    apply (exits_world_step source source' w Hstep), Hw.
  - intros b Hnot Hb. destruct (Hends b Hnot Hb) as [Hwrong | [w Hw]].
    + left. apply Hequivalent, Hwrong.
    + right. exists w. apply (exits_world_step source source' w Hstep), Hw.
Qed.

Theorem refines_world_target_steps : refines_world_target_steps_statement.
Proof.
  intros R source target target' Hstep.
  pose proof (step_equivalent target target' Hstep) as Hequivalent.
  split; intros [Hexits Hends]; split.
  - intros w Hw. destruct (Hexits w Hw) as (w' & Hw' & Hrelated).
    exists w'. split; [ | exact Hrelated ].
    apply (exits_world_step target target' w' Hstep), Hw'.
  - intros b Hnot Hb. apply (Hends b Hnot). apply Hequivalent, Hb.
  - intros w Hw. destruct (Hexits w Hw) as (w' & Hw' & Hrelated).
    exists w'. split; [ | exact Hrelated ].
    apply (exits_world_step target target' w' Hstep), Hw'.
  - intros b Hnot Hb. apply (Hends b Hnot). apply Hequivalent, Hb.
Qed.

Theorem goes_wrong_refines_world : goes_wrong_refines_world_statement.
Proof.
  intros R source target Hwrong. split.
  - intros w Hw. discriminate (exits_world_behaviour source w _ Hw Hwrong).
  - intros b _ _. left. exact Hwrong.
Qed.

(* ======================================================================== *)
(* Two units                                                                *)
(* ======================================================================== *)

(* Where [E] is reflexive, two exits of the same world are related by
   [worlds_modulo E]. *)
Theorem unit_refines_modulo_of_unit_refines :
  unit_refines_modulo_of_unit_refines_statement.
Proof.
  intros E imports source target Hrefl Hrefines.
  apply refines_world_of_refines; [ | exact Hrefines ].
  exact (proj2 (proj2 (proj2 (worlds_modulo_properties E))) Hrefl).
Qed.

Theorem unit_refines_modulo_equal : unit_refines_modulo_equal_statement.
Proof. intros imports source target. apply refines_modulo_equal. Qed.

Theorem unit_refines_modulo_renaming :
  unit_refines_modulo_renaming_statement.
Proof.
  intros imports source target. apply refines_modulo_renaming_modulo.
Qed.
