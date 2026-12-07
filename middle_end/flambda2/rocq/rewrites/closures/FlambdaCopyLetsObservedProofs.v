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


(* Proofs of the statements of FlambdaCopyLetsObservedSpec.v. Nothing
   here needs review.

   The simulation of FlambdaCopyLetsProofs.v is kept whole, through the
   observers too: a state of the unit is related to one of the result
   when its terms and its static environment bind no new code id, and
   the state that FlambdaCopyCodeProofs.copy_state makes of it is
   related to the second by FlambdaCopyLetsProofs.state_copied. That
   relation asks nothing of the continuations but that they be related,
   so an observer, which the two rewrites leave as it is, is related to
   itself, and the relation holds through its run. Two exits then have
   values related by FlambdaCopyLetsProofs.value_copied, which relates
   a constant and a location to themselves only, and heaps alike, which
   bind the same locations. The two tests of the unit are not used. *)

From Stdlib Require Import ZArith List Bool Arith.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaSimulationProofs FlambdaHeapSpec FlambdaHeapLawsSpec
  FlambdaHeapLawsProofs FlambdaClosuresProofs FlambdaImportsSpec
  FlambdaRunUnderSpec FlambdaObserversSpec FlambdaObserversProofs
  FlambdaHeapFreeSpec FlambdaLiftSpec FlambdaCopyCodeSpec
  FlambdaCopyCodeProofs FlambdaCopyLetsSpec FlambdaCopyLetsProofs
  FlambdaCopyLetsObservedSpec.
Import ListNotations.

(* ======================================================================== *)
(* A simulation gives [observed_refines]                                    *)
(* ======================================================================== *)

Section Observed.

Variable R : state -> state -> Prop.
Variable Q : state -> list value -> heap -> list value -> heap -> Prop.

Hypothesis R_step : ∀ s s' : state, R s s' -> answered_heaps R Q (step s) s'.

(* What is asked of two exits is what [observed_refines] compares. *)
Hypothesis Q_observed :
  ∀ (last : state) (vs : list value) (hp : heap) (vs' : list value)
    (hp' : heap),
    Q last vs hp vs' hp' -> same_scalars vs vs' ∧ map fst hp = map fst hp'.

(* Two related states, as results still to run, are related by
   [observed_refines]. *)
Lemma stuttering_observed (s s' : state) :
  R s s' -> observed_refines (Step s) (Step s').
Proof.
  intros Hrel. split.
  - intros k vs hp Hs. cbn [step_result_behaves] in Hs |- *.
    destruct Hs as [n [rd Hn]].
    destruct (stuttering_heaps_exit R Q R_step n s s' k vs hp rd Hrel Hn)
      as (m & last & vs' & hp' & rd' & Hm & Hlast & HQ).
    destruct (Q_observed last vs hp vs' hp' HQ) as [Hscalars Hkeys].
    exists vs', hp'. split; [ | split; assumption ].
    exists (m + 1), rd'. rewrite run_add, Hm. simpl. rewrite Hlast.
    reflexivity.
  - intros b Hnot Hb. cbn [step_result_behaves] in Hb |- *.
    destruct (behaves_ended s' b Hnot Hb) as [m Hended].
    destruct (stuttering_heaps_ends R Q R_step m s s' b Hrel Hended)
      as [n [Hwrong | (k & vs & hp & rd & Hexit)]].
    + left. exists n. exact Hwrong.
    + right. exists k, vs, hp, n, rd. exact Hexit.
Qed.

End Observed.

(* ======================================================================== *)
(* Observers are related to themselves                                      *)
(* ======================================================================== *)

(* A term with no static binding in it binds nothing static. *)
Fixpoint binds_no_static_statics (e : expr) {struct e} :
  binds_no_static e = true -> binds_statics e = false.
Proof.
  destruct e
    as [ x xkind d body | xs decls slots body | bindings body | k h body
       | handlers body | ap | ac | scrutinee arms | ];
    simpl; try (intros _; reflexivity).
  - apply binds_no_static_statics.
  - apply binds_no_static_statics.
  - discriminate.
  - destruct h as [params metadata handler]. simpl. intros Hno.
    apply andb_true_iff in Hno as [Hhandler Hbody].
    rewrite (binds_no_static_statics handler Hhandler),
      (binds_no_static_statics body Hbody).
    reflexivity.
  - intros Hno. apply andb_true_iff in Hno as [Hhandlers Hbody].
    rewrite (binds_no_static_statics body Hbody), orb_false_r.
    induction handlers as [ | [k [params metadata handler]] handlers IH];
      simpl; [ reflexivity | ].
    simpl in Hhandlers. apply andb_true_iff in Hhandlers as [Hh Hrest].
    rewrite (binds_no_static_statics handler Hh). exact (IH Hrest).
Qed.

(* The continuations of an environment of observers are related to
   themselves: the two rewrites leave an observer as it is. *)
Lemma observers_conts_copied (ids : list (code_id * code_id))
    (in_code : list (code_id * list path)) (slots : list value_slot)
    (conts : cont_env) :
  observers slots conts -> conts_copied ids in_code conts conts.
Proof.
  unfold observers, conts_copied.
  induction 1 as [ | [k c] conts Hc _ IH]; constructor; [ | exact IH ].
  split; [ reflexivity | ]. cbn [snd] in Hc |- *. revert Hc.
  destruct c
    as [ [params metadata body] vars kept recursive | k0 | c0 extra
       | remaining remaining_arity return_arity return_to exn_to
       | kinds return_to];
    simpl; try contradiction; [ | intros _; apply Outer_copied ].
  destruct vars; [ | contradiction ].
  destruct kept; [ | contradiction ].
  destruct recursive; [ | contradiction ].
  intros (Hno & _ & _).
  apply Closure_copied;
    [ | apply env_copied_nil | constructor | constructor ].
  exists [], root. rewrite copy_lets_handler_nil.
  rewrite (copy_lets_in_code_handler_none ids in_code
             (Handler params metadata body) (binds_no_static_statics body Hno)).
  reflexivity.
Qed.

(* ======================================================================== *)
(* The unit and the unit with one copy, under observers                     *)
(* ======================================================================== *)

(* A value related to another is the same value where either is a
   constant or a location. *)
Lemma value_copied_scalar (ids : list (code_id * code_id)) (v v' : value) :
  value_copied ids v v' -> scalar v ∨ scalar v' -> v = v'.
Proof.
  intros Hv Hscalar. destruct Hv; try reflexivity; exfalso;
    destruct Hscalar as [[[c Hc] | [l Hl]] | [[c Hc] | [l Hl]]];
    discriminate.
Qed.

Lemma values_copied_scalars (ids : list (code_id * code_id))
    (vs vs' : list value) :
  Forall2 (value_copied ids) vs vs' -> same_scalars vs vs'.
Proof.
  unfold same_scalars.
  induction 1 as [ | v v' vs vs' Hv _ IH]; constructor; [ | exact IH ].
  exact (value_copied_scalar ids v v' Hv).
Qed.

Section Unit.

Variable ids : list (code_id * code_id).
Variable symbols : list symbol.
Variable in_code : list (code_id * list path).

Hypothesis Hnew : distinct (map snd ids) = true.
Hypothesis Hapart : copies_apart ids = true.

(* A state of the unit and one of the result: the first binds no new
   id, and the state with the static copies that it determines is
   related to the second. *)
Definition observed_related (s s' : state) : Prop :=
  copied_inv ids s ∧ state_copied ids in_code (copy_state ids symbols s) s'.

(* What two exits are compared by: related values, and heaps alike. *)
Definition exit_copied (last : state) (vs : list value) (hp : heap)
    (vs' : list value) (hp' : heap) : Prop :=
  Forall2 (value_copied ids) vs vs' ∧ heap_alike (value_copied ids) hp hp'.

Lemma observed_related_step (s s' : state) :
  observed_related s s' ->
  answered_heaps observed_related exit_copied (step s) s'.
Proof.
  intros [Hinv Hrelated].
  pose proof (copy_step ids symbols Hnew s Hinv) as Hcopy.
  pose proof
    (lets_step ids in_code (copy_state ids symbols s) s' Hrelated
       (follows_copy_statics ids symbols Hnew Hapart (state_statics s)
          (proj2 Hinv))
       (apply_ok_copy_expr ids symbols (state_expr s)))
    as Hlets.
  destruct (step s) as [t | k vs hp rd | ]; unfold answered_heaps;
    [ | | exact I ].
  - destruct Hcopy as [Hstep Hinv']. rewrite Hstep in Hlets.
    destruct Hlets as (t' & Ht' & Hrelated').
    exists 0, t'. split; [ simpl; rewrite Ht'; reflexivity | ].
    split; [ exact Hinv' | exact Hrelated' ].
  - rewrite Hcopy in Hlets.
    destruct Hlets as (vs' & hp' & rd' & Hstep' & Hvs & Hheap).
    exists vs', hp', rd'. split; [ exact Hstep' | split; assumption ].
Qed.

Lemma exit_copied_observed (last : state) (vs : list value) (hp : heap)
    (vs' : list value) (hp' : heap) :
  exit_copied last vs hp vs' hp' ->
  same_scalars vs vs' ∧ map fst hp = map fst hp'.
Proof.
  intros [Hvs Hheap].
  exact (conj (values_copied_scalars ids vs vs' Hvs)
           (heap_alike_keys (value_copied ids) hp hp' Hheap)).
Qed.

(* The unit with one copy and the unit, run from a continuation
   environment of observers, from a static environment that holds no
   code and that the copy of static code leaves as it is, and from the
   empty heap, come to results that [observed_refines] relates. *)
Lemma copy_lets_observed (lets : list path) (slots : list value_slot)
    (e : expr) (conts : cont_env) (statics : static_env) :
  binds_no_code (map snd ids) e = true ->
  observers slots conts ->
  static_code statics = [] ->
  copy_statics ids symbols statics = statics ->
  observed_refines (Step (State e [] conts statics empty_heap no_reads))
    (Step
       (State
          (copy_lets_in_code ids in_code
             (copy_lets_expr ids lets root (copy_expr ids symbols e)))
          [] conts statics empty_heap no_reads)).
Proof.
  intros Hbinds Hobservers Hno_code Hsame.
  destruct (observers_copied ids symbols slots conts Hobservers)
    as [Hsame_conts Hconts].
  apply (stuttering_observed observed_related exit_copied
           observed_related_step exit_copied_observed).
  split.
  - split.
    + unfold terms_inv. simpl_state. refine (conj Hbinds (conj Hconts _)).
      intros id c Hlookup. rewrite Hno_code in Hlookup.
      discriminate Hlookup.
    + simpl_state. intros id _. rewrite Hno_code. reflexivity.
  - unfold copy_state. simpl_state. rewrite Hsame, Hsame_conts.
    apply State_copied;
      [ exists lets, root; reflexivity | apply env_copied_nil
      | exact (observers_conts_copied ids in_code slots conts Hobservers)
      | apply statics_copied_refl | constructor ].
Qed.

End Unit.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Theorem copy_let_code_refines_under_observers :
  copy_let_code_refines_under_observers_statement.
Proof.
  intros imports slots copy e conts Hobservers.
  destruct copy as [[ids symbols] [lets in_code]]. unfold copy_let_code.
  destruct (exits_plain_fine e) eqn:Hplain;
    [ | exact (observed_refines_refl _) ].
  destruct (free_of_heap_fine e) eqn:Hheap;
    [ | exact (observed_refines_refl _) ].
  destruct (copies_apart ids) eqn:Hapart;
    [ | exact (observed_refines_refl _) ].
  cbn [andb]. unfold copy_static_code, copy_ok.
  destruct (distinct (map fst ids) && distinct (map snd ids)
            && binds_no_code (map snd ids) e) eqn:Hok;
    [ | exact (observed_refines_refl _) ].
  apply andb_true_iff in Hok as [Hok Hbinds].
  apply andb_true_iff in Hok as [_ Hnew].
  exact (copy_lets_observed ids symbols in_code Hnew Hapart lets slots e
           conts (imports_statics imports) Hbinds Hobservers eq_refl
           (copy_statics_imports ids symbols imports)).
Qed.

Theorem with_let_copies_refines_under_observers :
  with_let_copies_refines_under_observers_statement.
Proof.
  intros imports slots copies.
  induction copies as [ | copy copies IH]; intros e;
    cbn [with_let_copies].
  - intros conts _. exact (observed_refines_refl _).
  - exact (refines_under_observers_trans slots _ _ _ e (copy_let_code copy e)
             _ (copy_let_code_refines_under_observers imports slots copy e)
             (IH (copy_let_code copy e))).
Qed.
