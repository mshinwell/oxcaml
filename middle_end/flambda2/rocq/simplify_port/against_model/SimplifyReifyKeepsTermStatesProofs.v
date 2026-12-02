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

(* THE PROOFS OF SimplifyReifyKeepsTermStatesSpec.v (reification keeps
   the term and the accumulator, in three cases), IN TWO PARTS. FIRST
   THE FIVE BRIDGES OF THE STATEMENT: none of the five says what the
   text returns. THEN THE PROOF OF THE STATEMENT ITSELF AND OF THE
   STATEMENT OVER A MACHINE (section 7; the comment there says how).
   THE SECOND PART HAS ITS OWN Require COMMANDS: THEY STAND WHERE ITS
   CODE BEGINS, after the bridges and after the comment of section 7,
   and not at the head of the file.
   THE FIVE BRIDGES:
   1. [port_keeps_term_calls_iff]: the instance over a machine
      of the nest, at the machine of the text, is the nest. Level by
      level, by [port_later_ok_iff] (SimplifyStatesProofs.v); of the
      answer, by cases ([port_answer_keeps_term_calls_iff]).
   2. [keeps_term_calls_do_not_lift]: the nest gives the nest of the
      companion [try_to_reify_keeps_states]
      (SimplifyReifyBindsStatesSpec.v), from the same state. The
      companion is about the states: under a nest (a premise on
      what the declared calls answer) that asks only that the text
      does not lift, it concludes of the state after and not which
      pair is returned; it takes no group of claims and no reading.
      Level by level the two nests ask the same call; of the answer,
      the companion's asks what this one asks of [Lift], and nothing
      of another answer.
   3. [keeps_gives_term_calls]: THE LANDED PREMISE GIVES
      THE NEST, at every record of states and from every state. Each
      level of the landed premise is of every fuel and every state,
      so the three guards of a level of the nest are not used
      ([if_returns_gives_later_ok]). At the level of [T.reify] the
      landed premise is taken at the two functions of the text; that
      they have its two predicates is shown as the landed proof
      shows it (SimplifyReifyKeepsProofs.v 58 to 63). NO CONVERSE IS
      PROVED.
   4. [keeps_term_calls_later]: where [stays] has its laws, the nest
      asked after a state is asked after every later state, by
      [later_ok_later] (SimplifyStatesProofs.v), of its first level.
   5. [keeps_term_machine_iff]: the statement over a
      machine and the statement of the states are one. The premise
      over a machine is the three premises of the statement; the
      nest by 1.
   TWO SMALL LEMMAS ARE OF THE FORM OF A CALL AFTER ANOTHER
   ([later_ok_weaken], [if_returns_gives_later_ok]): no other file
   of this folder has a lemma of either name. Facts of the same sort
   stand under other names: [if_returns_weaken]
   (FlambdaPortIntArithInvalidProofs.v), whose proof by [wp_weaken]
   has the two steps that the proofs of the two have, and
   [if_returns_ok_gives_later] (SimplifyStatesProofs.v).
   NO ADDITIONAL ASSUMPTION IS MADE IN THIS FILE BEYOND THE STATED
   PREMISES AND THE IMPORTED FRAMEWORK.

   This file follows no file of the compiler. THE BRIDGES GO THROUGH
   THE NESTS LEVEL BY LEVEL AND THROUGH THE CASES OF THE ANSWER, AND
   TRANSCRIBE THE BODY OF NO FUNCTION OF THE TEXT. [reify_with_tests]
   (SimplifyReifyBindsStatesSpec.v) is unfolded by its name in the
   third, and its two functions are not written. LINES OF THE
   BRIDGES ARE LINES OF SimplifyReifyBindsStatesProofs.v, byte for
   byte: the first six of the eight abbreviations of codes; seven
   of the first eight lines of the proof of
   [port_answer_keeps_term_calls_iff], which are lines of that of
   [port_answer_binds_calls_iff]; and thirteen of the eighteen
   lines of the proof of [port_keeps_term_calls_iff] between its
   first and its last, which are lines of that of
   [port_does_not_lift_calls_iff], nine of them in a row. The proof
   of [keeps_term_calls_do_not_lift] goes down the same levels with
   those nine lines, [later_ok_weaken] standing where they have
   [port_later_ok_iff]. The three lines that show that the two
   functions of the text have the two predicates are lines of the
   proof of [try_to_reify_keeps] (SimplifyReifyKeepsProofs.v 61 to
   63), with a bullet where that proof has another and without its
   closing brace. *)

From Stdlib Require Import Bool.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.lifting.Reification.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda2_types Flambda_kind Name Name_mode Option
  Or_invalid Simple Simplified_named Variable_.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyMachineSpec SimplifyMachineProofs
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyStatesProofs SimplifyReifyBindsMachineSpec
  SimplifyReifyBindsStatesSpec SimplifyReifyKeepsTermMachineSpec
  SimplifyReifyKeepsTermStatesSpec.
From SimplifyPortAgainstModel Require SimplifyReifyKeepsSpec.

(* The codes of the inputs of the calls. *)
#[local] Abbreviation c_bv := (dcode_of SimplifyPort.decl.Bound_var.t).
#[local] Abbreviation c_vr := (dcode_of SimplifyPort.decl.Variable_.t).
#[local] Abbreviation c_da := (dcode_of DA.t).
#[local] Abbreviation c_de := (dcode_of DE.t).
#[local] Abbreviation c_mode := (dcode_of SimplifyPort.decl.Name_mode.t).
#[local] Abbreviation c_smp := (dcode_of Simple.t).
#[local] Abbreviation c_find :=
  (dcode_of (T.Typing_env.t * SimplifyPort.decl.Name.t * option K.t)).
#[local] Abbreviation c_reify := (dcode_of (DE.t * T.Typing_env.t * T.t)).

(* ======================================================================== *)
(* 1. Two facts of the form of a call after another                         *)
(* ======================================================================== *)

(* What is asked of a call after a state may be weakened. *)
Lemma later_ok_weaken (St : states) (s0 : ocaml_state) (cx : dcode)
    (A : Type) (x : dEl cx) (m : M A)
    (Q Q' : ocaml_state -> A -> ocaml_state -> Prop) :
  (forall s a s', Q s a s' -> Q' s a s') ->
  later_ok St s0 x m Q -> later_ok St s0 x m Q'.
Proof.
  intros W H n s Hok Hst Hx.
  eapply wp_weaken; [exact (H n s Hok Hst Hx) | | intros e s' He; exact He].
  intros a s' Ha. exact (W s a s' Ha).
Qed.

(* What a call returns at every fuel and from every state, it returns
   from the states with [ok] that come after a state and hold its
   argument: the three guards are not used. *)
Lemma if_returns_gives_later_ok (St : states) (s0 : ocaml_state)
    (cx : dcode) (A : Type) (x : dEl cx) (m : M A) (Q : A -> Prop)
    (Q' : ocaml_state -> A -> ocaml_state -> Prop) :
  (forall s a s', Q a -> Q' s a s') ->
  if_returns m Q -> later_ok St s0 x m Q'.
Proof.
  intros W H n s _ _ _.
  eapply wp_weaken; [exact (H n s) | | intros e s' He; exact He].
  intros a s' Ha. exact (W s a s' Ha).
Qed.

(* ======================================================================== *)
(* 2. The instance over a machine of the nest is the nest                   *)
(* ======================================================================== *)

Lemma port_answer_keeps_term_calls_iff (St : states)
    (mode : SimplifyPort.decl.Name_mode.t)
    (v : SimplifyPort.decl.Variable_.t) (allow_lifting : bool)
    (answer : T.reification_result) (s0 : ocaml_state) :
  answer_keeps_term_calls St mode v allow_lifting answer s0
  <-> ganswer_keeps_term_calls opaque0 El_o0 opaque1 El_o1 port_machine St
        c_smp c_vr (dcode_of T.reification_result) c_mode answer_case
        SimplifyPort.decl.Name_mode.is_normal SimplifyPort.decl.Simple.var
        SimplifyPort.decl.Simple.equal mode v allow_lifting answer s0.
Proof.
  unfold answer_keeps_term_calls, ganswer_keeps_term_calls.
  destruct answer as [l | s | | ]; cbn [answer_case].
  - pose (c1 := c_mode).
    exact (port_later_ok_iff St s0 c1 _ mode _ _ _ (fun _ _ _ => iff_refl _)).
  - pose (c1 := c_vr). apply (port_later_ok_iff St s0 c1 _ v).
    intros _ sv s1.
    pose (c2 := dcode_of (Simple.t * Simple.t)).
    exact
      (port_later_ok_iff St s1 c2 _ (s, sv) _ _ _ (fun _ _ _ => iff_refl _)).
  - apply iff_refl.
  - apply iff_refl.
Qed.

Theorem port_keeps_term_calls_iff : port_reify_keeps_term_calls_iff_statement.
Proof.
  intros St dacc x kind allow_lifting s0. apply iff_sym.
  unfold port_reify_keeps_term_calls, greify_keeps_term_calls,
    reify_keeps_term_calls.
  pose (c1 := c_bv). apply (port_later_ok_iff St s0 c1 _ x).
  intros _ mode s1.
  apply (port_later_ok_iff St s1 c1 _ x). intros _ v s2.
  pose (c3 := c_da). apply (port_later_ok_iff St s2 c3 _ dacc).
  intros _ denv s3.
  pose (c4 := c_vr). apply (port_later_ok_iff St s3 c4 _ v).
  intros _ nm s4.
  pose (c5 := c_de). apply (port_later_ok_iff St s4 c5 _ denv).
  intros _ te s5.
  pose (c6 := c_find).
  apply (port_later_ok_iff St s5 c6 _ (te, nm, Some kind)). intros _ ty s6.
  apply (port_later_ok_iff St s6 c5 _ denv). intros _ te' s7.
  pose (c8 := c_reify).
  apply (port_later_ok_iff St s7 c8 _ (denv, te', ty)). intros _ answer s8.
  exact (port_answer_keeps_term_calls_iff St mode v allow_lifting answer s8).
Qed.

(* ======================================================================== *)
(* 3. The nest gives the nest of the companion                              *)
(* ======================================================================== *)

(* Level by level the two nests ask the same call; of the answer, the
   companion's asks what this one asks of an answer [Lift], and
   nothing of another answer. *)
Theorem keeps_term_calls_do_not_lift : keeps_term_calls_do_not_lift_statement.
Proof.
  intros St dacc x kind allow_lifting s0.
  unfold reify_keeps_term_calls, reify_does_not_lift_calls.
  pose (c1 := c_bv). apply (later_ok_weaken St s0 c1 _ x).
  intros _ mode s1.
  apply (later_ok_weaken St s1 c1 _ x). intros _ v s2.
  pose (c3 := c_da). apply (later_ok_weaken St s2 c3 _ dacc).
  intros _ denv s3.
  pose (c4 := c_vr). apply (later_ok_weaken St s3 c4 _ v).
  intros _ nm s4.
  pose (c5 := c_de). apply (later_ok_weaken St s4 c5 _ denv).
  intros _ te s5.
  pose (c6 := c_find).
  apply (later_ok_weaken St s5 c6 _ (te, nm, Some kind)). intros _ ty s6.
  apply (later_ok_weaken St s6 c5 _ denv). intros _ te' s7.
  pose (c8 := c_reify).
  apply (later_ok_weaken St s7 c8 _ (denv, te', ty)). intros _ answer s8.
  destruct answer as [l | s | | ]; intro H;
    [exact H | exact I | exact I | exact I].
Qed.

(* ======================================================================== *)
(* 4. The landed premise gives the nest                                     *)
(* ======================================================================== *)

(* What the landed premise asks of an answer, at every fuel and from
   every state, gives what the nest asks of it. *)
Lemma landed_answer_keeps_gives_term_calls (St : states)
    (mode : SimplifyPort.decl.Name_mode.t)
    (v : SimplifyPort.decl.Variable_.t) (allow_lifting : bool)
    (answer : T.reification_result) (s0 : ocaml_state) :
  SimplifyReifyKeepsSpec.answer_keeps mode v allow_lifting answer ->
  answer_keeps_term_calls St mode v allow_lifting answer s0.
Proof.
  destruct answer as [l | s | | ];
    cbn [SimplifyReifyKeepsSpec.answer_keeps answer_keeps_term_calls];
    intro H.
  - pose (c1 := c_mode).
    exact
      (if_returns_gives_later_ok St s0 c1 _ mode _ _ _ (fun _ _ _ E => E) H).
  - pose (c1 := c_vr).
    refine (if_returns_gives_later_ok St s0 c1 _ v _ _ _ _ H).
    intros _ sv s1 Hsv. cbv beta in Hsv.
    pose (c2 := dcode_of (Simple.t * Simple.t)).
    exact
      (if_returns_gives_later_ok St s1 c2 _ (s, sv) _ _ _
         (fun _ _ _ E => E) Hsv).
  - exact I.
  - destruct H.
Qed.

(* Each level of the landed premise is of every fuel and every state.
   At the level of [T.reify] the landed premise is taken at the two
   functions of the text, which have its two predicates (as in the
   landed proof, SimplifyReifyKeepsProofs.v). *)
Theorem keeps_gives_term_calls : landed_reify_keeps_gives_term_calls_statement.
Proof.
  intros St dacc x kind allow_lifting s0 H.
  unfold SimplifyReifyKeepsSpec.reify_keeps in H.
  unfold reify_keeps_term_calls.
  pose (c1 := c_bv).
  refine (if_returns_gives_later_ok St s0 c1 _ x _ _ _ _ H). clear H.
  intros _ mode s1 H. cbv beta in H.
  refine (if_returns_gives_later_ok St s1 c1 _ x _ _ _ _ H). clear H.
  intros _ v s2 H. cbv beta in H.
  pose (c3 := c_da).
  refine (if_returns_gives_later_ok St s2 c3 _ dacc _ _ _ _ H). clear H.
  intros _ denv s3 H. cbv beta in H.
  pose (c4 := c_vr).
  refine (if_returns_gives_later_ok St s3 c4 _ v _ _ _ _ H). clear H.
  intros _ nm s4 H. cbv beta in H.
  pose (c5 := c_de).
  refine (if_returns_gives_later_ok St s4 c5 _ denv _ _ _ _ H). clear H.
  intros _ te s5 H. cbv beta in H.
  pose (c6 := c_find).
  refine
    (if_returns_gives_later_ok St s5 c6 _ (te, nm, Some kind) _ _ _ _ H).
  clear H. intros _ ty s6 H. cbv beta in H.
  refine (if_returns_gives_later_ok St s6 c5 _ denv _ _ _ _ H). clear H.
  intros _ te' s7 H. cbv beta in H.
  pose (c8 := c_reify).
  refine
    (if_returns_gives_later_ok St s7 c8 _ (denv, te', ty) _
       (SimplifyReifyKeepsSpec.answer_keeps mode v allow_lifting) _ _ _).
  - intros _ answer s8 Ha.
    exact
      (landed_answer_keeps_gives_term_calls St mode v allow_lifting answer s8
         Ha).
  - (* The two functions of the text have the two predicates. *)
    unfold reify_with_tests. apply H.
    + intros var Q HQ. exact HQ.
    + intros var Q HQ. eapply if_returns_bind; [exact HQ | ].
      intros found Hfound. exact Hfound.
Qed.

(* ======================================================================== *)
(* 5. The nest after a later state                                          *)
(* ======================================================================== *)

(* The nest is its first level, asked after [s0]; the other levels
   are anchored at the states where the calls end. *)
Theorem keeps_term_calls_later : keeps_term_calls_later_statement.
Proof.
  intros St dacc x kind allow_lifting s0 s1 L H01 H.
  unfold reify_keeps_term_calls in *.
  pose (c1 := c_bv).
  exact (later_ok_later St s0 s1 c1 _ x _ _ L H01 H).
Qed.

(* ======================================================================== *)
(* 6. The statement over a machine is the statement of the states           *)
(* ======================================================================== *)

Theorem keeps_term_machine_iff : try_to_reify_keeps_term_machine_iff_statement.
Proof.
  split.
  - intros H starts dacc dbg term x kind_c allow_lifting n s Hok Hasks Hheld.
    apply (H starts dacc dbg term x kind_c allow_lifting n s).
    unfold port_reify_keeps_term_premise, greify_keeps_term_premise.
    split; [exact Hok | ].
    split; [exact Hheld | ].
    exact (proj2 (port_keeps_term_calls_iff _ dacc x kind_c _ s) Hasks).
  - intros H starts dacc dbg term x kind_c allow_lifting n s Hprem.
    unfold port_reify_keeps_term_premise, greify_keeps_term_premise
      in Hprem.
    destruct Hprem as (Hok & Hheld & Hasks).
    exact
      (H starts dacc dbg term x kind_c allow_lifting n s Hok
         (proj1 (port_keeps_term_calls_iff _ dacc x kind_c _ s) Hasks)
         Hheld).
Qed.

(* ======================================================================== *)
(* 7. The proof of the statement                                            *)
(* ======================================================================== *)

(* THE PROOF OF THE STATEMENT OF SimplifyReifyKeepsTermStatesSpec.v:
   REIFICATION KEEPS THE TERM AND THE ACCUMULATOR, IN THREE CASES, at
   the states of record ([reify_keeps_term_states]), and of the
   statement over a machine ([reify_keeps_term_machine]).

   THE WALK. The text of [try_to_reify] (lifting/Reification.v 282 to
   342) is stepped through from the state of the call, which has
   [ok], holds the accumulator, the bound variable and the kind, and
   after which the nest holds. EACH OF THE EIGHT CALLS DOWN TO
   [T.reify] IS TAKEN WITH TWO FACTS:
   - THAT IT KEEPS THE STATES: a lemma of the proofs of
     [try_to_reify_binds_states] (SimplifyReifyBindsStatesProofs.v:
     [keeps_name_mode], [keeps_bound_var], [keeps_denv],
     [keeps_name_var], [keeps_typing_env], [keeps_find],
     [keeps_reify]), each proved there from the list of record
     (SimplifyTextCallsSpec.v), which has the call. So the state
     after has [ok], holds what the state before held and what the
     call answered, and comes after the state before. NO CLAIM OF A
     NAMED GROUP IS TAKEN FOR THIS; the level of the nest, next, is
     an assumed premise on what the call returns.
   - ITS LEVEL OF THE NEST, taken at the state where the call before
     ended, which is the anchor of the level ([stays] is reflexive
     there). It gives the next level, anchored at the state after.
   The step is the tactic [walk_nest] of the same file.
   THEN, BY THE ANSWER OF [T.reify]:
   - [Lift]: [Name_mode.is_normal] is walked with its lemma of
     keeping ([keeps_is_normal]) and the last level of the nest:
     what it answers and the permission to lift are not both true,
     so the text takes the branch that returns the pair given.
   - [Simple]: the simple of the answer is held where the answer is
     ([held_reified_simple], of that file). [Simple.var]
     and [Simple.equal] are walked with their lemmas of keeping
     ([keeps_simple_var], [keeps_simple_equal]) and the two last
     levels of the nest: the equality answers true, so the text
     returns the pair given.
   - [Cannot_reify]: the text returns the pair given.
   - [Invalid_]: the nest is False there.
   NOT STEPPED THROUGH: the branch that lifts and the branch that
   makes a term of the simple of the answer; the nest excludes
   taking them in this proof. Nothing is said of what they return,
   of a raise or of a run out of fuel.

   WHAT THE PROOF USES OF EACH PREMISE: the [ok] of the state of the
   call and what it holds, at the first calls; each level of the
   nest once, at its anchor. THIS DESCRIBES THE USES IN THIS PROOF;
   it does not show that a part is necessary.

   THE STATEMENT OVER A MACHINE is by the statement and the
   equivalence of the two (the fifth bridge, above).

   NO ADDITIONAL ASSUMPTION IS MADE IN THIS FILE BEYOND THE STATED
   PREMISES AND THE IMPORTED FRAMEWORK. The framework: the states of
   record are those that SimplifyTextCallsSpec.v defines as reached
   from the starts of Simplify by its list of record (the declared
   calls and values, the values and the calls of the text); the
   lemmas of keeping are proved of them.

   This part follows no file of the compiler. THE PROOF OF
   [reify_keeps_term_states] WALKS THE BODY OF [try_to_reify] IN THE
   ROCQ TEXT OF SIMPLIFY (lifting/Reification.v 282 to 342) AND IS
   NOT THAT BODY WRITTEN AGAIN: it unfolds the function by its name
   and follows its declared calls down to [T.reify] and the cases of
   the answer in the order of the text, each call by a lemma of
   that one call. LINES OF IT ARE LINES OF THE PROOF OF THE COMPANION
   [try_to_reify_keeps_states] (SimplifyReifyBindsStatesProofs.v),
   byte for byte: twenty-one of its thirty-three lines from the
   head of the theorem to its last line. They are: of its seventeen
   lines down to the cases of the answer, fourteen (the three
   others differ in the names of the theorem, of its statement and
   of the nest, and in a sign), among them the nine lines of the
   eight steps down to [T.reify]; three of the four lines of the
   case [Lift]; the two lines of the case [Simple] that show that
   the simple of the answer is held; the comment of the case
   [Cannot_reify]; and the last line.
   The companion is about the states: under a nest (a premise on
   what the declared calls answer) that asks only that the text
   does not lift, it concludes of the state after and not which
   pair is returned; it takes no group of claims and no reading.
   The cases of the answer follow the proof of [try_to_reify_keeps]
   (SimplifyReifyKeepsProofs.v 46 to 71), with steps over the
   states of record where that proof has steps of [if_returns]. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.lifting.Reification.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda2_types Flambda_kind Name Name_mode Option
  Or_invalid Simple Simplified_named Variable_.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyMachineProofs SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStatesProofs SimplifyReachedSpec
  SimplifyReachedProofs SimplifyTextCallsSpec SimplifyListTactics
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyReifyBindsMachineSpec SimplifyReifyBindsStatesSpec
  SimplifyReifyBindsStatesProofs SimplifyReifyKeepsTermMachineSpec
  SimplifyReifyKeepsTermStatesSpec.
Import ListNotations.

Theorem reify_keeps_term_states : try_to_reify_keeps_term_states_statement.
Proof.
  intros starts dacc dbg term x kind_c allow_lifting n s0 Hok0 Hasks Hheld.
  pose proof (Lr starts) as L.
  cbv beta in Hasks. unfold reify_keeps_term_calls in Hasks.
  held_split L.
  unfold SimplifyPort.lifting.Reification.try_to_reify.
  walk_nest L (keeps_name_mode starts x) with Hasks as mode s1 Hmode.
  walk_nest L (keeps_bound_var starts x) with Hmode as v s2 Hv.
  walk_nest L (keeps_denv starts dacc) with Hv as denv s3 Hdenv.
  walk_nest L (keeps_name_var starts v) with Hdenv as nm s4 Hnm.
  walk_nest L (keeps_typing_env starts denv) with Hnm as te s5 Hte.
  walk_nest L (keeps_find starts te nm kind_c) with Hte as ty s6 Hty.
  walk_nest L (keeps_typing_env starts denv) with Hty as te' s7 Hte'.
  walk_nest L (keeps_reify starts denv te' ty) with Hte' as answer s8
    Hanswer.
  destruct answer as [to_lift | s | | ];
    cbn [answer_keeps_term_calls] in Hanswer.
  - (* An answer to lift, where the text does not lift. *)
    walk_nest L (keeps_is_normal starts mode) with Hanswer as normal s9
      Hnormal.
    rewrite Hnormal. apply wp_ret. reflexivity.
  - (* A simple that is the simple of the variable. *)
    assert (Hs8 : held (record_states starts) s8 s).
    { apply (held_reified_simple starts s8 s); assumption. }
    walk_nest L (keeps_simple_var starts v) with Hanswer as sv s9 Hsv.
    walk_nest L (keeps_simple_equal starts s sv) with Hsv as same s10 Hsame.
    rewrite Hsame. apply wp_ret. reflexivity.
  - (* Nothing is known. *)
    apply wp_ret. reflexivity.
  - (* Invalid: the nest shuts it out. *)
    destruct Hanswer.
Qed.

Theorem reify_keeps_term_machine : try_to_reify_keeps_term_machine_statement.
Proof.
  exact
    (proj2 keeps_term_machine_iff reify_keeps_term_states).
Qed.
