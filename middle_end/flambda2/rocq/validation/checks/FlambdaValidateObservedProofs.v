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

(* Proofs of the statements of FlambdaValidateObservedSpec.v. Nothing
   here needs review.

   The validation is followed verdict by verdict, as
   FlambdaValidateImportsProofs.validate_unit_sound_verdict_imports
   follows it, with the two terms run from one continuation environment
   of observers, as in FlambdaValidateRelatedProofs.v, whose lemmas of
   the steps are used here. The liftings are those of [with_lifting],
   related under observers where the test of the imports passes
   (FlambdaLiftTestedObservedProofs.v). With nothing imported every
   test of the imports passes. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaHeapSpec
  FlambdaBindersSpec FlambdaCompareSpec FlambdaCompareProofs
  FlambdaCompareOrderSpec FlambdaCompareOrderProofs FlambdaNormaliseSpec
  FlambdaNormaliseProofs FlambdaStaticsOrderSpec FlambdaStaticsOrderProofs
  FlambdaUnusedStaticsSpec FlambdaUnusedStaticsProofs
  FlambdaUnusedHeadStaticsSpec FlambdaUnusedHeadStaticsProofs
  FlambdaLoopifySpec FlambdaLoopifyProofs FlambdaLiftSpec
  FlambdaKnownSymbolsSpec FlambdaHoistStaticsSpec FlambdaKnownSlotsSpec
  FlambdaKnownSlotsProofs FlambdaFloatCodeSpec
  FlambdaFloatCodeProofs FlambdaValidateSpec FlambdaValidateProofs
  FlambdaValidateKnowingSpec FlambdaValidateKnowingProofs
  FlambdaImportsSpec FlambdaImportsProofs FlambdaValidateImportsSpec
  FlambdaValidateImportsProofs FlambdaStubCallsSpec FlambdaStubCallsProofs
  FlambdaNeverReturnsSpec FlambdaNeverReturnsProofs FlambdaExitWorldSpec
  FlambdaObserversSpec FlambdaObserversProofs FlambdaUnitFromProofs
  FlambdaValidateRelatedSpec FlambdaValidateRelatedProofs
  FlambdaLiftTestedObservedSpec FlambdaLiftTestedObservedProofs
  FlambdaValidateObservedSpec.
Import ListNotations.

(* ======================================================================== *)
(* With nothing imported                                                    *)
(* ======================================================================== *)

(* The static environment of no import binds nothing: every test of
   FlambdaValidateImportsSpec.v passes there. *)
Lemma static_names_free_in_nothing (e : expr) :
  static_names_free_in (imports_statics []) e = true.
Proof.
  unfold static_names_free_in.
  apply andb_true_iff. split; apply forallb_forall; reflexivity.
Qed.

Lemma head_free_in_nothing (e : expr) :
  head_free_in (imports_statics []) e = true.
Proof.
  unfold head_free_in.
  apply andb_true_iff. split; apply forallb_forall; reflexivity.
Qed.

Lemma made_free_in_nothing (made : option expr) :
  made_free_in (imports_statics []) made = true.
Proof.
  destruct made as [e | ]; [ apply static_names_free_in_nothing | ].
  reflexivity.
Qed.

Lemma lifting_free_in_nothing (L : lifting) (e : expr) :
  lifting_free_in (imports_statics []) L e = true.
Proof.
  unfold lifting_free_in, tables_free_in. cbv zeta.
  rewrite !made_free_in_nothing.
  destruct (tables_put L); [ reflexivity | apply head_free_in_nothing ].
Qed.

Lemma known_free_in_nothing (rounds : nat) (avoid : list continuation)
    (kept : list code_id) :
  ∀ e : expr, known_free_in (imports_statics []) rounds avoid kept e = true.
Proof.
  induction rounds as [ | rounds IH]; intros e; cbn [known_free_in];
    [ reflexivity | ].
  cbv zeta.
  destruct (fold_known_unit _);
    [ rewrite static_names_free_in_nothing; cbn [andb] | ];
    match goal with
    | |- context [if ?c then _ else _] => destruct c
    end;
    [ reflexivity | apply IH | reflexivity | apply IH ].
Qed.

Lemma known_own_free_in_nothing (calling own : bool) (rounds : nat)
    (avoid : list continuation) (kept : list code_id) :
  ∀ e : expr,
    known_own_free_in (imports_statics []) calling own rounds avoid kept e
    = true.
Proof.
  induction rounds as [ | rounds IH]; intros e; cbn [known_own_free_in];
    [ reflexivity | ].
  rewrite known_free_in_nothing. cbv zeta.
  match goal with
  | |- context [if ?c then _ else _] => destruct c
  end;
    [ reflexivity | apply IH ].
Qed.

Lemma tidy_known_free_in_nothing (inner rounds : nat) :
  ∀ e : expr, tidy_known_free_in (imports_statics []) inner rounds e = true.
Proof.
  induction rounds as [ | rounds IH]; intros e; cbn [tidy_known_free_in];
    [ reflexivity | ].
  cbv zeta.
  destruct (fold_known_unit _);
    [ rewrite static_names_free_in_nothing; cbn [andb] | ];
    match goal with
    | |- context [if ?c then _ else _] => destruct c
    end;
    [ reflexivity | apply IH | reflexivity | apply IH ].
Qed.

Lemma lifted_free_in_nothing (rounds : nat) (avoid : list continuation)
    (Ls : list lifting) (kept : list code_id) :
  ∀ e : expr,
    lifted_free_in (imports_statics []) rounds avoid Ls kept e = true.
Proof.
  induction Ls as [ | L Ls IH]; intros e; cbn [lifted_free_in].
  - apply tidy_known_free_in_nothing.
  - unfold normalise_lifted_own_free_in. cbv zeta.
    rewrite lifting_free_in_nothing, !known_own_free_in_nothing, IH.
    reflexivity.
Qed.

Lemma statics_first_free_in_nothing (Ls : list lifting) (e : expr) :
  statics_first_free_in (imports_statics []) Ls e = true.
Proof.
  unfold statics_first_free_in.
  destruct Ls as [ | L Ls]; [ reflexivity | ].
  destruct (hoist_statics (lifting_unit L) e);
    [ apply static_names_free_in_nothing | reflexivity ].
Qed.

Lemma head_removal_free_in_nothing (D : dropped) (e : expr) :
  head_removal_free_in (imports_statics []) D e = true.
Proof.
  unfold head_removal_free_in.
  destruct (drop_head_statics D e);
    [ apply head_free_in_nothing | reflexivity ].
Qed.

(* With nothing imported, the test of the imports accepts every verdict
   but [Not_validated]. *)
Lemma verdict_holds_from_nothing (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr) (v : validation) :
  v <> Not_validated ->
  verdict_holds_from (imports_statics []) rounds unused slots G Ls kept
    before after v
  = true.
Proof.
  intros Hvalidated.
  destruct v; cbn [verdict_holds_from holds_from]; try reflexivity.
  - apply head_free_in_nothing.
  - unfold lifted_holds_from. cbv zeta.
    rewrite head_removal_free_in_nothing, lifted_free_in_nothing,
      !statics_first_free_in_nothing, orb_true_r.
    reflexivity.
  - contradiction Hvalidated. reflexivity.
Qed.

(* ======================================================================== *)
(* The verdicts, from one environment of observers                          *)
(* ======================================================================== *)

Section Followed.

Variable imports : list (symbol * import_class).
Variable slots : list value_slot.
Variable conts : cont_env.
Hypothesis Hfollowed : observers slots conts.

Let statics := imports_statics imports.

(* The term before refines the term that the validation starts from:
   the stub calls demoted, the returns cut and the loops made. *)
Lemma source_reaches (G : loopified) (before : expr) :
  reaches imports conts before
    (loopify_unit G (cut_returns [] (demote_full_stub_calls before))).
Proof.
  apply refines_reaches.
  apply (refines_trans _ _ _
    (demote_full_stub_calls_refines before [] conts statics empty_heap rd_)).
  apply (refines_trans _ _ _
    (cut_returns_refines (demote_full_stub_calls before) [] conts statics
       empty_heap rd_)).
  exact (loopify_unit_refines G
           (cut_returns [] (demote_full_stub_calls before)) [] conts
           statics empty_heap rd_).
Qed.

(* The verdicts that do not lift, where the test of the imports
   [holds_from] passes. *)
Lemma validate_unit_reaches_unlifted (rounds : nat) (unused : dropped)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr) :
  holds_from statics rounds kept after
    (validate_unit rounds unused slots G Ls kept before after)
  = true ->
  reaches imports conts before after.
Proof.
  unfold validate_unit.
  destruct (expr_says_at_least [] [] before after) eqn:Hsame.
  - intros _. apply refines_reaches.
    exact (expr_says_at_least_sound _ _ Hsame [] conts statics empty_heap
             rd_).
  - cbv zeta. intros Hholds.
    apply (reaches_trans _ _ _ _ _ (source_reaches G before)).
    revert Hholds.
    generalize
      (loopify_unit G (cut_returns [] (demote_full_stub_calls before))).
    clear before Hsame. intros before.
    set (a := tidied_after rounds (normalise_after rounds kept after)).
    set (taken := negb (keeps_a_return a)).
    set (normalised :=
      tidied_before rounds
        (with_returns taken (normalise_before rounds kept before))).
    assert (Hnormalised_reaches : reaches imports conts before normalised).
    { apply refines_reaches.
      exact (expr_refines_trans _ _ _
               (normalise_before_refines rounds kept before)
               (expr_refines_trans _ _ _ (with_returns_refines taken _)
                  (tidied_before_refines rounds _))
               [] conts statics empty_heap rd_). }
    destruct (expr_says_at_least [] [] (order_statics_as a normalised) a)
      eqn:Hnormalised.
    + intros _. apply refines_reaches.
      exact (normalised_refines rounds kept taken before after Hnormalised
               [] conts statics empty_heap rd_).
    + intros Hholds.
      apply (reaches_trans _ _ _ _ _ Hnormalised_reaches).
      assert (Hremoved_reaches :
        reaches imports conts normalised (without_statics unused normalised)).
      { apply refines_reaches.
        exact (without_statics_refines_followed imports slots conts Hfollowed
                 unused normalised). }
      apply (reaches_trans _ _ _ _ _ Hremoved_reaches).
      revert Hholds.
      destruct
        (expr_says_at_least [] []
           (order_statics_as a (without_statics unused normalised)) a)
        eqn:Hremoved.
      * intros _. apply refines_reaches.
        exact (ordered_same_refines rounds kept _ after Hremoved [] conts
                 statics empty_heap rd_).
      * set (c := without_head_statics unused a).
        destruct
          (expr_says_at_least [] []
             (order_statics_as c (without_statics unused normalised)) c)
          eqn:Hremoved_head.
        -- (* The bindings removed from the head of the term after. *)
           intros Hhead. cbn [holds_from] in Hhead.
           assert (Hmade : head_removal_free_in statics unused a = true).
           { unfold head_removal_free_in.
             destruct (drop_head_statics unused a);
               [ exact Hhead | reflexivity ]. }
           apply refines_reaches.
           apply (refines_trans _
             (State c [] conts statics empty_heap no_reads)).
           { exact (expr_refines_trans _ _ _
                      (expr_equivalent_refines _ _
                         (order_statics_as_equivalent c _))
                      (expr_says_at_least_sound _ _ Hremoved_head)
                      [] conts statics empty_heap rd_). }
           apply (refines_trans _ _ _
             (without_head_statics_refines_followed imports slots conts
                Hfollowed unused a Hmade)).
           apply equivalent_refines, equivalent_sym.
           exact (tidied_after_normalised_equivalent rounds kept after []
                    conts statics empty_heap rd_).
        -- (* What is left lifts, or is not validated. *)
           repeat
             match goal with
             | |- context [if ?c then _ else _] => destruct c
             end;
             discriminate.
Qed.

(* A lifting of [with_lifting], where the test of the imports passes. *)
Lemma with_lifting_reaches (L : lifting) (e : expr) :
  lifting_free_in statics L e = true ->
  reaches imports conts e (with_lifting L e).
Proof.
  intros Hfree.
  exact (with_lifting_refines_under_observers imports L e Hfree conts
           (observers_any_slots slots conts Hfollowed)).
Qed.

(* The liftings in turn, each followed by its normalisation, where the
   test of the imports passes: the counterpart of
   FlambdaValidateRelatedProofs.lifted_in_turn_observed_reaches. *)
Lemma lifted_in_turn_reaches (rounds : nat) (avoid : list continuation)
    (Ls : list lifting) (kept : list code_id) :
  ∀ e : expr,
    lifted_free_in statics rounds avoid Ls kept e = true ->
    reaches imports conts e (lifted_in_turn rounds avoid Ls kept e).
Proof.
  induction Ls as [ | L Ls IH]; intros e;
    cbn [lifted_free_in lifted_in_turn].
  - intros Hfree. apply refines_reaches.
    apply (refines_trans _ _ _
      (read_known_slots_anywhere_refines_observed imports conts e
         (observers_any_slots slots conts Hfollowed))).
    exact (demote_and_tidy_known_refines_followed imports slots conts
             Hfollowed rounds _ Hfree).
  - intros Hfree.
    apply andb_true_iff in Hfree as [Hfree Hrest].
    apply andb_true_iff in Hfree as [Hlifting Hknown].
    apply (reaches_trans _ _ _ _ _ (with_lifting_reaches L e Hlifting)).
    apply (reaches_trans _ _ _
      (normalise_lifted_own (made_closures_called L) (own_closures_known L)
         rounds avoid kept (with_lifting L e))).
    + apply refines_reaches.
      exact (normalise_lifted_own_refines_followed imports slots conts
               Hfollowed (made_closures_called L) (own_closures_known L)
               rounds avoid kept _ Hknown).
    + exact (IH _ Hrest).
Qed.

(* The verdict that lifts, where the test of the imports
   [lifted_holds_from] passes. *)
Lemma validate_unit_reaches_lifted (rounds : nat) (unused : dropped)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr) :
  validate_unit rounds unused slots G Ls kept before after
  = Same_once_lifted ->
  lifted_holds_from statics rounds unused slots G Ls kept before after
  = true ->
  reaches imports conts before after.
Proof.
  intros Hverdict Hholds.
  apply (reaches_trans _ _ _ _ _ (source_reaches G before)).
  revert Hverdict Hholds. unfold validate_unit, lifted_holds_from.
  destruct (expr_says_at_least [] [] before after); [ discriminate | ].
  cbv zeta.
  generalize
    (loopify_unit G (cut_returns [] (demote_full_stub_calls before))).
  clear before. intros before.
  set (a := tidied_after rounds (normalise_after rounds kept after)).
  set (taken := negb (keeps_a_return a)).
  destruct (expr_says_at_least [] []
              (order_statics_as a
                 (tidied_before rounds
                    (with_returns taken
                       (normalise_before rounds kept before))))
              a);
    [ discriminate | ].
  destruct (expr_says_at_least [] []
              (order_statics_as a
                 (without_statics unused
                    (tidied_before rounds
                       (with_returns taken
                          (normalise_before rounds kept before)))))
              a);
    [ discriminate | ].
  set (c := without_head_statics unused a).
  destruct (expr_says_at_least [] []
              (order_statics_as c
                 (without_statics unused
                    (tidied_before rounds
                       (with_returns taken
                          (normalise_before rounds kept before)))))
              c);
    [ discriminate | ].
  set (lifted :=
    without_statics unused
      (without_slots slots
         (tidied_before rounds
            (with_returns taken
               (lifted_in_turn rounds (unit_continuations Ls) Ls kept
                  before))))).
  intros Hverdict Hholds.
  apply andb_true_iff in Hholds as [Hholds Hlast].
  apply andb_true_iff in Hholds as [Hhead Hlifted_free].
  (* the unit after, from the term compared *)
  assert (Hcleaned :
    refines (State c [] conts statics empty_heap no_reads)
      (State after [] conts statics empty_heap no_reads)).
  { apply (refines_trans _ _ _
      (without_head_statics_refines_followed imports slots conts Hfollowed
         unused a Hhead)).
    apply equivalent_refines, equivalent_sym.
    exact (tidied_after_normalised_equivalent rounds kept after [] conts
             statics empty_heap rd_). }
  (* the unit before, to the lifted term *)
  apply (reaches_trans _ _ _ _ _
    (lifted_in_turn_reaches rounds (unit_continuations Ls) Ls kept before
       Hlifted_free)).
  apply refines_reaches.
  apply (refines_trans _ (State lifted [] conts statics empty_heap no_reads)).
  { apply (refines_trans _ _ _
      (with_returns_refines taken _ [] conts statics empty_heap rd_)).
    apply (refines_trans _ _ _
      (tidied_before_refines rounds _ [] conts statics empty_heap rd_)).
    apply (refines_trans _ _ _
      (without_slots_refines_followed imports slots conts Hfollowed _)).
    exact (without_statics_refines_followed imports slots conts Hfollowed
             unused _). }
  revert Hverdict Hlast.
  destruct
    (expr_says_at_least [] []
       (order_statics_as (float_code (with_code_first c))
          (float_code lifted))
       (float_code (with_code_first c))) eqn:Hlifted.
  - (* the first comparison: the code of the unit after first *)
    intros _ _.
    apply (refines_trans _
      (State (with_code_first c) [] conts statics empty_heap no_reads)).
    { apply (expr_refines_trans _ _ _
        (expr_equivalent_refines _ _ (float_code_equivalent _))).
      apply (expr_refines_trans _ _ _
        (expr_equivalent_refines _ _
           (order_statics_as_equivalent (float_code (with_code_first c))
              _))).
      apply (expr_refines_trans _ _ _
        (expr_says_at_least_sound _ _ Hlifted)).
      apply expr_equivalent_refines, expr_equivalent_sym,
        float_code_equivalent. }
    apply (refines_trans _ (State c [] conts statics empty_heap no_reads));
      [ | exact Hcleaned ].
    apply equivalent_refines, equivalent_sym.
    exact (with_code_first_equivalent_followed imports slots conts Hfollowed
             c).
  - (* the second: the static bindings that need nothing first *)
    destruct
      (expr_says_at_least [] []
         (order_statics_as (with_statics_first Ls c)
            (with_statics_first Ls lifted))
         (with_statics_first Ls c)) eqn:Hfirst;
      [ | discriminate ].
    intros _ Hlast. cbn [orb] in Hlast.
    apply andb_true_iff in Hlast as [Hfirst_after Hfirst_lifted].
    apply (refines_trans _ _ _
      (equivalent_refines _ _
         (with_statics_first_equivalent_followed imports slots conts
            Hfollowed Ls lifted Hfirst_lifted))).
    apply (refines_trans _
      (State (with_statics_first Ls c) [] conts statics empty_heap no_reads)).
    { apply (expr_refines_trans _ _ _
        (expr_equivalent_refines _ _
           (order_statics_as_equivalent (with_statics_first Ls c) _))).
      exact (expr_says_at_least_sound _ _ Hfirst). }
    apply (refines_trans _ (State c [] conts statics empty_heap no_reads));
      [ | exact Hcleaned ].
    apply equivalent_refines, equivalent_sym.
    exact (with_statics_first_equivalent_followed imports slots conts
             Hfollowed Ls c Hfirst_after).
Qed.

(* Every verdict that the test of the imports accepts. *)
Lemma validate_unit_reaches (rounds : nat) (unused : dropped)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr) :
  verdict_holds_from statics rounds unused slots G Ls kept before after
    (validate_unit rounds unused slots G Ls kept before after)
  = true ->
  reaches imports conts before after.
Proof.
  intros Hholds.
  destruct (validate_unit rounds unused slots G Ls kept before after)
    eqn:Hverdict;
    cbn [verdict_holds_from] in Hholds;
    try (apply (validate_unit_reaches_unlifted rounds unused G Ls kept
                  before after);
         rewrite Hverdict; exact Hholds).
  exact (validate_unit_reaches_lifted rounds unused G Ls kept before after
           Hverdict Hholds).
Qed.

End Followed.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* The passage to the worlds, for two units whose code is closed, from
   the static environment of the imports, which holds no code. *)
Lemma under_observers_observed (imports : list (symbol * import_class))
    (slots : list value_slot) (before after : expr) :
  code_closed before = true ->
  code_closed after = true ->
  refines_under_observers slots (imports_statics imports) empty_heap
    no_reads before after ->
  refines_world (worlds_observed slots)
    (State before [] [] (imports_statics imports) empty_heap no_reads)
    (State after [] [] (imports_statics imports) empty_heap no_reads).
Proof.
  intros Hbefore Hafter.
  exact (proj1 (under_observers_worlds slots (imports_statics imports)
                  empty_heap no_reads before after Hbefore Hafter
                  (Forall_nil _))).
Qed.

Theorem validate_unit_under_observers :
  validate_unit_under_observers_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds conts
    Hfollowed.
  exact (validate_unit_reaches imports slots conts Hfollowed rounds unused G
           Ls kept before after Hholds).
Qed.

Theorem validate_unit_observed : validate_unit_observed_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds Hbefore
    Hafter.
  apply (under_observers_observed imports slots before after Hbefore Hafter).
  exact (validate_unit_under_observers imports rounds unused slots G Ls kept
           before after Hholds).
Qed.

Theorem validate_unit_observed_alone : validate_unit_observed_alone_statement.
Proof.
  intros rounds unused slots G Ls kept before after Hvalidated Hbefore
    Hafter.
  exact (validate_unit_observed [] rounds unused slots G Ls kept before after
           (verdict_holds_from_nothing rounds unused slots G Ls kept before
              after _ Hvalidated)
           Hbefore Hafter).
Qed.

Theorem validate_unit_knowing_under_observers :
  validate_unit_knowing_under_observers_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds.
  unfold verdict_knowing_holds_from, validate_unit_knowing in Hholds.
  (* the term before refines its normalised form under all
     environments, and the term after is equivalent to its own *)
  apply (refines_under_observers_trans _ _ _ _ _
    (normalise_knowing
       (normalise_before_round_avoiding
          (unit_continuations Ls ++ map snd G) kept)
       rounds before)).
  { apply expr_refines_under_observers.
    exact (normalise_knowing_refines _ rounds before
             (normalise_before_round_avoiding_refines
                (unit_continuations Ls ++ map snd G) kept)). }
  apply (refines_under_observers_trans _ _ _ _ _
    (normalise_knowing (normalise_after_round kept) rounds after)).
  { exact (validate_unit_under_observers imports rounds unused slots G Ls
             kept _ _ Hholds). }
  apply expr_refines_under_observers, expr_equivalent_refines,
    expr_equivalent_sym.
  exact (normalise_knowing_equivalent _ rounds after
           (normalise_after_round_equivalent kept)).
Qed.

Theorem validate_unit_knowing_observed :
  validate_unit_knowing_observed_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds Hbefore
    Hafter.
  apply (under_observers_observed imports slots before after Hbefore Hafter).
  exact (validate_unit_knowing_under_observers imports rounds unused slots G
           Ls kept before after Hholds).
Qed.

Theorem validate_unit_knowing_observed_alone :
  validate_unit_knowing_observed_alone_statement.
Proof.
  intros rounds unused slots G Ls kept before after Hvalidated Hbefore
    Hafter.
  exact (validate_unit_knowing_observed [] rounds unused slots G Ls kept
           before after
           (verdict_holds_from_nothing rounds unused slots G Ls kept _ _ _
              Hvalidated)
           Hbefore Hafter).
Qed.
