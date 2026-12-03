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

(* CR mshinwell: the lemma [k_fold] (lines 316 to 337 at 9e0849ea41) writes
   out the callback of the conversion and the add, with [convert] expanded,
   of Simplify_unary_primitive.v, lines 973 to 977 with 1044 to 1047
   (simplify_unary_primitive.ml, lines 547 to 549 with 615 to 616); its two
   lemmas of [Need_meet], [need_meet_correct] and [need_meet_binds], repeat
   the tails of [DA.add_variable] and [SPR.create], lines 983 to 984 with
   1048 (the compiler's lines 555 to 556 with 620). That text is
   Simplify_unary_primitive.v of the Rocq text, which follows
   middle_end/flambda2/simplify/simplify_unary_primitive.ml (Git blob
   10de6d9b44969d0e3948ac61e2cbf5fb2ea666fd), a file under the compiler's
   licence. The words of its head that this file follows no file of the
   compiler, or writes out no function of it, are of the file as a whole,
   and not of these parts. It is written for these proofs, and is not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits owed? *)

(* A DRAFT, ON THE KIT OF CODES, WITH THE THEOREM OF THE BINDING
   (SimplifyBindingStatesSpec.v). THE PROOFS OF THE FOUR STATEMENTS OF
   SimplifyReinterpTaggedInt64StatesSpec.v: the reinterpretation of a
   tagged integer as a naked [int64]
   ([Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify],
   Simplify_unary_primitive.v 1038 to 1049), rows 108, 128, 148 and
   165 (THE NUMBERS ARE THOSE OF A LIST OF STATEMENTS ABOUT SIMPLIFY
   WHICH THIS TREE HAS NOT; a number with no name beside it names
   nothing in this tree).
   - [reinterp_tagged_int64_correct_states] (row 148);
   - [reinterp_tagged_int64_unknown_states] (row 165);
   - [reinterp_tagged_int64_binds_states] (row 108);
   - [reinterp_tagged_int64_cases_states] (row 128).

   THE LANDED STATEMENTS of the numbers of this file that this file does
   not name: 108 [reinterp_tagged_int64_binds], 128
   [reinterp_tagged_int64_cases] (SimplifyUnaryBindsProofs.v); 148
   [reinterp_tagged_int64_correct], 165 [reinterp_tagged_int64_unknown]
   (SimplifyUnaryKindsProofs.v).

   THE WAY: EACH BY A WALK OF THE TEXT OF THE FUNCTION, call by call,
   at one fuel, by the tactics of SimplifyStatesProofs.v. THAT EACH
   CALL KEEPS THE STATES IS NO PREMISE: each is an entry of the kit's
   list of record (section 1; [keeps_denv], [keeps_typing_env] and
   [keeps_da_add_variable] are of SimplifyBindingStatesProofs.v, used as
   they are).
   THE FIRST FOUR CALLS, in all four: [DA.denv] of the accumulator;
   [DE.typing_env] and [DE.machine_width] of the environment
   answered; the prover on the typing environment answered and the
   type of the argument.
   - ROWS 108 AND 165 TAKE THE NEST OF THEIR START: its first level at
     the state of the call of the text; its second at the state
     after [DA.denv]; ITS THIRD, WHICH IS ASKED FROM THE STATES AFTER
     THE END OF [DE.typing_env], AT THE STATE AFTER [DE.machine_width],
     which comes after that end because [DE.machine_width] is a call
     of the list. So the answer is [Need_meet].
   - ROWS 128 AND 148 HAVE NO NEST, AND NONE IS MADE: the answer of the
     prover in the run walked is taken apart, three cases.
   THE BRANCH OF [Known_result] (128, 148). The set of the answer is
   held where the answer is ([known_set_held] of the kit: the
   inverse of the constructor, an entry of the list). THE FOLD IS ONE
   CALL SITE OF THE LIST, WHOLE ([k_fold]): on the pair of THE WIDTH
   THAT [DE.machine_width] ANSWERED IN THIS RUN and the set of the
   answer, with its function and the empty set as the text has
   them. NOTHING IS SAID OF WHAT THE FOLD COMPUTES: only that it keeps
   the states and that the set that it answers is held. Then
   [T.these_naked_int64s], [DA.add_variable] and [SPR.create] with
   the flag true, each from a state that holds its inputs. The
   claim on [SPR.create] gives a result made of the term; the term
   is a primitive; so the arm [computed_type_not_read], with the
   primitive and its debugging information ([made_computed]).
   THE BRANCH OF [Invalid] (128, 148): [SPR.create_invalid], by
   [im_make_invalid]: the arm [invalid_not_shown].
   THE BRANCH OF [Need_meet], OF THE RIGHT DECISION (148, 165;
   [need_meet_correct]), from the state [s] after the prover:
   - [T.any_naked_int64] is held at [s] ([any_naked_int64_held]: a
     declared constant of the list). THIS IS NOT THE LAW OF ITS
     READING, which rows 148 and 165 do not take;
   - the typing environment of the text of the accumulator reads at
     [s] as [tenv] (the start: at every later state that holds the
     accumulator); the accumulator has no type for the variable at
     [s], because it has none at the state of the call and [s] comes
     after it ([rl_variable_follows]);
   - [DA.add_variable] at the one type, by its claim
     ([rr_add_any_naked_int64]) with those three: the accumulator
     answered has for the variable, at the state after, a type that
     reads as the unknown type of the naked [int64]s. That type is
     held there ([rl_variable_type_held]);
   - [SPR.create] with the flag false, by its claim
     ([rr_make_result]): a result made of the term and OF THAT VERY
     ACCUMULATOR. AT THE STATE AFTER [SPR.create] the accumulator has
     the same type for the variable ([rl_variable_follows]) and the
     type reads as it read ([rl_type_follows]);
   - so the landed [result_correct] at the readings of that state
     ([reinterp_readback_correct]): the decision is that the term
     stays with the unknown type of the naked [int64]s, which is
     right for the model's primitive (the landed
     [unknown_kind_correct]).
   THE BRANCH OF [Need_meet], OF THE [Let] (108, 128;
   [need_meet_binds]), from the state [s] after the prover:
   - [T.any_naked_int64] is held at [s], and reads there as the
     unknown type ([rb_any_naked_int64], at [s]);
   - the typing environment of the text of the accumulator reads at
     [s] as [tenv]: THE START SAYS IT AT THE STATE OF THE CALL ONLY, and
     [text_env_carried] (SimplifyBindingStatesProofs.v) takes it to [s];
   - the variable of the result reads from the states after [s]
     ([later_ok_later]);
   - THE BINDING at [s] ([add_variable_starts_carried] of
     SimplifyBindingStatesProofs.v), with its eight premises as the
     statement has them and NINE CONDITIONS OF THE MODEL: the five of
     [binds_premises_states], and four that are facts of the model at
     the unknown type of the kind of the primitive (the landed
     [unknown_fits], [free_variables_unknown], [unknown_tags_hold],
     [unknown_kind_correct]). It gives an environment [tenv'] that the
     typing environment of the text of the accumulator answered
     reads as AT EVERY STATE AFTER THE STATE AFTER THE ADD, and in
     which the [Let] starts;
   - [SPR.create] with the flag false, BY ITS TWO CLAIMS ON THE ONE
     RUN ([rb_make_result] and [rb_flag], joined by the kit's
     [wp_and]): a result made of the term and of that very
     accumulator, with the flag false;
   - AT THE STATE AFTER [SPR.create]: the accumulator of the result
     reads as [tenv'] (the binding: that state comes after the state
     after the add); the term of the result is the term given, which
     reads there as [d] (the start, at that state); [d] runs as [d].
     So [result_binds_states] with that one [tenv'], and
     [does_not_reify].
   The statement concludes no more than [result_binds_states] and
   [does_not_reify]: that the variable is in scope under [tenv'],
   which the binding also gives, is not used.

   WHAT THE PROOFS USE OF THE PREMISES. Rows 148 and 165: the three
   laws, the two claims, that the term is a primitive, the three
   parts of [split_start], that the state of the call has [ok] and
   holds the accumulator, the term, the type of the argument and the
   variable; row 148, [im_make_invalid]; row 165, the nest. Rows 108
   and 128: the three fields of [reinterp_binds_claims]; the three
   parts of the start; the five conditions; the state of the call;
   row 108, the nest; row 128, [im_make_invalid] and that the term
   is a primitive. THE EIGHT PREMISES OF THE BINDING ARE HANDED TO THE
   TWO THEOREMS OF THE BINDING and are used nowhere else here. The
   laws of [stays] are a lemma of the kit at the states of record
   ([Lb]), not a premise. THIS DESCRIBES THE USES IN THIS PROOF; it
   does not show that a part is necessary, and it says nothing of
   what the proofs of the binding use of what they are handed.

   ONE LEMMA IS A COPY ([made_computed], section 2): the bytes of
   lines 137 to 150 of SimplifyUnaryArithSplitStatesProofs.v, with the
   comment that is before it there. This file does not require that
   file: the files that it requires compile in more than an hour.

   NOTHING HERE IS PROVED OF THE COMPILER: the laws and the claims are
   premises, and each is assumed. NO ADDITIONAL ASSUMPTION IS MADE IN
   THIS FILE BEYOND THE STATED PREMISES AND THE IMPORTED FRAMEWORK.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out
   no function of it but the function of the one call site of the
   fold, which the list of record has. *)

(* THE FIRST PART OF THIS FILE, FROM HERE TO THE LINE OF EQUALS SIGNS
   AFTER THE PROOF OF [readings_follow_give_reinterp_correct_laws], WAS
   WRITTEN AS A FILE OF ITS OWN: it has its head comment, the files that
   it requires, and its text. Where its head comment says "this file",
   it speaks of this part. *)

(* A DRAFT, ON THE KIT OF CODES, WITH THE THEOREM OF THE BINDING
   (SimplifyBindingStatesSpec.v). FIVE BRIDGES OF THE STATEMENTS OF
   SimplifyReinterpTaggedInt64StatesSpec.v (the reinterpretation of a
   tagged integer as a naked [int64]; rows 108, 128, 148, 165). THE
   FOUR STATEMENTS ARE NOT PROVED IN THIS FILE (they are proved in
   SimplifyReinterpTaggedInt64StatesProofs.v, which uses none of the
   five), and none of the five says what the function returns.
   1. [reinterp_kind]: the kind of the model's primitive is the kind
      of the naked [int64]s, by computation.
   2. [groups_give_reinterp_binds_claims]: the three claims of the arm
      that binds are fields of three groups in the form of the
      states. One way.
   3. [make_variable_gives_add_any_naked_int64]: THE CLAIM ON
      [DA.add_variable] AT THE ONE TYPE is given by the text of
      the general claim and the reading of [T.any_naked_int64]; the
      two conditions of the general claim on the model's type hold
      of the unknown type by computation. One way: a caller that
      holds the general claim AND THE READING OF [T.any_naked_int64]
      loses nothing.
   4. [groups_give_reinterp_correct_claims]: the two claims of the
      right decision, from two groups, by 3. One way.
   5. [readings_follow_give_reinterp_correct_laws]: the three laws are
      fields of the kit's [readings_follow]. One way.
   NO ADDITIONAL ASSUMPTION IS MADE IN THIS FILE BEYOND THE STATED
   PREMISES AND THE IMPORTED FRAMEWORK.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Import
  SimplifyReinterpTaggedInt64StatesSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryPrimitivesSpec.
Import ListNotations.

Theorem reinterp_kind : reinterp_kind_statement.
Proof. reflexivity. Qed.

Theorem groups_give_reinterp_binds_claims : groups_give_reinterp_binds_claims_statement.
Proof.
  intros St Rs Xs HK HM HF. constructor.
  - exact (type_any_naked_int64_ok _ _ HK).
  - exact (make_result_ok _ _ _ HM).
  - exact (flag_of_create_ok _ HF).
Qed.

Theorem make_variable_gives_add_any_naked_int64 : make_variable_gives_add_any_naked_int64_statement.
Proof.
  intros St Rs Xs HC1 HMV dacc x tenv n s Hok Hheld.
  eapply wp_weaken;
    [ exact (HMV dacc x T.any_naked_int64 tenv naked_int64_unknown n s Hok
               Hheld)
    | | intros e s' He; exact He ].
  intros dacc' s' H Henv Hnb Hfresh. cbv beta in H.
  exact (H Henv Hnb Hfresh (HC1 s Hok) eq_refl eq_refl).
Qed.

Theorem groups_give_reinterp_correct_claims : groups_give_reinterp_correct_claims_statement.
Proof.
  intros St Rs Xs HK HM. constructor.
  - exact
      (make_variable_gives_add_any_naked_int64 St Rs Xs
         (type_any_naked_int64_ok _ _ HK) (make_variable_ok _ _ _ HM)).
  - exact (make_result_ok _ _ _ HM).
Qed.

Theorem readings_follow_give_reinterp_correct_laws : readings_follow_give_reinterp_correct_laws_statement.
Proof.
  intros St Rs H. constructor.
  - exact (variable_follows _ _ H).
  - exact (variable_type_held _ _ H).
  - exact (type_follows _ _ H).
Qed.

(* ====================================================================== *)
(* THE PART FROM HERE TO THE END IS THIS FILE AS IT WAS BEFORE THE PART
   ABOVE WAS PUT IN IT. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.abbrev.simplify_unary_primitive Require Port_abbreviations.
From SimplifyPort.decl Require Target_ocaml_int Target_system.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaSimplifyPassSpec.
From OxCamlFlambda2Types Require FlambdaTypeCreatorsProofs.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStateLawsSpec
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyHeldLawsRecordSpec SimplifyHeldLawsRecordProofs
  SimplifyValueTextsStatesProofs SimplifyNameKindStatesProofs
  SimplifyDefinitionsStatesProofs SimplifyEquationClaimsPortProofs
  SimplifyBindingStatesProofs SimplifyReinterpTaggedInt64StatesSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryKindsProofs
  SimplifyUnaryBindsProofs SimplifyOutcomeSpec SimplifyReadingsSpec.
Import ListNotations.

Module TOI := SimplifyPort.decl.Target_ocaml_int.
Module MW := SimplifyPort.decl.Target_system.Machine_width.
Module I64 :=
  SimplifyPort.abbrev.simplify_unary_primitive.Port_abbreviations.Int64.

(* ======================================================================== *)
(* 1. The calls of the walk are in the list of record                       *)
(* ======================================================================== *)

Section The_calls.

  Context (starts : run_start -> Prop).

  #[local] Abbreviation St := (record_states starts).

  Lemma k_machine_width (denv : DE.t) :
    call_keeps St denv (DE.machine_width denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DE.machine_width p)) denv
      using (in_list calls_Downwards_env).
  Qed.

  Lemma k_prover (te : T.Typing_env.t) (ty : T.t) :
    call_keeps St (te, ty) (T.meet_equals_tagged_immediates te ty).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => T.meet_equals_tagged_immediates (F p) (S p)))
      (te, ty) using (in_list calls_Flambda2_types).
  Qed.

  (* THE FOLD OF THE BRANCH OF [Known_result] IS ONE CALL SITE of the list
     ([Unary_sites.text_calls_unary], SimplifyCallSites.v 417 to 431,
     the seventy-second entry of that group), on the pair of the
     width of the machine and the set. The entry is found by its
     place (seventy-one times the right side, then the left), as
     [in_unary_sites] finds its own: the search of
     the group entry by entry is slow. *)
  Lemma k_fold (mw : MW.t) (src : TOI.Set_.t) :
    call_keeps St (mw, src)
      (TOI.Set_.fold
         (fun src0 dst =>
            let! tmp1 :=
              (let! tmp1 := TOI.to_int64 src0 in
               let! tmp2 := I64.mul tmp1 U.int64_2L in
               I64.add tmp2 U.int64_1L) in
            I64.Set_.add tmp1 dst)
         src I64.Set_.empty).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p : MW.t * TOI.Set_.t =>
            TOI.Set_.fold
              (fun src0 dst =>
                 let! tmp1 :=
                   (let! tmp1 := TOI.to_int64 src0 in
                    let! tmp2 := I64.mul tmp1 U.int64_2L in
                    I64.add tmp2 U.int64_1L) in
                 I64.Set_.add tmp1 dst)
              (S p) I64.Set_.empty))
      (mw, src)
      using (unfold list_of_record; right; right; right; unfold text_calls;
             right; right; left; unfold Unary_sites.text_calls_unary;
             do 71 right; left; reflexivity).
  Qed.

  Lemma k_these (set : I64.Set_.t) :
    call_keeps St set (T.these_naked_int64s set).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.these_naked_int64s p)) set
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_create (term : Named.t) (b : bool) (dacc : DA.t) :
    call_keeps St (term, b, dacc) (SPR.create term b dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => SPR.create (F (F p)) (S (F p)) (S p)))
      (term, b, dacc) using (in_list calls_Simplify_primitive_result).
  Qed.

  Lemma k_create_invalid (dacc : DA.t) :
    call_keeps St dacc (SPR.create_invalid dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => SPR.create_invalid p)) dacc
      using (in_list calls_Simplify_primitive_result).
  Qed.

  (* THE DECLARED VALUE [T.any_naked_int64] IS HELD AT EVERY STATE WITH
     [ok]: an entry of the list of record (a declared constant,
     SimplifyDeclCallsSpec.v 3505). *)
  Lemma any_naked_int64_held (s : ocaml_state) :
    ok St s -> held St s T.any_naked_int64.
  Proof.
    intro Hok.
    exact
      (held_of_constant list_of_record (simplify_start starts)
         (simplify_seed starts) (dcode_of T.t) T.any_naked_int64 s
         ltac:(in_values values_Flambda2_types) Hok).
  Qed.

End The_calls.

(* The text of the function, unfolded to its calls. *)
Ltac the_text :=
  unfold reinterp_simplify,
    U.Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify,
    U.Make_simplify_reinterpret_64_bit_word.simplify.

(* ======================================================================== *)
(* 2. What a result says                                                    *)
(* ======================================================================== *)

(* THE LEMMA [made_computed] IS A COPY: the bytes of lines 137 to 150 of
   SimplifyUnaryArithSplitStatesProofs.v, with the comment that is
   before it there. THE COPY STARTS
   AFTER THIS COMMENT. *)

(* A RESULT MADE OF THE TERM: the term kept. *)
Lemma made_computed (term : Named.t) (r : SPR.t) (dacc' : DA.t) :
  term_is_prim term -> result_made_of r term dacc' ->
  SimplifyUnaryKindsSpec.computed_type_not_read term r.
Proof.
  intros (prim & dbg & ->) Hr.
  unfold SimplifyUnaryKindsSpec.computed_type_not_read.
  destruct r as [simplified | f]; [ | contradiction].
  destruct Hr as [_ Hnamed].
  destruct (SPR.simplified_named simplified) as [sn | ];
    [ | contradiction].
  cbn [is_the_term] in Hnamed. exists prim, dbg.
  split; [reflexivity | exact Hnamed].
Qed.

(* A RESULT MADE OF THE TERM, whose accumulator has for [x] a type that
   reads as the unknown type of the naked [int64]s: the landed right
   decision. *)
Lemma reinterp_readback_correct (R : readings) (term : Named.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (arg_m : simple) (r : SPR.t)
    (dacc' : DA.t) (ty : T.t) :
  term_is_prim term ->
  result_made_of r term dacc' ->
  type_of_variable R dacc' x = Some ty ->
  type_reads R ty naked_int64_unknown ->
  SimplifyUnaryPrimitivesSpec.result_correct R term x tenv
    (SimplifyUnaryKindsSpec.unary_term reinterp_u arg_m) r.
Proof.
  intros (prim & dbg & ->) Hr Hv Hty.
  destruct r as [simplified | f]; [ | contradiction].
  destruct Hr as [Hdacc Hnamed].
  destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
    [ | contradiction].
  cbn [is_the_term] in Hnamed.
  exists (SimplifyOutcomeSpec.Decides (Stays_with_type naked_int64_unknown)).
  split.
  - unfold SimplifyReadingsSpec.result_reads. rewrite Hsn. cbv beta iota.
    rewrite Hnamed, Hdacc.
    exists ty, naked_int64_unknown.
    split; [exact Hv | split; [exact Hty | left; split; reflexivity]].
  - exact
      (SimplifyUnaryKindsProofs.unknown_kind_correct tenv
         (FlambdaPrimitiveModel.Unary reinterp_u) [arg_m]).
Qed.

(* ======================================================================== *)
(* 3. The right decision (rows 148 and 165)                                 *)
(* ======================================================================== *)

Section The_correct.

  Context (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings).

  #[local] Abbreviation St := (record_states starts).

  Context (HL : reinterp_correct_laws St Rs)
    (HC : reinterp_correct_claims St Rs Xs).

  (* THE BRANCH OF [Need_meet], from a state [s] after the state [s0] of
     the call of the text: [DA.add_variable] at the one type, then
     [SPR.create]. *)
  Lemma need_meet_correct (dacc : DA.t) (term : Named.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg_m : simple) (s0 : ocaml_state) (n : nat)
      (s : ocaml_state) :
    term_is_prim term ->
    split_start St Rs Xs dacc x tenv s0 ->
    held St s0 dacc -> held St s0 x ->
    ok St s -> stays St s0 s -> held St s dacc -> held St s term ->
    held St s x ->
    wp
      (let* dacc0 := DA.add_variable dacc x T.any_naked_int64 in
       SPR.create term false dacc0)
      (fun r s' =>
         SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv
           (SimplifyUnaryKindsSpec.unary_term reinterp_u arg_m) r)
      any_exn n s.
  Proof.
    intros Hprim (Henv & Hbot & Hnone) Hd0 Hx0 Hok Hst Hd Ht Hx.
    pose proof (Lb starts) as L.
    pose proof (any_naked_int64_held starts s Hok) as Hany.
    assert (Hacc : env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv)
      by (apply Henv; assumption).
    assert (Hnone' : type_of_variable (Rs s) dacc x = None).
    { rewrite (rl_variable_follows _ _ HL s0 s dacc x Hst
                 ltac:(held_solve L)).
      exact Hnone. }
    walk L (keeps_da_add_variable starts dacc x T.any_naked_int64)
      with (rr_add_any_naked_int64 _ _ _ HC dacc x tenv) as dacc' s1 Hadd.
    destruct (Hadd Hacc Hbot Hnone') as (ty & Hv & Hty).
    assert (Hty1 : held St s1 ty).
    { apply (rl_variable_type_held _ _ HL s1 dacc' x ty);
        [assumption | held_solve L | exact Hv]. }
    walk_end L (k_create starts term false dacc')
      with (rr_make_result _ _ _ HC term false dacc') as r s2 Hr.
    apply (reinterp_readback_correct (Rs s2) term x tenv arg_m r dacc' ty Hprim
             Hr).
    - rewrite (rl_variable_follows _ _ HL s1 s2 dacc' x
                 ltac:(stays_chain L) ltac:(held_solve L)).
      exact Hv.
    - unfold type_reads in Hty |- *.
      rewrite (rl_type_follows _ _ HL s1 s2 ty ltac:(stays_chain L) Hty1).
      exact Hty.
  Qed.

End The_correct.

(* Row 148. *)
Theorem reinterp_tagged_int64_correct_states : reinterp_tagged_int64_correct_states_statement.
Proof.
  intros starts Rs Xs HL HC HI dacc term arg arg_ty x tenv arg_m d Hprim n s0
    Hok0 Hstart Hheld.
  pose proof (Lb starts) as L.
  held_split L.
  the_text.
  walk L (keeps_denv starts dacc) as denv s1.
  walk L (keeps_typing_env starts denv) as te s2.
  walk L (k_machine_width starts denv) as mw s3.
  walk L (k_prover starts te arg_ty) as answer s4.
  destruct answer as [src | | ]; cbv beta iota.
  - (* Known_result: the term kept. *)
    match goal with
    | H : held _ s4 (T.Known_result src) |- _ =>
        pose proof
          (known_set_held starts (dcode_of TOI.Set_.t) s4 src
             ltac:(assumption) H) as Hsrc
    end.
    walk L (k_fold starts mw src) as dst s5.
    walk L (k_these starts dst) as ty s6.
    walk L (keeps_da_add_variable starts dacc x ty) as dacc' s7.
    walk_end L (k_create starts term true dacc')
      with (rr_make_result _ _ _ HC term true dacc') as r s8 Hr.
    right; left. exact (made_computed term r dacc' Hprim Hr).
  - (* Need_meet: the variable gets the unknown type. *)
    eapply wp_weaken;
      [ apply (need_meet_correct starts Rs Xs HL HC dacc term x tenv arg_m s0 n
                 s4 Hprim Hstart);
        first [ assumption | stays_chain L | held_solve L ]
      | intros r s' Hres; left; exact Hres
      | intros; exact I ].
  - (* Invalid. *)
    walk_end L (k_create_invalid starts dacc)
      with (im_make_invalid _ HI dacc) as r s5 Hr.
    right; right. exact Hr.
Qed.

(* Row 165. *)
Theorem reinterp_tagged_int64_unknown_states : reinterp_tagged_int64_unknown_states_statement.
Proof.
  intros starts Rs Xs HL HC dacc term arg arg_ty x tenv arg_m d Hprim n s0
    Hok0 (Hstart & Hnest) Hheld.
  pose proof (Lb starts) as L.
  held_split L.
  the_text. unfold reinterp_need_meet_calls in Hnest.
  walk L (keeps_denv starts dacc) with Hnest as denv s1 Hdenv.
  walk L (keeps_typing_env starts denv) with Hdenv as te s2 Hte.
  walk L (k_machine_width starts denv) as mw s3.
  walk L (k_prover starts te arg_ty) with Hte as answer s4 Ha.
  subst answer. cbv beta iota.
  apply (need_meet_correct starts Rs Xs HL HC dacc term x tenv arg_m s0 n s4
           Hprim Hstart);
    first [ assumption | stays_chain L | held_solve L ].
Qed.

(* ======================================================================== *)
(* 4. The [Let] (rows 108 and 128)                                          *)
(* ======================================================================== *)

Section The_binds.

  Context (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind).

  #[local] Abbreviation St := (record_states starts).

  Context (HL : type_env_follow St Rs)
    (HHa : reading_held St (fun s => da_text (Xs s)))
    (HHe : reading_held St (fun s => de_text (Xs s)))
    (HVs : forall s : ocaml_state, value_text_claims (Xs s))
    (HTs : forall s : ocaml_state, binding_text_claims (Xs s))
    (HNK : name_kind_claims St Rs tnm nmr Vs kind_of)
    (HD : definition_joined St Rs Vs kind_of definition_holds)
    (HE : equation_claims St Rs tnm nmr)
    (HC : reinterp_binds_claims St Rs).

  (* THE BRANCH OF [Need_meet], from a state [s] after the state [s0] of
     the call of the text: the binding at the state of the add, then
     [SPR.create] by its two claims. *)
  Lemma need_meet_binds
      (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
      (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (x_m : variable) (arg_m : simple) (s0 : ocaml_state) (n : nat)
      (s : ocaml_state) :
    let d := SimplifyUnaryKindsSpec.unary_term reinterp_u arg_m in
    binds_premises_states good good' tenv x_m d
      (SimplifyUnaryBindsSpec.unary_kind reinterp_u) ->
    reinterp_cases_start St Rs Xs Vs dacc term x tenv x_m d s0 ->
    ok St s0 -> held St s0 dacc ->
    ok St s -> stays St s0 s -> held St s dacc -> held St s term ->
    held St s x ->
    wp
      (let* dacc0 := DA.add_variable dacc x T.any_naked_int64 in
       SPR.create term false dacc0)
      (fun r s' =>
         result_binds_states good good' (Rs s') (Xs s') x_m
           (SimplifyUnaryBindsSpec.unary_kind reinterp_u) tenv d r
         /\ SimplifyResultBindsSpec.does_not_reify r)
      any_exn n s.
  Proof.
    intros d (Hfresh & Hwf & Hfits & Hgv & Hgk) (Henv & Hterm & Hx) Hok0 Hd0
      Hok Hst Hd Ht Hxh.
    pose proof (Lb starts) as L.
    pose proof (any_naked_int64_held starts s Hok) as Hany.
    assert (Hacc : env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv)
      by exact
           (text_env_carried starts Rs Xs HL HHa HHe HVs dacc tenv s0 s Hok0
              Hd0 Hst Henv).
    assert
      (Hb :
         wp (DA.add_variable dacc x T.any_naked_int64)
           (fun dacc' s' =>
              exists tenv' : Typing_env.t,
                env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
                /\ in_scope_in_terms tenv' x_m
                /\ (forall s1 : ocaml_state,
                      stays St s' s1 ->
                      env_reads (Rs s1) (accumulator_typing_env (Xs s1) dacc')
                        tenv')
                /\ let_starts good good' tenv x_m
                     (FlambdaTypeGrammar.kind naked_int64_unknown) d tenv')
           any_exn n s).
    { apply
        (add_variable_starts_carried starts Rs Xs Dn tnm nmr Vs kind_of HL
           HHa HHe HVs HTs HNK HD HE good good' dacc x T.any_naked_int64 tenv
           x_m naked_int64_unknown d Hwf Hfresh Hfits).
      - exact (SimplifyUnaryBindsProofs.unknown_fits tenv _).
      - intros y Hin. unfold naked_int64_unknown in Hin.
        rewrite SimplifyUnaryBindsProofs.free_variables_unknown in Hin.
        destruct Hin.
      - exact
          (SimplifyUnaryKindsProofs.unknown_kind_correct tenv
             (FlambdaPrimitiveModel.Unary reinterp_u) [arg_m]).
      - exact Hgv.
      - exact (SimplifyUnaryBindsProofs.unknown_tags_hold good tenv x_m d _).
      - unfold naked_int64_unknown.
        rewrite FlambdaTypeCreatorsProofs.kind_unknown. exact Hgk.
      - exact Hok.
      - split; [exact Hacc | ].
        split; [exact (rb_any_naked_int64 _ _ HC s Hok) | ].
        split.
        + exact (later_ok_later _ s0 s (dcode_of Bound_var.t) _ x _ _ L Hst
                   (proj1 Hx)).
        + exact (later_ok_later _ s0 s (dcode_of Bound_var.t) _ x _ _ L Hst
                   (proj2 Hx)).
      - held_solve L. }
    eapply
      (wp_step _ _ _ _ _ _ _ _
         (keeps_da_add_variable starts dacc x T.any_naked_int64));
      [ assumption | held_solve L | exact Hb | ].
    intros dacc' s1 (tenv' & Hr' & _ & Hlater & Hls) Hok1 Hh1 Hg1 Hst1.
    eapply (wp_end _ _ _ _ _ _ _ (k_create starts term false dacc'));
      [ assumption | held_solve L
      | apply wp_and;
        [ eapply (rb_make_result _ _ HC term false dacc');
          [assumption | held_solve L]
        | eapply (rb_flag _ _ HC term false dacc');
          [assumption | held_solve L] ]
      | ].
    intros r s2 (Hr & Hflag) Hok2 Hh2 Hg2 Hst2. cbv beta in Hr, Hflag.
    assert (Hterm2 : term_reads_as (Rs s2) term d)
      by (apply Hterm; [assumption | stays_chain L | held_solve L]).
    unfold result_made_of in Hr. unfold result_flag_is in Hflag.
    unfold result_binds_states, SimplifyResultBindsSpec.does_not_reify.
    destruct r as [simplified | rw]; [ | destruct Hr].
    destruct Hr as (Hdacc & Hsn).
    destruct (SPR.simplified_named simplified) as [sn | ];
      [ | destruct Hsn].
    split; [ | exact Hflag].
    exists d, tenv'.
    split; [exact (Hterm2 _ Hsn) | ].
    split; [intros statics hp hp' rd rd' vars v _ Hrun; exact Hrun | ].
    rewrite Hdacc.
    split; [exact (Hlater s2 Hst2) | ].
    unfold naked_int64_unknown in Hls.
    rewrite FlambdaTypeCreatorsProofs.kind_unknown in Hls. exact Hls.
  Qed.

End The_binds.

(* Row 108. *)
Theorem reinterp_tagged_int64_binds_states : reinterp_tagged_int64_binds_states_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE HC
    good good' dacc term arg arg_ty x tenv x_m arg_m d Hm n s0 Hok0
    (Hstart & Hnest) Hheld.
  pose proof (Lb starts) as L.
  held_split L.
  the_text. unfold reinterp_need_meet_calls in Hnest.
  walk L (keeps_denv starts dacc) with Hnest as denv s1 Hdenv.
  walk L (keeps_typing_env starts denv) with Hdenv as te s2 Hte.
  walk L (k_machine_width starts denv) as mw s3.
  walk L (k_prover starts te arg_ty) with Hte as answer s4 Ha.
  subst answer. cbv beta iota.
  apply (need_meet_binds starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs
           HTs HNK HD HE HC good good' dacc term x tenv x_m arg_m s0 n s4 Hm
           Hstart);
    first [ assumption | stays_chain L | held_solve L ].
Qed.

(* Row 128. *)
Theorem reinterp_tagged_int64_cases_states : reinterp_tagged_int64_cases_states_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE HC
    HI good good' dacc term arg arg_ty x tenv x_m arg_m d Hprim Hm n s0 Hok0
    Hstart Hheld.
  pose proof (Lb starts) as L.
  held_split L.
  the_text.
  walk L (keeps_denv starts dacc) as denv s1.
  walk L (keeps_typing_env starts denv) as te s2.
  walk L (k_machine_width starts denv) as mw s3.
  walk L (k_prover starts te arg_ty) as answer s4.
  destruct answer as [src | | ]; cbv beta iota.
  - (* Known_result: the term kept. *)
    match goal with
    | H : held _ s4 (T.Known_result src) |- _ =>
        pose proof
          (known_set_held starts (dcode_of TOI.Set_.t) s4 src
             ltac:(assumption) H) as Hsrc
    end.
    walk L (k_fold starts mw src) as dst s5.
    walk L (k_these starts dst) as ty s6.
    walk L (keeps_da_add_variable starts dacc x ty) as dacc' s7.
    walk_end L (k_create starts term true dacc')
      with (rb_make_result _ _ HC term true dacc') as r s8 Hr.
    right; left. exact (made_computed term r dacc' Hprim Hr).
  - (* Need_meet: the [Let]. *)
    eapply wp_weaken;
      [ apply (need_meet_binds starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe
                 HVs HTs HNK HD HE HC good good' dacc term x tenv x_m arg_m
                 s0 n s4 Hm Hstart);
        first [ assumption | stays_chain L | held_solve L ]
      | intros r s' Hres; left; exact Hres
      | intros; exact I ].
  - (* Invalid. *)
    walk_end L (k_create_invalid starts dacc)
      with (im_make_invalid _ HI dacc) as r s5 Hr.
    right; right. exact Hr.
Qed.
