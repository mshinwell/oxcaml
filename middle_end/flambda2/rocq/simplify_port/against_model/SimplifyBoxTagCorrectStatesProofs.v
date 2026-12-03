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

(* CR mshinwell: the lines 398 to 400 at 9e0849ea41 (in
   [add_then_create_correct]) write out [DA.add_variable] and then
   [SPR.create] with the flag true, with the type abstracted, of
   Simplify_unary_primitive.v, lines 317 to 318 and 329 to 330
   (simplify_unary_primitive.ml, lines 205 to 206 and 215 to 216). That
   text is Simplify_unary_primitive.v of the Rocq text, which follows
   middle_end/flambda2/simplify/simplify_unary_primitive.ml (Git blob
   10de6d9b44969d0e3948ac61e2cbf5fb2ea666fd), a file under the compiler's
   licence. The words of its head that this file follows no file of the
   compiler, or writes out no function of it, are of the file as a whole,
   and not of these parts. It is written for these proofs, and is not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits owed? *)

(* A DRAFT, ON THE KIT OF CODES, WITH THE THEOREM OF THE BINDING
   (SimplifyBindingStatesSpec.v). THE PROOFS OF THE TWO STATEMENTS OF
   SimplifyBoxTagCorrectStatesSpec.v:
   - [simplify_box_number_correct_states] (row 168);
   - [simplify_tag_immediate_correct_states] (row 167).

   The numbers of rows are those of a list of statements about Simplify
   which this tree has not; a number with no name beside it names
   nothing in this tree. THE LANDED STATEMENTS of the numbers of this
   file that this file does not name: 167
   [simplify_tag_immediate_correct], 168 [simplify_box_number_correct]
   (SimplifyUnaryPrimitivesProofs.v).

   THE WAY: EACH BY A WALK OF THE TEXT OF THE FUNCTION, call by call,
   at one fuel, by the tactics of SimplifyStatesProofs.v, as the
   rows of [Reinterpret] are proved. THAT EACH CALL KEEPS THE STATES
   IS NO PREMISE: each is an entry of the kit's list of record
   (section 1; [keeps_da_add_variable] is of
   SimplifyBindingStatesProofs.v, used as it is).
   THE TWO LAST CALLS ARE ONE LEMMA ([add_then_create_correct]), from a
   state [s] after the state [s0] of the call of the text that holds
   a type [ty] that reads there as [ty_m], under a claim
   [add_variable_reads] from [ty_m] to [ty_res] and where every
   value of [d] has [ty_res]:
   - the typing environment of the text of the accumulator reads at
     [s] as [tenv] (the start: at every later state that holds the
     accumulator); the accumulator has no type for the variable at
     [s], because it has none at [s0] and [s] comes after it
     ([rl_variable_follows]);
   - [DA.add_variable] by the claim, with those and the reading of
     [ty]: the accumulator answered has for the variable, at the
     state after, a type that reads as [ty_res]. That type is held
     there ([rl_variable_type_held]);
   - [SPR.create] with the flag true, by its claim: a result made of
     the term and OF THAT VERY ACCUMULATOR. At the state after
     [SPR.create] the accumulator has the same type for the variable
     ([rl_variable_follows]) and the type reads as it read
     ([rl_type_follows]);
   - so the landed [result_correct] at the readings of that state
     ([made_correct]): the decision is that the term stays with the
     type [ty_res]. The term is a primitive by a premise, so the
     claim on [SPR.create] gives that the term of the result is that
     primitive with its debugging information.
   ROW 168. [Alloc_mode.For_allocations.as_type] of the mode: only
   that it keeps the states is used; the mode answered is held. The
   type of the argument reads, at the state after, as it read at
   the state of the call ([rl_type_follows]). BY THE KIND, nine cases:
   the maker of the kind, by its claim at that reading: the type
   made reads, at the state after, as the model's box of the kind
   with the contents [ty_m], at some mode. Then the lemma, with
   [bx_add_boxed] at that type. Every value of the model's
   [Box_number] has that type at every mode ([box_number_correct]: the
   model's [box_number_typed] and [box_number_satisfied], as in the
   landed proof).
   ROW 167. [T.tag_immediate] of the type of the argument, by its
   claim at the reading of the start: the type made reads as
   [tag_immediate ty_m]. BY THE MODEL'S [must_be_singleton] OF THAT
   TYPE, three cases:
   - it shows the one constant [c]: the lemma with
     [tg_add_one_constant]; every value of the model's
     [Tag_immediate] is that constant (the model's
     [tag_immediate_typed] and [must_be_singleton_satisfied]);
   - it shows none: the lemma with [tg_add_no_constant]; every value
     has [tag_immediate ty_m] ([tag_immediate_typed]);
   - IT HAS NO ANSWER: THE PREMISE OF THE STATEMENT SHUTS THE CASE OUT.
     Nothing is proved of it.

   WHAT THE PROOFS USE OF THE PREMISES. The three laws; of the claims
   of row 168, the maker of the kind of the case, [bx_add_boxed] and
   [bx_make_result]; of those of row 167, all four; that the term is
   a primitive; [argument_type]; the two parts of the start; that
   the state of the call has [ok] and holds the inputs; in row 167,
   that [must_be_singleton] has an answer. The laws of [stays] are a
   lemma of the kit at the states of record ([Lb]), not a premise.
   THIS DESCRIBES THE USES IN THIS PROOF; it does not show that a part
   is necessary.

   NOTHING HERE IS PROVED OF THE COMPILER: the laws and the claims are
   premises, and each is assumed. NO ADDITIONAL ASSUMPTION IS MADE IN
   THIS FILE BEYOND THE STATED PREMISES AND THE IMPORTED FRAMEWORK.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out
   no function of it. *)

(* THE FIRST PART OF THIS FILE, FROM HERE TO THE LINE OF EQUALS SIGNS
   AFTER THE PROOF OF [groups_give_tag_correct_claims], WAS WRITTEN AS A
   FILE OF ITS OWN: it has its head comment, the files that it requires,
   and its text. Where its head comment says "this file", it speaks of
   this part. *)

(* A DRAFT, ON THE KIT OF CODES, WITH THE THEOREM OF THE BINDING
   (SimplifyBindingStatesSpec.v). FIVE BRIDGES OF THE STATEMENTS OF
   SimplifyBoxTagCorrectStatesSpec.v (the right decision of
   [Box_number] and of [Tag_immediate]; rows 168 and 167). THE TWO
   STATEMENTS ARE NOT PROVED IN THIS FILE (they are proved in
   SimplifyBoxTagCorrectStatesProofs.v, which uses none of the five),
   and none of the five says what a function returns.
   1. [box_tag_terms]: the two model's terms are the landed ones, by
      computation.
   2. [tag_immediate_singleton]: the model's [must_be_singleton] of
      [tag_immediate ty_m], by that of [ty_m], by computation: WHICH
      TYPES OF THE ARGUMENT THE NARROWING PREMISE OF ROW 167 SHUTS OUT.
   3. [make_variable_gives_add_reads]: THE TEXT OF THE GENERAL
      CLAIM ON [DA.add_variable], written out as a premise, gives the
      form [add_variable_reads] at every model's type that is no
      alias and shows no one constant. One way.
   4. [groups_give_box_correct_claims]: the eleven claims of row 168
      are given by two groups in the form of the states: the
      nine makers each by one field; [bx_add_boxed] by 3, the two
      conditions on the model's type by computation; [bx_make_result]
      by one field. One way.
   5. [groups_give_tag_correct_claims]: the four claims of row 167, by
      the same two groups: [tg_tag_immediate] by one field;
      [tg_add_no_constant] by 3 (the type is no alias by
      computation; that it shows no constant is the premise of the
      claim); [tg_add_one_constant] by the field of the one
      constant; [tg_make_result] by one field. One way.
   The three laws of the readings are those of the rows of [Reinterpret]
   ([reinterp_correct_laws], SimplifyReinterpTaggedInt64StatesSpec.v);
   their bridge from the kit's [readings_follow] is
   [readings_follow_give_reinterp_correct_laws], in the first part of
   SimplifyReinterpTaggedInt64StatesProofs.v. NO ADDITIONAL ASSUMPTION
   IS MADE IN THIS FILE BEYOND THE STATED PREMISES AND THE IMPORTED
   FRAMEWORK.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Import SimplifyBoxTagCorrectStatesSpec.
Import ListNotations.

Theorem box_tag_terms : box_tag_terms_statement.
Proof. split; intros; reflexivity. Qed.

Theorem tag_immediate_singleton : tag_immediate_singleton_statement.
Proof. intro ty_m. reflexivity. Qed.

Theorem make_variable_gives_add_reads : make_variable_gives_add_reads_statement.
Proof.
  intros St Rs Xs HMV ty_m Halias Hsingle dacc x ty tenv n s Hok Hheld.
  eapply wp_weaken;
    [ exact (HMV dacc x ty tenv ty_m n s Hok Hheld)
    | | intros e s' He; exact He ].
  intros dacc' s' H Henv Hnb Hfresh Hty. cbv beta in H.
  exact (H Henv Hnb Hfresh Hty Halias Hsingle).
Qed.

Theorem groups_give_box_correct_claims : groups_give_box_correct_claims_statement.
Proof.
  intros St Rs Xs HU HM. constructor.
  - exact (box_float32_ok _ _ HU).
  - exact (box_float_ok _ _ HU).
  - exact (box_int32_ok _ _ HU).
  - exact (box_int64_ok _ _ HU).
  - exact (box_nativeint_ok _ _ HU).
  - exact (box_vec128_ok _ _ HU).
  - exact (box_vec256_ok _ _ HU).
  - exact (box_vec512_ok _ _ HU).
  - exact (box_mask_ok _ _ HU).
  - intros k ty_m mode_m.
    exact
      (make_variable_gives_add_reads St Rs Xs (make_variable_ok _ _ _ HM)
         (FlambdaTypeGrammar.box_number k ty_m mode_m) eq_refl eq_refl).
  - exact (make_result_ok _ _ _ HM).
Qed.

Theorem groups_give_tag_correct_claims : groups_give_tag_correct_claims_statement.
Proof.
  intros St Rs Xs HU HM. constructor.
  - exact (tag_immediate_ok _ _ HU).
  - intros ty_m Hsingle.
    exact
      (make_variable_gives_add_reads St Rs Xs (make_variable_ok _ _ _ HM)
         (FlambdaTypeGrammar.tag_immediate ty_m) eq_refl Hsingle).
  - intros ty_m c Hsingle dacc x ty tenv n s Hok Hheld.
    eapply wp_weaken;
      [ exact
          (make_variable_of_one_constant_ok _ _ _ HM dacc x ty tenv
             (FlambdaTypeGrammar.tag_immediate ty_m) c n s Hok Hheld)
      | | intros e s' He; exact He ].
    intros dacc' s' H Henv Hnb Hfresh Hty. cbv beta in H.
    exact (H Henv Hnb Hfresh Hty eq_refl Hsingle).
  - exact (make_result_ok _ _ _ HM).
Qed.

(* ====================================================================== *)
(* THE PART FROM HERE TO THE END IS THIS FILE AS IT WAS BEFORE THE PART
   ABOVE WAS PUT IN IT. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Alloc_mode.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyBoxingSpec FlambdaSimplifyBoxingProofs
  FlambdaSimplifyPassSpec.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStateLawsSpec
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyValueTextsStatesProofs SimplifyNameKindStatesProofs
  SimplifyDefinitionsStatesProofs SimplifyEquationClaimsPortProofs
  SimplifyBindingStatesProofs SimplifyBoxTagCorrectStatesSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryPrimitivesProofs
  SimplifyOutcomeSpec SimplifyReadingsSpec.
Import ListNotations.

Module AMA := SimplifyPort.decl.Alloc_mode.For_allocations.
Module AMT := SimplifyPort.decl.Alloc_mode.For_types.

(* ======================================================================== *)
(* 1. The calls of the walk are in the list of record                       *)
(* ======================================================================== *)

Section The_calls.

  Context (starts : run_start -> Prop).

  #[local] Abbreviation St := (record_states starts).

  Lemma k_as_type (m : AMA.t) : call_keeps St m (AMA.as_type m).
  Proof.
    keeps_by (mk_call _ _ (fun p => AMA.as_type p)) m
      using (in_list calls_Alloc_mode).
  Qed.

  Lemma k_box_float32 (ty : T.t) (mode : AMT.t) :
    call_keeps St (ty, mode) (T.box_float32 ty mode).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.box_float32 (F p) (S p))) (ty, mode)
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_box_float (ty : T.t) (mode : AMT.t) :
    call_keeps St (ty, mode) (T.box_float ty mode).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.box_float (F p) (S p))) (ty, mode)
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_box_int32 (ty : T.t) (mode : AMT.t) :
    call_keeps St (ty, mode) (T.box_int32 ty mode).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.box_int32 (F p) (S p))) (ty, mode)
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_box_int64 (ty : T.t) (mode : AMT.t) :
    call_keeps St (ty, mode) (T.box_int64 ty mode).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.box_int64 (F p) (S p))) (ty, mode)
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_box_nativeint (ty : T.t) (mode : AMT.t) :
    call_keeps St (ty, mode) (T.box_nativeint ty mode).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.box_nativeint (F p) (S p))) (ty, mode)
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_box_vec128 (ty : T.t) (mode : AMT.t) :
    call_keeps St (ty, mode) (T.box_vec128 ty mode).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.box_vec128 (F p) (S p))) (ty, mode)
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_box_vec256 (ty : T.t) (mode : AMT.t) :
    call_keeps St (ty, mode) (T.box_vec256 ty mode).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.box_vec256 (F p) (S p))) (ty, mode)
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_box_vec512 (ty : T.t) (mode : AMT.t) :
    call_keeps St (ty, mode) (T.box_vec512 ty mode).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.box_vec512 (F p) (S p))) (ty, mode)
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_box_mask (ty : T.t) (mode : AMT.t) :
    call_keeps St (ty, mode) (T.box_mask ty mode).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.box_mask (F p) (S p))) (ty, mode)
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_tag_immediate (ty : T.t) : call_keeps St ty (T.tag_immediate ty).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.tag_immediate p)) ty
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_create (term : Named.t) (b : bool) (dacc : DA.t) :
    call_keeps St (term, b, dacc) (SPR.create term b dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => SPR.create (F (F p)) (S (F p)) (S p)))
      (term, b, dacc) using (in_list calls_Simplify_primitive_result).
  Qed.

End The_calls.

(* ======================================================================== *)
(* 2. What a result says                                                    *)
(* ======================================================================== *)

(* A RESULT MADE OF THE TERM, whose accumulator has for [x] a type that
   reads as a type that every value of [d] has: the landed right
   decision. *)
Lemma made_correct (R : readings) (term : Named.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (d : named) (ty_res : flambda_type) (r : SPR.t)
    (dacc' : DA.t) (ty : T.t) :
  term_is_prim term ->
  result_made_of r term dacc' ->
  type_of_variable R dacc' x = Some ty ->
  type_reads R ty ty_res ->
  outcome_correct tenv d (Stays_with_type ty_res) ->
  SimplifyUnaryPrimitivesSpec.result_correct R term x tenv d r.
Proof.
  intros (prim & dbg & ->) Hr Hv Hty Hright.
  destruct r as [simplified | f]; [ | contradiction].
  destruct Hr as [Hdacc Hnamed].
  destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
    [ | contradiction].
  cbn [is_the_term] in Hnamed.
  exists (SimplifyOutcomeSpec.Decides (Stays_with_type ty_res)).
  split; [ | exact Hright].
  unfold SimplifyReadingsSpec.result_reads. rewrite Hsn. cbv beta iota.
  rewrite Hnamed, Hdacc.
  exists ty, ty_res.
  split; [exact Hv | split; [exact Hty | left; split; reflexivity]].
Qed.

(* ======================================================================== *)
(* 3. The two last calls                                                    *)
(* ======================================================================== *)

Section The_correct.

  Context (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings).

  #[local] Abbreviation St := (record_states starts).

  Context (HL : reinterp_correct_laws St Rs)
    (HR :
       forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
         if_returns_ok St (term, try_reify, dacc)
           (SPR.create term try_reify dacc)
           (fun _ r _ => result_made_of r term dacc)).

  (* [DA.add_variable] of a type that reads as [ty_m], then [SPR.create]
     with the flag true, from a state [s] after the state [s0] of the
     call of the text. *)
  Lemma add_then_create_correct (dacc : DA.t) (term : Named.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (d : named) (ty : T.t)
      (ty_m ty_res : flambda_type) (s0 : ocaml_state) (n : nat)
      (s : ocaml_state) :
    term_is_prim term ->
    split_start St Rs Xs dacc x tenv s0 ->
    held St s0 dacc -> held St s0 x ->
    ok St s -> stays St s0 s -> held St s dacc -> held St s term ->
    held St s x -> held St s ty ->
    type_reads (Rs s) ty ty_m ->
    add_variable_reads St Rs Xs ty_m ty_res ->
    outcome_correct tenv d (Stays_with_type ty_res) ->
    wp
      (let* dacc0 := DA.add_variable dacc x ty in
       SPR.create term true dacc0)
      (fun r s' =>
         SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r)
      any_exn n s.
  Proof.
    intros Hprim (Henv & Hbot & Hnone) Hd0 Hx0 Hok Hst Hd Ht Hx Hty Hreads
      Hadd Hright.
    pose proof (Lb starts) as L.
    assert (Hacc : env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv)
      by (apply Henv; assumption).
    assert (Hnone' : type_of_variable (Rs s) dacc x = None).
    { rewrite (rl_variable_follows _ _ HL s0 s dacc x Hst
                 ltac:(held_solve L)).
      exact Hnone. }
    walk L (keeps_da_add_variable starts dacc x ty)
      with (Hadd dacc x ty tenv) as dacc' s1 Ha.
    destruct (Ha Hacc Hbot Hnone' Hreads) as (ty' & Hv & Hty').
    assert (Hty1 : held St s1 ty').
    { apply (rl_variable_type_held _ _ HL s1 dacc' x ty');
        [assumption | held_solve L | exact Hv]. }
    walk_end L (k_create starts term true dacc')
      with (HR term true dacc') as r s2 Hr.
    apply (made_correct (Rs s2) term x tenv d ty_res r dacc' ty' Hprim Hr).
    - rewrite (rl_variable_follows _ _ HL s1 s2 dacc' x
                 ltac:(stays_chain L) ltac:(held_solve L)).
      exact Hv.
    - unfold type_reads in Hty' |- *.
      rewrite (rl_type_follows _ _ HL s1 s2 ty' ltac:(stays_chain L) Hty1).
      exact Hty'.
    - exact Hright.
  Qed.

End The_correct.

(* ======================================================================== *)
(* 4. [Box_number] (row 168)                                                *)
(* ======================================================================== *)

(* Every value of the model's [Box_number] on an argument of the type
   [ty_m] has the type of the boxed numbers of that kind with those
   contents, at any mode. *)
Lemma box_number_correct (tenv : Typing_env.t)
    (k : FlambdaKindModel.boxable_number) (arg_m : simple)
    (ty_m : flambda_type) (mode_m : FlambdaTypeGrammar.Alloc_mode.t) :
  argument_type tenv arg_m ty_m ->
  outcome_correct tenv
    (Prim (FlambdaPrimitiveModel.Unary (FlambdaPrimitiveModel.Box_number k))
       [arg_m])
    (Stays_with_type (FlambdaTypeGrammar.box_number k ty_m mode_m)).
Proof.
  intros Hargty.
  apply SimplifyUnaryPrimitivesProofs.stays_correct_of_eval; [reflexivity | ].
  intros statics vars v Hsat Hev.
  pose proof (box_number_typed tenv statics vars _ arg_m ty_m v Hsat Hargty
                Hev) as Hheap.
  apply box_number_satisfied in Hheap. apply box_number_satisfied.
  exact Hheap.
Qed.

Theorem simplify_box_number_correct_states : simplify_box_number_correct_states_statement.
Proof.
  intros starts Rs Xs HL HC kind alloc_mode dacc term arg arg_ty x tenv arg_m
    ty_m d Hprim Hargty n s0 Hok0 (Hstart & Hty0) Hheld.
  pose proof (Lb starts) as L.
  held_split L.
  unfold box_number_simplify, U.simplify_box_number.
  walk L (k_as_type starts alloc_mode) as mode s1.
  assert (Hty1 : type_reads (Rs s1) arg_ty ty_m).
  { unfold type_reads in Hty0 |- *.
    rewrite (rl_type_follows _ _ HL s0 s1 arg_ty ltac:(stays_chain L)
               ltac:(assumption)).
    exact Hty0. }
  destruct kind; cbv beta iota;
    [ walk L (k_box_float32 starts arg_ty mode)
        with (bx_box_float32 _ _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_float starts arg_ty mode)
        with (bx_box_float _ _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_int32 starts arg_ty mode)
        with (bx_box_int32 _ _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_int64 starts arg_ty mode)
        with (bx_box_int64 _ _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_nativeint starts arg_ty mode)
        with (bx_box_nativeint _ _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_vec128 starts arg_ty mode)
        with (bx_box_vec128 _ _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_vec256 starts arg_ty mode)
        with (bx_box_vec256 _ _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_vec512 starts arg_ty mode)
        with (bx_box_vec512 _ _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_mask starts arg_ty mode)
        with (bx_box_mask _ _ _ HC arg_ty ty_m mode) as ty s2 Hbox ];
    destruct (Hbox Hty1) as (mode_m & Hty2);
    match type of Hty2 with
    | type_reads _ _ ?boxed =>
        apply (add_then_create_correct starts Rs Xs HL
                 (bx_make_result _ _ _ HC) dacc term x tenv d ty boxed boxed
                 s0 n s2 Hprim Hstart)
    end;
    first
      [ exact Hty2
      | exact (bx_add_boxed _ _ _ HC _ ty_m mode_m)
      | exact (box_number_correct tenv _ arg_m ty_m mode_m Hargty)
      | assumption | stays_chain L | held_solve L ].
Qed.

(* ======================================================================== *)
(* 5. [Tag_immediate] (row 167)                                             *)
(* ======================================================================== *)

Theorem simplify_tag_immediate_correct_states : simplify_tag_immediate_correct_states_statement.
Proof.
  intros starts Rs Xs HL HC dacc term arg arg_ty x tenv arg_m ty_m d Hprim
    Hargty Hanswer n s0 Hok0 (Hstart & Hty0) Hheld.
  pose proof (Lb starts) as L.
  held_split L.
  unfold tag_immediate_simplify, U.simplify_tag_immediate.
  walk L (k_tag_immediate starts arg_ty)
    with (tg_tag_immediate _ _ _ HC arg_ty ty_m) as ty s1 Htag.
  specialize (Htag Hty0).
  (* Every value of [Tag_immediate] has the type of the tagged
     immediates. *)
  assert
    (Htyped :
       forall (statics : static_env) (vars : env) (v : value),
         env_satisfies tenv statics vars ->
         eval_named statics vars d = Some v ->
         type_satisfied statics vars v
           (FlambdaTypeGrammar.tag_immediate ty_m)).
  { intros statics vars v Hsat Hev.
    exact (tag_immediate_typed tenv statics vars arg_m ty_m v Hsat Hargty
             Hev). }
  destruct
    (FlambdaTypeGrammar.must_be_singleton
       (FlambdaTypeGrammar.tag_immediate ty_m))
    as [[c | ] | ] eqn:Hsingle.
  - (* The type shows one constant: the variable is its alias. *)
    apply (add_then_create_correct starts Rs Xs HL (tg_make_result _ _ _ HC)
             dacc term x tenv d ty (FlambdaTypeGrammar.tag_immediate ty_m)
             (FlambdaTypeGrammar.this_const c) s0 n s1 Hprim Hstart);
      first
        [ exact Htag
        | exact (tg_add_one_constant _ _ _ HC ty_m c Hsingle)
        | assumption | stays_chain L | held_solve L | idtac ].
    apply SimplifyUnaryPrimitivesProofs.stays_correct_of_eval;
      [reflexivity | ].
    intros statics vars v Hsat Hev. apply this_const_satisfied.
    exact (must_be_singleton_satisfied statics vars v _ c Hsingle
             (Htyped statics vars v Hsat Hev)).
  - (* It shows none. *)
    apply (add_then_create_correct starts Rs Xs HL (tg_make_result _ _ _ HC)
             dacc term x tenv d ty (FlambdaTypeGrammar.tag_immediate ty_m)
             (FlambdaTypeGrammar.tag_immediate ty_m) s0 n s1 Hprim Hstart);
      first
        [ exact Htag
        | exact (tg_add_no_constant _ _ _ HC ty_m Hsingle)
        | assumption | stays_chain L | held_solve L | idtac ].
    apply SimplifyUnaryPrimitivesProofs.stays_correct_of_eval;
      [reflexivity | exact Htyped].
  - (* [must_be_singleton] has no answer: shut out by the premise. *)
    exact (False_ind _ (Hanswer eq_refl)).
Qed.
