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

(* CR mshinwell: the lines 379 to 381 at 9e0849ea41 (in
   [add_then_create_binds]) write out [DA.add_variable] and then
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
   SimplifyBoxTagBindsStatesSpec.v:
   - [simplify_tag_immediate_binds_states] (row 109);
   - [simplify_box_number_binds_states] (row 110).

   The numbers of rows are those of a list of statements about Simplify
   which this tree has not; a number with no name beside it names
   nothing in this tree. THE LANDED STATEMENTS of the numbers of this
   file that this file does not name: 108 [reinterp_tagged_int64_binds],
   109 [simplify_tag_immediate_binds], 110 [simplify_box_number_binds],
   128 [reinterp_tagged_int64_cases] (SimplifyUnaryBindsProofs.v); 167
   [simplify_tag_immediate_correct], 168 [simplify_box_number_correct]
   (SimplifyUnaryPrimitivesProofs.v).

   THE WAY: EACH BY A WALK OF THE TEXT OF THE FUNCTION, call by call,
   at one fuel, by the tactics of SimplifyStatesProofs.v, as rows 108
   and 128 are proved. THAT EACH CALL KEEPS THE STATES IS NO PREMISE:
   each is an entry of the kit's list of record (the lemmas [k_...]
   of SimplifyBoxTagCorrectStatesProofs.v, and [keeps_da_add_variable]
   of SimplifyBindingStatesProofs.v). THE TWO LAST CALLS ARE ONE LEMMA
   ([add_then_create_binds]), from a state [s] after the state [s0] of
   the call of the text that holds a type [ty] that reads there as
   [ty_m], where [ty_m] has the four properties of the model that the
   theorem of the binding asks:
   - the typing environment of the text of the accumulator reads at
     [s] as [tenv]: it reads so at [s0] (the start) and the reading
     is carried ([text_env_carried], SimplifyBindingStatesProofs.v);
   - [DA.add_variable] BY THE THEOREM OF THE BINDING
     ([add_variable_starts_carried]) at [ty] and [ty_m]: the
     accumulator answered reads, at the state after and at every
     state that comes after it, as an environment [tenv'] with
     [let_starts];
   - [SPR.create] with the flag true, by its claim: a result made of
     the term and OF THAT VERY ACCUMULATOR;
   - so [result_binds_states] at the readings of the state after
     [SPR.create]: the term of the result reads as [d] (the start,
     at that state, with what the claim gives of the term: the term
     of the result is the term given where that is a simple or a
     primitive); [d] runs as [d]; the accumulator of the result
     reads as [tenv'], with [let_starts].
   THE FOUR PROPERTIES OF THE MODEL ([tag_immediate_binds_facts],
   [box_number_binds_facts]): the type made fits the environment;
   its free variables are in scope in terms; every value of the
   primitive on the argument has it; no name of it is under a
   [Get_tag] relation. Each by the lemmas that the landed proofs
   name, from [argument_typed], the premise on the kind of [ty_m]
   and that the environment fits.
   ROW 109. [T.tag_immediate] of the type of the argument, by its
   claim at the reading of the start: the type made reads as
   [tag_immediate ty_m]. Then the lemma. THERE IS NO CASE ON THE
   MODEL'S [must_be_singleton], which row 167 has: the theorem of
   the binding asks nothing of it.
   ROW 110. [Alloc_mode.For_allocations.as_type] of the mode: only
   that it keeps the states is used. The type of the argument
   reads, at the state after, as it read at the state of the call
   (the law [te_type_follows]). BY THE KIND, nine cases: the maker of
   the kind, by its claim at that reading: the type made reads as
   the model's box of the kind with the contents [ty_m], at some
   mode. Then the lemma.

   WHAT THE PROOFS USE OF THE PREMISES. The eight premises of the
   binding, each given to the two theorems of the binding as it is
   (the law of the reading of a type is also used in row 110, across
   [as_type]); of the claims of row 109, both; of those of row 110,
   the maker of the kind of the case and [bb_make_result];
   [argument_typed]; the premise on the kind; the five conditions
   of [binds_premises_states]; the two parts of the start; that the
   state of the call has [ok] and holds the inputs. The laws of
   [stays] are a lemma at the states of record ([Lb],
   SimplifyBindingStatesProofs.v), not a premise. THIS DESCRIBES THE
   USES IN THIS PROOF; it does not show that a part is necessary.

   NOTHING HERE IS PROVED OF THE COMPILER: the laws and the claims are
   premises, and each is assumed. NO ADDITIONAL ASSUMPTION IS MADE IN
   THIS FILE BEYOND THE STATED PREMISES AND THE IMPORTED FRAMEWORK.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out
   no function of it. *)

(* THE FIRST PART OF THIS FILE, FROM HERE TO THE LINE OF EQUALS SIGNS
   AFTER THE PROOF OF [correct_claims_give_binds_claims], WAS WRITTEN AS
   A FILE OF ITS OWN: it has its head comment, the files that it
   requires, and its text. Where its head comment says "this file", it
   speaks of this part. *)

(* A DRAFT, ON THE KIT OF CODES, WITH THE THEOREM OF THE BINDING
   (SimplifyBindingStatesSpec.v). FIVE BRIDGES OF THE STATEMENTS OF
   SimplifyBoxTagBindsStatesSpec.v ([Tag_immediate] and [Box_number]
   for the [Let]; rows 109 and 110). THE TWO STATEMENTS ARE NOT PROVED
   IN THIS FILE (they are proved in SimplifyBoxTagBindsStatesProofs.v,
   which uses none of the five), and none of the five says what a
   function returns.
   1. [box_tag_binds_terms]: the two model's terms of the statements
      (the landed [unary_term]) are the terms of rows 167 and 168,
      by computation.
   2. [box_tag_binds_kinds]: the kind of the two [Let]s (the landed
      [unary_kind]) is the kind of the values, by computation.
   3. [groups_give_tag_binds_claims]: the two claims of row 109 are
      given by two groups in the form of the states, each by
      one field. One way.
   4. [groups_give_box_binds_claims]: the ten claims of row 110, by
      the same two groups, each by one field. One way.
   5. [correct_claims_give_binds_claims]: the claims of rows 167 and
      168 give those of rows 109 and 110, each by one field: the
      claims on the makers and on [SPR.create] are the same texts.
      One way: rows 167 and 168 take claims on [DA.add_variable]
      more.
   The eight premises of the binding are those of
   SimplifyBindingStatesSpec.v; what gives them is not stated again
   here. NO ADDITIONAL ASSUMPTION IS MADE IN THIS FILE BEYOND THE STATED
   PREMISES AND THE IMPORTED FRAMEWORK.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Import SimplifyBoxTagBindsStatesSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec.
Import ListNotations.

Theorem box_tag_binds_terms : box_tag_binds_terms_statement.
Proof. split; intros; reflexivity. Qed.

Theorem box_tag_binds_kinds : box_tag_binds_kinds_statement.
Proof. split; [reflexivity | intros k; destruct k; reflexivity]. Qed.

Theorem groups_give_tag_binds_claims : groups_give_tag_binds_claims_statement.
Proof.
  intros St Rs Xs HU HM. constructor.
  - exact (tag_immediate_ok _ _ HU).
  - exact (make_result_ok _ _ _ HM).
Qed.

Theorem groups_give_box_binds_claims : groups_give_box_binds_claims_statement.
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
  - exact (make_result_ok _ _ _ HM).
Qed.

Theorem correct_claims_give_binds_claims : correct_claims_give_binds_claims_statement.
Proof.
  intros St Rs Xs. split; intro HC; constructor.
  - exact (tg_tag_immediate _ _ _ HC).
  - exact (tg_make_result _ _ _ HC).
  - exact (bx_box_float32 _ _ _ HC).
  - exact (bx_box_float _ _ _ HC).
  - exact (bx_box_int32 _ _ _ HC).
  - exact (bx_box_int64 _ _ _ HC).
  - exact (bx_box_nativeint _ _ _ HC).
  - exact (bx_box_vec128 _ _ _ HC).
  - exact (bx_box_vec256 _ _ _ HC).
  - exact (bx_box_vec512 _ _ _ HC).
  - exact (bx_box_mask _ _ _ HC).
  - exact (bx_make_result _ _ _ HC).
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
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaMeetHeadsProofs
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyBoxingSpec FlambdaSimplifyBoxingProofs
  FlambdaSimplifyPassSpec.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStateLawsSpec
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyValueTextsStatesProofs SimplifyNameKindStatesProofs
  SimplifyDefinitionsStatesProofs SimplifyEquationClaimsPortProofs
  SimplifyBindingStatesProofs SimplifyBoxTagCorrectStatesProofs
  SimplifyBoxTagBindsStatesSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  FlambdaModelArgumentFitsProofs.
From SimplifyPortAgainstModel Require SimplifyUnaryPrimitivesProofs
  SimplifyUnaryBindsProofs SimplifyUnaryBindsSpec SimplifyUnaryKindsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The model's side: what the theorem of the binding asks of the type    *)
(* ======================================================================== *)

(* THE FOUR PREMISES OF THE MODEL THAT THE THEOREM OF THE BINDING ASKS OF THE
   TYPE GIVEN TO THE VARIABLE, at the type of the tagged immediates
   whose number has the type of the argument: it fits; its free
   variables are in scope in terms; every value of the primitive has
   it; no name of it is under a [Get_tag] relation. By the lemmas
   that the landed proof names (SimplifyUnaryBindsProofs.v 748 to
   762). *)
Lemma tag_immediate_binds_facts (tenv : Typing_env.t) (arg_m : simple)
    (ty_m : flambda_type) :
  typing_env_fits tenv ->
  argument_typed tenv arg_m ty_m ->
  FlambdaTypeGrammar.kind ty_m
  = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate ->
  type_fits tenv (FlambdaTypeGrammar.tag_immediate ty_m)
  /\ (forall y : variable,
        In y (free_variables (FlambdaTypeGrammar.tag_immediate ty_m)) ->
        in_scope_in_terms tenv y)
  /\ runs_typed tenv
       (SimplifyUnaryKindsSpec.unary_term
          FlambdaPrimitiveModel.Tag_immediate arg_m)
       (FlambdaTypeGrammar.tag_immediate ty_m)
  /\ tag_names (FlambdaTypeGrammar.tag_immediate ty_m) = [].
Proof.
  intros Hfits Hargty Hkind.
  split.
  { exact (proj2 (tag_immediate_fits tenv ty_m)
             (conj Hkind
                (proj1 (proj2 (argument_typed_fits tenv arg_m ty_m Hfits
                                 Hargty))))). }
  split.
  { intros y Hy.
    exact (SimplifyUnaryBindsProofs.argument_typed_scope tenv arg_m ty_m y
             Hargty (tag_immediate_free_variables ty_m y Hy)). }
  split.
  { exact
      (SimplifyUnaryBindsProofs.runs_typed_canonical tenv
         FlambdaPrimitiveModel.Tag_immediate arg_m ty_m _ Hargty
         (fun a Hta =>
            SimplifyUnaryPrimitivesProofs.stays_correct_of_eval tenv
              FlambdaPrimitiveModel.Tag_immediate a _ eq_refl
              (fun statics vars v Hsat Hev =>
                 tag_immediate_typed tenv statics vars a ty_m v Hsat Hta
                   Hev))). }
  exact (eq_trans (SimplifyUnaryBindsProofs.tag_names_tag_immediate ty_m)
           (SimplifyUnaryBindsProofs.argument_typed_tags tenv arg_m ty_m
              Hargty)).
Qed.

(* The same at the type of the boxed numbers of a kind whose contents
   have the type of the argument, at any mode (the landed proof,
   SimplifyUnaryBindsProofs.v 804 to 820). *)
Lemma box_number_binds_facts (tenv : Typing_env.t)
    (k : FlambdaKindModel.boxable_number) (arg_m : simple)
    (ty_m : flambda_type) (mode_m : FlambdaTypeGrammar.Alloc_mode.t) :
  typing_env_fits tenv ->
  argument_typed tenv arg_m ty_m ->
  FlambdaTypeGrammar.kind ty_m = unboxed_kind k ->
  type_fits tenv (FlambdaTypeGrammar.box_number k ty_m mode_m)
  /\ (forall y : variable,
        In y (free_variables (FlambdaTypeGrammar.box_number k ty_m mode_m)) ->
        in_scope_in_terms tenv y)
  /\ runs_typed tenv
       (SimplifyUnaryKindsSpec.unary_term
          (FlambdaPrimitiveModel.Box_number k) arg_m)
       (FlambdaTypeGrammar.box_number k ty_m mode_m)
  /\ tag_names (FlambdaTypeGrammar.box_number k ty_m mode_m) = [].
Proof.
  intros Hfits Hargty Hkind.
  split.
  { exact (SimplifyUnaryBindsProofs.box_number_fits tenv k ty_m mode_m Hkind
             (proj1 (proj2 (argument_typed_fits tenv arg_m ty_m Hfits
                              Hargty)))). }
  split.
  { intros y Hy.
    exact (SimplifyUnaryBindsProofs.argument_typed_scope tenv arg_m ty_m y
             Hargty (box_number_free_variables k ty_m mode_m y Hy)). }
  split.
  { exact
      (SimplifyUnaryBindsProofs.runs_typed_canonical tenv
         (FlambdaPrimitiveModel.Box_number k) arg_m ty_m _ Hargty
         (fun a Hta =>
            SimplifyUnaryPrimitivesProofs.stays_correct_of_eval tenv
              (FlambdaPrimitiveModel.Box_number k) a _ eq_refl
              (fun statics vars v Hsat Hev =>
                 proj2 (box_number_satisfied statics vars v k ty_m mode_m)
                   (proj1 (box_number_satisfied statics vars v k ty_m
                             FlambdaTypeGrammar.Alloc_mode.Heap)
                      (box_number_typed tenv statics vars k a ty_m v Hsat
                         Hta Hev))))). }
  exact (eq_trans (SimplifyUnaryBindsProofs.tag_names_box_number k ty_m
                     mode_m)
           (SimplifyUnaryBindsProofs.argument_typed_tags tenv arg_m ty_m
              Hargty)).
Qed.

(* The kind of a type of boxed numbers is the kind of the values. *)
Lemma kind_box_number (k : FlambdaKindModel.boxable_number)
    (ty_m : flambda_type) (mode_m : FlambdaTypeGrammar.Alloc_mode.t) :
  FlambdaTypeGrammar.kind (FlambdaTypeGrammar.box_number k ty_m mode_m)
  = SimplifyUnaryBindsSpec.unary_kind (FlambdaPrimitiveModel.Box_number k).
Proof. destruct k; reflexivity. Qed.

(* ======================================================================== *)
(* 2. The two last calls                                                    *)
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
    (HR :
       forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
         if_returns_ok St (term, try_reify, dacc)
           (SPR.create term try_reify dacc)
           (fun _ r _ => result_made_of r term dacc)).

  (* [DA.add_variable] of a type that reads as [ty_m], by the theorem of
     the binding at the state of the add, then [SPR.create] with the
     flag true by its claim, from a state [s] after the state [s0] of
     the call of the text. *)
  Lemma add_then_create_binds
      (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
      (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (x_m : variable) (d : named) (ty : T.t) (ty_m : flambda_type)
      (kind_m : flambda_kind) (s0 : ocaml_state) (n : nat) (s : ocaml_state) :
    FlambdaTypeGrammar.kind ty_m = kind_m ->
    binds_premises_states good good' tenv x_m d kind_m ->
    reinterp_cases_start St Rs Xs Vs dacc term x tenv x_m d s0 ->
    type_fits tenv ty_m
    /\ (forall y : variable,
          In y (free_variables ty_m) -> in_scope_in_terms tenv y)
    /\ runs_typed tenv d ty_m
    /\ tag_names ty_m = [] ->
    ok St s0 -> held St s0 dacc ->
    ok St s -> stays St s0 s -> held St s dacc -> held St s term ->
    held St s x -> held St s ty ->
    type_reads (Rs s) ty ty_m ->
    wp
      (let* dacc0 := DA.add_variable dacc x ty in
       SPR.create term true dacc0)
      (fun r s' =>
         result_binds_states good good' (Rs s') (Xs s') x_m kind_m tenv d r)
      any_exn n s.
  Proof.
    intros Hkind (Hfresh & Hwf & Hfits & Hgv & Hgk) (Henv & Hterm & Hx)
      (Hfit & Hfree & Hruns & Htags) Hok0 Hd0 Hok Hst Hd Ht Hxh Hty Hreads.
    subst kind_m.
    pose proof (Lb starts) as L.
    assert (Hacc : env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv)
      by exact
           (text_env_carried starts Rs Xs HL HHa HHe HVs dacc tenv s0 s Hok0
              Hd0 Hst Henv).
    assert
      (Hb :
         wp (DA.add_variable dacc x ty)
           (fun dacc' s' =>
              exists tenv' : Typing_env.t,
                env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
                /\ in_scope_in_terms tenv' x_m
                /\ (forall s1 : ocaml_state,
                      stays St s' s1 ->
                      env_reads (Rs s1) (accumulator_typing_env (Xs s1) dacc')
                        tenv')
                /\ let_starts good good' tenv x_m
                     (FlambdaTypeGrammar.kind ty_m) d tenv')
           any_exn n s).
    { apply
        (add_variable_starts_carried starts Rs Xs Dn tnm nmr Vs kind_of HL
           HHa HHe HVs HTs HNK HD HE good good' dacc x ty tenv x_m ty_m d Hwf
           Hfresh Hfits Hfit Hfree Hruns Hgv).
      - intros statics hp hp' rd rd' vars valuation v _ _ _ nm w Hin.
        rewrite Htags in Hin. destruct Hin.
      - exact Hgk.
      - exact Hok.
      - split; [exact Hacc | ].
        split; [exact Hreads | ].
        split.
        + exact (later_ok_later _ s0 s (dcode_of Bound_var.t) _ x _ _ L Hst
                   (proj1 Hx)).
        + exact (later_ok_later _ s0 s (dcode_of Bound_var.t) _ x _ _ L Hst
                   (proj2 Hx)).
      - held_solve L. }
    eapply
      (wp_step _ _ _ _ _ _ _ _ (keeps_da_add_variable starts dacc x ty));
      [ assumption | held_solve L | exact Hb | ].
    intros dacc' s1 (tenv' & Hr' & _ & Hlater & Hls) Hok1 Hh1 Hg1 Hst1.
    eapply (wp_end _ _ _ _ _ _ _ (k_create starts term true dacc'));
      [ assumption | held_solve L
      | eapply (HR term true dacc'); [assumption | held_solve L]
      | ].
    intros r s2 Hr Hok2 Hh2 Hg2 Hst2. cbv beta in Hr.
    assert (Hterm2 : term_reads_as (Rs s2) term d)
      by (apply Hterm; [assumption | stays_chain L | held_solve L]).
    unfold result_made_of in Hr. unfold result_binds_states.
    destruct r as [simplified | rw]; [ | destruct Hr].
    destruct Hr as (Hdacc & Hsn).
    destruct (SPR.simplified_named simplified) as [sn | ];
      [ | destruct Hsn].
    exists d, tenv'.
    split; [exact (Hterm2 _ Hsn) | ].
    split; [intros statics hp hp' rd rd' vars v _ Hrun; exact Hrun | ].
    rewrite Hdacc.
    split; [exact (Hlater s2 Hst2) | exact Hls].
  Qed.

End The_binds.

(* ======================================================================== *)
(* 3. [Tag_immediate] (row 109)                                             *)
(* ======================================================================== *)

Theorem simplify_tag_immediate_binds_states : simplify_tag_immediate_binds_states_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE HC
    good good' dacc term arg arg_ty x tenv x_m arg_m ty_m u d Hargty Hkind Hm
    n s0 Hok0 (Hstart & Hty0) Hheld.
  pose proof (Lb starts) as L.
  held_split L.
  unfold tag_immediate_simplify, U.simplify_tag_immediate.
  walk L (k_tag_immediate starts arg_ty)
    with (tb_tag_immediate _ _ HC arg_ty ty_m) as ty s1 Htag.
  specialize (Htag Hty0).
  pose proof Hm as (_ & _ & Hfits & _).
  apply (add_then_create_binds starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe
           HVs HTs HNK HD HE (tb_make_result _ _ HC) good good' dacc term x
           tenv x_m d ty (FlambdaTypeGrammar.tag_immediate ty_m)
           (SimplifyUnaryBindsSpec.unary_kind u) s0 n s1 eq_refl Hm Hstart
           (tag_immediate_binds_facts tenv arg_m ty_m Hfits Hargty Hkind));
    first [ exact Htag | assumption | stays_chain L | held_solve L ].
Qed.

(* ======================================================================== *)
(* 4. [Box_number] (row 110)                                                *)
(* ======================================================================== *)

Theorem simplify_box_number_binds_states : simplify_box_number_binds_states_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE HC
    good good' kind alloc_mode dacc term arg arg_ty x tenv x_m arg_m ty_m u d
    Hargty Hkind Hm n s0 Hok0 (Hstart & Hty0) Hheld.
  pose proof (Lb starts) as L.
  held_split L.
  unfold box_number_simplify, U.simplify_box_number.
  walk L (k_as_type starts alloc_mode) as mode s1.
  assert (Hty1 : type_reads (Rs s1) arg_ty ty_m).
  { unfold type_reads in Hty0 |- *.
    rewrite (te_type_follows _ _ HL s0 s1 arg_ty ltac:(stays_chain L)
               ltac:(assumption)).
    exact Hty0. }
  pose proof Hm as (_ & _ & Hfits & _).
  destruct kind; cbv beta iota;
    [ walk L (k_box_float32 starts arg_ty mode)
        with (bb_box_float32 _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_float starts arg_ty mode)
        with (bb_box_float _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_int32 starts arg_ty mode)
        with (bb_box_int32 _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_int64 starts arg_ty mode)
        with (bb_box_int64 _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_nativeint starts arg_ty mode)
        with (bb_box_nativeint _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_vec128 starts arg_ty mode)
        with (bb_box_vec128 _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_vec256 starts arg_ty mode)
        with (bb_box_vec256 _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_vec512 starts arg_ty mode)
        with (bb_box_vec512 _ _ HC arg_ty ty_m mode) as ty s2 Hbox
    | walk L (k_box_mask starts arg_ty mode)
        with (bb_box_mask _ _ HC arg_ty ty_m mode) as ty s2 Hbox ];
    destruct (Hbox Hty1) as (mode_m & Hty2);
    match type of Hty2 with
    | type_reads _ _ (FlambdaTypeGrammar.box_number ?k _ _) =>
        apply (add_then_create_binds starts Rs Xs Dn tnm nmr Vs kind_of HL
                 HHa HHe HVs HTs HNK HD HE (bb_make_result _ _ HC) good good'
                 dacc term x tenv x_m d ty
                 (FlambdaTypeGrammar.box_number k ty_m mode_m)
                 (SimplifyUnaryBindsSpec.unary_kind u) s0 n s2
                 (kind_box_number k ty_m mode_m) Hm Hstart
                 (box_number_binds_facts tenv k arg_m ty_m mode_m Hfits
                    Hargty Hkind))
    end;
    first [ exact Hty2 | assumption | stays_chain L | held_solve L ].
Qed.
