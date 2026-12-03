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

(* CR mshinwell: the lines 679 to 681 at 9e0849ea41 (in
   [add_then_create_correct_flag]) write out the tail of [DA.add_variable]
   and then [SPR.create], and the lemmas [k_relation_is_int] and
   [k_relation_get_tag] (lines 353 to 406) write out the relational
   callbacks, instantiated, of Simplify_unary_primitive.v, lines 340 to 346
   (simplify_unary_primitive.ml, lines 230 to 233), with the route of the
   flag false before them (lines 372 to 373; the compiler's lines 248 to
   249). That text is Simplify_unary_primitive.v of the Rocq text, which
   follows middle_end/flambda2/simplify/simplify_unary_primitive.ml (Git
   blob 10de6d9b44969d0e3948ac61e2cbf5fb2ea666fd), a file under the
   compiler's licence. The words of its head that this file follows no file
   of the compiler, or writes out no function of it, are of the file as a
   whole, and not of these parts. It is written for these proofs, and is
   not a transcription of that text as a function (PROVENANCE.md has the
   row). This file has the MIT header of an original file: are more credits
   owed? *)

(* A DRAFT, ON THE KIT OF CODES, WITH THE THEOREM OF THE BINDING
   (SimplifyBindingStatesSpec.v). THE PROOFS OF THE THREE STATEMENTS OF
   SimplifyIsIntGetTagStatesSpec.v:
   - [simplify_get_tag_correct_states] (row 170);
   - [simplify_get_tag_cases_states] (row 130);
   - [simplify_is_int_correct_states] (row 169).

   The numbers of rows are those of a list of statements about Simplify
   which this tree has not; a number with no name beside it names
   nothing in this tree. THE LANDED STATEMENTS of the numbers of this
   file that this file does not name: 130 [simplify_get_tag_cases]
   (SimplifyUnaryBindsProofs.v); 167 [simplify_tag_immediate_correct],
   168 [simplify_box_number_correct], 169 [simplify_is_int_correct], 170
   [simplify_get_tag_correct] (SimplifyUnaryPrimitivesProofs.v).

   THE WAY: EACH BY A WALK OF THE TEXT OF THE FUNCTION, call by call,
   at one fuel, by the tactics of SimplifyStatesProofs.v, with no
   nest: the answer of the prover in the run walked is taken apart.
   THAT EACH CALL KEEPS THE STATES IS NO PREMISE: each is an entry of
   the kit's list of record (section 1), AND SO ARE THE TWO SITES OF
   [DA.map_denv] of the relational primitive, each with its relation
   put in.
   THE RELATIONAL PRIMITIVE ([relation_is_int_kept],
   [relation_get_tag_kept]), from a state that holds the
   accumulator, the term, the scrutinee and the variable:
   [DA.map_denv], its keeping only; then [SPR.create] with the flag
   true, by its claim: a result made of the term. The term is a
   primitive by a premise, so the term is kept ([made_kept]). NOTHING
   IS USED, AND NOTHING IS SAID, OF THE ACCUMULATOR THAT [DA.map_denv]
   ANSWERS.
   ROWS 170 AND 130 ARE ONE WALK ([get_tag_walk]), for a conclusion
   [P] of an Invalid result that holds where the model's prover
   proves that the argument is an immediate:
   - [DA.typing_env], by its claim at the reading of the start: the
     environment answered reads, at the state after, as [tenv];
   - the type of the argument reads there as it read at the state of
     the call (the law);
   - [T.prove_is_int], by the narrowed claim at true, with those two
     readings, [well_formed_input] and the guard;
   - it proves an immediate: the model's prover proves it (the
     claim); [SPR.create_invalid] by its claim: [P];
   - it proves that it is none, or does not know: the relational
     primitive: the term is kept.
   ROW 170: [P] is that the result is right: [Get_tag] of an
   immediate has no value (the model's [let_get_tag_of_immediate]).
   ROW 130: [P] is [result_binds_states] and [does_not_reify]: the
   primitive never runs (the landed [get_tag_of_immediate_runs]).
   THE GUARD: its first part from the premise on the type of the
   argument, its second is the narrowing premise.
   ROW 169. With [variant_only]: the relational primitive. Without:
   [DA.typing_env] and the prover as above, THE CLAIM TAKEN AT true
   AND AT false FOR THE ONE CALL ([wp_and]); BY THE ANSWER:
   - it proves [b]: the model's prover proves [b]. [DA.denv] and
     [DE.machine_width], their keeping only. [Target_ocaml_int.bool_]
     by its claim, which gives the claim on [T.this_naked_immediate]
     from the states after: the type made reads as [bool_type b].
     THE TWO LAST CALLS ([add_then_create_correct_flag]: the lemma of
     rows 167 and 168 with the flag as a parameter; here it is
     false): [DA.add_variable] by [ir_add_alias], [SPR.create] by its
     claim, the type of the variable carried by the three laws. The
     decision is right because every value of [Is_int] is that
     boolean (the landed [is_int_proved_typed]);
   - it does not know: [SPR.create_unknown] at [K.naked_immediate],
     which is held (a declared value of the list), by [ir_unknown]:
     the reading of the accumulator at that state is that of the
     start; the accumulator has no type for the variable there (the
     first law). The decision is right because the unknown type of
     the naked immediates is right of [Is_int] (the landed
     [is_int_unknown_correct]).

   WHAT THE PROOFS USE OF THE PREMISES. Rows 170 and 130: the one
   law; the three claims and [invalid_maker]; that the term is a
   primitive; the premise on the type of the argument;
   [well_formed_input]; the narrowing premise; the two parts of the
   start; that the state of the call has [ok] and holds the five
   inputs. Row 169: the three laws; the six claims; the same
   premises; the parts of [typed_split_start]. The laws of [stays]
   are a lemma at the states of record ([Lb],
   SimplifyBindingStatesProofs.v), not a premise. THIS DESCRIBES THE
   USES IN THIS PROOF; it does not show that a part is necessary.

   NOTHING HERE IS PROVED OF THE COMPILER: the laws and the claims are
   premises, and each is assumed. NO ADDITIONAL ASSUMPTION IS MADE IN
   THIS FILE BEYOND THE STATED PREMISES AND THE IMPORTED FRAMEWORK.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out
   no function of it. *)

(* THE FIRST PART OF THIS FILE, FROM HERE TO THE LINE OF EQUALS SIGNS
   AFTER THE PROOF OF [groups_give_is_int_correct_claims], WAS WRITTEN
   AS A FILE OF ITS OWN: it has its head comment, the files that it
   requires, and its text. Where its head comment says "this file", it
   speaks of this part. *)

(* A DRAFT, ON THE KIT OF CODES, WITH THE THEOREM OF THE BINDING
   (SimplifyBindingStatesSpec.v). SIX BRIDGES OF THE STATEMENTS OF
   SimplifyIsIntGetTagStatesSpec.v ([Is_int] and [Get_tag]; rows 169,
   170 and 130). THE THREE STATEMENTS ARE NOT PROVED IN THIS FILE (they
   are proved in SimplifyIsIntGetTagStatesProofs.v, which uses none
   of the six), and none of the six says what a function returns.
   1. [prove_is_int_ok_gives_narrow]: THE CLAIM ON THE PROVER
      (the text of [prove_is_int_ok] of [unary_provers_ok]
      (SimplifyUnaryGroupsStatesSpec.v), written out as a premise) GIVES
      THE NARROWED CLAIM at every boolean: the guard is one condition
      more. One way. IT IS NO PROOF OF EITHER CLAIM OF THE COMPILER.
   2. [row_premises_give_guard]: WHICH PREMISE OF A ROW PAYS WHICH PART
      OF THE GUARD: [argument_type] (rows 169 and 170) or
      [argument_typed] (row 130) pays the first part; the narrowing
      premise is the second.
   3. [constant_alias_examples]: the narrowing premise holds of the
      alias type of a tagged immediate and of no alias type of a
      naked immediate, by computation.
   4. [laws_give_type_reading]: the three laws of row 169 give the
      one law of rows 170 and 130; so do the two laws of the
      binding.
   5. [groups_give_get_tag_claims]: two groups in the form of
      the states and the claim on [DA.typing_env] give the three
      claims of rows 170 and 130: the claim on the prover by 1. One
      way.
   6. [groups_give_is_int_correct_claims]: three groups, the
      claim on [DA.typing_env] and the two claims of text of a value
      at the reading of expressions of every state give the six
      claims of row 169: the claim on the prover by 1; [ir_add_alias]
      and [ir_unknown] by the fields of [unary_makers_ok], whose
      reading of the accumulator is the landed one:
      [text_env_gives_accumulator] (SimplifyValueTextsStatesProofs.v)
      gives it from the reading of the text; [ir_unknown] AND the field
      [naked_immediate_reads_ok]. One way.
   BRIDGES 5 AND 6 TAKE WHOLE GROUPS: [unary_provers_ok], whose one
   field is the claim without the guard, and (6) [unary_makers_ok],
   which has the field [no_singleton_ok]. THE THREE THEOREMS DO NOT
   TAKE THOSE GROUPS. The claim on [DA.typing_env] is a premise of 5
   and 6: the claim that its text is taken from is not in this tree.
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
From OxCamlFlambda2Types Require FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPortAgainstModel Require Import SimplifyValueTextsStatesProofs
  SimplifyIsIntGetTagStatesSpec.
From SimplifyPortAgainstModel Require FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

Theorem prove_is_int_ok_gives_narrow : prove_is_int_ok_gives_narrow_statement.
Proof.
  intros St Rs HS b te ty tenv ty_m n s Hok Hheld.
  eapply wp_weaken;
    [ exact (HS te ty tenv ty_m b n s Hok Hheld)
    | | intros e s' He; exact He ].
  intros answer s' H Henv Hty Hwf _ Hanswer. cbv beta in H.
  exact (H Henv Hty Hwf Hanswer).
Qed.

Theorem row_premises_give_guard : row_premises_give_guard_statement.
Proof.
  split; intros tenv arg_m ty_m Hargty Hnarrow; split;
    [ exists arg_m; exists arg_m; split; [exact Hargty | left; reflexivity]
    | exact Hnarrow
    | exists arg_m; exact Hargty
    | exact Hnarrow ].
Qed.

Theorem constant_alias_examples : constant_alias_examples_statement.
Proof.
  split.
  - intros i c H. cbn in H. injection H as <-. exists i. reflexivity.
  - intros i H.
    destruct (H (FlambdaModel.Naked_immediate i) eq_refl) as [j Hj].
    discriminate Hj.
Qed.

Theorem laws_give_type_reading : laws_give_type_reading_statement.
Proof.
  intros St Rs. split; intro H.
  - exact (rl_type_follows _ _ H).
  - exact (te_type_follows _ _ H).
Qed.

Theorem groups_give_get_tag_claims : groups_give_get_tag_claims_statement.
Proof.
  intros St Rs Xs HP HM HTA. constructor.
  - exact HTA.
  - exact (prove_is_int_ok_gives_narrow St Rs (prove_is_int_ok _ _ HP) true).
  - exact (make_result_ok _ _ _ HM).
Qed.

Theorem groups_give_is_int_correct_claims : groups_give_is_int_correct_claims_statement.
Proof.
  intros St Rs Xs HV HP HU HM HTA. constructor.
  - exact HTA.
  - exact (prove_is_int_ok_gives_narrow St Rs (prove_is_int_ok _ _ HP)).
  - exact (this_bool_ok _ _ HU).
  - intros b dacc x ty tenv n s Hok Hheld.
    eapply wp_weaken;
      [ exact (alias_variable_ok _ _ HU dacc tenv x ty (if b then 1 else 0)%Z
                 n s Hok Hheld)
      | | intros e s' He; exact He ].
    intros dacc' s' H Henv Hnb Hfresh Hty. cbv beta in H.
    exact (H (text_env_gives_accumulator (Rs s) (Xs s) (HV s) dacc tenv Henv)
             Hnb Hfresh Hty).
  - intros dacc tenv x term n s Hok Hheld.
    eapply wp_weaken;
      [ exact (unknown_ok _ _ HU dacc tenv x K.naked_immediate term n s Hok
                 Hheld)
      | | intros e s' He; exact He ].
    intros r s' H Henv Hnb Hfresh. cbv beta in H.
    destruct
      (H (text_env_gives_accumulator (Rs s) (Xs s) (HV s) dacc tenv Henv) Hnb
         Hfresh)
      as (dacc' & ty & Hres & Hv & Hty).
    exists dacc', ty.
    split; [exact Hres | split; [exact Hv | ]].
    unfold naked_immediate_unknown.
    rewrite <- (naked_immediate_reads_ok _ _ HU). exact Hty.
  - exact (make_result_ok _ _ _ HM).
Qed.

(* ====================================================================== *)
(* THE PART FROM HERE TO THE END IS THIS FILE AS IT WAS BEFORE THE PART
   ABOVE WAS PUT IN IT. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Alloc_mode Bound_var Name Target_ocaml_int
  Target_system.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPrimitivesSpec FlambdaSimplifyPrimitivesProofs
  FlambdaSimplifyPassSpec.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStateLawsSpec
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyHeldLawsRecordSpec SimplifyHeldLawsRecordProofs
  SimplifyValueTextsStatesProofs SimplifyNameKindStatesProofs
  SimplifyDefinitionsStatesProofs SimplifyEquationClaimsPortProofs
  SimplifyBindingStatesProofs SimplifyBoxTagCorrectStatesProofs
  SimplifyIsIntGetTagStatesSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  FlambdaModelIsIntProvedSpec FlambdaModelIsIntProvedProofs
  FlambdaModelUnaryPrimitiveRunsSpec FlambdaModelUnaryPrimitiveRunsProofs.
From SimplifyPortAgainstModel Require SimplifyUnaryPrimitivesProofs
  SimplifyUnaryPrimitivesSpec SimplifyUnaryBindsSpec SimplifyUnaryKindsSpec
  SimplifyResultBindsSpec SimplifyOutcomeSpec SimplifyReadingsSpec.
Import ListNotations.

Module TOI := SimplifyPort.decl.Target_ocaml_int.
Module MW := SimplifyPort.decl.Target_system.Machine_width.

(* ======================================================================== *)
(* 1. The calls of the walk are in the list of record                       *)
(* ======================================================================== *)

Section The_calls.

  Context (starts : run_start -> Prop).

  #[local] Abbreviation St := (record_states starts).

  Lemma k_typing_env (dacc : DA.t) :
    call_keeps St dacc (DA.typing_env dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => DA.typing_env p)) dacc
      using (in_list calls_Downwards_acc).
  Qed.

  Lemma k_prove_is_int (te : T.Typing_env.t) (ty : T.t) :
    call_keeps St (te, ty) (T.prove_is_int te ty).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.prove_is_int (F p) (S p))) (te, ty)
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_machine_width (denv : DE.t) :
    call_keeps St denv (DE.machine_width denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DE.machine_width p)) denv
      using (in_list calls_Downwards_env).
  Qed.

  Lemma k_bool (mw : MW.t) (b : bool) :
    call_keeps St (mw, b) (TOI.bool_ mw b).
  Proof.
    keeps_by (mk_call _ _ (fun p => TOI.bool_ (F p) (S p))) (mw, b)
      using (in_list calls_Target_ocaml_int).
  Qed.

  Lemma k_this_naked_immediate (i : TOI.t) :
    call_keeps St i (T.this_naked_immediate i).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.this_naked_immediate p)) i
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_create_unknown (dacc : DA.t) (x : Bound_var.t) (k : K.t)
      (term : Named.t) :
    call_keeps St (dacc, x, k, term) (SPR.create_unknown dacc x k term).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SPR.create_unknown (F (F (F p))) (S (F (F p))) (S (F p))
                     (S p)))
      (dacc, x, k, term) using (in_list calls_Simplify_primitive_result).
  Qed.

  Lemma k_create_invalid (dacc : DA.t) :
    call_keeps St dacc (SPR.create_invalid dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => SPR.create_invalid p)) dacc
      using (in_list calls_Simplify_primitive_result).
  Qed.

  (* THE TWO SITES OF [DA.map_denv] IN [simplify_relational_primitive] ARE
     TWO ENTRIES of the list ([Unary_sites.text_calls_unary],
     SimplifyCallSites.v 438 to 448 and 449 to 459, the last two
     entries of that group), each with its relation put in, on the
     accumulator, the variable of the result and the scrutinee. Each
     is found by its place, as the entry of the fold of the rows of
     [Reinterpret] is (the seventy-second). *)
  Lemma k_relation_is_int (dacc : DA.t) (x : Bound_var.t) (arg : Simple.t) :
    call_keeps St (dacc, x, arg)
      (DA.map_denv dacc
         (fun denv =>
            let* denv := DE.define_variable denv x K.naked_immediate in
            DE.map_typing_env denv
              (fun tenv =>
                 let! tmp1 := SimplifyPort.decl.Bound_var.var x in
                 let! tmp2 := SimplifyPort.decl.Name.var tmp1 in
                 T.Typing_env.add_is_int_relation tenv tmp2 arg))).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p : DA.t * Bound_var.t * Simple.t =>
            DA.map_denv (F (F p))
              (fun denv =>
                 let* denv :=
                   DE.define_variable denv (S (F p)) K.naked_immediate in
                 DE.map_typing_env denv
                   (fun tenv =>
                      let! tmp1 := SimplifyPort.decl.Bound_var.var (S (F p))
                      in
                      let! tmp2 := SimplifyPort.decl.Name.var tmp1 in
                      T.Typing_env.add_is_int_relation tenv tmp2 (S p)))))
      (dacc, x, arg)
      using (unfold list_of_record; right; right; right; unfold text_calls;
             right; right; left; unfold Unary_sites.text_calls_unary;
             do 72 right; left; reflexivity).
  Qed.

  Lemma k_relation_get_tag (dacc : DA.t) (x : Bound_var.t) (arg : Simple.t) :
    call_keeps St (dacc, x, arg)
      (DA.map_denv dacc
         (fun denv =>
            let* denv := DE.define_variable denv x K.naked_immediate in
            DE.map_typing_env denv
              (fun tenv =>
                 let! tmp1 := SimplifyPort.decl.Bound_var.var x in
                 let! tmp2 := SimplifyPort.decl.Name.var tmp1 in
                 T.Typing_env.add_get_tag_relation tenv tmp2 arg))).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p : DA.t * Bound_var.t * Simple.t =>
            DA.map_denv (F (F p))
              (fun denv =>
                 let* denv :=
                   DE.define_variable denv (S (F p)) K.naked_immediate in
                 DE.map_typing_env denv
                   (fun tenv =>
                      let! tmp1 := SimplifyPort.decl.Bound_var.var (S (F p))
                      in
                      let! tmp2 := SimplifyPort.decl.Name.var tmp1 in
                      T.Typing_env.add_get_tag_relation tenv tmp2 (S p)))))
      (dacc, x, arg)
      using (unfold list_of_record; right; right; right; unfold text_calls;
             right; right; left; unfold Unary_sites.text_calls_unary;
             do 73 right; reflexivity).
  Qed.

  (* THE DECLARED VALUE [K.naked_immediate] IS HELD AT EVERY STATE WITH
     [ok]: an entry of the list of record (a declared constant,
     SimplifyDeclCallsSpec.v 4471). *)
  Lemma naked_immediate_held (s : ocaml_state) :
    ok St s -> held St s K.naked_immediate.
  Proof.
    intro Hok.
    exact
      (held_of_constant list_of_record (simplify_start starts)
         (simplify_seed starts) (dcode_of K.t) K.naked_immediate s
         ltac:(in_values values_Flambda_kind) Hok).
  Qed.

End The_calls.

(* ======================================================================== *)
(* 2. What a result says                                                    *)
(* ======================================================================== *)

(* A RESULT MADE OF THE TERM, where the term is a primitive: the term is
   kept, with its debugging information. *)
Lemma made_kept (term : Named.t) (r : SPR.t) (dacc' : DA.t) :
  term_is_prim term -> result_made_of r term dacc' ->
  SimplifyUnaryPrimitivesSpec.kept_type_not_read term r.
Proof.
  intros (prim & dbg & ->) Hr.
  unfold result_made_of in Hr.
  unfold SimplifyUnaryPrimitivesSpec.kept_type_not_read.
  destruct r as [simplified | f]; [ | contradiction].
  destruct Hr as [_ Hnamed].
  destruct (SPR.simplified_named simplified) as [sn | ]; [ | contradiction].
  cbn [is_the_term] in Hnamed. exists prim, dbg.
  split; [reflexivity | exact Hnamed].
Qed.

(* The first part of the guard of the claim on the prover, from the
   landed premise on the type of the argument. *)
Lemma argument_type_typed (tenv : Typing_env.t) (arg_m : simple)
    (ty_m : flambda_type) :
  argument_type tenv arg_m ty_m -> argument_typed tenv arg_m ty_m.
Proof. intro H. exists arg_m. split; [exact H | left; reflexivity]. Qed.

(* ======================================================================== *)
(* 3. The relational primitive, and the two calls before the prover's       *)
(*    answer                                                                *)
(* ======================================================================== *)

Section The_walks.

  Context (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings).

  #[local] Abbreviation St := (record_states starts).

  Context (HR :
       forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
         if_returns_ok St (term, try_reify, dacc)
           (SPR.create term try_reify dacc)
           (fun _ r _ => result_made_of r term dacc)).

  (* THE RELATIONAL PRIMITIVE WITH [TE.add_is_int_relation], from a state
     that holds the accumulator, the term, the scrutinee and the
     variable: the term is kept. NOTHING IS SAID OF THE ACCUMULATOR THAT
     [DA.map_denv] ANSWERS: only that the call keeps the states. *)
  Lemma relation_is_int_kept (dacc : DA.t) (term : Named.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (n : nat) (s : ocaml_state) :
    term_is_prim term ->
    ok St s -> held St s dacc -> held St s term -> held St s arg ->
    held St s x ->
    wp
      (U.simplify_relational_primitive dacc term arg arg_ty x
         T.Typing_env.add_is_int_relation)
      (fun r _ => SimplifyUnaryPrimitivesSpec.kept_type_not_read term r)
      any_exn n s.
  Proof.
    intros Hprim Hok Hd Ht Ha Hx.
    pose proof (Lb starts) as L.
    unfold U.simplify_relational_primitive.
    walk L (k_relation_is_int starts dacc x arg) as dacc' s1.
    walk_end L (k_create starts term true dacc')
      with (HR term true dacc') as r s2 Hr.
    exact (made_kept term r dacc' Hprim Hr).
  Qed.

  (* The same with [TE.add_get_tag_relation]. *)
  Lemma relation_get_tag_kept (dacc : DA.t) (term : Named.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (n : nat) (s : ocaml_state) :
    term_is_prim term ->
    ok St s -> held St s dacc -> held St s term -> held St s arg ->
    held St s x ->
    wp
      (U.simplify_relational_primitive dacc term arg arg_ty x
         T.Typing_env.add_get_tag_relation)
      (fun r _ => SimplifyUnaryPrimitivesSpec.kept_type_not_read term r)
      any_exn n s.
  Proof.
    intros Hprim Hok Hd Ht Ha Hx.
    pose proof (Lb starts) as L.
    unfold U.simplify_relational_primitive.
    walk L (k_relation_get_tag starts dacc x arg) as dacc' s1.
    walk_end L (k_create starts term true dacc')
      with (HR term true dacc') as r s2 Hr.
    exact (made_kept term r dacc' Hprim Hr).
  Qed.

End The_walks.

(* ======================================================================== *)
(* 4. [Get_tag] (rows 170 and 130)                                          *)
(* ======================================================================== *)

Section The_get_tag.

  Context (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings).

  #[local] Abbreviation St := (record_states starts).

  Context (HL : type_reading_follows St Rs)
    (HC : get_tag_claims St Rs Xs) (HI : invalid_maker St).

  (* THE WALK OF [simplify_get_tag], for a conclusion [P] of the Invalid
     result that holds where the model's prover proves that the
     argument is an immediate. *)
  Lemma get_tag_walk (P : SPR.t -> Prop) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (ty_m : flambda_type) (n : nat) (s0 : ocaml_state) :
    term_is_prim term ->
    FlambdaProversSpec.well_formed_input tenv ty_m ->
    prover_guard tenv ty_m ->
    (FlambdaProvers.Provers.prove_is_int tenv ty_m
     = Some (FlambdaProvers.Proof_of_property.Proved true) ->
     forall r : SPR.t, is_invalid_result r -> P r) ->
    ok St s0 -> prover_start Rs Xs dacc arg_ty tenv ty_m s0 ->
    held St s0 (dacc, term, arg, arg_ty, x) ->
    wp (get_tag_simplify dacc term arg arg_ty x)
      (fun r _ =>
         P r \/ SimplifyUnaryPrimitivesSpec.kept_type_not_read term r)
      any_exn n s0.
  Proof.
    intros Hprim Hwf Hguard HP Hok0 (Henv0 & Hty0) Hheld.
    pose proof (Lb starts) as L.
    held_split L.
    unfold get_tag_simplify, U.simplify_get_tag.
    walk L (k_typing_env starts dacc)
      with (gt_typing_env _ _ _ HC dacc tenv) as te s1 Hte.
    specialize (Hte Henv0).
    assert (Hty1 : type_reads (Rs s1) arg_ty ty_m).
    { unfold type_reads in Hty0 |- *.
      rewrite (HL s0 s1 arg_ty ltac:(stays_chain L) ltac:(assumption)).
      exact Hty0. }
    walk L (k_prove_is_int starts te arg_ty)
      with (gt_prove_true _ _ _ HC te arg_ty tenv ty_m) as answer s2 Hanswer.
    specialize (Hanswer Hte Hty1 Hwf Hguard).
    destruct answer as [[ | ] | ]; cbv beta iota.
    - (* Proved an immediate: Invalid. *)
      walk_end L (k_create_invalid starts dacc)
        with (im_make_invalid _ HI dacc) as r s3 Hr.
      left. exact (HP (Hanswer eq_refl) r Hr).
    - (* The relation: NOT COVERED, the term is kept. *)
      eapply wp_weaken;
        [ apply (relation_get_tag_kept starts (gt_make_result _ _ _ HC) dacc
                   term arg arg_ty x n s2 Hprim);
          first [ assumption | held_solve L ]
        | intros r s' Hr; right; exact Hr
        | intros; exact I ].
    - eapply wp_weaken;
        [ apply (relation_get_tag_kept starts (gt_make_result _ _ _ HC) dacc
                   term arg arg_ty x n s2 Hprim);
          first [ assumption | held_solve L ]
        | intros r s' Hr; right; exact Hr
        | intros; exact I ].
  Qed.

End The_get_tag.

(* Row 170. *)
Theorem simplify_get_tag_correct_states : simplify_get_tag_correct_states_statement.
Proof.
  intros starts Rs Xs HL HC HI dacc term arg arg_ty x tenv arg_m ty_m d Hprim
    Hargty Hwf Hnarrow n s0 Hok0 Hstart Hheld.
  eapply wp_weaken;
    [ apply (get_tag_walk starts Rs Xs HL HC HI
               (fun r =>
                  forall R : readings,
                    SimplifyUnaryPrimitivesSpec.result_correct R term x tenv d
                      r)
               dacc term arg arg_ty x tenv ty_m n s0 Hprim Hwf
               (conj (ex_intro _ arg_m (argument_type_typed _ _ _ Hargty))
                  Hnarrow));
      [ | exact Hok0 | exact Hstart | exact Hheld ]
    | intros r s' [Hr | Hr]; [left; exact (Hr (Rs s')) | right; exact Hr]
    | intros; exact I ].
  (* The Invalid result is right: [Get_tag] of an immediate has no
     value. *)
  intros Hprover r Hr R.
  destruct r as [simplified | f]; [ | contradiction].
  cbn [is_invalid_result] in Hr.
  exists (SimplifyOutcomeSpec.Decides Becomes_invalid). split.
  - unfold SimplifyReadingsSpec.result_reads. rewrite Hr. reflexivity.
  - intros x' declared body.
    exact (let_get_tag_of_immediate tenv x' declared arg_m ty_m body Hargty
             Hprover).
Qed.

(* Row 130. *)
Theorem simplify_get_tag_cases_states : simplify_get_tag_cases_states_statement.
Proof.
  intros starts Rs Xs HL HC HI good good' x_m dacc term arg arg_ty x tenv
    arg_m ty_m u d Hprim Hargty Hwf Hnarrow n s0 Hok0 Hstart Hheld.
  eapply wp_weaken;
    [ apply (get_tag_walk starts Rs Xs HL HC HI
               (fun r =>
                  forall (R : readings) (X : expr_readings),
                    result_binds_states good good' R X x_m
                      (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
                    /\ SimplifyResultBindsSpec.does_not_reify r)
               dacc term arg arg_ty x tenv ty_m n s0 Hprim Hwf
               (conj (ex_intro _ arg_m Hargty) Hnarrow));
      [ | exact Hok0 | exact Hstart | exact Hheld ]
    | intros r s' [Hr | Hr];
      [left; exact (Hr (Rs s') (Xs s')) | right; exact Hr]
    | intros; exact I ].
  (* The Invalid result: the primitive never runs. *)
  intros Hprover r Hr R X.
  destruct r as [simplified | f]; [ | contradiction].
  cbn [is_invalid_result] in Hr.
  unfold result_binds_states, SimplifyResultBindsSpec.does_not_reify.
  rewrite Hr. split; [ | exact I].
  exact (get_tag_of_immediate_runs tenv arg_m ty_m Hargty Hprover).
Qed.

(* ======================================================================== *)
(* 5. [Is_int] (row 169)                                                    *)
(* ======================================================================== *)

Section The_is_int.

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
     WITH ANY FLAG, from a state [s] after the state [s0] of the call
     of the text: the lemma [add_then_create_correct] of rows 167 and
     168, which is of the flag true, with the flag as a parameter. *)
  Lemma add_then_create_correct_flag (flag : bool) (dacc : DA.t)
      (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t) (d : named)
      (ty : T.t) (ty_m ty_res : flambda_type) (s0 : ocaml_state) (n : nat)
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
       SPR.create term flag dacc0)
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
    walk_end L (k_create starts term flag dacc')
      with (HR term flag dacc') as r s2 Hr.
    apply (made_correct (Rs s2) term x tenv d ty_res r dacc' ty' Hprim Hr).
    - rewrite (rl_variable_follows _ _ HL s1 s2 dacc' x
                 ltac:(stays_chain L) ltac:(held_solve L)).
      exact Hv.
    - unfold type_reads in Hty' |- *.
      rewrite (rl_type_follows _ _ HL s1 s2 ty' ltac:(stays_chain L) Hty1).
      exact Hty'.
    - exact Hright.
  Qed.

End The_is_int.

Theorem simplify_is_int_correct_states : simplify_is_int_correct_states_statement.
Proof.
  intros starts Rs Xs HL HC variant_only dacc term arg arg_ty x tenv arg_m
    ty_m d Hprim Hargty Hwf Hnarrow n s0 Hok0 (Hstart & Hty0) Hheld.
  pose proof (Lb starts) as L.
  held_split L.
  unfold is_int_simplify, U.simplify_is_int.
  destruct variant_only; cbv beta iota.
  - (* The relation: NOT COVERED, the term is kept. *)
    eapply wp_weaken;
      [ apply (relation_is_int_kept starts (ir_make_result _ _ _ HC) dacc
                 term arg arg_ty x n s0 Hprim);
        assumption
      | intros r s' Hr; right; split; [reflexivity | exact Hr]
      | intros; exact I ].
  - (* Without [variant_only] the result is right, whatever the prover
       answers. *)
    apply (wp_weaken _
             (fun r s' =>
                SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv
                  d r)
             _ any_exn any_exn n s0);
      [ | intros r s' Hr; left; exact Hr | intros e s' He; exact He ].
    pose proof Hstart as (Henv & Hbot & Hnone).
    assert (Hguard : prover_guard tenv ty_m)
      by exact (conj (ex_intro _ arg_m (argument_type_typed _ _ _ Hargty))
                  Hnarrow).
    walk L (k_typing_env starts dacc)
      with (ir_typing_env _ _ _ HC dacc tenv) as te s1 Hte.
    assert (Hte1 : env_reads (Rs s1) te tenv)
      by (apply Hte; apply Henv; first [ assumption | stays_chain L ]).
    assert (Hty1 : type_reads (Rs s1) arg_ty ty_m).
    { unfold type_reads in Hty0 |- *.
      rewrite (rl_type_follows _ _ HL s0 s1 arg_ty ltac:(stays_chain L)
                 ltac:(assumption)).
      exact Hty0. }
    (* The prover, by its claim at true and at false. *)
    walk_assoc.
    eapply (wp_step _ _ _ _ _ _ _ _ (k_prove_is_int starts te arg_ty));
      [ assumption | held_solve L
      | apply wp_and;
        [ eapply (ir_prove _ _ _ HC true te arg_ty tenv ty_m);
          [assumption | held_solve L]
        | eapply (ir_prove _ _ _ HC false te arg_ty tenv ty_m);
          [assumption | held_solve L] ]
      | ].
    intros answer s2 (Htrue & Hfalse) Hok2 Hh2 Hg2 Hst2.
    cbv beta in Htrue, Hfalse.
    specialize (Htrue Hte1 Hty1 Hwf Hguard).
    specialize (Hfalse Hte1 Hty1 Hwf Hguard).
    destruct answer as [b | ]; cbv beta iota.
    + (* Proved: the variable gets the alias type of the boolean. *)
      assert (Hprover :
        FlambdaProvers.Provers.prove_is_int tenv ty_m
        = Some (FlambdaProvers.Proof_of_property.Proved b)).
      { destruct b; [exact (Htrue eq_refl) | exact (Hfalse eq_refl)]. }
      walk L (keeps_denv starts dacc) as denv s3.
      walk L (k_machine_width starts denv) as mw s4.
      walk L (k_bool starts mw b)
        with (ir_this_bool _ _ _ HC mw b) as i s5 Hbool.
      walk L (k_this_naked_immediate starts i) with Hbool as ty s6 Hty.
      apply (add_then_create_correct_flag starts Rs Xs HL
               (ir_make_result _ _ _ HC) false dacc term x tenv d ty
               (bool_type b) (bool_type b) s0 n s6 Hprim Hstart);
        first
          [ exact Hty
          | exact (ir_add_alias _ _ _ HC b)
          | exact (is_int_proved_typed tenv arg_m ty_m b Hargty Hprover)
          | assumption | stays_chain L | held_solve L ].
    + (* Unknown: the variable gets the unknown type of its kind. *)
      pose proof (naked_immediate_held starts s2 ltac:(assumption)) as Hk.
      assert (Hacc2 :
        env_reads (Rs s2) (accumulator_typing_env (Xs s2) dacc) tenv)
        by (apply Henv; first [ assumption | stays_chain L | held_solve L ]).
      assert (Hnone2 : type_of_variable (Rs s2) dacc x = None).
      { rewrite (rl_variable_follows _ _ HL s0 s2 dacc x
                   ltac:(stays_chain L) ltac:(held_solve L)).
        exact Hnone. }
      walk_end L (k_create_unknown starts dacc x K.naked_immediate term)
        with (ir_unknown _ _ _ HC dacc tenv x term) as r s3 Hr.
      destruct (Hr Hacc2 Hbot Hnone2) as (dacc' & ty & Hres & Hv & Hty).
      exact (made_correct (Rs s3) term x tenv d naked_immediate_unknown r dacc'
               ty Hprim Hres Hv Hty
               (SimplifyUnaryPrimitivesProofs.is_int_unknown_correct tenv
                  arg_m)).
Qed.
