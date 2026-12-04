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


(* The proofs of the statements of SimplifyUnaryKindsSpec.v. Nothing
   here needs review but that each theorem has the statement of its
   name. Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of each statement are premises of the
   theorem, as the statement has them. This file follows no file of the
   compiler: it steps through the Rocq text of Simplify by the names of
   that text, and writes out no function of it. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaPrimitiveModel FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaPrimitiveSpec FlambdaHeapSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaSimplifyPassSpec FlambdaSimplifyPassProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Number_adjuncts Or_invalid
  Simple Simplified_named Simplify_primitive_result.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermSpec
  SimplifyOutcomeSpec SimplifyOutcomeProofs SimplifyReadingsSpec
  SimplifyContractsSpec SimplifyTactics SimplifyAccumulatorContractsSpec
  SimplifyUnaryContractsSpec
  SimplifyUnaryPrimitivesSpec SimplifyUnaryPrimitivesProofs
  SimplifyUnaryKindsContractsSpec
  SimplifyUnaryKindsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* A short name for the Rocq text of the file of Simplify. *)
Module U := SimplifyPort.Simplify_unary_primitive.

(* ======================================================================== *)
(* What a result says                                                       *)
(* ======================================================================== *)

(* An integer kind of the compiler has the model's kind of that name. *)
Lemma kind_of_int_or_float_int (k : K.Standard_int_or_float.t)
    (k_m : standard_int) :
  standard_int_of_int_or_float k = Some k_m ->
  kind_of_int_or_float k = kind_of_standard_int k_m.
Proof. destruct k; cbn; intros H; try discriminate; injection H as <-;
  reflexivity. Qed.

(* The term that a primitive reads from is a primitive. *)
Lemma kinds_term_is_prim (R : readings) (term : Named.t)
    (d : FlambdaModel.named) :
  kinds_term_reads R term d ->
  exists (prim : P.t) (dbg : Debuginfo.t),
    term = SimplifyPort.decl.Flambda.Prim prim dbg.
Proof.
  destruct term; cbn [kinds_term_reads]; try contradiction.
  intros _. eexists _, _. reflexivity.
Qed.

(* Two steps and the rest: the first two taken together. *)
Lemma if_returns_bind_assoc_rev {A B C : Type} (m : M A) (f : A -> M B)
    (k : B -> M C) (Q : C -> Prop) :
  if_returns (bind (bind m f) k) Q ->
  if_returns (bind m (fun a => bind (f a) k)) Q.
Proof.
  apply if_returns_as_run. intros n s. rewrite !run_bind.
  destruct (run m n s); reflexivity.
Qed.

Section Under_the_contracts.

  Context (R : readings) (HM : makers R) (HU : unary_makers R).

  (* The value of a primitive in a state that satisfies the
     environment strictly has the unknown type of its result kind. *)
  Lemma unknown_kind_correct (tenv : Typing_env.t) (p : prim)
      (args : list FlambdaModel.simple) :
    outcome_correct tenv (Prim p args)
      (Stays_with_type (unknown (prim_result_kind p))).
  Proof.
    apply (proj2 (outcome_correct_is_the_models _ _ _)).
    intros statics hp hp' rd rd' vars v Hsat Hexec.
    apply unknown_satisfied.
    exact (prim_kind_sound tenv p args statics hp hp' rd rd' vars v Hsat
             Hexec).
  Qed.

  (* [SPR.create_unknown] of the term at a kind that reads as the result
     kind of its primitive: a result that is right. *)
  Lemma create_unknown_correct (term : Named.t) (p : prim)
      (args : list FlambdaModel.simple) (dacc : DA.t) (tenv : Typing_env.t)
      (x : Bound_var.t) (kind : K.t) (d : FlambdaModel.named) :
    (exists (prim : P.t) (dbg : Debuginfo.t),
       term = SimplifyPort.decl.Flambda.Prim prim dbg) ->
    d = Prim p args ->
    kind_of_compiler kind = prim_result_kind p ->
    accumulator_reads R dacc tenv ->
    Typing_env.is_bottom tenv = false ->
    type_of_variable R dacc x = None ->
    if_returns (SPR.create_unknown dacc x kind term)
      (fun r => result_correct R term x tenv d r).
  Proof.
    intros (prim & dbg & ->) -> Hkind Hacc Hnot_bottom Hfresh.
    m_weaken
      (make_unknown R HU dacc tenv x kind
         (SimplifyPort.decl.Flambda.Prim prim dbg) Hacc Hnot_bottom Hfresh)
      as r Hr.
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [(ty & Hx & Hty) Hnamed].
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | contradiction].
    cbn [is_the_term] in Hnamed.
    exists (Decides (Stays_with_type (unknown (kind_of_compiler kind)))).
    split.
    - unfold result_reads. rewrite Hsn. cbv beta iota. rewrite Hnamed.
      exists ty, (unknown (kind_of_compiler kind)).
      split; [exact Hx | split; [exact Hty | left; split; reflexivity]].
    - rewrite Hkind. exact (unknown_kind_correct tenv p args).
  Qed.

  (* [SPR.create] of the term with an accumulator that has for [x] a
     type that reads as the unknown type of the result kind of its
     primitive: a result that is right. *)
  Lemma create_unknown_typed_correct (term : Named.t) (p : prim)
      (args : list FlambdaModel.simple) (b : bool) (dacc' : DA.t)
      (tenv : Typing_env.t) (x : Bound_var.t) (ty : T.t)
      (d : FlambdaModel.named) :
    (exists (prim : P.t) (dbg : Debuginfo.t),
       term = SimplifyPort.decl.Flambda.Prim prim dbg) ->
    d = Prim p args ->
    type_of_variable R dacc' x = Some ty ->
    type_reads R ty (unknown (prim_result_kind p)) ->
    if_returns (SPR.create term b dacc')
      (fun r => result_correct R term x tenv d r).
  Proof.
    intros (prim & dbg & ->) -> Hx Hty.
    m_weaken (make_result R HM (SimplifyPort.decl.Flambda.Prim prim dbg) b
                dacc') as r Hr.
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [Hdacc Hnamed].
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | contradiction].
    cbn [is_the_term] in Hnamed.
    exists (Decides (Stays_with_type (unknown (prim_result_kind p)))).
    split.
    - unfold result_reads. rewrite Hsn. cbv beta iota. rewrite Hnamed, Hdacc.
      exists ty, (unknown (prim_result_kind p)).
      split; [exact Hx | split; [exact Hty | left; split; reflexivity]].
    - exact (unknown_kind_correct tenv p args).
  Qed.

  (* [SPR.create] of the term: NOT COVERED, the term is kept. *)
  Lemma create_computed (term : Named.t) (b : bool) (dacc' : DA.t) :
    (exists (prim : P.t) (dbg : Debuginfo.t),
       term = SimplifyPort.decl.Flambda.Prim prim dbg) ->
    if_returns (SPR.create term b dacc') (computed_type_not_read term).
  Proof.
    intros (prim & dbg & ->).
    m_weaken (make_result R HM (SimplifyPort.decl.Flambda.Prim prim dbg) b
                dacc') as r Hr.
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [_ Hnamed]. unfold computed_type_not_read.
    destruct (SPR.simplified_named simplified) as [sn | ];
      [ | contradiction].
    cbn [is_the_term] in Hnamed. exists prim, dbg. split; [reflexivity | ].
    exact Hnamed.
  Qed.

  (* [SPR.create_invalid]: NOT COVERED, the result is Invalid. *)
  Lemma create_invalid_not_shown (dacc : DA.t) :
    if_returns (SPR.create_invalid dacc) invalid_not_shown.
  Proof.
    m_weaken (make_invalid R HM dacc) as r Hr. exact Hr.
  Qed.

End Under_the_contracts.

(* ======================================================================== *)
(* [Opaque_identity]                                                        *)
(* ======================================================================== *)

Theorem opaque_identity_correct : opaque_identity_correct_statement.
Proof.
  intros R HM HU dacc kind term arg arg_ty x tenv arg_m d
    ((Hacc & Harg & Hterm) & Hnot_bottom & Hfresh).
  unfold SimplifyPort.Simplify_unary_primitive.simplify_opaque_identity.
  exact (create_unknown_correct R HU term _ [arg_m] dacc tenv x kind d
           (kinds_term_is_prim R term d Hterm) eq_refl eq_refl Hacc
           Hnot_bottom Hfresh).
Qed.

(* ======================================================================== *)
(* [Int_arith]                                                              *)
(* ======================================================================== *)

Theorem unary_int_arith_correct : unary_int_arith_correct_statement.
Proof.
  intros R HM HU HK Num_t Num_Set_t is_empty map swap_byte_endianness not_
    kind prover these kind_m op dacc term arg arg_ty x tenv arg_m Hkind d
    ((Hacc & Harg & Hterm) & Hnot_bottom & Hfresh).
  pose proof (kinds_term_is_prim R term d Hterm) as Hprim.
  unfold SimplifyPort.Simplify_unary_primitive.Unary_int_arith.simplify.
  m_any te. m_any answer.
  destruct answer as [ints | | ].
  - (* Known: NOT COVERED, Simplify computes. *)
    unfold seq. m_assoc. m_any is_empty_answer. m_any unit_answer.
    cbv zeta. m_any possible_results. m_any ty. m_any dacc'.
    m_weaken (create_computed R HM term true dacc' Hprim) as r Hr.
    right; left; exact Hr.
  - (* Need_meet: only the kind. *)
    m_with (to_kind_int_or_float R HK kind) as result_kind Hresult_kind.
    m_weaken
      (create_unknown_correct R HU term _ [arg_m] dacc tenv x result_kind d
         Hprim eq_refl
         (eq_trans Hresult_kind (kind_of_int_or_float_int kind kind_m Hkind))
         Hacc Hnot_bottom Hfresh)
      as r Hr.
    left; exact Hr.
  - (* Invalid: NOT COVERED. *)
    m_weaken (create_invalid_not_shown R HM dacc) as r Hr.
    right; right; exact Hr.
Qed.

Theorem int_arith_tagged_correct : int_arith_tagged_correct_statement.
Proof.
  intros R HM HU HK op dacc term arg arg_ty x tenv arg_m d Hpremises.
  unfold U.Unary_int_arith_tagged_immediate.simplify.
  apply (unary_int_arith_correct R HM HU HK); [ | exact Hpremises].
  rewrite (kind_is_tagged R HM). reflexivity.
Qed.

Theorem int_arith_naked_imm_correct : int_arith_naked_imm_correct_statement.
Proof.
  intros R HM HU HK op dacc term arg arg_ty x tenv arg_m d Hpremises.
  unfold U.Unary_int_arith_naked_immediate.simplify.
  apply (unary_int_arith_correct R HM HU HK); [ | exact Hpremises].
  rewrite (kind_naked_immediates R HK). reflexivity.
Qed.

Theorem int_arith_int8_correct : int_arith_int8_correct_statement.
Proof.
  intros R HM HU HK op dacc term arg arg_ty x tenv arg_m d Hpremises.
  unfold U.Unary_int_arith_naked_int8.simplify.
  apply (unary_int_arith_correct R HM HU HK); [ | exact Hpremises].
  rewrite (kind_int8s R HK). reflexivity.
Qed.

Theorem int_arith_int16_correct : int_arith_int16_correct_statement.
Proof.
  intros R HM HU HK op dacc term arg arg_ty x tenv arg_m d Hpremises.
  unfold U.Unary_int_arith_naked_int16.simplify.
  apply (unary_int_arith_correct R HM HU HK); [ | exact Hpremises].
  rewrite (kind_int16s R HK). reflexivity.
Qed.

Theorem int_arith_int32_correct : int_arith_int32_correct_statement.
Proof.
  intros R HM HU HK op dacc term arg arg_ty x tenv arg_m d Hpremises.
  unfold U.Unary_int_arith_naked_int32.simplify.
  apply (unary_int_arith_correct R HM HU HK); [ | exact Hpremises].
  rewrite (kind_int32s R HK). reflexivity.
Qed.

Theorem int_arith_int64_correct : int_arith_int64_correct_statement.
Proof.
  intros R HM HU HK op dacc term arg arg_ty x tenv arg_m d Hpremises.
  unfold U.Unary_int_arith_naked_int64.simplify.
  apply (unary_int_arith_correct R HM HU HK); [ | exact Hpremises].
  rewrite (kind_int64s R HK). reflexivity.
Qed.

Theorem int_arith_nativeint_correct : int_arith_nativeint_correct_statement.
Proof.
  intros R HM HU HK op dacc term arg arg_ty x tenv arg_m d Hpremises.
  unfold U.Unary_int_arith_naked_nativeint.simplify.
  apply (unary_int_arith_correct R HM HU HK); [ | exact Hpremises].
  rewrite (kind_nativeints R HK). reflexivity.
Qed.

(* ======================================================================== *)
(* [String_length]                                                          *)
(* ======================================================================== *)

Theorem string_length_correct : string_length_correct_statement.
Proof.
  intros R HM HU dacc term arg arg_ty x tenv arg_m d
    ((Hacc & Harg & Hterm) & Hnot_bottom & Hfresh).
  pose proof (kinds_term_is_prim R term d Hterm) as Hprim.
  unfold U.simplify_string_length.
  m_any te. m_any answer.
  destruct answer as [str_infos | | ].
  - (* Known: NOT COVERED, Simplify computes the lengths, or knows no
       string. *)
    m_any is_empty. destruct is_empty.
    + m_weaken (create_invalid_not_shown R HM dacc) as r Hr.
      right; right; exact Hr.
    + repeat (first [m_assoc | m_any ?]).
      eapply if_returns_weaken;
      [exact (create_computed R HM term _ _ Hprim) | intros r Hr].
      right; left; exact Hr.
  - (* Need_meet: only the kind. *)
    m_weaken
      (create_unknown_correct R HU term _ [arg_m] dacc tenv x K.naked_immediate
         d Hprim eq_refl
         (f_equal kind_of_compiler (kind_naked_immediate R HU)) Hacc
         Hnot_bottom Hfresh)
      as r Hr.
    left; exact Hr.
  - (* Invalid: NOT COVERED. *)
    m_weaken (create_invalid_not_shown R HM dacc) as r Hr.
    right; right; exact Hr.
Qed.

(* ======================================================================== *)
(* [Num_conv]                                                               *)
(* ======================================================================== *)

(* The steps of the shared function [Make_simplify_int_conv.simplify],
   the same for each instance. *)
Ltac int_conv_steps R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m
    Hdst d Hpremises :=
  let Hacc := fresh "Hacc" in
  let Harg := fresh "Harg" in
  let Hterm := fresh "Hterm" in
  let Hnot_bottom := fresh "Hnot_bottom" in
  let Hfresh := fresh "Hfresh" in
  destruct Hpremises as ((Hacc & Harg & Hterm) & Hnot_bottom & Hfresh);
  let Hprim := fresh "Hprim" in
  pose proof (kinds_term_is_prim R term d Hterm) as Hprim;
  unfold U.Make_simplify_int_conv.simplify; cbv beta;
  apply if_returns_bind_any; intros [ | ];
  [ (* The same kind: NOT COVERED, the term becomes the argument. *)
    apply if_returns_bind_any; intros dacc';
    eapply if_returns_bind; [exact (make_simple R HM arg) | intros t ->];
    eapply if_returns_weaken;
    [ exact
        (make_result R HM (SimplifyPort.decl.Flambda.Simple arg) false dacc')
    | ];
    intros r Hr;
    right; left;
    destruct r as [simplified | f]; [ | contradiction];
    destruct Hr as [_ Hnamed]; unfold argument_not_shown;
    destruct (SPR.simplified_named simplified) as [sn | ];
    [exact Hnamed | contradiction]
  | m_assoc; apply if_returns_bind_any; intros te;
    apply if_returns_bind_any; intros [is_ | | ];
    [ (* Known: NOT COVERED, Simplify computes. *)
      unfold seq; m_assoc; apply if_returns_bind_any; intros cardinal;
      apply if_returns_bind_any; intros unit_answer;
      m_assoc; apply if_returns_bind_any; intros denv;
      apply if_returns_bind_any; intros machine_width;
      destruct dst; try discriminate Hdst;
      unfold U.Make_simplify_int_conv.simplify_For_kind_result;
      repeat (first [m_assoc | m_any ?]);
      refine
        (if_returns_weaken _ _ _ (create_computed R HM term _ _ Hprim) _);
      intros r Hr;
      right; right; left; exact Hr
    | (* Need_meet: only the kind. *)
      eapply if_returns_bind;
      [exact (to_kind_int_or_float R HK dst) | ];
      intros result_kind Hresult_kind;
      eapply if_returns_weaken;
      [ exact
          (create_unknown_correct R HU term _ [arg_m] dacc tenv x result_kind
             d Hprim eq_refl
             (eq_trans Hresult_kind
                (kind_of_int_or_float_int dst dst_m Hdst))
             Hacc Hnot_bottom Hfresh)
      | ];
    intros r Hr;
      left; exact Hr
    | (* Invalid: NOT COVERED. *)
      eapply if_returns_weaken;
      [exact (create_invalid_not_shown R HM dacc) | ];
      intros r Hr;
      right; right; right; exact Hr ] ].

Theorem int_conv_tagged_correct : int_conv_tagged_correct_statement.
Proof.
  intros R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m Hdst d
    Hpremises.
  unfold U.Simplify_int_conv_tagged_immediate.simplify.
  int_conv_steps R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m
    Hdst d Hpremises.
Qed.

Theorem int_conv_naked_imm_correct : int_conv_naked_imm_correct_statement.
Proof.
  intros R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m Hdst d
    Hpremises.
  unfold U.Simplify_int_conv_naked_immediate.simplify.
  int_conv_steps R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m
    Hdst d Hpremises.
Qed.

Theorem int_conv_int8_correct : int_conv_int8_correct_statement.
Proof.
  intros R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m Hdst d
    Hpremises.
  unfold U.Simplify_int_conv_naked_int8.simplify.
  int_conv_steps R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m
    Hdst d Hpremises.
Qed.

Theorem int_conv_int16_correct : int_conv_int16_correct_statement.
Proof.
  intros R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m Hdst d
    Hpremises.
  unfold U.Simplify_int_conv_naked_int16.simplify.
  int_conv_steps R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m
    Hdst d Hpremises.
Qed.

Theorem int_conv_int32_correct : int_conv_int32_correct_statement.
Proof.
  intros R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m Hdst d
    Hpremises.
  unfold U.Simplify_int_conv_naked_int32.simplify.
  int_conv_steps R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m
    Hdst d Hpremises.
Qed.

Theorem int_conv_int64_correct : int_conv_int64_correct_statement.
Proof.
  intros R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m Hdst d
    Hpremises.
  unfold U.Simplify_int_conv_naked_int64.simplify.
  int_conv_steps R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m
    Hdst d Hpremises.
Qed.

Theorem int_conv_nativeint_correct : int_conv_nativeint_correct_statement.
Proof.
  intros R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m Hdst d
    Hpremises.
  unfold U.Simplify_int_conv_naked_nativeint.simplify.
  int_conv_steps R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m
    Hdst d Hpremises.
Qed.

(* ======================================================================== *)
(* A tagged integer reinterpreted as a naked [int64]                        *)
(* ======================================================================== *)

Theorem reinterp_tagged_int64_correct : reinterp_tagged_int64_correct_statement.
Proof.
  intros R HM HU HK dacc term arg arg_ty x tenv arg_m d
    ((Hacc & Harg & Hterm) & Hnot_bottom & Hfresh).
  pose proof (kinds_term_is_prim R term d Hterm) as Hprim.
  unfold U.Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify,
    U.Make_simplify_reinterpret_64_bit_word.simplify.
  m_any denv. m_any te. m_any machine_width. m_any answer.
  destruct answer as [src | | ].
  - (* Known: NOT COVERED, Simplify computes. *)
    repeat (first [m_assoc | m_any ?]).
    eapply if_returns_weaken;
      [exact (create_computed R HM term _ _ Hprim) | intros r Hr].
    right; left; exact Hr.
  - (* Need_meet: the type of any naked [int64]. *)
    m_with
      (make_variable R HM dacc x T.any_naked_int64 tenv _ Hacc Hnot_bottom
         Hfresh (type_any_naked_int64 R HK) eq_refl eq_refl)
      as dacc' (ty & Hx & Hty).
    m_weaken
      (create_unknown_typed_correct R HM term _ [arg_m] false dacc' tenv x ty d
         Hprim eq_refl Hx Hty)
      as r Hr.
    left; exact Hr.
  - (* Invalid: NOT COVERED. *)
    m_weaken (create_invalid_not_shown R HM dacc) as r Hr.
    right; right; exact Hr.
Qed.

(* ======================================================================== *)
(* Where the prover knows nothing                                           *)
(* ======================================================================== *)

Theorem unary_int_arith_unknown : unary_int_arith_unknown_statement.
Proof.
  intros R HM HU HK Num_t Num_Set_t is_empty map swap_byte_endianness not_
    kind prover these kind_m op dacc term arg arg_ty x tenv arg_m Hkind d
    ((Hacc & Harg & Hterm) & Hnot_bottom & Hfresh) Hprover.
  pose proof (kinds_term_is_prim R term d Hterm) as Hprim.
  unfold U.Unary_int_arith.simplify.
  apply if_returns_bind_assoc_rev.
  eapply if_returns_bind;
    [exact (if_returns_bind _ _ _ _ Hprover (fun _ H => H)) | ].
  intros answer Hanswer. cbv beta in Hanswer. subst answer. cbv beta iota.
  m_with (to_kind_int_or_float R HK kind) as result_kind Hresult_kind.
  exact (create_unknown_correct R HU term _ [arg_m] dacc tenv x result_kind d
           Hprim eq_refl
           (eq_trans Hresult_kind (kind_of_int_or_float_int kind kind_m Hkind))
           Hacc Hnot_bottom Hfresh).
Qed.

Theorem int_arith_tagged_unknown : int_arith_tagged_unknown_statement.
Proof.
  intros R HM HU HK op dacc term arg arg_ty x tenv arg_m d Hpremises
    Hprover.
  unfold U.Unary_int_arith_tagged_immediate.simplify.
  apply (unary_int_arith_unknown R HM HU HK);
    [ rewrite (kind_is_tagged R HM); reflexivity
    | exact Hpremises
    | exact Hprover ].
Qed.

Theorem int_arith_naked_imm_unknown : int_arith_naked_imm_unknown_statement.
Proof.
  intros R HM HU HK op dacc term arg arg_ty x tenv arg_m d Hpremises
    Hprover.
  unfold U.Unary_int_arith_naked_immediate.simplify.
  apply (unary_int_arith_unknown R HM HU HK);
    [ rewrite (kind_naked_immediates R HK); reflexivity
    | exact Hpremises
    | exact Hprover ].
Qed.

Theorem int_arith_int8_unknown : int_arith_int8_unknown_statement.
Proof.
  intros R HM HU HK op dacc term arg arg_ty x tenv arg_m d Hpremises
    Hprover.
  unfold U.Unary_int_arith_naked_int8.simplify.
  apply (unary_int_arith_unknown R HM HU HK);
    [ rewrite (kind_int8s R HK); reflexivity
    | exact Hpremises
    | exact Hprover ].
Qed.

Theorem int_arith_int16_unknown : int_arith_int16_unknown_statement.
Proof.
  intros R HM HU HK op dacc term arg arg_ty x tenv arg_m d Hpremises
    Hprover.
  unfold U.Unary_int_arith_naked_int16.simplify.
  apply (unary_int_arith_unknown R HM HU HK);
    [ rewrite (kind_int16s R HK); reflexivity
    | exact Hpremises
    | exact Hprover ].
Qed.

Theorem int_arith_int32_unknown : int_arith_int32_unknown_statement.
Proof.
  intros R HM HU HK op dacc term arg arg_ty x tenv arg_m d Hpremises
    Hprover.
  unfold U.Unary_int_arith_naked_int32.simplify.
  apply (unary_int_arith_unknown R HM HU HK);
    [ rewrite (kind_int32s R HK); reflexivity
    | exact Hpremises
    | exact Hprover ].
Qed.

Theorem int_arith_int64_unknown : int_arith_int64_unknown_statement.
Proof.
  intros R HM HU HK op dacc term arg arg_ty x tenv arg_m d Hpremises
    Hprover.
  unfold U.Unary_int_arith_naked_int64.simplify.
  apply (unary_int_arith_unknown R HM HU HK);
    [ rewrite (kind_int64s R HK); reflexivity
    | exact Hpremises
    | exact Hprover ].
Qed.

Theorem int_arith_nativeint_unknown : int_arith_nativeint_unknown_statement.
Proof.
  intros R HM HU HK op dacc term arg arg_ty x tenv arg_m d Hpremises
    Hprover.
  unfold U.Unary_int_arith_naked_nativeint.simplify.
  apply (unary_int_arith_unknown R HM HU HK);
    [ rewrite (kind_nativeints R HK); reflexivity
    | exact Hpremises
    | exact Hprover ].
Qed.

Theorem string_length_unknown : string_length_unknown_statement.
Proof.
  intros R HM HU dacc term arg arg_ty x tenv arg_m d
    ((Hacc & Harg & Hterm) & Hnot_bottom & Hfresh) Hprover.
  pose proof (kinds_term_is_prim R term d Hterm) as Hprim.
  unfold U.simplify_string_length.
  apply if_returns_bind_assoc_rev.
  eapply if_returns_bind;
    [exact (if_returns_bind _ _ _ _ Hprover (fun _ H => H)) | ].
  intros answer Hanswer. cbv beta in Hanswer. subst answer. cbv beta iota.
  exact (create_unknown_correct R HU term _ [arg_m] dacc tenv x K.naked_immediate
           d Hprim eq_refl
           (f_equal kind_of_compiler (kind_naked_immediate R HU)) Hacc
           Hnot_bottom Hfresh).
Qed.

(* The steps of the shared function of [Num_conv] where the kinds differ
   and the prover knows nothing, the same for each instance. *)
Ltac int_conv_unknown_steps R HU HK dst dst_m dacc term arg x tenv arg_m
    Hdst d Hpremises Hdiffer Hprover :=
  let Hacc := fresh "Hacc" in
  let Harg := fresh "Harg" in
  let Hterm := fresh "Hterm" in
  let Hnot_bottom := fresh "Hnot_bottom" in
  let Hfresh := fresh "Hfresh" in
  let Hprim := fresh "Hprim" in
  destruct Hpremises as ((Hacc & Harg & Hterm) & Hnot_bottom & Hfresh);
  pose proof (kinds_term_is_prim R term d Hterm) as Hprim;
  unfold U.Make_simplify_int_conv.simplify; cbv beta;
  eapply if_returns_bind; [exact Hdiffer | ];
  intros same Hsame; cbv beta in Hsame; subst same; cbv iota;
  eapply if_returns_bind;
    [exact (if_returns_bind _ _ _ _ Hprover (fun _ H => H)) | ];
  intros answer Hanswer; cbv beta in Hanswer; subst answer; cbv beta iota;
  eapply if_returns_bind; [exact (to_kind_int_or_float R HK dst) | ];
  intros result_kind Hresult_kind;
  exact (create_unknown_correct R HU term _ [arg_m] dacc tenv x result_kind d
           Hprim eq_refl
           (eq_trans Hresult_kind (kind_of_int_or_float_int dst dst_m Hdst))
           Hacc Hnot_bottom Hfresh).

Theorem int_conv_tagged_unknown : int_conv_tagged_unknown_statement.
Proof.
  intros R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m Hdst d
    Hpremises Hdiffer Hprover.
  unfold U.Simplify_int_conv_tagged_immediate.simplify.
  int_conv_unknown_steps R HU HK dst dst_m dacc term arg x tenv arg_m
    Hdst d Hpremises Hdiffer Hprover.
Qed.

Theorem int_conv_naked_imm_unknown : int_conv_naked_imm_unknown_statement.
Proof.
  intros R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m Hdst d
    Hpremises Hdiffer Hprover.
  unfold U.Simplify_int_conv_naked_immediate.simplify.
  int_conv_unknown_steps R HU HK dst dst_m dacc term arg x tenv arg_m
    Hdst d Hpremises Hdiffer Hprover.
Qed.

Theorem int_conv_int8_unknown : int_conv_int8_unknown_statement.
Proof.
  intros R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m Hdst d
    Hpremises Hdiffer Hprover.
  unfold U.Simplify_int_conv_naked_int8.simplify.
  int_conv_unknown_steps R HU HK dst dst_m dacc term arg x tenv arg_m
    Hdst d Hpremises Hdiffer Hprover.
Qed.

Theorem int_conv_int16_unknown : int_conv_int16_unknown_statement.
Proof.
  intros R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m Hdst d
    Hpremises Hdiffer Hprover.
  unfold U.Simplify_int_conv_naked_int16.simplify.
  int_conv_unknown_steps R HU HK dst dst_m dacc term arg x tenv arg_m
    Hdst d Hpremises Hdiffer Hprover.
Qed.

Theorem int_conv_int32_unknown : int_conv_int32_unknown_statement.
Proof.
  intros R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m Hdst d
    Hpremises Hdiffer Hprover.
  unfold U.Simplify_int_conv_naked_int32.simplify.
  int_conv_unknown_steps R HU HK dst dst_m dacc term arg x tenv arg_m
    Hdst d Hpremises Hdiffer Hprover.
Qed.

Theorem int_conv_int64_unknown : int_conv_int64_unknown_statement.
Proof.
  intros R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m Hdst d
    Hpremises Hdiffer Hprover.
  unfold U.Simplify_int_conv_naked_int64.simplify.
  int_conv_unknown_steps R HU HK dst dst_m dacc term arg x tenv arg_m
    Hdst d Hpremises Hdiffer Hprover.
Qed.

Theorem int_conv_nativeint_unknown : int_conv_nativeint_unknown_statement.
Proof.
  intros R HM HU HK dst dst_m dacc term arg arg_ty x tenv arg_m Hdst d
    Hpremises Hdiffer Hprover.
  unfold U.Simplify_int_conv_naked_nativeint.simplify.
  int_conv_unknown_steps R HU HK dst dst_m dacc term arg x tenv arg_m
    Hdst d Hpremises Hdiffer Hprover.
Qed.

Theorem reinterp_tagged_int64_unknown : reinterp_tagged_int64_unknown_statement.
Proof.
  intros R HM HU HK dacc term arg arg_ty x tenv arg_m d
    ((Hacc & Harg & Hterm) & Hnot_bottom & Hfresh) Hprover.
  pose proof (kinds_term_is_prim R term d Hterm) as Hprim.
  unfold U.Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify,
    U.Make_simplify_reinterpret_64_bit_word.simplify.
  m_with Hprover as denv Hdenv. m_with Hdenv as te Hte.
  m_any machine_width.
  eapply if_returns_bind; [exact Hte | ].
  intros answer Hanswer. cbv beta in Hanswer. subst answer. cbv beta iota.
  m_with
    (make_variable R HM dacc x T.any_naked_int64 tenv _ Hacc Hnot_bottom
       Hfresh (type_any_naked_int64 R HK) eq_refl eq_refl)
    as dacc' (ty & Hx & Hty).
  exact (create_unknown_typed_correct R HM term _ [arg_m] false dacc' tenv x ty
           d Hprim eq_refl Hx Hty).
Qed.

(* ======================================================================== *)
(* The dispatcher                                                           *)
(* ======================================================================== *)

(* A unary primitive on [arg] reads, by the reading of each unit. *)
Lemma unary_reads_prim (R : readings) (u : P.unary_primitive)
    (u_m : unary_primitive) (arg : Simple.t) (arg_m : FlambdaModel.simple)
    (dbg : Debuginfo.t) :
  unary_of_compiler u = Some u_m ->
  simple_reads R arg arg_m ->
  unary_term_reads R (SimplifyPort.decl.Flambda.Prim (P.Unary u arg) dbg)
    (unary_term u_m arg_m).
Proof.
  intros Hu Harg. cbn [unary_term_reads unary_primitive_reads].
  exists u_m, arg_m. split; [exact Hu | split; [exact Harg | reflexivity]].
Qed.

Lemma kinds_reads_prim (R : readings) (u : P.unary_primitive)
    (u_m : unary_primitive) (arg : Simple.t) (arg_m : FlambdaModel.simple)
    (dbg : Debuginfo.t) :
  kinds_unary_of_compiler u = Some u_m ->
  simple_reads R arg arg_m ->
  kinds_term_reads R (SimplifyPort.decl.Flambda.Prim (P.Unary u arg) dbg)
    (unary_term u_m arg_m).
Proof.
  intros Hu Harg. cbn [kinds_term_reads kinds_primitive_reads].
  exists u_m, arg_m. split; [exact Hu | split; [exact Harg | reflexivity]].
Qed.

(* A case that is not covered: nothing is said. *)
Ltac not_covered_case := apply if_returns_any; intros _; exact I.

Theorem unary_primitive_correct : unary_primitive_correct_statement.
Proof.
  intros R HA HM HU HP HK dacc original_prim prim arg arg_ty dbg x tenv
    arg_m ty_m -> Hacc Harg Hty Hargty Hwf Hnot_bottom Hfresh.
  unfold U.simplify_unary_primitive.
  m_any min_name_mode.
  eapply if_returns_bind; [exact (make_prim R HM (P.Unary prim arg) dbg) | ].
  intros term ->. unfold unary_answer. cbv beta iota zeta.
  pose proof (conj Hnot_bottom Hfresh) as Hrest.
  destruct prim;
    first
      [ not_covered_case
      | (* Block_load *)
        lazymatch goal with
        | |- context [P.Block_load _ ?m _] => destruct m; not_covered_case
        end
      | (* Is_int *)
        refine (simplify_is_int_correct R HA HM HU HP _ dacc _ arg arg_ty x
                  tenv arg_m ty_m (conj Hacc (conj Harg (conj Hty _)))
                  Hargty Hwf Hnot_bottom Hfresh);
        (apply unary_reads_prim; [reflexivity | exact Harg])
      | (* Get_tag *)
        refine (simplify_get_tag_correct R HA HM HU HP dacc _ arg arg_ty x
                  tenv arg_m ty_m (conj Hacc (conj Harg (conj Hty _)))
                  Hargty Hwf Hnot_bottom Hfresh);
        (apply unary_reads_prim; [reflexivity | exact Harg])
      | (* Box_number *)
        refine (simplify_box_number_correct R HM HU _ _ dacc _ arg arg_ty x
                  tenv arg_m ty_m (conj Hacc (conj Harg (conj Hty _)))
                  Hargty Hnot_bottom Hfresh);
        (apply unary_reads_prim; [reflexivity | exact Harg])
      | (* Tag_immediate *)
        refine (simplify_tag_immediate_correct R HM HU dacc _ arg arg_ty x
                  tenv arg_m ty_m (conj Hacc (conj Harg (conj Hty _)))
                  Hargty Hnot_bottom Hfresh);
        (apply unary_reads_prim; [reflexivity | exact Harg])
      | (* String_length *)
        refine (string_length_correct R HM HU dacc _ arg arg_ty x
                  tenv arg_m (conj (conj Hacc (conj Harg _)) Hrest));
        (apply kinds_reads_prim; [reflexivity | exact Harg])
      | (* Opaque_identity *)
        refine (opaque_identity_correct R HM HU dacc _ _ arg arg_ty x
                  tenv arg_m (conj (conj Hacc (conj Harg _)) Hrest));
        (apply kinds_reads_prim; [reflexivity | exact Harg])
      | (* Int_arith *)
        lazymatch goal with
        | |- context [P.Int_arith ?k _] =>
          destruct k;
          [ apply (int_arith_tagged_correct R HM HU HK)
          | apply (int_arith_naked_imm_correct R HM HU HK)
          | apply (int_arith_int8_correct R HM HU HK)
          | apply (int_arith_int16_correct R HM HU HK)
          | apply (int_arith_int32_correct R HM HU HK)
          | apply (int_arith_int64_correct R HM HU HK)
          | apply
              (int_arith_nativeint_correct R HM HU HK) ];
          refine (conj (conj Hacc (conj Harg _)) Hrest);
          (apply kinds_reads_prim; [reflexivity | exact Harg])
        end
      | (* Num_conv *)
        lazymatch goal with
        | |- context [P.Num_conv ?src ?dst] =>
          destruct src; cbn [standard_int_of_int_or_float];
          try not_covered_case;
          destruct (standard_int_of_int_or_float dst) as [dst_m | ] eqn:Hdst;
          try not_covered_case;
          [ refine
              (int_conv_tagged_correct R HM HU HK dst dst_m
                 dacc _ arg arg_ty x tenv arg_m Hdst _)
          | refine
              (int_conv_naked_imm_correct R HM HU HK dst dst_m
                 dacc _ arg arg_ty x tenv arg_m Hdst _)
          | refine
              (int_conv_int8_correct R HM HU HK dst dst_m
                 dacc _ arg arg_ty x tenv arg_m Hdst _)
          | refine
              (int_conv_int16_correct R HM HU HK dst dst_m
                 dacc _ arg arg_ty x tenv arg_m Hdst _)
          | refine
              (int_conv_int32_correct R HM HU HK dst dst_m
                 dacc _ arg arg_ty x tenv arg_m Hdst _)
          | refine
              (int_conv_int64_correct R HM HU HK dst dst_m
                 dacc _ arg arg_ty x tenv arg_m Hdst _)
          | refine
              (int_conv_nativeint_correct R HM HU HK dst dst_m
                 dacc _ arg arg_ty x tenv arg_m Hdst _) ];
          refine (conj (conj Hacc (conj Harg _)) Hrest);
          (apply kinds_reads_prim;
           [ cbn [kinds_unary_of_compiler standard_int_of_int_or_float];
             rewrite Hdst; reflexivity
           | exact Harg ])
        end
      | (* Reinterpret_64_bit_word *)
        lazymatch goal with
        | |- context [P.Reinterpret_64_bit_word ?w] =>
          destruct w; unfold U.simplify_reinterpret_64_bit_word;
          try not_covered_case;
          refine (reinterp_tagged_int64_correct R
                    HM HU HK dacc _ arg arg_ty x tenv arg_m
                    (conj (conj Hacc (conj Harg _)) Hrest));
          (apply kinds_reads_prim; [reflexivity | exact Harg])
        end ].
Qed.
