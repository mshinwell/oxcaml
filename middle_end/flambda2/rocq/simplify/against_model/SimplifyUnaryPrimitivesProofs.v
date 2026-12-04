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


(* The proofs of the statements of SimplifyUnaryPrimitivesSpec.v.
   Nothing here needs review but that each theorem has the statement of
   its name. Nothing is assumed in this file: the readings, the groups
   of contracts and the premises of each statement are premises of the
   theorem, as the statement has them. This file follows no file of the
   compiler: it steps through the Rocq text of Simplify by the names of
   that text, and writes out no function of it. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaPrimitiveModel FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaHeapSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvProofs FlambdaProvers
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyPrimitivesProofs FlambdaSimplifyBoxingSpec
  FlambdaSimplifyBoxingProofs FlambdaSimplifyPassSpec
  FlambdaSimplifyPassProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Alloc_mode Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda2_types Flambda_kind
  Flambda_primitive Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermSpec
  FlambdaPortIntArithInvalidTermProofs FlambdaModelIsIntProvedSpec
  FlambdaModelIsIntProvedProofs SimplifyOutcomeSpec SimplifyOutcomeProofs
  SimplifyReadingsSpec SimplifyContractsSpec SimplifyTactics
  SimplifyAccumulatorContractsSpec SimplifyUnaryContractsSpec
  SimplifyUnaryPrimitivesSpec.
Import ListNotations.

Local Open Scope Z_scope.

Section Under_the_contracts.

  Context (R : readings) (HM : makers R).

  (* The term that a unary primitive reads from is a primitive. *)
  Lemma unary_term_is_prim (term : Named.t) (d : FlambdaModel.named) :
    unary_term_reads R term d ->
    exists (prim : P.t) (dbg : Debuginfo.t),
      term = SimplifyPort.decl.Flambda.Prim prim dbg.
  Proof.
    destruct term; cbn [unary_term_reads]; try contradiction.
    intros _. eexists _, _. reflexivity.
  Qed.

  (* [SPR.create] of the term, with an accumulator that has for [x] a
     type that reads as [ty_m]: a result that is right where every
     value of [d] has [ty_m]. *)
  Lemma create_stays_correct (term : Named.t) (d : FlambdaModel.named) (b : bool)
      (dacc' : DA.t) (x : Bound_var.t) (tenv : Typing_env.t) (ty' : T.t)
      (ty_m : flambda_type) :
    unary_term_reads R term d ->
    type_of_variable R dacc' x = Some ty' ->
    type_reads R ty' ty_m ->
    outcome_correct tenv d (Stays_with_type ty_m) ->
    if_returns (SPR.create term b dacc')
      (fun r => result_correct R term x tenv d r).
  Proof.
    intros Hterm Hx Hty Hok.
    destruct (unary_term_is_prim term d Hterm) as (prim & dbg & ->).
    m_weaken (make_result R HM (SimplifyPort.decl.Flambda.Prim prim dbg) b
                dacc') as r Hr.
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [Hdacc Hnamed].
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | contradiction].
    cbn [is_the_term] in Hnamed.
    exists (Decides (Stays_with_type ty_m)). split; [ | exact Hok].
    unfold result_reads. rewrite Hsn. cbv beta iota. rewrite Hnamed, Hdacc.
    exists ty', ty_m.
    split; [exact Hx | split; [exact Hty | left; split; reflexivity]].
  Qed.

  (* [SPR.create] of the term with any accumulator: the term is kept. *)
  Lemma create_kept (term : Named.t) (d : FlambdaModel.named) (b : bool)
      (dacc' : DA.t) :
    unary_term_reads R term d ->
    if_returns (SPR.create term b dacc') (kept_type_not_read term).
  Proof.
    intros Hterm.
    destruct (unary_term_is_prim term d Hterm) as (prim & dbg & ->).
    m_weaken (make_result R HM (SimplifyPort.decl.Flambda.Prim prim dbg) b
                dacc') as r Hr.
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [_ Hnamed]. unfold kept_type_not_read.
    destruct (SPR.simplified_named simplified) as [sn | ];
      [ | contradiction].
    cbn [is_the_term] in Hnamed. exists prim, dbg. split; [reflexivity | ].
    exact Hnamed.
  Qed.

  (* A type of the model that a primitive's value has, from the fact of
     its pure value. *)
  Lemma stays_correct_of_eval (tenv : Typing_env.t) (u : unary_primitive)
      (arg_m : FlambdaModel.simple) (ty_m : flambda_type) :
    named_reads_heap (Prim (Unary u) [arg_m]) = false ->
    (forall (statics : static_env) (vars : env) (v : value),
       env_satisfies tenv statics vars ->
       eval_named statics vars (Prim (Unary u) [arg_m]) = Some v ->
       type_satisfied statics vars v ty_m) ->
    outcome_correct tenv (Prim (Unary u) [arg_m]) (Stays_with_type ty_m).
  Proof.
    intros Hpure Htyped.
    apply (proj2 (outcome_correct_is_the_models _ _ _)).
    apply stays_with_type_pure; [exact Hpure | ].
    intros statics vars v Hsat Hev.
    exact (Htyped statics vars v
             (env_satisfies_strictly_env_satisfies tenv statics vars Hsat)
             Hev).
  Qed.

End Under_the_contracts.

(* ======================================================================== *)
(* [Tag_immediate]                                                          *)
(* ======================================================================== *)

Theorem simplify_tag_immediate_correct : simplify_tag_immediate_correct_statement.
Proof.
  intros R HM HU dacc term arg arg_ty x tenv arg_m ty_m d
    (Hacc & Harg & Hty & Hterm) Hargty Hnot_bottom Hfresh.
  unfold SimplifyPort.Simplify_unary_primitive.simplify_tag_immediate.
  m_with (type_tag_immediate R HU arg_ty ty_m Hty) as ty Hty'.
  (* Every value of [Tag_immediate] has the type of the tagged
     immediates. *)
  assert (Htyped :
    forall (statics : static_env) (vars : env) (v : value),
      env_satisfies tenv statics vars ->
      eval_named statics vars d = Some v ->
      type_satisfied statics vars v (tag_immediate ty_m)).
  { intros statics vars v Hsat Hev.
    exact (tag_immediate_typed tenv statics vars arg_m ty_m v Hsat Hargty
             Hev). }
  destruct (must_be_singleton (tag_immediate ty_m)) as [[c | ] | ]
    eqn:Hsingle.
  - (* The type shows one constant: the variable is its alias. *)
    m_with
      (make_variable_of_one_constant R HM dacc x ty tenv _ c Hacc
         Hnot_bottom Hfresh Hty' eq_refl Hsingle)
      as dacc' (ty' & Hx & Hty'').
    apply (create_stays_correct R HM term d true dacc' x tenv ty' _ Hterm Hx
             Hty'').
    apply stays_correct_of_eval; [reflexivity | ].
    intros statics vars v Hsat Hev. apply this_const_satisfied.
    exact (must_be_singleton_satisfied statics vars v _ c Hsingle
             (Htyped statics vars v Hsat Hev)).
  - (* It shows none. *)
    m_with
      (make_variable R HM dacc x ty tenv _ Hacc Hnot_bottom Hfresh Hty'
         eq_refl Hsingle)
      as dacc' (ty' & Hx & Hty'').
    apply (create_stays_correct R HM term d true dacc' x tenv ty' _ Hterm Hx
             Hty'').
    apply stays_correct_of_eval; [reflexivity | ].
    exact Htyped.
  - (* [must_be_singleton] has no answer: [DA.add_variable] does not
       return. *)
    m_with
      (add_variable_no_singleton_answer R HU dacc tenv x ty _ Hacc
         Hnot_bottom Hfresh Hty' Hsingle)
      as dacc' Hfalse.
    contradiction.
Qed.

(* ======================================================================== *)
(* [Box_number]                                                             *)
(* ======================================================================== *)

Theorem simplify_box_number_correct : simplify_box_number_correct_statement.
Proof.
  intros R HM HU kind alloc_mode dacc term arg arg_ty x tenv arg_m ty_m d
    (Hacc & Harg & Hty & Hterm) Hargty Hnot_bottom Hfresh.
  unfold SimplifyPort.Simplify_unary_primitive.simplify_box_number.
  m_assoc. m_any mode.
  (* The type made, of each kind: the field of that kind. *)
  destruct kind;
    [ m_with (type_box_float32 R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_float R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_int32 R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_int64 R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_nativeint R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_vec128 R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_vec256 R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_vec512 R HU arg_ty ty_m mode Hty) as ty Hbox
    | m_with (type_box_mask R HU arg_ty ty_m mode Hty) as ty Hbox ].
  (* Then the same steps for each kind. *)
  all:
    destruct Hbox as (mode_m & Hty');
    m_with (make_variable R HM dacc x ty tenv _ Hacc Hnot_bottom Hfresh Hty'
                eq_refl eq_refl) as dacc'
      (ty' & Hx & Hty'');
    apply (create_stays_correct R HM term d true dacc' x tenv ty' _ Hterm Hx
             Hty'');
    apply stays_correct_of_eval; [reflexivity | ];
    intros statics vars v Hsat Hev;
    pose proof (box_number_typed tenv statics vars _ arg_m ty_m v Hsat Hargty
                  Hev) as Hheap;
    apply box_number_satisfied in Hheap; apply box_number_satisfied;
    exact Hheap.
Qed.

(* ======================================================================== *)
(* [Is_int]                                                                 *)
(* ======================================================================== *)

(* Where the prover does not know: every value of [Is_int] without
   [variant_only] has the unknown type of the naked immediates. *)
Lemma is_int_unknown_correct (tenv : Typing_env.t)
    (arg_m : FlambdaModel.simple) :
  outcome_correct tenv (Prim (Unary (Is_int false)) [arg_m])
    (Stays_with_type (unknown (Naked_number Kind_naked_immediate))).
Proof.
  apply (proj2 (outcome_correct_is_the_models _ _ _)).
  intros statics hp hp' rd rd' vars v Hsat Hexec.
  apply unknown_satisfied.
  exact (prim_kind_sound tenv (Unary (Is_int false)) [arg_m] statics hp hp'
           rd rd' vars v Hsat Hexec).
Qed.

Theorem simplify_is_int_correct : simplify_is_int_correct_statement.
Proof.
  intros R HA HM HU HP variant_only dacc term arg arg_ty x tenv arg_m ty_m d
    (Hacc & Harg & Hty & Hterm) Hargty Hwf Hnot_bottom Hfresh.
  unfold SimplifyPort.Simplify_unary_primitive.simplify_is_int.
  destruct variant_only.
  - (* The relation: NOT COVERED, the term is kept. *)
    unfold
      SimplifyPort.Simplify_unary_primitive.simplify_relational_primitive.
    m_any dacc'.
    m_weaken (create_kept R HM term d true dacc' Hterm) as r Hr.
    right. split; [reflexivity | exact Hr].
  - apply (if_returns_weaken _ (fun r => result_correct R term x tenv d r));
      [ | intros r Hr; left; exact Hr].
    m_with (typing_env_of_accumulator R HA dacc tenv Hacc) as te Hte.
    m_with
      (if_returns_both _ _ _
         (prove_is_int_proved R HP te arg_ty tenv ty_m true Hte Hty Hwf)
         (prove_is_int_proved R HP te arg_ty tenv ty_m false Hte Hty Hwf))
      as answer [Htrue Hfalse].
    destruct answer as [b | ].
    + (* Proved: the variable gets the type of the boolean. *)
      assert (Hprover :
        Provers.prove_is_int tenv ty_m = Some (Proof_of_property.Proved b)).
      { destruct b; [exact (Htrue eq_refl) | exact (Hfalse eq_refl)]. }
      m_assoc. m_any denv. m_any machine_width.
      m_assoc. m_with (type_this_bool R HU machine_width b) as i Hi.
      m_with Hi as ty Hty'.
      m_with
        (make_alias_variable R HU dacc tenv x ty _ Hacc Hnot_bottom Hfresh
           Hty')
        as dacc'
        (ty' & Hx & Hty'').
      apply (create_stays_correct R HM term d false dacc' x tenv ty' _ Hterm Hx
               Hty'').
      exact (is_int_proved_typed tenv arg_m ty_m b Hargty Hprover).
    + (* Unknown: the variable gets the unknown type of its kind. *)
      m_weaken (make_unknown R HU dacc tenv x K.naked_immediate term Hacc
                  Hnot_bottom Hfresh) as r Hr.
      rewrite (kind_naked_immediate R HU) in Hr.
      destruct (unary_term_is_prim R term d Hterm) as (prim & dbg & ->).
      destruct r as [simplified | f]; [ | contradiction].
      destruct Hr as [(ty & Hx & Hty') Hnamed].
      destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
        [ | contradiction].
      cbn [is_the_term] in Hnamed.
      exists
        (Decides
           (Stays_with_type (unknown (Naked_number Kind_naked_immediate)))).
      split; [ | exact (is_int_unknown_correct tenv arg_m)].
      unfold result_reads. rewrite Hsn. cbv beta iota. rewrite Hnamed.
      exists ty, (unknown (Naked_number Kind_naked_immediate)).
      split; [exact Hx | split; [exact Hty' | left; split; reflexivity]].
Qed.

(* ======================================================================== *)
(* [Get_tag]                                                                *)
(* ======================================================================== *)

Theorem simplify_get_tag_correct : simplify_get_tag_correct_statement.
Proof.
  intros R HA HM HU HP dacc term arg arg_ty x tenv arg_m ty_m d
    (Hacc & Harg & Hty & Hterm) Hargty Hwf _ _.
  unfold SimplifyPort.Simplify_unary_primitive.simplify_get_tag.
  m_with (typing_env_of_accumulator R HA dacc tenv Hacc) as te Hte.
  m_with (prove_is_int_proved R HP te arg_ty tenv ty_m true Hte Hty Hwf)
    as answer Htrue.
  destruct answer as [[ | ] | ].
  - (* Proved an immediate: Invalid, and that is right. *)
    m_weaken (make_invalid R HM dacc) as r Hr. left.
    destruct r as [simplified | f]; [ | contradiction].
    exists (Decides Becomes_invalid). split.
    + unfold result_reads. cbn [is_invalid_result] in Hr. rewrite Hr.
      reflexivity.
    + intros x' declared body.
      exact (let_get_tag_of_immediate tenv x' declared arg_m ty_m body
               Hargty (Htrue eq_refl)).
  - (* The relation: NOT COVERED, the term is kept. *)
    unfold
      SimplifyPort.Simplify_unary_primitive.simplify_relational_primitive.
    m_any dacc'.
    m_weaken (create_kept R HM term d true dacc' Hterm) as r Hr.
    right. exact Hr.
  - unfold
      SimplifyPort.Simplify_unary_primitive.simplify_relational_primitive.
    m_any dacc'.
    m_weaken (create_kept R HM term d true dacc' Hterm) as r Hr.
    right. exact Hr.
Qed.
