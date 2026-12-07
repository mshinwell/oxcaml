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

(* The theorems here, proved in SimplifyUnaryBindsProofs.v, are about the
   functions of the Rocq text of Simplify that simplify unary primitives
   (Simplify_unary_primitive.v). README.md explains the terms reading,
   contract, model and Rocq text of Simplify. Each theorem restates one of
   SimplifyUnaryKindsSpec.v or SimplifyUnaryPrimitivesSpec.v, its twin, with
   the conclusion [result_binds] (SimplifyResultBindsSpec.v) in place of
   [result_correct]. Except for [Tag_immediate] and [Box_number], the
   theorems pair [result_binds] with [does_not_reify]. The theorems are:
   - [opaque_identity_binds], and the twins of the seventeen theorems whose
     names end in _unknown: the unary [Int_arith] (the shared function and
     its seven instances), [String_length], the seven [Num_conv] between
     integer kinds, and the reinterpretation of a tagged integer as a naked
     int64. All but the first assume [need_meet_answered] of the prover
     and, for [Num_conv], [kinds_differ] of the test of the kinds.
   - [simplify_tag_immediate_binds], [simplify_box_number_binds] and
     [simplify_is_int_binds], the last for [Is_int] without [variant_only].
   - The theorems whose names end in _cases: for every answer of the
     prover, the conclusion above or another disjunct, taken from the twin.
     There is one for each function of the first group but
     [Opaque_identity], and one each for [Is_int] and [Get_tag].

   Each theorem assumes groups of contracts, [accumulator_reads] of [dacc]
   and [tenv], readings of the argument and of the term, and, except for
   [Get_tag], [binds_premises] (SimplifyResultBindsSpec.v). *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitive FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Alloc_mode Bound_var Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive Name
  Number_adjuncts Simple Simplify_primitive_result.
From SimplifyAgainstModel Require Export SimplifyResultBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryBindsContractsSpec.
Import ListNotations.

(* The type of [good] and [good'] (SimplifyBindingSpec.v). *)
Definition start_property : Type :=
  Typing_env.t -> FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env
  -> Prop.

(* The kind of the result of the model's unary primitive [u]. *)
Definition unary_kind (u : FlambdaPrimitive.unary_primitive)
    : flambda_kind :=
  FlambdaPrimitiveLawsSpec.prim_result_kind (FlambdaPrimitive.Unary u).

(* The property of being the type [ty_m]. *)
Definition only (ty_m : flambda_type) : flambda_type -> Prop :=
  fun ty_m' => ty_m' = ty_m.

(* The groups of contracts of every theorem here but the one on [Get_tag].
   The two theorems on [Is_int] also assume [accumulator] and
   [unary_provers]. *)
Definition unary_binds_groups (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    : Prop :=
  makers R /\ unary_makers R /\ kind_contracts R /\ unary_binders R
  /\ result_flags
  /\ texts X /\ binding_texts X /\ definitions R name_of var_of kind_of
  /\ environments R name_of subkind_of.

Definition opaque_identity_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dacc : DA.t) (kind : K.t) (term : Named.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Opaque_identity (kind_of_compiler kind))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_opaque_identity dacc
           kind term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition unary_int_arith_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (Num_t Num_Set_t : Type) (is_empty : Num_Set_t -> M bool)
      (map : (Num_t -> M Num_t) -> Num_Set_t -> M Num_Set_t)
      (swap_byte_endianness not_ : Num_t -> M Num_t)
      (kind : K.Standard_int_or_float.t)
      (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut Num_Set_t))
      (these : Num_Set_t -> M T.t) (kind_m : FlambdaKind.standard_int)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float kind = Some kind_m ->
      let u :=
        (FlambdaPrimitive.Unary_int_arith kind_m
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te => need_meet_answered (prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive.Unary_int_arith.simplify
           is_empty map swap_byte_endianness not_ kind prover these op dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_arith_tagged_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Unary_int_arith
           FlambdaKind.Standard_tagged_immediate
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_tagged_immediates
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_tagged_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_arith_naked_imm_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Unary_int_arith
           FlambdaKind.Standard_naked_immediate
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_naked_immediates
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_arith_int8_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Unary_int_arith
           FlambdaKind.Standard_naked_int8
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_int8s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int8.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_arith_int16_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Unary_int_arith
           FlambdaKind.Standard_naked_int16
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_int16s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int16.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_arith_int32_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Unary_int_arith
           FlambdaKind.Standard_naked_int32
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_int32s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int32.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_arith_int64_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Unary_int_arith
           FlambdaKind.Standard_naked_int64
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_int64s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int64.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_arith_nativeint_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Unary_int_arith
           FlambdaKind.Standard_naked_nativeint
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_nativeints
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_nativeint.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition string_length_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u := FlambdaPrimitive.String_length in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.typing_env dacc)
        (fun te => need_meet_answered (T.meet_strings te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_string_length dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_conv_tagged_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKind.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitive.Num_conv
           FlambdaKind.Standard_tagged_immediate dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      kinds_differ
        (Simplify.decl.Number_adjuncts.For_tagged_immediates
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_tagged_immediates
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_tagged_immediate.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_conv_naked_imm_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKind.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitive.Num_conv
           FlambdaKind.Standard_naked_immediate dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      kinds_differ
        (Simplify.decl.Number_adjuncts.For_naked_immediates
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_naked_immediates
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_immediate.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_conv_int8_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKind.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitive.Num_conv
           FlambdaKind.Standard_naked_int8 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      kinds_differ
        (Simplify.decl.Number_adjuncts.For_int8s
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_int8s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_int8.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_conv_int16_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKind.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitive.Num_conv
           FlambdaKind.Standard_naked_int16 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      kinds_differ
        (Simplify.decl.Number_adjuncts.For_int16s
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_int16s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_int16.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_conv_int32_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKind.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitive.Num_conv
           FlambdaKind.Standard_naked_int32 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      kinds_differ
        (Simplify.decl.Number_adjuncts.For_int32s
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_int32s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_int32.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_conv_int64_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKind.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitive.Num_conv
           FlambdaKind.Standard_naked_int64 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      kinds_differ
        (Simplify.decl.Number_adjuncts.For_int64s
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_int64s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_int64.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition int_conv_nativeint_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKind.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitive.Num_conv
           FlambdaKind.Standard_naked_nativeint dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      kinds_differ
        (Simplify.decl.Number_adjuncts.For_nativeints
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_nativeints
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_nativeint.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

Definition reinterp_tagged_int64_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Reinterpret_64_bit_word
           FlambdaPrimitive.Tagged_int63_as_unboxed_int64)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns (DA.denv dacc)
        (fun denv =>
           if_returns (DE.typing_env denv)
             (fun te =>
                need_meet_answered
                  (T.meet_equals_tagged_immediates te arg_ty))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

(* ======================================================================== *)
(* Three primitives of SimplifyUnaryPrimitivesSpec.v                        *)
(* ======================================================================== *)

(* The three theorems below assume a reading [ty_m] of the type of the
   argument, and [argument_typed] (FlambdaModelPrimitiveRunsSpec.v) where
   the twin has [argument_type]: [ty_m] may be the type of a simple whose
   canonical element is the argument. *)

(* The theorem on [Tag_immediate] assumes that [ty_m] has the kind of
   naked immediates. The flag is true, so the conclusion is [result_binds]
   only. *)
Definition simplify_tag_immediate_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple) (ty_m : flambda_type),
      let u := FlambdaPrimitive.Tag_immediate in
      let d := unary_term u arg_m in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      argument_typed tenv arg_m ty_m ->
      FlambdaTypeGrammar.kind ty_m = Naked_number Kind_naked_immediate ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (tag_immediate ty_m)) ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_tag_immediate dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r).

(* The types of the boxed numbers of the kind [k] whose contents have
   the type [ty_m], at any allocation mode. *)
Definition boxed_types (k : boxable_number) (ty_m : flambda_type)
    : flambda_type -> Prop :=
  fun ty_m' =>
    exists alloc_mode_m : FlambdaTypeGrammar.Alloc_mode.t,
      ty_m' = box_number k ty_m alloc_mode_m.

(* The theorem on [Box_number] of the kind [kind], at any allocation mode,
   assumes that [ty_m] has the kind of the unboxed number. The flag is
   true, so the conclusion is [result_binds] only. *)
Definition simplify_box_number_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (kind : K.Boxable_number.t)
      (alloc_mode : Simplify.decl.Alloc_mode.For_allocations.t)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple) (ty_m : flambda_type),
      let u := FlambdaPrimitive.Box_number (boxable_of_compiler kind) in
      let d := unary_term u arg_m in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      argument_typed tenv arg_m ty_m ->
      FlambdaTypeGrammar.kind ty_m
      = unboxed_kind (boxable_of_compiler kind) ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (boxed_types (boxable_of_compiler kind) ty_m) ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_box_number kind
           alloc_mode dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r).

(* The types that [Is_int] without [variant_only] may give the variable:
   the unknown type of the naked immediates, or the alias type of 0 or of
   1. *)
Definition is_int_types : flambda_type -> Prop :=
  fun ty_m' =>
    ty_m' = unknown (Naked_number Kind_naked_immediate)
    \/ ty_m' = this_naked_immediate 0%Z
    \/ ty_m' = this_naked_immediate 1%Z.

(* The theorem on [Is_int] without [variant_only] holds for any answer of
   the prover. The flag is false. *)
Definition simplify_is_int_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    accumulator R -> unary_provers R ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple) (ty_m : flambda_type),
      let u := FlambdaPrimitive.Is_int false in
      let d := unary_term u arg_m in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      argument_typed tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        is_int_types ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_is_int false dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m (unary_kind u) tenv d r
           /\ does_not_reify r).

(* ======================================================================== *)
(* Every answer of the prover                                               *)
(* ======================================================================== *)

(* The theorems below hold for every answer of the prover. They are the
   twins of the theorems whose names end in _correct, in
   SimplifyUnaryKindsSpec.v down to the reinterpretation and in
   SimplifyUnaryPrimitivesSpec.v for the last two. The first disjunct is
   [result_binds] and [does_not_reify]; the others are those of the
   twin. *)

Definition unary_int_arith_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (Num_t Num_Set_t : Type) (is_empty : Num_Set_t -> M bool)
      (map : (Num_t -> M Num_t) -> Num_Set_t -> M Num_Set_t)
      (swap_byte_endianness not_ : Num_t -> M Num_t)
      (kind : K.Standard_int_or_float.t)
      (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut Num_Set_t))
      (these : Num_Set_t -> M T.t) (kind_m : FlambdaKind.standard_int)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float kind = Some kind_m ->
      let u :=
        (FlambdaPrimitive.Unary_int_arith kind_m
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive.Unary_int_arith.simplify
           is_empty map swap_byte_endianness not_ kind prover these op dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           (* CR-someday mshinwell: Where the prover knows the numbers or the
              strings, or answers Invalid, the theorems of this section
              down to the reinterpretation do not show [result_binds].
              SimplifyUnaryKindsSpec.v says, for [computed_type_not_read]
              and [invalid_not_shown], that lemmas of the model are
              missing, and for Invalid also contracts of the provers. *)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_arith_tagged_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Unary_int_arith
           FlambdaKind.Standard_tagged_immediate
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_tagged_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_arith_naked_imm_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Unary_int_arith
           FlambdaKind.Standard_naked_immediate
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_arith_int8_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Unary_int_arith
           FlambdaKind.Standard_naked_int8
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int8.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_arith_int16_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Unary_int_arith
           FlambdaKind.Standard_naked_int16
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int16.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_arith_int32_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Unary_int_arith
           FlambdaKind.Standard_naked_int32
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int32.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_arith_int64_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Unary_int_arith
           FlambdaKind.Standard_naked_int64
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int64.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_arith_nativeint_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Unary_int_arith
           FlambdaKind.Standard_naked_nativeint
           (unary_int_arith_op_of_compiler op))
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_nativeint.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition string_length_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u := FlambdaPrimitive.String_length in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_string_length dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_conv_tagged_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKind.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitive.Num_conv
           FlambdaKind.Standard_tagged_immediate dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_tagged_immediate.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           (* CR-someday mshinwell: Where the kind test answers true, the result
              is the argument, and the seven theorems on [Num_conv] in this
              section do not show [result_binds] for it.
              SimplifyUnaryKindsSpec.v says, for [argument_not_shown], that a
              lemma of the model is missing: that conversion from a kind to
              itself is the identity. *)
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_conv_naked_imm_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKind.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitive.Num_conv
           FlambdaKind.Standard_naked_immediate dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_immediate.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_conv_int8_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKind.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitive.Num_conv
           FlambdaKind.Standard_naked_int8 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_int8.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_conv_int16_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKind.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitive.Num_conv
           FlambdaKind.Standard_naked_int16 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_int16.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_conv_int32_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKind.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitive.Num_conv
           FlambdaKind.Standard_naked_int32 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_int32.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_conv_int64_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKind.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitive.Num_conv
           FlambdaKind.Standard_naked_int64 dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_int64.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition int_conv_nativeint_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKind.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let u :=
        (FlambdaPrimitive.Num_conv
           FlambdaKind.Standard_naked_nativeint dst_m)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_nativeint.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

Definition reinterp_tagged_int64_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple),
      let u :=
        (FlambdaPrimitive.Reinterpret_64_bit_word
           FlambdaPrimitive.Tagged_int63_as_unboxed_int64)
      in
      let d := unary_term u arg_m in
      kinds_inputs_read R dacc term arg tenv d arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        (only (unknown (unary_kind u))) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* The theorem on [Is_int] holds with or without [variant_only]. *)
Definition simplify_is_int_cases_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (var_of : Simplify.decl.Variable_.t -> FlambdaIdentifiers.variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    unary_binds_groups R X name_of var_of kind_of subkind_of ->
    accumulator R -> unary_provers R ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (variant_only : bool) (dacc : DA.t) (term : Named.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple) (ty_m : flambda_type),
      let u := FlambdaPrimitive.Is_int variant_only in
      let d := unary_term u arg_m in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      argument_typed tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d (unary_kind u)
        is_int_types ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_is_int variant_only
           dacc term arg arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           (* CR-someday mshinwell: With [variant_only], the case goes through
              the meet, and the theorem does not show [result_binds]:
              [kept_type_not_read] (SimplifyUnaryPrimitivesSpec.v) constrains
              neither the type that the variable gets nor the accumulator. *)
           \/ (variant_only = true /\ kept_type_not_read term r)).

(* Where the prover proves the argument of [Get_tag] an immediate, the
   result is Invalid and [never_runs] (FlambdaModelPrimitiveRunsSpec.v)
   gives the first disjunct, so [binds_premises] is not a premise. *)
Definition simplify_get_tag_cases_statement : Prop :=
  forall (R : readings), makers R -> accumulator R -> unary_provers R ->
    forall (good good' : start_property) (x_m : FlambdaIdentifiers.variable)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaIdentifiers.simple) (ty_m : flambda_type),
      let u := FlambdaPrimitive.Get_tag in
      let d := unary_term u arg_m in
      unary_inputs_read R dacc term arg arg_ty tenv d arg_m ty_m ->
      argument_typed tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_get_tag dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           (result_binds good good' R x_m (unary_kind u) tenv d r
            /\ does_not_reify r)
           (* CR-someday mshinwell: Unless the prover proves the argument an
              immediate, the case goes through the meet, and the theorem
              does not show [result_binds]: [kept_type_not_read]
              constrains neither the type that the variable gets nor the
              accumulator. *)
           \/ kept_type_not_read term r).
