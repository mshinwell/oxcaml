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


(* The theorems here, proved in SimplifyUnaryKindsProofs.v, are about the
   functions of Simplify_unary_primitive.v for unary primitives for
   which Simplify can record only the kind: [Opaque_identity], the unary
   [Int_arith] (the shared function [Unary_int_arith.simplify] and its
   seven instances), [String_length], [Num_conv] between integer kinds and
   the reinterpretation of a tagged integer as a naked [int64]. README.md
   explains the terms reading, contract, model and Rocq text of Simplify.

   For the individual functions, the _correct theorems conclude that if
   the function returns a result [r], then [result_correct] holds of [r]
   (SimplifyUnaryPrimitivesSpec.v: [r] has a reading as a decision that
   is right for the model's term), or one of the weaker conclusions
   [computed_type_not_read], [invalid_not_shown] and [argument_not_shown]
   holds. For these functions, one such decision keeps the term and gives
   the variable the model's unknown type of its kind ([Stays_with_type]).

   The statements whose names end in _unknown, one for each function but
   [Opaque_identity], conclude [result_correct] alone, under premises on
   the call of the prover ([need_meet_answered]) and, for [Num_conv], on
   the test of the kinds ([kinds_differ]). The last statement, about the
   dispatcher [simplify_unary_primitive], concludes [unary_answer].

   Each statement assumes the groups of contracts that it names, that the
   typing environment is not bottom, and that the reading gives the
   result variable no type in the accumulator. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel
  FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Mutability Or_invalid Simple Simplified_named Simplify_primitive_result.
From SimplifyAgainstModel Require Export SimplifyAccumulatorContractsSpec
  SimplifyUnaryPrimitivesSpec SimplifyUnaryKindsContractsSpec.
Import ListNotations.

(* A weaker conclusion, for the case where Simplify computes the result
   from what the prover knows: the result is not Invalid and keeps the
   primitive of [term]. It asks nothing of the type of the variable. *)
(* CR-someday mshinwell: Show that the computed type contains the result
   for each number or string allowed by the argument type. *)
Definition computed_type_not_read (term : Named.t) (r : SPR.t) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Ok sn =>
      exists (prim : P.t) (dbg : Debuginfo.t),
        term = Simplify.decl.Flambda.Prim prim dbg
        /\ Simplify.decl.Simplified_named.named sn
           = Simplify.decl.Simplified_named.Prim prim dbg
    | Simplify.decl.Or_invalid.Invalid => False
    end
  | Simplify.decl.Simplified_named.Rewritten _ => False
  end.

(* A weaker conclusion: the result is Invalid. *)
(* CR-someday mshinwell: Where the prover answers Invalid, or knows no
   string, the theorems do not show that the Invalid result is right.
   Contracts of these provers and a lemma of the model are missing. *)
Definition invalid_not_shown (r : SPR.t) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Simplified simplified =>
    SPR.simplified_named simplified = Simplify.decl.Or_invalid.Invalid
  | Simplify.decl.Simplified_named.Rewritten _ => False
  end.

(* A weaker conclusion: the result is the argument [arg]. *)
(* CR-someday mshinwell: A [Num_conv] from a kind to itself becomes its
   argument. The theorems do not show that this is right. A lemma of the
   model is missing: that this conversion is the identity. *)
Definition argument_not_shown (arg : Simple.t) (r : SPR.t) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Ok sn =>
      Simplify.decl.Simplified_named.named sn
      = Simplify.decl.Simplified_named.Simple arg
    | Simplify.decl.Or_invalid.Invalid => False
    end
  | Simplify.decl.Simplified_named.Rewritten _ => False
  end.

(* The accumulator, argument and term have readings. The environment is
   not bottom, and the reading gives the result variable no type in
   [dacc]. *)
Definition kinds_premises (R : readings) (dacc : DA.t) (term : Named.t)
    (arg : Simple.t) (x : Bound_var.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (d : FlambdaModel.named)
    (arg_m : FlambdaModel.simple) : Prop :=
  kinds_inputs_read R dacc term arg tenv d arg_m
  (* CR-someday mshinwell: These two conjuncts leave out an accumulator
     whose typing environment is bottom, and a result variable to which the
     reading gives a type in [dacc]. *)
  /\ FlambdaTypingEnv.Typing_env.is_bottom tenv = false
  /\ type_of_variable R dacc x = None.

(* The model's term of the unary primitive [u] on [arg_m]. *)
Definition unary_term (u : FlambdaPrimitiveModel.unary_primitive)
    (arg_m : FlambdaModel.simple) : FlambdaModel.named :=
  FlambdaModel.Prim (FlambdaPrimitiveModel.Unary u) [arg_m].

(* ======================================================================== *)
(* [Opaque_identity]                                                        *)
(* ======================================================================== *)

Definition opaque_identity_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R ->
    forall (dacc : DA.t) (kind : K.t) (term : Named.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_opaque_identity dacc
           kind term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

(* ======================================================================== *)
(* [Int_arith]                                                              *)
(* ======================================================================== *)

(* The shared function, for any prover and operations of a module of
   integers whose kind corresponds to the model's integer kind [kind_m]. *)
Definition unary_int_arith_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (Num_t Num_Set_t : Type) (is_empty : Num_Set_t -> M bool)
      (map : (Num_t -> M Num_t) -> Num_Set_t -> M Num_Set_t)
      (swap_byte_endianness not_ : Num_t -> M Num_t)
      (kind : K.Standard_int_or_float.t)
      (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut Num_Set_t))
      (these : Num_Set_t -> M T.t) (kind_m : FlambdaKindModel.standard_int)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float kind = Some kind_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith kind_m
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive.Unary_int_arith.simplify
           is_empty map swap_byte_endianness not_ kind prover these op dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* The instance of the tagged immediates. *)
Definition int_arith_tagged_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_tagged_immediate
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_tagged_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* The instance of the naked immediates. *)
Definition int_arith_naked_imm_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_immediate
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* The instance of the naked int8s. *)
Definition int_arith_int8_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int8
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int8.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* The instance of the naked int16s. *)
Definition int_arith_int16_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int16
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int16.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* The instance of the naked int32s. *)
Definition int_arith_int32_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int32
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int32.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* The instance of the naked int64s. *)
Definition int_arith_int64_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int64
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int64.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* The instance of the naked nativeints. *)
Definition int_arith_nativeint_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_nativeint
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_nativeint.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* ======================================================================== *)
(* [String_length]                                                          *)
(* ======================================================================== *)

Definition string_length_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d := unary_term FlambdaPrimitiveModel.String_length arg_m in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_string_length dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* ======================================================================== *)
(* [Num_conv] from an integer kind to an integer kind                       *)
(* ======================================================================== *)

(* From the tagged immediates, to any integer kind [dst]. *)
Definition int_conv_tagged_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_tagged_immediate dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_tagged_immediate.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* From the naked immediates, to any integer kind [dst]. *)
Definition int_conv_naked_imm_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_immediate dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_immediate.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* From the naked int8s, to any integer kind [dst]. *)
Definition int_conv_int8_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int8 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_int8.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* From the naked int16s, to any integer kind [dst]. *)
Definition int_conv_int16_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int16 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_int16.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* From the naked int32s, to any integer kind [dst]. *)
Definition int_conv_int32_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int32 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_int32.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* From the naked int64s, to any integer kind [dst]. *)
Definition int_conv_int64_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int64 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_int64.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* From the naked nativeints, to any integer kind [dst]. *)
Definition int_conv_nativeint_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_nativeint dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_int_conv_naked_nativeint.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* ======================================================================== *)
(* A tagged integer reinterpreted as a naked [int64]                        *)
(* ======================================================================== *)

Definition reinterp_tagged_int64_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Reinterpret_64_bit_word
             FlambdaPrimitiveModel.Tagged_int63_as_unboxed_int64)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* ======================================================================== *)
(* Statements with the strong conclusion alone                              *)
(* ======================================================================== *)

(* The statements below conclude [result_correct] alone. They assume
   [need_meet_answered] of the prover's call, and those of [Num_conv] also
   assume [kinds_differ]. *)

(* CR-someday mshinwell: This premise excludes prover calls that can
   return any answer other than [Need_meet]. *)
Definition need_meet_answered {A : Type} (call : M (T.meet_shortcut A))
    : Prop :=
  if_returns call (fun answer => answer = T.Need_meet).

(* CR-someday mshinwell: This premise excludes conversions for which the
   kind comparison can return true. *)
Definition kinds_differ (src dst : K.Standard_int_or_float.t) : Prop :=
  if_returns (K.Standard_int_or_float.equal src dst)
    (fun same => same = false).

Definition unary_int_arith_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (Num_t Num_Set_t : Type) (is_empty : Num_Set_t -> M bool)
      (map : (Num_t -> M Num_t) -> Num_Set_t -> M Num_Set_t)
      (swap_byte_endianness not_ : Num_t -> M Num_t)
      (kind : K.Standard_int_or_float.t)
      (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut Num_Set_t))
      (these : Num_Set_t -> M T.t) (kind_m : FlambdaKindModel.standard_int)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float kind = Some kind_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith kind_m
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te => need_meet_answered (prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive.Unary_int_arith.simplify
           is_empty map swap_byte_endianness not_ kind prover these op dacc
           term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_arith_tagged_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_tagged_immediate
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_tagged_immediates
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_tagged_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_arith_naked_imm_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_immediate
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_naked_immediates
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_arith_int8_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int8
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_int8s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int8.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_arith_int16_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int16
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_int16s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int16.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_arith_int32_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int32
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_int32s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int32.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_arith_int64_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int64
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_int64s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_int64.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_arith_nativeint_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_nativeint
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (Simplify.decl.Number_adjuncts.For_nativeints
                .unboxed_prover te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive
           .Unary_int_arith_naked_nativeint.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition string_length_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d := unary_term FlambdaPrimitiveModel.String_length arg_m in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te => need_meet_answered (T.meet_strings te arg_ty)) ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_string_length dacc
           term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_conv_tagged_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_tagged_immediate dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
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
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_conv_naked_imm_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_immediate dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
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
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_conv_int8_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int8 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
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
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_conv_int16_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int16 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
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
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_conv_int32_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int32 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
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
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_conv_int64_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int64 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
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
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_conv_nativeint_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_nativeint dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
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
        (fun r : SPR.t => result_correct R term x tenv d r).

(* Simplify fetches the typing environment through [DA.denv] and
   [DE.typing_env], and calls [DE.machine_width] before the prover. The
   premise is on the two getters and the prover only. *)
Definition reinterp_tagged_int64_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Reinterpret_64_bit_word
             FlambdaPrimitiveModel.Tagged_int63_as_unboxed_int64)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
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
        (fun r : SPR.t => result_correct R term x tenv d r).

(* ======================================================================== *)
(* The dispatcher [simplify_unary_primitive]                                *)
(* ======================================================================== *)

(* Why a case of the dispatcher is not covered. *)
Inductive gap : Type :=
  (* Simplify asks a prover that may go through the meet, and no theorem
     of this folder gives a reading of its answer. *)
  | Through_the_meet
  (* The model does not have the primitive. *)
  | Model_has_not_the_primitive
  (* The model has the primitive, but a lemma about it that the case
     needs is missing. *)
  | Model_lemma_missing
  (* The model's machine (FlambdaSemanticsSpec.v) gives the primitive no
     value, so a statement of it would be vacuous. *)
  | No_value_in_the_machine
  (* No reading is given here for the case: the tag and the size of a
     block load have none. *)
  | Reading_not_given.

(* The conclusion for a case that is not covered, for the reason [g]. *)
Definition not_covered (g : gap) : Prop := True.

(* The conclusion of the dispatcher's theorem, by primitive: that of the
   statement about the function that it calls, or [not_covered] with the
   reason. [arg_m] is the reading of the argument. *)
Definition unary_answer (R : readings) (prim : P.unary_primitive)
    (arg : Simple.t) (arg_m : FlambdaModel.simple) (term : Named.t)
    (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t) (r : SPR.t)
    : Prop :=
  let right (u : FlambdaPrimitiveModel.unary_primitive) :=
    result_correct R term x tenv (unary_term u arg_m) r
  in
  match prim with
  (* The primitives of SimplifyUnaryPrimitivesSpec.v *)
  | P.Tag_immediate => right FlambdaPrimitiveModel.Tag_immediate
  | P.Box_number kind _ =>
    right (FlambdaPrimitiveModel.Box_number (boxable_of_compiler kind))
  | P.Is_int variant_only =>
    right (FlambdaPrimitiveModel.Is_int variant_only)
    \/ (variant_only = true /\ kept_type_not_read term r)
  | P.Get_tag =>
    right FlambdaPrimitiveModel.Get_tag \/ kept_type_not_read term r
  (* The primitives of this file *)
  | P.Opaque_identity _ kind =>
    right (FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind))
  | P.Int_arith kind op =>
    right
      (FlambdaPrimitiveModel.Unary_int_arith (standard_int_of_compiler kind)
         (unary_int_arith_op_of_compiler op))
    \/ computed_type_not_read term r
    \/ invalid_not_shown r
  | P.Num_conv src dst =>
    match standard_int_of_int_or_float src,
          standard_int_of_int_or_float dst with
    | Some src_m, Some dst_m =>
      right (FlambdaPrimitiveModel.Num_conv src_m dst_m)
      \/ argument_not_shown arg r
      \/ computed_type_not_read term r
      \/ invalid_not_shown r
    (* CR-someday mshinwell: The model has no [Num_conv] involving a float
       kind. *)
    | _, _ => not_covered Model_has_not_the_primitive
    end
  | P.String_length _ =>
    right FlambdaPrimitiveModel.String_length
    \/ computed_type_not_read term r
    \/ invalid_not_shown r
  | P.Reinterpret_64_bit_word reinterpret =>
    match reinterpret with
    | P.Reinterpret_64_bit_word.Tagged_int63_as_unboxed_int64 =>
      right
        (FlambdaPrimitiveModel.Reinterpret_64_bit_word
           FlambdaPrimitiveModel.Tagged_int63_as_unboxed_int64)
      \/ computed_type_not_read term r
      \/ invalid_not_shown r
    (* CR-someday mshinwell: [Unboxed_int64_as_tagged_int63] needs a lemma of
       the model that is missing: that the value has the type of any tagged
       immediate. *)
    | P.Reinterpret_64_bit_word.Unboxed_int64_as_tagged_int63 =>
      not_covered Model_lemma_missing
    (* CR-someday mshinwell: The model has neither reinterpretation
       involving float64. *)
    | P.Reinterpret_64_bit_word.Unboxed_int64_as_unboxed_float64
    | P.Reinterpret_64_bit_word.Unboxed_float64_as_unboxed_int64 =>
      not_covered Model_has_not_the_primitive
    end
  (* The primitives that are not covered *)
  (* CR-someday mshinwell: The kind of the load needs a reading of its
     access kind, and an Invalid result on a constant needs a lemma of the
     model. *)
  | P.Block_load _ Mutability.Mutable _ =>
    not_covered Reading_not_given
  (* CR-someday mshinwell: These cases need a reading of a prover answer
     through the meet. *)
  | P.Block_load _ (Mutability.Immutable | Mutability.Immutable_unique) _
  | P.Project_function_slot _ _ | P.Project_value_slot _ _
  | P.Unbox_number _ | P.Untag_immediate | P.Array_length _ | P.Is_null =>
    not_covered Through_the_meet
  (* CR-someday mshinwell: [Boolean_not] needs a lemma of the model that is
     missing: that the value has the type of the two booleans. *)
  | P.Boolean_not => not_covered Model_lemma_missing
  (* CR-someday mshinwell: The model's machine has no region, and with
     [ghost] true there is no term of the model. *)
  | P.End_region _ | P.End_try_region _ =>
    not_covered No_value_in_the_machine
  (* CR-someday mshinwell: The model has none of the following primitives. *)
  | P.Float_arith _ _ | P.Reinterpret_boxed_vector | P.Is_boxed_float
  | P.Is_flat_float_array | P.Int_as_pointer _ | P.Bigarray_length _
  | P.Duplicate_array _ _ _ _ | P.Duplicate_block _ _ | P.Obj_dup _
  | P.Get_header | P.Peek _ | P.Make_lazy _ _ =>
    not_covered Model_has_not_the_primitive
  end.

(* The theorem about the dispatcher assumes the groups of contracts of the
   functions that it calls. [original_prim] is the primitive [prim] on
   [arg], and [ty_m] is the reading of the argument's type. *)
Definition unary_primitive_correct_statement : Prop :=
  forall R : readings,
    accumulator R -> makers R -> unary_makers R -> unary_provers R ->
    kind_contracts R ->
    forall (dacc : DA.t) (original_prim : P.t) (prim : P.unary_primitive)
      (arg : Simple.t) (arg_ty : T.t) (dbg : Debuginfo.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      original_prim = P.Unary prim arg ->
      accumulator_reads R dacc tenv ->
      simple_reads R arg arg_m ->
      type_reads R arg_ty ty_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      (* CR-someday mshinwell: As in [kinds_premises], these two premises
         leave out an accumulator whose typing environment is bottom, and a
         result variable to which the reading gives a type in [dacc]. *)
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      if_returns
        (Simplify.Simplify_unary_primitive.simplify_unary_primitive dacc
           original_prim prim arg arg_ty dbg x)
        (fun r : SPR.t =>
           unary_answer R prim arg arg_m
             (Simplify.decl.Flambda.Prim original_prim dbg) x tenv r).
