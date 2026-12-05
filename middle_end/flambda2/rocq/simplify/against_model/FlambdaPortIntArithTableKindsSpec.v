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

(* The statements here say that the table of Simplify for integer
   arithmetic with one argument unknown is sound at each of the seven kinds
   of integer. README.md explains the terms contract, model and Rocq text of
   Simplify. The proofs are in FlambdaPortIntArithTableKindsProofs.v. The
   file uses the definitions of FlambdaPortIntArithTableSpec.v, which it
   exports and which states the same for the tagged immediates alone.

   The table is in the functor [Int_ops_for_binary_arith] of
   Simplify_binary_primitive.v, which the Rocq text applies at seven modules
   of numbers of [Number_adjuncts], as simplify_binary_primitive.ml does.
   For each module and each of its functions [op_lhs_unknown] and
   [op_rhs_unknown] there is a statement, for every kind of integer of the
   model: on a known argument that fits the machine width, the function does
   not raise, leaves the state as it was if it returns, and its answer is
   sound at the width of that kind ([answer_is_sound]): an answer [Exactly],
   [The_other_side] or [Invalid] is right for the model's [eval_int_arith]
   at every unknown argument in range.

   Each statement assumes four contracts, on [Num.zero], [Num.one],
   [Num.minus_one] and [Num.equal] of the module's numbers. The machine
   width, the integer that a number stands for and the numbers that fit the
   machine width are parameters. The statements are for every kind because
   decl/ declares the kind of each module ([standard_int_kind]) as a
   parameter. The widths are the model's, which are those of a 64-bit
   target. *)

From Stdlib Require Import ZArith Bool.
From OxCamlFlambda2 Require Import FlambdaKindModel FlambdaPrimitiveModel
  FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From Simplify Require Import Port_monad Kit_laws.
From Simplify Require Simplify_binary_primitive.
From Simplify.decl Require Flambda_primitive Number_adjuncts
  Target_system.
From SimplifyAgainstModel Require Export FlambdaPortIntArithTableSpec.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The statements over any numbers and any table                          *)
(* ======================================================================== *)

(* The two statements over any type of numbers with its constants 0, 1
   and -1 and its test of equality, any table over those numbers, and a
   width of the model. Their premises and conclusion are those of
   [op_lhs_unknown_statement] and [op_rhs_unknown_statement] of
   FlambdaPortIntArithTableSpec.v. *)
Section Any_table.

  Variable num : Type.
  Variable width : Z.
  Variable zero one minus_one : Target_system.Machine_width.t -> M num.
  Variable equal : num -> num -> M bool.
  Variable table :
    Target_system.Machine_width.t -> P.binary_int_arith_op -> num ->
    M (answer num).

  (* The known number is the right argument. *)
  Definition lhs_unknown_table_sound : Prop :=
    forall (machine_width : Target_system.Machine_width.t)
      (value : num -> Z) (compatible : num -> Prop),
      constant_reads_as value compatible (zero machine_width) 0 ->
      constant_reads_as value compatible (one machine_width) 1 ->
      constant_reads_as value compatible (minus_one machine_width) (-1) ->
      tests_equality value compatible equal ->
      forall (op : P.binary_int_arith_op) (rhs : num),
        (* CR-someday mshinwell: The left-unknown table is covered only
           when the known right argument satisfies [compatible]. *)
        compatible rhs ->
        pure_if_returns (table machine_width op rhs)
          (fun a =>
             answer_is_sound width value a
               (fun j =>
                  eval_int_arith width (int_arith_op_of_port op) j
                    (value rhs))).

  (* The known number is the left argument. *)
  Definition rhs_unknown_table_sound : Prop :=
    forall (machine_width : Target_system.Machine_width.t)
      (value : num -> Z) (compatible : num -> Prop),
      constant_reads_as value compatible (zero machine_width) 0 ->
      constant_reads_as value compatible (one machine_width) 1 ->
      constant_reads_as value compatible (minus_one machine_width) (-1) ->
      tests_equality value compatible equal ->
      forall (op : P.binary_int_arith_op) (lhs : num),
        (* CR-someday mshinwell: The right-unknown table is covered only
           when the known left argument satisfies [compatible]. *)
        compatible lhs ->
        pure_if_returns (table machine_width op lhs)
          (fun a =>
             answer_is_sound width value a
               (fun j =>
                  eval_int_arith width (int_arith_op_of_port op)
                    (value lhs) j)).

End Any_table.

(* ======================================================================== *)
(* The seven tables of the Rocq text                                      *)
(* ======================================================================== *)

(* The seven tables under short names. [Tagged] is defined in
   FlambdaPortIntArithTableSpec.v. *)
Module Ops_tagged := Tagged.
Module Ops_naked :=
  Simplify.Simplify_binary_primitive
    .Int_ops_for_binary_arith_naked_immediate.
Module Ops_int8 :=
  Simplify.Simplify_binary_primitive
    .Int_ops_for_binary_arith_int8.
Module Ops_int16 :=
  Simplify.Simplify_binary_primitive
    .Int_ops_for_binary_arith_int16.
Module Ops_int32 :=
  Simplify.Simplify_binary_primitive
    .Int_ops_for_binary_arith_int32.
Module Ops_int64 :=
  Simplify.Simplify_binary_primitive
    .Int_ops_for_binary_arith_int64.
Module Ops_nativeint :=
  Simplify.Simplify_binary_primitive
    .Int_ops_for_binary_arith_nativeint.

(* The fourteen statements: for each table, [lhs_unknown_table_sound] and
   [rhs_unknown_table_sound] at its module of numbers, at the width of
   every kind. Each comment below names the kind that number_adjuncts.ml
   gives the module of numbers. *)

(* [Int_ops_for_binary_arith_tagged_immediate], over the numbers of
   [Number_adjuncts.For_tagged_immediates]. The compiler pairs it with
   [Standard_tagged_immediate], of 63 bits in the model. *)
Definition tagged_op_lhs_unknown_statement : Prop :=
  forall kind : standard_int,
    lhs_unknown_table_sound Ops_tagged.Num.t (int_width kind)
      Ops_tagged.Num.zero Ops_tagged.Num.one Ops_tagged.Num.minus_one
      Ops_tagged.Num.equal Ops_tagged.op_lhs_unknown.

Definition tagged_op_rhs_unknown_statement : Prop :=
  forall kind : standard_int,
    rhs_unknown_table_sound Ops_tagged.Num.t (int_width kind)
      Ops_tagged.Num.zero Ops_tagged.Num.one Ops_tagged.Num.minus_one
      Ops_tagged.Num.equal Ops_tagged.op_rhs_unknown.

(* [Int_ops_for_binary_arith_naked_immediate], over the numbers of
   [Number_adjuncts.For_naked_immediates]. The compiler pairs it with
   [Standard_naked_immediate], of 63 bits in the model. *)
Definition naked_op_lhs_unknown_statement : Prop :=
  forall kind : standard_int,
    lhs_unknown_table_sound Ops_naked.Num.t (int_width kind)
      Ops_naked.Num.zero Ops_naked.Num.one Ops_naked.Num.minus_one
      Ops_naked.Num.equal Ops_naked.op_lhs_unknown.

Definition naked_op_rhs_unknown_statement : Prop :=
  forall kind : standard_int,
    rhs_unknown_table_sound Ops_naked.Num.t (int_width kind)
      Ops_naked.Num.zero Ops_naked.Num.one Ops_naked.Num.minus_one
      Ops_naked.Num.equal Ops_naked.op_rhs_unknown.

(* [Int_ops_for_binary_arith_int8], over the numbers of
   [Number_adjuncts.For_int8s]. The compiler pairs it with
   [Standard_naked_int8], of 8 bits. *)
Definition int8_op_lhs_unknown_statement : Prop :=
  forall kind : standard_int,
    lhs_unknown_table_sound Ops_int8.Num.t (int_width kind)
      Ops_int8.Num.zero Ops_int8.Num.one Ops_int8.Num.minus_one
      Ops_int8.Num.equal Ops_int8.op_lhs_unknown.

Definition int8_op_rhs_unknown_statement : Prop :=
  forall kind : standard_int,
    rhs_unknown_table_sound Ops_int8.Num.t (int_width kind)
      Ops_int8.Num.zero Ops_int8.Num.one Ops_int8.Num.minus_one
      Ops_int8.Num.equal Ops_int8.op_rhs_unknown.

(* [Int_ops_for_binary_arith_int16], over the numbers of
   [Number_adjuncts.For_int16s]. The compiler pairs it with
   [Standard_naked_int16], of 16 bits. *)
Definition int16_op_lhs_unknown_statement : Prop :=
  forall kind : standard_int,
    lhs_unknown_table_sound Ops_int16.Num.t (int_width kind)
      Ops_int16.Num.zero Ops_int16.Num.one Ops_int16.Num.minus_one
      Ops_int16.Num.equal Ops_int16.op_lhs_unknown.

Definition int16_op_rhs_unknown_statement : Prop :=
  forall kind : standard_int,
    rhs_unknown_table_sound Ops_int16.Num.t (int_width kind)
      Ops_int16.Num.zero Ops_int16.Num.one Ops_int16.Num.minus_one
      Ops_int16.Num.equal Ops_int16.op_rhs_unknown.

(* [Int_ops_for_binary_arith_int32], over the numbers of
   [Number_adjuncts.For_int32s]. The compiler pairs it with
   [Standard_naked_int32], of 32 bits. *)
Definition int32_op_lhs_unknown_statement : Prop :=
  forall kind : standard_int,
    lhs_unknown_table_sound Ops_int32.Num.t (int_width kind)
      Ops_int32.Num.zero Ops_int32.Num.one Ops_int32.Num.minus_one
      Ops_int32.Num.equal Ops_int32.op_lhs_unknown.

Definition int32_op_rhs_unknown_statement : Prop :=
  forall kind : standard_int,
    rhs_unknown_table_sound Ops_int32.Num.t (int_width kind)
      Ops_int32.Num.zero Ops_int32.Num.one Ops_int32.Num.minus_one
      Ops_int32.Num.equal Ops_int32.op_rhs_unknown.

(* [Int_ops_for_binary_arith_int64], over the numbers of
   [Number_adjuncts.For_int64s]. The compiler pairs it with
   [Standard_naked_int64], of 64 bits. *)
Definition int64_op_lhs_unknown_statement : Prop :=
  forall kind : standard_int,
    lhs_unknown_table_sound Ops_int64.Num.t (int_width kind)
      Ops_int64.Num.zero Ops_int64.Num.one Ops_int64.Num.minus_one
      Ops_int64.Num.equal Ops_int64.op_lhs_unknown.

Definition int64_op_rhs_unknown_statement : Prop :=
  forall kind : standard_int,
    rhs_unknown_table_sound Ops_int64.Num.t (int_width kind)
      Ops_int64.Num.zero Ops_int64.Num.one Ops_int64.Num.minus_one
      Ops_int64.Num.equal Ops_int64.op_rhs_unknown.

(* [Int_ops_for_binary_arith_nativeint], over the numbers of
   [Number_adjuncts.For_nativeints]. The compiler pairs it with
   [Standard_naked_nativeint], of 64 bits in the model. *)
Definition nativeint_op_lhs_unknown_statement : Prop :=
  forall kind : standard_int,
    lhs_unknown_table_sound Ops_nativeint.Num.t (int_width kind)
      Ops_nativeint.Num.zero Ops_nativeint.Num.one Ops_nativeint.Num.minus_one
      Ops_nativeint.Num.equal Ops_nativeint.op_lhs_unknown.

Definition nativeint_op_rhs_unknown_statement : Prop :=
  forall kind : standard_int,
    rhs_unknown_table_sound Ops_nativeint.Num.t (int_width kind)
      Ops_nativeint.Num.zero Ops_nativeint.Num.one Ops_nativeint.Num.minus_one
      Ops_nativeint.Num.equal Ops_nativeint.op_rhs_unknown.

(* ======================================================================== *)
(* This file and FlambdaPortIntArithTableSpec.v                           *)
(* ======================================================================== *)

(* The two statements of FlambdaPortIntArithTableSpec.v follow from the two
   for the tagged immediates here, since the model's [tagged_width] is the
   width of the kind [Standard_tagged_immediate]. *)
Definition tagged_statements_agree_statement : Prop :=
  (tagged_op_lhs_unknown_statement -> op_lhs_unknown_statement)
  /\ (tagged_op_rhs_unknown_statement -> op_rhs_unknown_statement).
