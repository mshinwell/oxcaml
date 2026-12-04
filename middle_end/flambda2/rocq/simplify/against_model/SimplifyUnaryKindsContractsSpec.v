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


(* This file defines readings and contracts for five unary primitives.
   The statements in SimplifyUnaryKindsSpec.v use these readings and
   assume the contracts where needed. README.md explains the terms reading,
   contract, model and Rocq text of Simplify.

   Section 1 gives a reading of [Opaque_identity], [Int_arith], [Num_conv]
   between two integer kinds, [String_length] and the reinterpretation of
   a tagged integer as a naked int64, each as the model's primitive of
   that name on one argument, from the readings of SimplifyReadingsSpec.v.
   Section 2 declares [kind_contracts]: unproved claims about the kinds
   that [K.Standard_int_or_float.to_kind] and some declared constants
   give, and about the type of any naked int64. The comments cite the
   compiler lines read, under middle_end/flambda2/. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel
  FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Bound_var Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Number_adjuncts Simple.
From SimplifyAgainstModel Require Export SimplifyUnaryContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The reading                                                           *)
(* ======================================================================== *)

(* An integer kind of the compiler as the model's kind of that name. *)
Definition standard_int_of_compiler (k : K.Standard_int.t)
    : FlambdaKindModel.standard_int :=
  match k with
  | K.Standard_int.Tagged_immediate =>
    FlambdaKindModel.Standard_tagged_immediate
  | K.Standard_int.Naked_immediate =>
    FlambdaKindModel.Standard_naked_immediate
  | K.Standard_int.Naked_int8 => FlambdaKindModel.Standard_naked_int8
  | K.Standard_int.Naked_int16 => FlambdaKindModel.Standard_naked_int16
  | K.Standard_int.Naked_int32 => FlambdaKindModel.Standard_naked_int32
  | K.Standard_int.Naked_int64 => FlambdaKindModel.Standard_naked_int64
  | K.Standard_int.Naked_nativeint =>
    FlambdaKindModel.Standard_naked_nativeint
  end.

(* A kind of integer or float of the compiler as the model's integer kind
   of that name. A float kind has none: the model's [Num_conv] is between
   integers only. *)
Definition standard_int_of_int_or_float (k : K.Standard_int_or_float.t)
    : option FlambdaKindModel.standard_int :=
  match k with
  | K.Standard_int_or_float.Tagged_immediate =>
    Some FlambdaKindModel.Standard_tagged_immediate
  | K.Standard_int_or_float.Naked_immediate =>
    Some FlambdaKindModel.Standard_naked_immediate
  | K.Standard_int_or_float.Naked_int8 =>
    Some FlambdaKindModel.Standard_naked_int8
  | K.Standard_int_or_float.Naked_int16 =>
    Some FlambdaKindModel.Standard_naked_int16
  | K.Standard_int_or_float.Naked_int32 =>
    Some FlambdaKindModel.Standard_naked_int32
  | K.Standard_int_or_float.Naked_int64 =>
    Some FlambdaKindModel.Standard_naked_int64
  | K.Standard_int_or_float.Naked_nativeint =>
    Some FlambdaKindModel.Standard_naked_nativeint
  | K.Standard_int_or_float.Naked_float32
  | K.Standard_int_or_float.Naked_float =>
    None
  end.

(* The model's kind for a kind of integer or float of the compiler. *)
Definition kind_of_int_or_float (k : K.Standard_int_or_float.t)
    : FlambdaKindModel.flambda_kind :=
  match k with
  | K.Standard_int_or_float.Tagged_immediate => FlambdaKindModel.Value
  | K.Standard_int_or_float.Naked_immediate =>
    FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate
  | K.Standard_int_or_float.Naked_float32 =>
    FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_float32
  | K.Standard_int_or_float.Naked_float =>
    FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_float
  | K.Standard_int_or_float.Naked_int8 =>
    FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_int8
  | K.Standard_int_or_float.Naked_int16 =>
    FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_int16
  | K.Standard_int_or_float.Naked_int32 =>
    FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_int32
  | K.Standard_int_or_float.Naked_int64 =>
    FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_int64
  | K.Standard_int_or_float.Naked_nativeint =>
    FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_nativeint
  end.

Definition unary_int_arith_op_of_compiler (op : P.unary_int_arith_op)
    : FlambdaPrimitiveModel.unary_int_arith_op :=
  match op with
  | P.Swap_byte_endianness => FlambdaPrimitiveModel.Swap_byte_endianness
  | P.Not => FlambdaPrimitiveModel.Not
  end.

(* The model's primitive of the same name, for the five primitives of
   this file; the other unary primitives have none. It ignores the flag
   [middle_end_only] of [Opaque_identity], and whether [String_length] is
   of a string or of bytes. *)
Definition kinds_unary_of_compiler (prim : P.unary_primitive)
    : option FlambdaPrimitiveModel.unary_primitive :=
  match prim with
  | P.Opaque_identity _ kind =>
    Some (FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind))
  | P.Int_arith kind op =>
    Some
      (FlambdaPrimitiveModel.Unary_int_arith (standard_int_of_compiler kind)
         (unary_int_arith_op_of_compiler op))
  | P.Num_conv src dst =>
    match standard_int_of_int_or_float src,
          standard_int_of_int_or_float dst with
    | Some src_m, Some dst_m =>
      Some (FlambdaPrimitiveModel.Num_conv src_m dst_m)
    | _, _ => None
    end
  | P.String_length _ => Some FlambdaPrimitiveModel.String_length
  | P.Reinterpret_64_bit_word
      P.Reinterpret_64_bit_word.Tagged_int63_as_unboxed_int64 =>
    Some
      (FlambdaPrimitiveModel.Reinterpret_64_bit_word
         FlambdaPrimitiveModel.Tagged_int63_as_unboxed_int64)
  | _ => None
  end.

(* [d] is a reading of [prim]: [prim] is one of the five unary primitives
   on a simple, and [d] is the model's primitive on the simple's reading. *)
Definition kinds_primitive_reads (R : readings) (prim : P.t)
    (d : FlambdaModel.named) : Prop :=
  match prim with
  | P.Unary u arg =>
    exists (u_m : FlambdaPrimitiveModel.unary_primitive)
      (arg_m : FlambdaModel.simple),
      kinds_unary_of_compiler u = Some u_m
      /\ simple_reads R arg arg_m
      /\ d = FlambdaModel.Prim (FlambdaPrimitiveModel.Unary u_m) [arg_m]
  | _ => False
  end.

(* [d] is a reading of [term]: [term] is such a primitive, with any
   debugging information. *)
Definition kinds_term_reads (R : readings) (term : Named.t)
    (d : FlambdaModel.named) : Prop :=
  match term with
  | Simplify.decl.Flambda.Prim prim _ => kinds_primitive_reads R prim d
  | _ => False
  end.

(* The inputs of a function of Simplify on such a primitive have readings:
   [tenv] of the accumulator, [arg_m] of the argument and [d] of the term.
   This premise does not require a reading of the argument's type. *)
Definition kinds_inputs_read (R : readings) (dacc : DA.t) (term : Named.t)
    (arg : Simple.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (d : FlambdaModel.named) (arg_m : FlambdaModel.simple) : Prop :=
  accumulator_reads R dacc tenv
  /\ simple_reads R arg arg_m
  /\ kinds_term_reads R term d.

(* ======================================================================== *)
(* 2. The kinds                                                             *)
(* ======================================================================== *)

Record kind_contracts (R : readings) : Prop := {
  (* If [K.Standard_int_or_float.to_kind] returns, the model kind of its
     answer is [kind_of_int_or_float] of its input (kinds/flambda_kind.ml,
     lines 1327 to 1337). *)
  to_kind_int_or_float :
    forall k : K.Standard_int_or_float.t,
      if_returns (K.Standard_int_or_float.to_kind k)
        (fun kind => kind_of_compiler kind = kind_of_int_or_float k);
  (* The kinds of the modules of [Number_adjuncts] for the integers other
     than the tagged immediates, which [kind_is_tagged] of
     SimplifyContractsSpec.v covers (simplify/number_adjuncts.ml, lines
     372, 620, 750, 833, 924 and 1015). *)
  kind_naked_immediates :
    Simplify.decl.Number_adjuncts.For_naked_immediates
      .standard_int_or_float_kind
    = K.Standard_int_or_float.Naked_immediate;
  kind_int8s :
    Simplify.decl.Number_adjuncts.For_int8s.standard_int_or_float_kind
    = K.Standard_int_or_float.Naked_int8;
  kind_int16s :
    Simplify.decl.Number_adjuncts.For_int16s.standard_int_or_float_kind
    = K.Standard_int_or_float.Naked_int16;
  kind_int32s :
    Simplify.decl.Number_adjuncts.For_int32s.standard_int_or_float_kind
    = K.Standard_int_or_float.Naked_int32;
  kind_int64s :
    Simplify.decl.Number_adjuncts.For_int64s.standard_int_or_float_kind
    = K.Standard_int_or_float.Naked_int64;
  kind_nativeints :
    Simplify.decl.Number_adjuncts.For_nativeints
      .standard_int_or_float_kind
    = K.Standard_int_or_float.Naked_nativeint;
  (* The model's unknown type of the naked int64s is a reading of
     [T.any_naked_int64] (types/grammar/type_grammar.ml, line 4376;
     types/grammar/more_type_creators.ml, line 30, where [unknown] of that
     kind is this type). *)
  type_any_naked_int64 :
    type_reads R T.any_naked_int64
      (FlambdaTypeGrammar.unknown
         (FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_int64))
}.
