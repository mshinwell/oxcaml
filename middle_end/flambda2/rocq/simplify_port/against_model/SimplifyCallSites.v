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

(* CR mshinwell: at the commit that adds this file, 79 of its 124
   entries give a declared function a function of the Rocq text of
   Simplify that is written out, adapted, in this file: in the entry
   itself or in a definition that several entries use, with the free
   values of the function put in the entry's input. The other 45 write
   out no function of that text. The files of the text that those
   functions are from follow files of middle_end/flambda2/simplify/ and
   carry their headers. This original file has the MIT header of the
   files written for these proofs; the transcription rule gives those
   donors' LGPL 2.1/linking-exception notice. Are additional donor
   credits needed for the functions written out? *)

(* THE CALL SITES OF THE TEXT, by groups, each a module: the entries
   of [text_calls] (SimplifyTextCallsSpec.v) that are written in the
   names of a file of Simplify's Rocq text, which a module of its own
   imports. SimplifyTextCallsSpec.v gives each module a short name of
   its own and makes [text_calls] of them. Of its 124 entries, 79 give
   a declared function a function of the Rocq text that is written out,
   adapted, in this file, in the entry itself or in a definition that
   several entries use, with the free values of the function put in the
   entry's input: 79 is a number of entries, not of functions. The file
   of the text follows a file of the compiler. The other 45 write out no
   function of the text: 2 apply a function of the text; the 2 of
   [Opener_sites] are first-order instances, not call sites of the
   text; the 15 of [Text_parameters] are Parameters of the text; the 4
   of [Fuel_values] are values of the fuel; and 22 give a declared
   function a named function, declared or of the text, as the text
   gives it.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyReachedSpec
  SimplifyDeclCallsSpec SimplifyTextValuesSpec.
Require SimplifyPort.abbrev.simplify_unary_primitive.Port_abbreviations.
Require SimplifyPort.Simplify_unary_primitive.
Require SimplifyPort.Simplify_binary_primitive.
Require SimplifyPort.Rebuilt_expr SimplifyPort.Simplified_expr
  SimplifyPort.Simplify SimplifyPort.Simplify_switch_expr
  SimplifyPort.Continuation_extra_params_and_args
  SimplifyPort.unboxing.Unboxing_types SimplifyPort.flow.Flow_analysis
  SimplifyPort.flow.Control_flow_graph
  SimplifyPort.inlining.Call_site_inlining_decision
  SimplifyPort.Simplify_unary_primitive SimplifyPort.Simplify_apply_expr.
From SimplifyPort.decl Require Simplify_import Downwards_env
  Flambda2_types Option Number_adjuncts Numeric_types String
  String_info Target_ocaml_int Target_system Targetint_32_64 ListLabels
  Simple Simplified_named Flambda_kind Flambda_primitive Upwards_acc
  Bound_parameter Bound_var Bound_pattern Name_mode Bound_parameters
  Continuation Flambda Original_handlers Specialization_cost Flow
  Apply_cont_rewrite_id Downwards_acc Or_invalid Simplify_named_result
  Simplify_simple Stdlib_ Simplify_import Or_unknown Tag
  Symbol_projection Simplify_common Alloc_mode Mutability Variable_
  Simplify_primitive_result List Flambda_features Apply_cont_rewrite_id.
Require SimplifyPort.Join_points.
From SimplifyPort.decl Require Code_id Or_bottom One_continuation_use
  Continuation_use_kind Comparison_result Int_ids.
Require SimplifyPort.Simplify_expr.
From SimplifyPort.decl Require Call_site_inlining_decision_type
  Flambda_arity Loopify_state.

(* THE CALL SITES OF THE UNARY PRIMITIVES, in the Known_result
   branches of Unary_int_arith (Set_.map at [swap_byte_endianness] and
   [not_], at the 7 integer modules), of
   Make_simplify_int_conv.simplify_For_kind_result (Set_.fold, at each
   module and each kind of result), of [simplify_string_length] and of
   the reinterpretation of a tagged int63 as an int64; in the names of
   Simplify_unary_primitive.v. *)
Module Unary_sites.
Import SimplifyPort.decl.Simplify_import
  SimplifyPort.abbrev.simplify_unary_primitive.Port_abbreviations.
Module NA := SimplifyPort.decl.Number_adjuncts.
Definition text_calls_unary (c : call) : Prop :=
  c = mk_call _ _
      (fun p : NA.For_tagged_immediates.Num.Set_.t =>
         NA.For_tagged_immediates.Num.Set_.map
           NA.For_tagged_immediates.Num.swap_byte_endianness p)
  \/ c = mk_call _ _
      (fun p : NA.For_tagged_immediates.Num.Set_.t =>
         NA.For_tagged_immediates.Num.Set_.map
           NA.For_tagged_immediates.Num.not_ p)
  \/ c = mk_call _ _
      (fun p : NA.For_naked_immediates.Num.Set_.t =>
         NA.For_naked_immediates.Num.Set_.map
           NA.For_naked_immediates.Num.swap_byte_endianness p)
  \/ c = mk_call _ _
      (fun p : NA.For_naked_immediates.Num.Set_.t =>
         NA.For_naked_immediates.Num.Set_.map
           NA.For_naked_immediates.Num.not_ p)
  \/ c = mk_call _ _
      (fun p : NA.For_int8s.Num.Set_.t =>
         NA.For_int8s.Num.Set_.map NA.For_int8s.Num.swap_byte_endianness p)
  \/ c = mk_call _ _
      (fun p : NA.For_int8s.Num.Set_.t =>
         NA.For_int8s.Num.Set_.map NA.For_int8s.Num.not_ p)
  \/ c = mk_call _ _
      (fun p : NA.For_int16s.Num.Set_.t =>
         NA.For_int16s.Num.Set_.map NA.For_int16s.Num.swap_byte_endianness p)
  \/ c = mk_call _ _
      (fun p : NA.For_int16s.Num.Set_.t =>
         NA.For_int16s.Num.Set_.map NA.For_int16s.Num.not_ p)
  \/ c = mk_call _ _
      (fun p : NA.For_int32s.Num.Set_.t =>
         NA.For_int32s.Num.Set_.map NA.For_int32s.Num.swap_byte_endianness p)
  \/ c = mk_call _ _
      (fun p : NA.For_int32s.Num.Set_.t =>
         NA.For_int32s.Num.Set_.map NA.For_int32s.Num.not_ p)
  \/ c = mk_call _ _
      (fun p : NA.For_int64s.Num.Set_.t =>
         NA.For_int64s.Num.Set_.map NA.For_int64s.Num.swap_byte_endianness p)
  \/ c = mk_call _ _
      (fun p : NA.For_int64s.Num.Set_.t =>
         NA.For_int64s.Num.Set_.map NA.For_int64s.Num.not_ p)
  \/ c = mk_call _ _
      (fun p : NA.For_nativeints.Num.Set_.t =>
         NA.For_nativeints.Num.Set_.map
           NA.For_nativeints.Num.swap_byte_endianness p)
  \/ c = mk_call _ _
      (fun p : NA.For_nativeints.Num.Set_.t =>
         NA.For_nativeints.Num.Set_.map NA.For_nativeints.Num.not_ p)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t *
        NA.For_tagged_immediates.Num.Set_.t =>
         NA.For_tagged_immediates.Num.Set_.fold (fun n r => let! v := (fun t
           => NA.For_tagged_immediates.Num.to_immediate t (F p)) n in
           Target_ocaml_int.Set_.add v r) (S p) Target_ocaml_int.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_tagged_immediates.Num.Set_.t =>
         NA.For_tagged_immediates.Num.Set_.fold (fun n r => let! v :=
           (NA.For_tagged_immediates.Num.to_naked_float32) n in
           Float32.Set_.add v r) p Float32.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_tagged_immediates.Num.Set_.t =>
         NA.For_tagged_immediates.Num.Set_.fold (fun n r => let! v :=
           (NA.For_tagged_immediates.Num.to_naked_float) n in Float.Set_.add
           v r) p Float.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_tagged_immediates.Num.Set_.t =>
         NA.For_tagged_immediates.Num.Set_.fold (fun n r => let! v :=
           (NA.For_tagged_immediates.Num.to_naked_int8) n in
           Numeric_types.Int8.Set_.add v r) p Numeric_types.Int8.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_tagged_immediates.Num.Set_.t =>
         NA.For_tagged_immediates.Num.Set_.fold (fun n r => let! v :=
           (NA.For_tagged_immediates.Num.to_naked_int16) n in
           Numeric_types.Int16.Set_.add v r) p Numeric_types.Int16.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_tagged_immediates.Num.Set_.t =>
         NA.For_tagged_immediates.Num.Set_.fold (fun n r => let! v :=
           (NA.For_tagged_immediates.Num.to_naked_int32) n in Int32.Set_.add
           v r) p Int32.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_tagged_immediates.Num.Set_.t =>
         NA.For_tagged_immediates.Num.Set_.fold (fun n r => let! v :=
           (NA.For_tagged_immediates.Num.to_naked_int64) n in Int64.Set_.add
           v r) p Int64.Set_.empty)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t *
        NA.For_tagged_immediates.Num.Set_.t =>
         NA.For_tagged_immediates.Num.Set_.fold (fun n r => let! v := (fun n
           => NA.For_tagged_immediates.Num.to_naked_nativeint n (F p)) n in
           Targetint_32_64.Set_.add v r) (S p) Targetint_32_64.Set_.empty)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t *
        NA.For_naked_immediates.Num.Set_.t =>
         NA.For_naked_immediates.Num.Set_.fold (fun n r => let! v := (fun t
           => NA.For_naked_immediates.Num.to_immediate t (F p)) n in
           Target_ocaml_int.Set_.add v r) (S p) Target_ocaml_int.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_naked_immediates.Num.Set_.t =>
         NA.For_naked_immediates.Num.Set_.fold (fun n r => let! v :=
           (NA.For_naked_immediates.Num.to_naked_float32) n in
           Float32.Set_.add v r) p Float32.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_naked_immediates.Num.Set_.t =>
         NA.For_naked_immediates.Num.Set_.fold (fun n r => let! v :=
           (NA.For_naked_immediates.Num.to_naked_float) n in Float.Set_.add v
           r) p Float.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_naked_immediates.Num.Set_.t =>
         NA.For_naked_immediates.Num.Set_.fold (fun n r => let! v :=
           (NA.For_naked_immediates.Num.to_naked_int8) n in
           Numeric_types.Int8.Set_.add v r) p Numeric_types.Int8.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_naked_immediates.Num.Set_.t =>
         NA.For_naked_immediates.Num.Set_.fold (fun n r => let! v :=
           (NA.For_naked_immediates.Num.to_naked_int16) n in
           Numeric_types.Int16.Set_.add v r) p Numeric_types.Int16.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_naked_immediates.Num.Set_.t =>
         NA.For_naked_immediates.Num.Set_.fold (fun n r => let! v :=
           (NA.For_naked_immediates.Num.to_naked_int32) n in Int32.Set_.add v
           r) p Int32.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_naked_immediates.Num.Set_.t =>
         NA.For_naked_immediates.Num.Set_.fold (fun n r => let! v :=
           (NA.For_naked_immediates.Num.to_naked_int64) n in Int64.Set_.add v
           r) p Int64.Set_.empty)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t *
        NA.For_naked_immediates.Num.Set_.t =>
         NA.For_naked_immediates.Num.Set_.fold (fun n r => let! v := (fun n
           => NA.For_naked_immediates.Num.to_naked_nativeint n (F p)) n in
           Targetint_32_64.Set_.add v r) (S p) Targetint_32_64.Set_.empty)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t * NA.For_int8s.Num.Set_.t =>
         NA.For_int8s.Num.Set_.fold (fun n r => let! v := (fun t =>
           NA.For_int8s.Num.to_immediate t (F p)) n in
           Target_ocaml_int.Set_.add v r) (S p) Target_ocaml_int.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int8s.Num.Set_.t =>
         NA.For_int8s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int8s.Num.to_naked_float32) n in Float32.Set_.add v r) p
           Float32.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int8s.Num.Set_.t =>
         NA.For_int8s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int8s.Num.to_naked_float) n in Float.Set_.add v r) p
           Float.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int8s.Num.Set_.t =>
         NA.For_int8s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int8s.Num.to_naked_int8) n in Numeric_types.Int8.Set_.add
           v r) p Numeric_types.Int8.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int8s.Num.Set_.t =>
         NA.For_int8s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int8s.Num.to_naked_int16) n in
           Numeric_types.Int16.Set_.add v r) p Numeric_types.Int16.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int8s.Num.Set_.t =>
         NA.For_int8s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int8s.Num.to_naked_int32) n in Int32.Set_.add v r) p
           Int32.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int8s.Num.Set_.t =>
         NA.For_int8s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int8s.Num.to_naked_int64) n in Int64.Set_.add v r) p
           Int64.Set_.empty)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t * NA.For_int8s.Num.Set_.t =>
         NA.For_int8s.Num.Set_.fold (fun n r => let! v := (fun n =>
           NA.For_int8s.Num.to_naked_nativeint n (F p)) n in
           Targetint_32_64.Set_.add v r) (S p) Targetint_32_64.Set_.empty)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t * NA.For_int16s.Num.Set_.t =>
         NA.For_int16s.Num.Set_.fold (fun n r => let! v := (fun t =>
           NA.For_int16s.Num.to_immediate t (F p)) n in
           Target_ocaml_int.Set_.add v r) (S p) Target_ocaml_int.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int16s.Num.Set_.t =>
         NA.For_int16s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int16s.Num.to_naked_float32) n in Float32.Set_.add v r) p
           Float32.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int16s.Num.Set_.t =>
         NA.For_int16s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int16s.Num.to_naked_float) n in Float.Set_.add v r) p
           Float.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int16s.Num.Set_.t =>
         NA.For_int16s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int16s.Num.to_naked_int8) n in Numeric_types.Int8.Set_.add
           v r) p Numeric_types.Int8.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int16s.Num.Set_.t =>
         NA.For_int16s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int16s.Num.to_naked_int16) n in
           Numeric_types.Int16.Set_.add v r) p Numeric_types.Int16.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int16s.Num.Set_.t =>
         NA.For_int16s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int16s.Num.to_naked_int32) n in Int32.Set_.add v r) p
           Int32.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int16s.Num.Set_.t =>
         NA.For_int16s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int16s.Num.to_naked_int64) n in Int64.Set_.add v r) p
           Int64.Set_.empty)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t * NA.For_int16s.Num.Set_.t =>
         NA.For_int16s.Num.Set_.fold (fun n r => let! v := (fun n =>
           NA.For_int16s.Num.to_naked_nativeint n (F p)) n in
           Targetint_32_64.Set_.add v r) (S p) Targetint_32_64.Set_.empty)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t * NA.For_int32s.Num.Set_.t =>
         NA.For_int32s.Num.Set_.fold (fun n r => let! v := (fun t =>
           NA.For_int32s.Num.to_immediate t (F p)) n in
           Target_ocaml_int.Set_.add v r) (S p) Target_ocaml_int.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int32s.Num.Set_.t =>
         NA.For_int32s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int32s.Num.to_naked_float32) n in Float32.Set_.add v r) p
           Float32.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int32s.Num.Set_.t =>
         NA.For_int32s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int32s.Num.to_naked_float) n in Float.Set_.add v r) p
           Float.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int32s.Num.Set_.t =>
         NA.For_int32s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int32s.Num.to_naked_int8) n in Numeric_types.Int8.Set_.add
           v r) p Numeric_types.Int8.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int32s.Num.Set_.t =>
         NA.For_int32s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int32s.Num.to_naked_int16) n in
           Numeric_types.Int16.Set_.add v r) p Numeric_types.Int16.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int32s.Num.Set_.t =>
         NA.For_int32s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int32s.Num.to_naked_int32) n in Int32.Set_.add v r) p
           Int32.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int32s.Num.Set_.t =>
         NA.For_int32s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int32s.Num.to_naked_int64) n in Int64.Set_.add v r) p
           Int64.Set_.empty)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t * NA.For_int32s.Num.Set_.t =>
         NA.For_int32s.Num.Set_.fold (fun n r => let! v := (fun n =>
           NA.For_int32s.Num.to_naked_nativeint n (F p)) n in
           Targetint_32_64.Set_.add v r) (S p) Targetint_32_64.Set_.empty)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t * NA.For_int64s.Num.Set_.t =>
         NA.For_int64s.Num.Set_.fold (fun n r => let! v := (fun t =>
           NA.For_int64s.Num.to_immediate t (F p)) n in
           Target_ocaml_int.Set_.add v r) (S p) Target_ocaml_int.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int64s.Num.Set_.t =>
         NA.For_int64s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int64s.Num.to_naked_float32) n in Float32.Set_.add v r) p
           Float32.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int64s.Num.Set_.t =>
         NA.For_int64s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int64s.Num.to_naked_float) n in Float.Set_.add v r) p
           Float.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int64s.Num.Set_.t =>
         NA.For_int64s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int64s.Num.to_naked_int8) n in Numeric_types.Int8.Set_.add
           v r) p Numeric_types.Int8.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int64s.Num.Set_.t =>
         NA.For_int64s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int64s.Num.to_naked_int16) n in
           Numeric_types.Int16.Set_.add v r) p Numeric_types.Int16.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int64s.Num.Set_.t =>
         NA.For_int64s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int64s.Num.to_naked_int32) n in Int32.Set_.add v r) p
           Int32.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_int64s.Num.Set_.t =>
         NA.For_int64s.Num.Set_.fold (fun n r => let! v :=
           (NA.For_int64s.Num.to_naked_int64) n in Int64.Set_.add v r) p
           Int64.Set_.empty)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t * NA.For_int64s.Num.Set_.t =>
         NA.For_int64s.Num.Set_.fold (fun n r => let! v := (fun n =>
           NA.For_int64s.Num.to_naked_nativeint n (F p)) n in
           Targetint_32_64.Set_.add v r) (S p) Targetint_32_64.Set_.empty)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t * NA.For_nativeints.Num.Set_.t =>
         NA.For_nativeints.Num.Set_.fold (fun n r => let! v := (fun t =>
           NA.For_nativeints.Num.to_immediate t (F p)) n in
           Target_ocaml_int.Set_.add v r) (S p) Target_ocaml_int.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_nativeints.Num.Set_.t =>
         NA.For_nativeints.Num.Set_.fold (fun n r => let! v :=
           (NA.For_nativeints.Num.to_naked_float32) n in Float32.Set_.add v
           r) p Float32.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_nativeints.Num.Set_.t =>
         NA.For_nativeints.Num.Set_.fold (fun n r => let! v :=
           (NA.For_nativeints.Num.to_naked_float) n in Float.Set_.add v r) p
           Float.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_nativeints.Num.Set_.t =>
         NA.For_nativeints.Num.Set_.fold (fun n r => let! v :=
           (NA.For_nativeints.Num.to_naked_int8) n in
           Numeric_types.Int8.Set_.add v r) p Numeric_types.Int8.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_nativeints.Num.Set_.t =>
         NA.For_nativeints.Num.Set_.fold (fun n r => let! v :=
           (NA.For_nativeints.Num.to_naked_int16) n in
           Numeric_types.Int16.Set_.add v r) p Numeric_types.Int16.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_nativeints.Num.Set_.t =>
         NA.For_nativeints.Num.Set_.fold (fun n r => let! v :=
           (NA.For_nativeints.Num.to_naked_int32) n in Int32.Set_.add v r) p
           Int32.Set_.empty)
  \/ c = mk_call _ _
      (fun p : NA.For_nativeints.Num.Set_.t =>
         NA.For_nativeints.Num.Set_.fold (fun n r => let! v :=
           (NA.For_nativeints.Num.to_naked_int64) n in Int64.Set_.add v r) p
           Int64.Set_.empty)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t * NA.For_nativeints.Num.Set_.t =>
         NA.For_nativeints.Num.Set_.fold (fun n r => let! v := (fun n =>
           NA.For_nativeints.Num.to_naked_nativeint n (F p)) n in
           Targetint_32_64.Set_.add v r) (S p) Targetint_32_64.Set_.empty)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t * String_info.Set_.t =>
         String_info.Set_.fold (fun str lengths => let! l := String.length
           str in let! i := Target_ocaml_int.of_int (F p) l in
           Target_ocaml_int.Set_.add i lengths) (S p)
           Target_ocaml_int.Set_.empty)
  \/ c = mk_call _ _
      (fun p : Target_system.Machine_width.t * Target_ocaml_int.Set_.t =>
         Target_ocaml_int.Set_.fold
           (fun src dst =>
              let! tmp1 :=
                (fun (_ : Target_system.Machine_width.t) i =>
                   let! tmp1 := Target_ocaml_int.to_int64 i in
                   let! tmp2 :=
                     Int64.mul tmp1
                       SimplifyPort.Simplify_unary_primitive.int64_2L in
                   Int64.add tmp2
                     SimplifyPort.Simplify_unary_primitive.int64_1L)
                  (F p) src in
              Int64.Set_.add tmp1 dst)
           (S p) Int64.Set_.empty)
  (* DA.map_denv in [simplify_relational_primitive],
     Simplify_unary_primitive.v 334 to 348 (the compiler's 218 to
     235), at its two calls, 357 to 358 ([TE.add_is_int_relation]) and
     409 to 411 ([TE.add_get_tag_relation]), the relation put in; its
     free values [result_var] and [scrutinee]; on
     ((dacc, result_var), scrutinee). *)
  \/ c = mk_call _ _
      (fun p : DA.t * Bound_var.t * Simple.t =>
         DA.map_denv (F (F p))
           (fun denv =>
              let* denv :=
                DE.define_variable denv (S (F p)) K.naked_immediate in
              DE.map_typing_env denv
                (fun tenv =>
                   let! tmp1 := Bound_var.var (S (F p)) in
                   let! tmp2 := Name.var tmp1 in
                   TE.add_is_int_relation tenv tmp2 (S p))))
  \/ c = mk_call _ _
      (fun p : DA.t * Bound_var.t * Simple.t =>
         DA.map_denv (F (F p))
           (fun denv =>
              let* denv :=
                DE.define_variable denv (S (F p)) K.naked_immediate in
              DE.map_typing_env denv
                (fun tenv =>
                   let! tmp1 := Bound_var.var (S (F p)) in
                   let! tmp2 := Name.var tmp1 in
                   TE.add_get_tag_relation tenv tmp2 (S p)))).
End Unary_sites.

(* THE CALL SITES OF THE APPLY_CONT EXPRESSIONS, in the names of
   Simplify_apply_cont_expr.v. *)
Module Apply_cont_sites.
Import SimplifyPort.decl.Simplify_import.
(* The declared modules by their full names: a short name may be a
   module of the text. *)
Module SN := SimplifyPort.decl.Simplified_named.
Module Smp := SimplifyPort.decl.Simple.
Module BVr := SimplifyPort.decl.Bound_var.
Module BPn := SimplifyPort.decl.Bound_pattern.
Module NM := SimplifyPort.decl.Name_mode.
Module LL := SimplifyPort.decl.ListLabels.
Definition text_calls_apply_cont (c : call) : Prop :=
  (* ListLabels.map2 in [inline_linearly_used_continuation],
     Simplify_apply_cont_expr.v 72 to 94 of Simplify's Rocq text: the text's
     function, on its free value [uacc]; on ((uacc, params), args). *)
  c = mk_call _ _
    ((fun p : SimplifyPort.decl.Upwards_acc.t
                 * list SimplifyPort.decl.Bound_parameter.t * list Smp.t =>
           LL.map2
             (fun (param : BP.t) (arg : Smp.t) =>
                let* '(param_var, param_uid) := BP.var_and_uid param in
                let* named := Named.create_simple arg in
                let! tmp1 := Smp.var param_var in
                let! tmp2 := Smp.equal arg tmp1 in
                if tmp2
                then ret (SN.Delete_binding (Some named))
                else
                  let* let_bound :=
                    let! tmp1 := BVr.create param_var param_uid NM.normal in
                    BPn.singleton tmp1
                  in
                  let* machine_width :=
                    let! tmp1 := UA.uenv (F (F p)) in
                    UE.machine_width tmp1
                  in
                  let! tmp1 := SN.create machine_width named in
                  ret (SN.Keep_binding let_bound tmp1 (Some named)))
             (S (F p)) (S p))
     : _ -> M (list SN.binding_to_place)).
End Apply_cont_sites.

(* THE CALL SITES OF THE ARITHMETIC OF TAGGED IMMEDIATES, at
   Binary_int_arith_tagged_immediate, Simplify_binary_primitive.v of
   Simplify's Rocq text: (a) the fold of the pairs, 706 to 718; (b) and (c)
   the folds of one side, 731 to 735 and 744 to 748, at the function that
   [simplify_only_one_side_known] (562 to 652) gives them, written once
   ([one_side_function]). *)
Module Arith_tagged_sites.
Module SBP := SimplifyPort.Simplify_binary_primitive.
Module AT := SBP.Int_ops_for_binary_arith_tagged_immediate.
Module BA := SBP.Binary_int_arith_tagged_immediate.
Module ATR := SBP.Binary_int_arith_tagged_immediate.Possible_result.
Module DE := SimplifyPort.decl.Downwards_env.
Module K := SimplifyPort.decl.Flambda_kind.
Module P := SimplifyPort.decl.Flambda_primitive.
Module Simple := SimplifyPort.decl.Simple.
Module TS := SimplifyPort.decl.Target_system.

(* (a) 706 to 718 at Binary_int_arith_tagged_immediate: on
   ((denv, op), all_pairs). *)
Definition arith_pairs_fold : call :=
  mk_call _ _
    (fun p =>
       AT.Pair.Set_.fold
         (fun '(i1, i2) possible_results =>
            let* machine_width := DE.machine_width (F (F p)) in
            let! tmp7 := AT.op machine_width (S (F p)) i1 i2 in
            match tmp7 with
            | None => ret possible_results
            | Some result =>
                ATR.Set_.add (ATR.Exactly result) possible_results
            end)
         (S p) ATR.Set_.empty).

(* The function that simplify_only_one_side_known (572 to 652) gives
   its folder, on its free values. *)
Definition one_side_function (denv : DE.t) (other_side : Simple.t)
    (op : AT.Num.t
          -> M (SBP.binary_arith_outcome_for_one_side_only AT.Result.t))
    (i : AT.Num.t) (possible_results : option ATR.Set_.t)
    : M (option ATR.Set_.t) :=
  match possible_results with
  | None => ret None
  | Some possible_results =>
    let! tmp1 := op i in
    match tmp1 with
    | SBP.Exactly result =>
      let! tmp2 := ATR.Set_.add (ATR.Exactly result) possible_results in
      ret (Some tmp2)
    | SBP.The_other_side =>
      let! tmp2 := ATR.Set_.add (ATR.Simple other_side) possible_results in
      ret (Some tmp2)
    | SBP.Negation_of_the_other_side =>
      let* standard_int_kind :=
        match AT.arg_kind with
        | K.Standard_int_or_float.Tagged_immediate =>
          ret K.Standard_int.Tagged_immediate
        | K.Standard_int_or_float.Naked_immediate =>
          ret K.Standard_int.Naked_immediate
        | K.Standard_int_or_float.Naked_int8 =>
          ret K.Standard_int.Naked_int8
        | K.Standard_int_or_float.Naked_int16 =>
          ret K.Standard_int.Naked_int16
        | K.Standard_int_or_float.Naked_int32 =>
          ret K.Standard_int.Naked_int32
        | K.Standard_int_or_float.Naked_int64 =>
          ret K.Standard_int.Naked_int64
        | K.Standard_int_or_float.Naked_nativeint =>
          ret K.Standard_int.Naked_nativeint
        | K.Standard_int_or_float.Naked_float
        | K.Standard_int_or_float.Naked_float32 =>
          fatal_error
            ("Cannot use [Negation_of_the_other_side] with floats; "
             ++ "use the float version instead")%string
        end
      in
      let* machine_width := DE.machine_width denv in
      let* zero :=
        let! tmp2 := K.Standard_int.to_kind standard_int_kind in
        Simple.const_int_of_kind machine_width tmp2 0%Z
      in
      let& prim :=
        P.Binary (P.Int_arith_ standard_int_kind P.Sub) zero other_side
      in
      let! tmp3 := ATR.Set_.add (ATR.Prim prim) possible_results in
      ret (Some tmp3)
    | SBP.Bitwise_not_of_the_other_side kind =>
      let& prim := P.Unary (P.Int_arith kind P.Not) other_side in
      let! tmp2 := ATR.Set_.add (ATR.Prim prim) possible_results in
      ret (Some tmp2)
    | SBP.Float_negation_of_the_other_side width =>
      let& prim := P.Unary (P.Float_arith width P.Neg) other_side in
      let! tmp2 := ATR.Set_.add (ATR.Prim prim) possible_results in
      ret (Some tmp2)
    | SBP.Cannot_simplify => ret None
    | SBP.Invalid => ret (Some possible_results)
    end
  end.

(* (b) 731 to 735 (the right side unknown): on
   ((((denv, arg2), machine_width), op), nums1). *)
Definition arith_rhs_unknown_fold : call :=
  mk_call _ _
    (fun p =>
       AT.Lhs.Set_.fold
         (one_side_function (F (F (F (F p)))) (S (F (F (F p))))
            (fun i => AT.op_rhs_unknown (S (F (F p))) (S (F p)) i))
         (S p) (Some ATR.Set_.empty)).

(* (c) 744 to 748 (the left side unknown): on
   ((((denv, arg1), machine_width), op), nums2). *)
Definition arith_lhs_unknown_fold : call :=
  mk_call _ _
    (fun p =>
       AT.Rhs.Set_.fold
         (one_side_function (F (F (F (F p)))) (S (F (F (F p))))
            (fun i => AT.op_lhs_unknown (S (F (F p))) (S (F p)) i))
         (S p) (Some ATR.Set_.empty)).

Definition text_calls_arith_tagged (c : call) : Prop :=
  c = arith_pairs_fold \/ c = arith_rhs_unknown_fold
  \/ c = arith_lhs_unknown_fold.
End Arith_tagged_sites.

(* THE OPENERS OF A NON-RECURSIVE LET_CONT, by their first-order
   instances: the opening of the binder of the continuation and of the
   binder of the parameters, each with the function that returns what
   it is given. SimplifyLetContToBodyTraceSpec.v has the two openings
   of [split_non_recursive_let_cont] in this form ([open_cont_text],
   [open_params_text]). *)
Module Opener_sites.
(* A CALL THAT MAKES SOMETHING AND GIVES IT TO A FUNCTION ([op], at
   every type of answers): its FIRST-ORDER INSTANCE is the call with
   the function that returns what it is given. *)
Definition instance {A : Type} (op : forall B : Type, (A -> M B) -> M B)
    : M A :=
  op A (fun a => ret a).

(* THE TWO OPENINGS OF A NON-RECURSIVE [Let_cont], and their
   first-order instances as calls of the list of the reached set. *)
Definition open_let_cont
    (handler : SimplifyPort.decl.Flambda.Non_recursive_let_cont_handler.t)
    (B : Type)
    (f : SimplifyPort.decl.Continuation.t * SimplifyPort.decl.Flambda.Expr.t ->
         M B) : M B :=
  SimplifyPort.decl.Flambda.Non_recursive_let_cont_handler.pattern_match
    handler (fun cont body => f (cont, body)).

Definition open_handler
    (ch : SimplifyPort.decl.Flambda.Continuation_handler.t) (B : Type)
    (f : SimplifyPort.decl.Bound_parameters.t
         * SimplifyPort.decl.Flambda.Expr.t -> M B) : M B :=
  SimplifyPort.decl.Flambda.Continuation_handler.pattern_match ch
    (fun params handler_expr => f (params, handler_expr)).

Definition open_let_cont_call : call :=
  mk_call _ _ (fun handler => instance (open_let_cont handler)).

Definition open_handler_call : call :=
  mk_call _ _ (fun ch => instance (open_handler ch)).

Definition text_calls_openers (c : call) : Prop :=
  c = open_let_cont_call \/ c = open_handler_call.
End Opener_sites.

(* THE CALL SITES OF A NON-RECURSIVE LET_CONT, Simplify_let_cont_expr.v
   of Simplify's Rocq text, by the declared names. *)
Module Let_cont_sites.
Module DE := SimplifyPort.decl.Downwards_env.
Module DA := SimplifyPort.decl.Downwards_acc.
Module SC := SimplifyPort.decl.Specialization_cost.
Definition text_calls_let_cont (c : call) : Prop :=
  (* DE.map_specialization_cost, line 2596, at the declared
     Specialization_cost.add_continuations given its first two
     arguments (2593 to 2595); its free values the flag and the
     handlers; on ((flag, handlers), denv). *)
  c = mk_call _ _
    ((fun p : bool * SimplifyPort.decl.Original_handlers.t * DE.t =>
           DE.map_specialization_cost
             (SC.add_continuations (F (F p)) (S (F p))) (S p))
     : _ -> M DE.t)
  (* DA.map_denv, line 2702, at the declared
     DE.set_has_seen_a_non_liftable_continuation; on dacc. *)
  \/ c = mk_call _ _
    ((fun dacc : DA.t =>
           DA.map_denv dacc DE.set_has_seen_a_non_liftable_continuation)
     : _ -> M DA.t).
End Let_cont_sites.

(* THE CALL SITES OF THE WAY DOWN OF AN APPLY_CONT,
   Simplify_apply_cont_expr.v of Simplify's Rocq text, by the declared names. *)
Module Apply_cont_down_sites.
Module DA := SimplifyPort.decl.Downwards_acc.
Module ACd := SimplifyPort.decl.Flambda.Apply_cont.
Definition text_calls_apply_cont_down (c : call) : Prop :=
  (* DA.map_flow_acc, lines 262 to 268 (the compiler's 188 to 195), at
     the text's function [record_args_for_data_flow], on its free
     values [apply_cont], [rewrite_id] and [args]; on
     (((dacc, apply_cont), rewrite_id), args). *)
  c = mk_call _ _
    ((fun p : DA.t * ACd.t * SimplifyPort.decl.Apply_cont_rewrite_id.t
                 * list SimplifyPort.decl.Simple.t =>
           DA.map_flow_acc (F (F (F p)))
             (fun data_flow =>
                let! tmp1 := ACd.continuation (S (F (F p))) in
                SimplifyPort.decl.Flow.Acc.add_apply_cont_args (S (F p)) tmp1
                  (S p) data_flow))
     : _ -> M DA.t).
End Apply_cont_down_sites.

(* THE CALL SITES OF THE ARM OF A PRIMITIVE OF [simplify_named0],
   Simplify_named.v of Simplify's Rocq text (the compiler's simplify_named.ml
   95 to 185), by the declared names. *)
Module Named_sites.
Module DA := SimplifyPort.decl.Downwards_acc.
Module DE := SimplifyPort.decl.Downwards_env.
Module P := SimplifyPort.decl.Flambda_primitive.
Module BPt := SimplifyPort.decl.Bound_pattern.
Module BV := SimplifyPort.decl.Bound_var.
Module NM := SimplifyPort.decl.Name_mode.
Module SdN := SimplifyPort.decl.Simplified_named.
Module SNR := SimplifyPort.decl.Simplify_named_result.
Module SS := SimplifyPort.decl.Simplify_simple.
Definition text_calls_named (c : call) : Prop :=
  (* DA.map_denv, lines 176 to 180 (the compiler's 126 to 131), at
     DE.map_specialization_cost of the declared
     Specialization_cost.add_prim given [bound_var] and [prim] (each
     made by [papp], which is [ret]); on ((dacc, bound_var), prim). *)
  c = mk_call _ _
    ((fun p =>
           DA.map_denv (F (F p))
             (DE.map_specialization_cost
                (SimplifyPort.decl.Specialization_cost.add_prim (S (F p))
                   (S p))))
     : (DA.t * BV.t * P.t) -> M DA.t)
  (* P.map_args, lines 150 to 157 (the compiler's 105 to 109), at the
     text's function of [dacc] and [min_name_mode]; on
     ((dacc, min_name_mode), prim). *)
  \/ c = mk_call _ _
    ((fun p =>
           P.map_args
             (fun simple =>
                let! tmp2 := SS.simplify_simple (F (F p)) simple (S (F p)) in
                SimplifyPort.decl.Stdlib_.snd tmp2)
             (S p))
     : (DA.t * NM.t * P.t) -> M P.t)
  (* DA.map_denv, lines 161 to 166 (the compiler's 112 to 115), at the
     text's function of [prim] and [bound_var]; on
     ((dacc, bound_var), prim). *)
  \/ c = mk_call _ _
    ((fun p =>
           DA.map_denv (F (F p))
             (fun denv =>
                let! tmp1 := P.result_kind' (S p) in
                DE.define_variable denv (S (F p)) tmp1))
     : (DA.t * BV.t * P.t) -> M DA.t)
  (* Or_invalid.map, lines 235 to 241 (the compiler's 176 to 184), at
     the text's function of [dacc], [bound_pattern] and [named]; on
     (((defining_expr, dacc), bound_pattern), named). *)
  \/ c = mk_call _ _
    ((fun p =>
           SimplifyPort.decl.Or_invalid.map (F (F (F p)))
             (fun defining_expr =>
                SNR.create (S (F (F p)))
                  (SdN.Keep_binding (S (F p)) defining_expr (Some (S p)))))
     : (SimplifyPort.decl.Or_invalid.t SdN.t * DA.t * BPt.t
         * SimplifyPort.decl.Flambda.Named.t)
       -> M (SimplifyPort.decl.Or_invalid.t SNR.t)).
End Named_sites.

(* THE PARAMETERS OF THE TEXT: the names that a file of Simplify's Rocq text
  declares as a [Parameter] (extracted as the compiler's
   value or function), which the script of [text_values] does not read
   (it reads definitions). Each as an entry of its sort: a constant or
   a pure function as a call that answers at once, a call as a call.
   Not here: the eliminators [match_simplified_handler_] and
   [match_field_decision], which take a function (an entry is added at
   a call site, as for a declared call). Found by grep "^Parameter" in
   the text's files, those of the monad (Port_monad.v, Kit_refuses.v)
   left out. *)
Module Text_parameters.
Module SBP := SimplifyPort.Simplify_binary_primitive.
Module SDE := SimplifyPort.Simplified_expr.
Module CEPA := SimplifyPort.Continuation_extra_params_and_args.
Module UT := SimplifyPort.unboxing.Unboxing_types.
Module FA := SimplifyPort.flow.Flow_analysis.
Module CSID := SimplifyPort.inlining.Call_site_inlining_decision.
Definition text_calls_parameters (c : call) : Prop :=
  (* Simplify_binary_primitive.v 279: a pure function. *)
  c = mk_call _ _ (fun p => ret (SBP.K_Standard_int_or_float_to_kind p))
  (* Rebuilt_expr.v 204, Simplify_switch_expr.v 1430,
     Simplify_unary_primitive.v 67 and 69: constants. *)
  \/ c = mk_call _ _
        (fun _ : unit => ret SimplifyPort.Rebuilt_expr.term_not_rebuilt)
  \/ c = mk_call _ _
        (fun _ : unit => ret SimplifyPort.Simplify_switch_expr.float_0)
  \/ c = mk_call _ _
        (fun _ : unit => ret SimplifyPort.Simplify_unary_primitive.int64_2L)
  \/ c = mk_call _ _
        (fun _ : unit => ret SimplifyPort.Simplify_unary_primitive.int64_1L)
  (* flow/Flow_analysis.v 55, 71 and 78: constants. *)
  \/ c = mk_call _ _ (fun _ : unit => ret FA.dominator_graph_ppf)
  \/ c = mk_call _ _ (fun _ : unit => ret FA.control_flow_graph_ppf)
  \/ c = mk_call _ _ (fun _ : unit => ret FA.dot_count)
  (* Simplified_expr.v 250, Simplify.v 54, unboxing/Unboxing_types.v
     167: makers of records, on their fields in order. *)
  \/ c = mk_call _ _
        (fun p =>
           ret (SDE.mk_simplified_handler_ (F (F (F (F (F (F p))))))
                  (S (F (F (F (F (F p)))))) (S (F (F (F (F p)))))
                  (S (F (F (F p)))) (S (F (F p))) (S (F p)) (S p)))
  \/ c = mk_call _ _
        (fun p =>
           ret (SimplifyPort.Simplify.mk_simplify_result
                  (F (F (F (F p)))) (S (F (F (F p)))) (S (F (F p)))
                  (S (F p)) (S p)))
  \/ c = mk_call _ _
        (fun p => ret (UT.mk_field_decision (F (F p)) (S (F p)) (S p)))
  (* Continuation_extra_params_and_args.v 89 and 91,
     flow/Control_flow_graph.v 580,
     inlining/Call_site_inlining_decision.v 210: calls. *)
  \/ c = mk_call _ _ (fun p => CEPA.Extra_arg_print (F p) (S p))
  \/ c = mk_call _ _ (fun p => CEPA.Extra_arg_List_print (F p) (S p))
  \/ c = mk_call _ _
        (fun p => SimplifyPort.flow.Control_flow_graph.braces_to_brackets p)
  \/ c = mk_call _ _
        (fun p => CSID.argument_types_useful__ p).
End Text_parameters.

(* THE CALL SITES OF THE IMMUTABLE LOAD: Simplify_unary_primitive.v 1413 to
  1594 of Simplify's Rocq text (the
   compiler's simplify_unary_primitive.ml 882 to 1007) and
   Simplify_common.v 629 to 646 (simplify_common.ml 467 to 479). The
   functions of 4 and 5 are the text's, written out on their free
   values ([load_cse_function], [load_projection_function]). *)
Module Load_sites.
Import SimplifyPort.decl.Simplify_import.
Local Open Scope string_scope.
Module SUP := SimplifyPort.Simplify_unary_primitive.
Module OU := SimplifyPort.decl.Or_unknown.
Module Tg := SimplifyPort.decl.Tag.
Module SyP := SimplifyPort.decl.Symbol_projection.
Module BVr := SimplifyPort.decl.Bound_var.
Module Smp := SimplifyPort.decl.Simple.

(* The function of 1494 to 1563, on its free values. *)
Definition load_cse_function (block_ty : T.t)
    (access_kind : P.Block_access_kind.t) (result_var : BVr.t)
    (block : Smp.t) (dacc : DA.t) : M DA.t :=
  let! tmp1 := DA.typing_env dacc in
  let! tmp2 :=
    T.prove_unique_fully_constructed_immutable_heap_block tmp1 block_ty
  in
  match tmp2 with
  | T.Unknown => ret dacc
  | T.Proved (T4 tag shape_from_type _size field_simples) =>
    let! tmp1 := Tg.Scannable.of_tag tag in
    match tmp1 with
    | None => ret dacc
    | Some tag =>
      let* block_kind :=
        match access_kind with
        | P.Block_access_kind.Values _ _ _ =>
          let* arity :=
            SimplifyPort.decl.List.map (fun _ => ret K.With_subkind.any_value)
              field_simples
          in
          ret (P.Block_kind.Values tag arity)
        | P.Block_access_kind.Naked_floats _ => ret P.Block_kind.Naked_floats
        | P.Block_access_kind.Mixed _ _ _ shape =>
          match shape_from_type with
          | K.Block_shape.Scannable
              (K.Scannable_block_shape.Mixed_record shape_from_type) =>
            let! tmp1 := K.Mixed_block_shape.equal shape shape_from_type in
            if tmp1
            then ret tt
            else
              fatal_error
                "Block access kind disagrees with block shape from type"
          | K.Block_shape.Scannable K.Scannable_block_shape.Value_only
          | K.Block_shape.Float_record =>
            fatal_error
              "Block access kind disagrees with block shape from type"
          end ;;
          ret (P.Block_kind.Mixed tag shape)
        end
      in
      let* alloc_region := SUP.get_my_alloc_region dacc in
      let* prim :=
        let! tmp1 :=
          SimplifyPort.decl.Alloc_mode.For_allocations.heap alloc_region in
        P.Eligible_for_cse.create
          (P.Variadic
             (P.Make_block block_kind SimplifyPort.decl.Mutability.Immutable
                tmp1)
             field_simples)
      in
      match prim with
      | None => ret dacc
      | Some prim =>
        DA.map_denv dacc
          (fun denv =>
            let! tmp1 := BVr.name_mode result_var in
            DE.add_cse denv prim block tmp1)
      end
    end
  end.

(* The function of 1577 to 1594, on its free values. *)
Definition load_projection_function (access_kind : P.Block_access_kind.t)
    (field : SimplifyPort.decl.Target_ocaml_int.t) (arg : Smp.t)
    (result_var : BVr.t) (dacc : DA.t) : M DA.t :=
  let* kind := P.Block_access_kind.element_subkind_for_load access_kind in
  let& block_shape :=
    match access_kind with
    | P.Block_access_kind.Values _ _ _ =>
      K.Block_shape.Scannable K.Scannable_block_shape.Value_only
    | P.Block_access_kind.Naked_floats _ => K.Block_shape.Float_record
    | P.Block_access_kind.Mixed _ _ _ shape =>
      K.Block_shape.Scannable (K.Scannable_block_shape.Mixed_record shape)
    end
  in
  let! tmp1 := SyP.Projection.block_load field block_shape in
  SimplifyPort.decl.Simplify_common.add_symbol_projection dacc arg tmp1
    result_var kind.

  (* 1. 1445 (and 1468): Or_unknown.map at the declared
     Tag.Scannable.to_tag; on the tag. *)
Definition site_tag : call :=
  mk_call _ _
    ((fun p => OU.map p Tg.Scannable.to_tag)
     : (OU.t Tg.Scannable.t) -> M (OU.t Tg.t)).

(* 2. 1512 to 1514: List.map at a function that holds nothing; on
   the list of the simples. *)
Definition site_arity : call :=
  mk_call _ _
    ((fun p =>
           SimplifyPort.decl.List.map (fun _ => ret K.With_subkind.any_value)
             p)
     : (list Smp.t) -> M (list K.With_subkind.t)).

(* 3. 1557 to 1560: DA.map_denv at the function that adds the
   equation of common subexpressions; on (((dacc, result_var), prim),
   block). *)
Definition site_add_cse : call :=
  mk_call _ _
    ((fun p =>
           DA.map_denv (F (F (F p)))
             (fun denv =>
                let! tmp1 := BVr.name_mode (S (F (F p))) in
                DE.add_cse denv (S (F p)) (S p) tmp1))
     : (DA.t * BVr.t * P.Eligible_for_cse.t * Smp.t) -> M DA.t).

(* 4. 1493 to 1563: SPR.map_dacc at [load_cse_function]; on
   ((((result, block_ty), access_kind), result_var), block). *)
Definition site_map_dacc_cse : call :=
  mk_call _ _
    ((fun p =>
           SPR.map_dacc (F (F (F (F p))))
             (load_cse_function (S (F (F (F p)))) (S (F (F p))) (S (F p))
                (S p)))
     : (SPR.t * T.t * P.Block_access_kind.t * BVr.t * Smp.t) -> M SPR.t).

(* 5. 1576 to 1594: SPR.map_dacc at [load_projection_function]; on
   ((((result, access_kind), field), arg), result_var). *)
Definition site_map_dacc_projection : call :=
  mk_call _ _
    ((fun p =>
           SPR.map_dacc (F (F (F (F p))))
             (load_projection_function (S (F (F (F p)))) (S (F (F p)))
                (S (F p)) (S p)))
     : (SPR.t * P.Block_access_kind.t * SimplifyPort.decl.Target_ocaml_int.t
         * Smp.t * BVr.t) -> M SPR.t).

(* 6. Simplify_common.v 638 to 646: Simple.pattern_match' at the
   three functions of the text; on ((((projected_from, dacc),
   projection), kind), projection_bound_to). *)
Definition site_pattern_match : call :=
  mk_call _ _
    ((fun p =>
           Smp.pattern_match' (F (F (F (F p))))
             (fun _ _ => ret (S (F (F (F p)))))
             (fun symbol_projected_from _ =>
                let* proj :=
                  SyP.create symbol_projected_from (S (F (F p))) (S (F p))
                in
                let* var := BVr.var (S p) in
                DA.map_denv (S (F (F (F p))))
                  (fun denv => DE.add_symbol_projection denv var proj))
             (fun _ => ret (S (F (F (F p))))))
     : (Smp.t * DA.t * SyP.Projection.t * K.With_subkind.t * BVr.t) -> M DA.t).

(* 7. Simplify_common.v 645: DA.map_denv at the function that adds
   the symbol projection; on ((dacc, var), proj). *)
Definition site_add_projection : call :=
  mk_call _ _
    ((fun p =>
           DA.map_denv (F (F p))
             (fun denv => DE.add_symbol_projection denv (S (F p)) (S p)))
     : (DA.t * SimplifyPort.decl.Variable_.t * SyP.t) -> M DA.t).

Definition text_calls_load (c : call) : Prop :=
  c = site_tag \/ c = site_arity \/ c = site_add_cse
  \/ c = site_map_dacc_cse \/ c = site_map_dacc_projection
  \/ c = site_pattern_match \/ c = site_add_projection.
End Load_sites.

(* THE CALL SITES OF A DIRECT CALL,
   Simplify_apply_expr.v of Simplify's Rocq text, in the names of that file. *)
Module Apply_sites.
Import SimplifyPort.decl.Flambda.Import_.
Import SimplifyPort.decl.Simplify_import.
Module SAE := SimplifyPort.Simplify_apply_expr.
(* DA.map_flow_acc, lines 105 to 111 (the compiler's 47 to 49), at
   the text's [record_free_names_of_apply_as_used0] given its first
   three arguments; on (((dacc, apply), use_id), exn_cont_use_id). *)
Definition site_flow_of_apply : call :=
  mk_call _ _
    ((fun p =>
           DA.map_flow_acc (F (F (F p)))
             (SAE.record_free_names_of_apply_as_used0 (S (F (F p)))
                (S (F p)) (S p)))
     : (DA.t * Apply.t * option SimplifyPort.decl.Apply_cont_rewrite_id.t
         * SimplifyPort.decl.Apply_cont_rewrite_id.t) -> M DA.t).

(* List.iter2, lines 1665 to 1681 (the compiler's 1283 to 1296), the
   check of the kinds in [simplify_apply_shared], at the text's
   function of [kind_mismatch] and [apply]; on (((apply,
   kind_mismatch), kinds), arg_types). The format is the text's,
   written as two pieces joined. *)
Definition site_kind_check : call :=
  mk_call _ _
    ((fun p =>
           SimplifyPort.decl.List.iter2
             (fun kind_with_subkind arg_type =>
                let* kind := K.With_subkind.kind kind_with_subkind in
                let! tmp3 := T.kind arg_type in
                let! tmp4 := K.equal kind tmp3 in
                if negb tmp4
                then
                  let! tmp5 :=
                    SimplifyPort.decl.Flambda_features.kind_checks tt in
                  if negb tmp5
                  then set (S (F (F p))) true
                  else
                    fatal_errorf6
                      ("Argument kind %a from arity does not match kind "
                       ++ "from type %a for application:@ %a")%string
                      K.print kind T.print arg_type Apply.print
                      (F (F (F p)))
                else ret tt)
             (S (F p)) (S p))
     : (Apply.t * ref bool * list K.With_subkind.t * list T.t) -> M unit).

(* T.Code_age_relation.meet_set, lines 1293 to 1301 (the compiler's
   995 to 999), at the function that the text gives it, the resolver
   of code ages of the typing environment; on (((rel, te), ids), s1). *)
Module Cage := SimplifyPort.decl.Flambda2_types.Code_age_relation.
Module Tenv := SimplifyPort.decl.Flambda2_types.Typing_env.
Definition site_code_age_meet : call :=
  mk_call _ _
    ((fun p =>
       Cage.meet_set (F (F (F p)))
         (Tenv.code_age_relation_resolver (S (F (F p))))
         (S (F p)) (S p))
     : (Cage.t * Tenv.t * SimplifyPort.decl.Code_id.Set_.t
     * SimplifyPort.decl.Code_id.Set_.t)
       -> M (SimplifyPort.decl.Or_bottom.t
               SimplifyPort.decl.Code_id.Set_.t)).

(* Call_site_inlining_decision.make_decision, lines 365 to 367 (the
   compiler's 241 to 244), at the functions that the text gives it:
   Simplify_expr.v 271 to 275 makes them of the fuel (papp1
   simplify_expr fuel, papp1 rebuild_expr fuel), so the input holds the
   fuel, not the functions; on ((((fuel, dacc), function_type),
   apply), result_arity). *)
Module CSD := SimplifyPort.inlining.Call_site_inlining_decision.
Module SEx := SimplifyPort.Simplify_expr.
Definition site_make_decision : call :=
  mk_call _ _
    ((fun p =>
        CSD.make_decision (S (F (F (F p))))
          (SEx.simplify_expr (F (F (F (F p)))))
          (SEx.rebuild_expr (F (F (F (F p)))))
          (S (F (F p))) (S (F p)) (S p))
     : (Port_monad.fuel * DA.t
        * SimplifyPort.decl.Flambda2_types.Function_type.t * Apply.t
        * SimplifyPort.decl.Flambda_arity.t_Complex)
       -> M SimplifyPort.decl.Call_site_inlining_decision_type.t).

(* [arity_mismatch], lines 1124 to 1154 (a local fix and List.exists2_
   with a function of the text); on (params_arity, args_arity). *)
Definition site_arity_mismatch : call :=
  mk_call _ _
    ((fun p => SAE.arity_mismatch (F p) (S p))
     : (SimplifyPort.decl.Flambda_arity.t_Complex
        * SimplifyPort.decl.Flambda_arity.t_Complex) -> M bool).

(* [loopify_decision_for_call], lines 114 to 183 (a function of the text
   over the simples of the call); on (dacc, apply). *)
Definition site_loopify_decision : call :=
  mk_call _ _
    ((fun p => SAE.loopify_decision_for_call (F p) (S p))
     : (DA.t * Apply.t) -> M SimplifyPort.decl.Loopify_state.t).

Definition text_calls_apply (c : call) : Prop :=
  c = site_flow_of_apply \/ c = site_kind_check \/ c = site_code_age_meet
  \/ c = site_make_decision \/ c = site_arity_mismatch
  \/ c = site_loopify_decision.
End Apply_sites.

(* THE FUEL OF THE MONAD (Port_monad.v 443 to 454): made ([Out], [More])
   and taken apart, as the values of a type of the text, and the fuel
   of a run ([get_fuel]). So a fuel is held at every state with [ok]
   (SimplifyHeldLawsRecordProofs.v, [fuel_held]). *)
Module Fuel_values.
Definition site_fuel_out : call :=
  mk_call _ _ ((fun _ : unit => ret Port_monad.Out) : unit -> M fuel).
Definition site_fuel_more : call :=
  mk_call _ _ ((fun p => ret (Port_monad.More p)) : fuel -> M fuel).
Definition site_fuel_less : call :=
  mk_call _ _
    ((fun r =>
        ret (match r with
             | Port_monad.More x1 => Some x1
             | Port_monad.Out => None
             end))
     : fuel -> M (option fuel)).
Definition site_get_fuel : call :=
  mk_call _ _ (Port_monad.get_fuel : unit -> M fuel).
Definition text_calls_fuel (c : call) : Prop :=
  c = site_fuel_out \/ c = site_fuel_more \/ c = site_fuel_less
  \/ c = site_get_fuel.
End Fuel_values.

(* THE CALL SITE OF THE ENVIRONMENT OF A USE, in [add_or_meet]:
   DE.map_typing_env, Join_points.v 456 of Simplify's Rocq text. *)
Module Use_env_sites.
Module DE := SimplifyPort.decl.Downwards_env.
Module U := SimplifyPort.decl.One_continuation_use.
Module BPs := SimplifyPort.decl.Bound_parameters.
Module TEd := SimplifyPort.decl.Flambda2_types.Typing_env.
(* Join_points.v 445 to 449: the function that the text gives
   DE.map_typing_env at 456, on its free values. *)
Definition add_or_meet (is_recursive : bool) (params : BPs.t) (use : U.t)
    (typing_env : TEd.t) : M TEd.t :=
  bind (U.arg_types use)
    (fun param_types =>
       SimplifyPort.Join_points.add_equations_on_params typing_env
         is_recursive params param_types).
Definition site_use_env : call :=
  mk_call _ _
    ((fun p : bool * BPs.t * U.t * DE.t =>
       DE.map_typing_env (S p)
         (add_or_meet (F (F (F p))) (S (F (F p))) (S (F p))))
     : _ -> M DE.t).
Definition text_calls_use_env (c : call) : Prop := c = site_use_env.
End Use_env_sites.

(* THE CALL SITES OF THE GENERAL CASE OF [compute_handler_env],
   Join_points.v of Simplify's Rocq text (the compiler's
   join_points.ml 385 to 442), by the declared names. *)
Module Handler_sites.
Module DE := SimplifyPort.decl.Downwards_env.
Module U := SimplifyPort.decl.One_continuation_use.
Module BPs := SimplifyPort.decl.Bound_parameters.
Module CUK := SimplifyPort.decl.Continuation_use_kind.
Module ARI := SimplifyPort.decl.Apply_cont_rewrite_id.
(* What the text makes of a use: its environment, its identifier and
   its kind. *)
Definition use_env : Type := tuple3 DE.t ARI.t CUK.t.
(* List.map, line 475 (the compiler's 388), at the text's function
   [compute_use_env_with_ids] given its first three arguments, of
   which the first is [None]; on ((is_recursive, params), uses). *)
Definition site_map_use_envs : call :=
  mk_call _ _
    ((fun p : bool * BPs.t * list U.t =>
       SimplifyPort.decl.List.map
         (SimplifyPort.Join_points.compute_use_env_with_ids None (F (F p))
            (S (F p)))
         (S p))
     : _ -> M (list use_env)).
(* List.for_all, lines 511 to 513 (the compiler's 425 to 427), at the
   function that asks whether the environment of a use is cold; on
   the list of what the text made of the uses. *)
Definition cold_use (u : use_env) : M bool :=
  match u with
  | T3 use_env _ _ => DE.is_cold use_env
  end.
Definition site_only_cold_uses : call :=
  mk_call _ _
    ((fun l : list use_env => SimplifyPort.decl.List.for_all cold_use l)
     : _ -> M bool).
(* List.exists_, lines 519 to 527 (the compiler's 430 to 437), at the
   function that says whether a use escapes; on the same list. *)
Definition escaping_use (u : use_env) : M bool :=
  match u with
  | T3 _ _ cont_use_kind =>
    match (cont_use_kind : CUK.t) with
    | CUK.Inlinable | CUK.Non_inlinable false => ret false
    | CUK.Non_inlinable true => ret true
    end
  end.
Definition site_escapes : call :=
  mk_call _ _
    ((fun l : list use_env => SimplifyPort.decl.List.exists_ escaping_use l)
     : _ -> M bool).
Definition text_calls_handler (c : call) : Prop :=
  c = site_map_use_envs \/ c = site_only_cold_uses \/ c = site_escapes.
End Handler_sites.

(* THE CALL SITE OF THE RECOVERY OF A COMPARISON, in
   [recover_comparison_primitive]: Simple.pattern_match at the
   function of [try_one_direction], Simplify_binary_primitive.v 2184 to
   2215 of Simplify's Rocq text (the function calls Simple.pattern_match'
   at three more); on (((dacc, left), right), op). *)
Module Binary_sites.
Import SimplifyPort.decl.Simplify_import.
(* The declared module, and not the text's of the same name, which the
   codes of the text load. *)
Module Comparison_result := SimplifyPort.decl.Comparison_result.
Definition site_recover_direction : call :=
  mk_call _ _
    ((fun p =>
       Simple.pattern_match (S (F p))
         (fun _ _ => ret None)
         (fun const =>
            let! tmp1 := Const.descr const in
            match tmp1 with
            | Int_ids.Const.Descr.Tagged_immediate i =>
              let! tmp2 := DA.denv (F (F (F p))) in
              let! tmp3 := DE.machine_width tmp2 in
              let! tmp4 := Target_ocaml_int.zero tmp3 in
              let! tmp5 := Target_ocaml_int.equal i tmp4 in
              if tmp5
              then
                Simple.pattern_match' (S (F (F p)))
                  (fun var _ =>
                     let! tmp6 := DA.denv (F (F (F p))) in
                     let! tmp7 := DE.find_comparison_result tmp6 var in
                     match tmp7 with
                     | None => ret None
                     | Some comp =>
                       Comparison_result.convert_result_compared_to_tagged_zero
                         comp (S p)
                     end)
                  (fun _ _ => ret None)
                  (fun _ => ret None)
              else ret None
            | _ => ret None
            end))
     : (DA.t * Simple.t * Simple.t * P.comparison P.signed_or_unsigned)
       -> M (option P.t)).

Definition text_calls_binary_sites (c : call) : Prop :=
  c = site_recover_direction.
End Binary_sites.
