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

(* CR mshinwell: two entries of this file write out functions that a file
   of the Rocq text of Simplify passes to a declared function: the entry
   of text_calls_lifting, the two functions that lifting/Reification.v
   gives to T.reify (lines 296 to 299); the entry of text_calls_binary,
   the function that Simplify_binary_primitive.v gives to the fold of a
   set of pairs (lines 708 to 716). Those files of the text follow files
   of middle_end/flambda2/simplify/ and carry their headers. This
   original file has the MIT header of the files written for these
   proofs; the transcription rule gives those donors' LGPL
   2.1/linking-exception notice. Are additional donor credits needed for
   these two entries? *)

(* This file defines the list of record [list_of_record] and the states of
   record [record_states], reached from the starts of Simplify by calls of
   that list. README.md explains the terms declared function, Rocq text of
   Simplify, list of record, states of record and keeps the states.

   The list has four parts. SimplifyDeclCallsSpec.v and
   SimplifyTextValuesSpec.v give the forms that the generators of
   tools/listgen accept. Each entry needs codes for its input and answer.
   - [decl_calls]: declared calls with no arrow or M in an argument type
     and no arrow in the answer type, as written;
   - [decl_values]: declared constants, and operations that construct or
     take apart values of declared types;
   - [text_values]: constructor and record operations for types of the
     text, including types in non-nested functors at the instances that
     top-level modules of the same file make;
   - [text_calls]: selected call sites, here and in SimplifyCallSites.v,
     including calls whose inputs carry the free values of the functions
     that the text passes, and other entries of SimplifyCallSites.v: opener
     instances, parameters of the text and values of the fuel, among others.

   A theorem stated at [record_states] is about the list as these four files
   define it. By the theorem [reached_call_keeps], every call of the list
   keeps these states.

   This file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyReachedSpec
  SimplifyDeclCallsSpec SimplifyTextValuesSpec.
Require Simplify.abbrev.simplify_unary_primitive.Port_abbreviations.
Require Simplify.Simplify_unary_primitive.
Require Simplify.Simplify_binary_primitive.
Require Simplify.Rebuilt_expr Simplify.Simplified_expr
  Simplify.Simplify Simplify.Simplify_switch_expr
  Simplify.Continuation_extra_params_and_args
  Simplify.unboxing.Unboxing_types Simplify.flow.Flow_analysis
  Simplify.flow.Control_flow_graph
  Simplify.inlining.Call_site_inlining_decision
  Simplify.Simplify_unary_primitive Simplify.Simplify_apply_expr.
From Simplify.decl Require Simplify_import Downwards_env
  Flambda2_types Option Number_adjuncts Numeric_types String
  String_info Target_ocaml_int Target_system Targetint_32_64 ListLabels
  Simple Simplified_named Flambda_kind Flambda_primitive Upwards_acc
  Bound_parameter Bound_var Bound_pattern Name_mode Bound_parameters
  Continuation Flambda Original_handlers Specialization_cost Flow
  Apply_cont_rewrite_id Downwards_acc Or_invalid Simplify_named_result
  Simplify_simple Stdlib_ Simplify_import Or_unknown Tag
  Symbol_projection Simplify_common Alloc_mode Mutability Variable_
  Simplify_primitive_result List Flambda_features Apply_cont_rewrite_id.
From SimplifyAgainstModel Require SimplifyCallSites.

(* The call site of the lifting. *)
Definition text_calls_lifting (c : call) : Prop :=
  (* This entry is the call of T.reify in [try_to_reify], lines 295 to 300
     of lifting/Reification.v, with the two functions that the text gives
     it. Both take a variable and capture [denv]. The input of the entry is
     ((denv, typing_env), ty). *)
  c = mk_call _ _
        (fun p =>
           Simplify.decl.Flambda2_types.reify (S (F p))
             (fun var =>
                Simplify.decl.Downwards_env.is_defined_at_toplevel
                  (F (F p)) var)
             (fun var =>
                let! tmp1 :=
                  Simplify.decl.Downwards_env.find_symbol_projection
                    (F (F p)) var in
                Simplify.decl.Option.is_some tmp1)
             (S (F p)) (S p)).

(* The call site of the binary primitives. *)
Module SBP := Simplify.Simplify_binary_primitive.
Module CT := SBP.Int_ops_for_binary_comp_tagged_immediate.
Module CTR := SBP.Binary_int_comp_tagged_immediate.Possible_result.
Definition text_calls_binary (c : call) : Prop :=
  (* This entry is the call of N.Pair.Set_.fold in
     Binary_arith_like.simplify, lines 706 to 718 of
     Simplify_binary_primitive.v, at the instance
     Binary_int_comp_tagged_immediate, with the text's function. The free
     values of that function are [denv] and [op], and the input of the entry
     is ((denv, op), all_pairs). *)
  c = mk_call _ _
        (fun p =>
           CT.Pair.Set_.fold
             (fun '(i1, i2) possible_results =>
                let* machine_width :=
                  Simplify.decl.Downwards_env.machine_width (F (F p))
                in
                let! tmp7 := CT.op machine_width (S (F p)) i1 i2 in
                match tmp7 with
                | None => ret possible_results
                | Some result =>
                    CTR.Set_.add (CTR.Exactly result) possible_results
                end)
             (S p) CTR.Set_.empty).

(* Short names for the groups of entries in SimplifyCallSites.v. *)
Module Unary_sites := SimplifyCallSites.Unary_sites.
Module Apply_cont_sites := SimplifyCallSites.Apply_cont_sites.
Module Arith_tagged_sites := SimplifyCallSites.Arith_tagged_sites.
Module Opener_sites := SimplifyCallSites.Opener_sites.
Module Let_cont_sites := SimplifyCallSites.Let_cont_sites.
Module Apply_cont_down_sites := SimplifyCallSites.Apply_cont_down_sites.
Module Named_sites := SimplifyCallSites.Named_sites.
Module Text_parameters := SimplifyCallSites.Text_parameters.
Module Load_sites := SimplifyCallSites.Load_sites.
Module Apply_sites := SimplifyCallSites.Apply_sites.
Module Use_env_sites := SimplifyCallSites.Use_env_sites.
Module Handler_sites := SimplifyCallSites.Handler_sites.
Module Binary_sites := SimplifyCallSites.Binary_sites.
Module Fuel_values := SimplifyCallSites.Fuel_values.


(* The two entries above and the groups from SimplifyCallSites.v. *)
Definition text_calls (c : call) : Prop :=
  text_calls_lifting c \/ text_calls_binary c
  \/ Unary_sites.text_calls_unary c
  \/ Apply_cont_sites.text_calls_apply_cont c
  \/ Arith_tagged_sites.text_calls_arith_tagged c
  \/ Opener_sites.text_calls_openers c
  \/ Let_cont_sites.text_calls_let_cont c
  \/ Apply_cont_down_sites.text_calls_apply_cont_down c
  \/ Named_sites.text_calls_named c
  \/ Text_parameters.text_calls_parameters c
  \/ Load_sites.text_calls_load c
  \/ Apply_sites.text_calls_apply c
  \/ Use_env_sites.text_calls_use_env c
  \/ Handler_sites.text_calls_handler c
  \/ Binary_sites.text_calls_binary_sites c
  \/ Fuel_values.text_calls_fuel c.

(* The list of record. *)
Definition list_of_record (c : call) : Prop :=
  decl_calls c \/ decl_values c \/ text_values c \/ text_calls c.

(* The states of record: the states that calls of [list_of_record] reach
   from the starts in [starts] (SimplifyReachedSpec.v). *)
Definition record_states (starts : run_start -> Prop) : states :=
  reached_states list_of_record (simplify_start starts)
    (simplify_seed starts).
