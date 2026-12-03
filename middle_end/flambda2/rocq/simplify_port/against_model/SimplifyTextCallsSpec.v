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

(* THE LIST OF RECORD ([list_of_record]): the one list of the states of
   record ([record_states]), over which the statements that take those
   states are stated (a form over any record of states, and an Example
   over a machine of its own, are not), in four
   parts:
   - [decl_calls]: the declared calls that are first order as written,
     of the forms that its generator reads;
   - [decl_values]: the declared constants, and the constructors of
     declared types, made and taken apart, as calls that answer at
     once, of the forms that its generator reads;
   - [text_values]: the same for the types that Simplify's Rocq text
     defines (a type of a functor at each instance), of the forms that
     its generator reads;
   - [text_calls]: SELECTED calls that the text makes of a declared
     function with its own functions: the call sites that the walks of
     the theorems pass, among them instances of openers at [ret]; not
     every callback call in the text is in it. A declared call that
     takes a function is in the list at the functions that the text
     gives it, as ONE first-order call on the free values of those
     functions and its other arguments.
   THE FIRST THREE PARTS ARE GENERATED, IN TWO FILES, by the generators
   of tools/listgen (SimplifyDeclCallsSpec.v: [decl_calls] and
   [decl_values]; SimplifyTextValuesSpec.v: [text_values]); the heads of
   those files say which forms they read, which they leave out (among
   them the forms exn, exception, tuple3 to tuple6, exn_payload, result,
   M, fmt_args and fuel of the monad, of which the generator makes no
   constructor entry: a tuple of the monad is no entry, and is held where
   its parts are, by its code, SimplifyCodesSpec.v; the values of the
   fuel are entries of SimplifyCallSites.v), and which entries have a
   type that is a
   function by a definition. [text_calls] is written by hand, here and in
   SimplifyCallSites.v: selected call sites (the declared function, the
   text's functions, their free values, and the lines of the text), and
   entries of other forms, which the head of SimplifyCallSites.v counts.
   AT [record_states] NO FIELD "keeps" IS ASSUMED OF A CALL OF THE LIST:
   a call that a walk needs and the list lacks is added to the list;
   over any other record of states such a field is to be supplied where
   a statement needs it, as a premise or proved (the Example over a
   machine proves its own, [joint_calls_keep]). A
   theorem's proof that a call is in the list (SimplifyListTactics.v)
   stands when the list grows; a law said of the states of record is said of
   the list as it is, and again when it grows (SimplifyReachedSpec.v). THE
   LIST IS FIXED by this file, SimplifyCallSites.v, SimplifyDeclCallsSpec.v
   and SimplifyTextValuesSpec.v as they are in the tree; a theorem stated at
   [record_states] is of that list, and an entry added makes another list. NO
   ENTRY OF THE LIST IS, BY ITS NAME, A CALL THAT EMPTIES OR RESETS A TABLE:
   what was checked, outside this tree, is the names of the direct entries of
   the list against the assignments of the tables of identifiers and the
   calls of an initialise or a reset in the compiler's source. NOT EXAMINED:
   the bodies that an entry delegates to; callbacks and function values;
   nested imports; modules outside middle_end/flambda2; the driver.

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
From SimplifyPortAgainstModel Require SimplifyCallSites.

(* THE CALL SITES OF THE LIFTING. *)
Definition text_calls_lifting (c : call) : Prop :=
  (* T.reify in [try_to_reify], lifting/Reification.v 295 to 300 of
    Simplify's Rocq text: the two functions of [denv] that the text gives it; on
     ((denv, typing_env), ty). *)
  c = mk_call _ _
        (fun p =>
           SimplifyPort.decl.Flambda2_types.reify (S (F p))
             (fun var =>
                SimplifyPort.decl.Downwards_env.is_defined_at_toplevel
                  (F (F p)) var)
             (fun var =>
                let! tmp1 :=
                  SimplifyPort.decl.Downwards_env.find_symbol_projection
                    (F (F p)) var in
                SimplifyPort.decl.Option.is_some tmp1)
             (S (F p)) (S p)).

(* THE CALL SITES OF THE BINARY PRIMITIVES. *)
Module SBP := SimplifyPort.Simplify_binary_primitive.
Module CT := SBP.Int_ops_for_binary_comp_tagged_immediate.
Module CTR := SBP.Binary_int_comp_tagged_immediate.Possible_result.
Definition text_calls_binary (c : call) : Prop :=
  (* N.Pair.Set_.fold in Binary_arith_like.simplify,
     Simplify_binary_primitive.v 706 to 718 of Simplify's Rocq text, at
     Binary_int_comp_tagged_immediate: the text's function, on its free
     values [denv] and [op]; on ((denv, op), all_pairs). *)
  c = mk_call _ _
        (fun p =>
           CT.Pair.Set_.fold
             (fun '(i1, i2) possible_results =>
                let* machine_width :=
                  SimplifyPort.decl.Downwards_env.machine_width (F (F p))
                in
                let! tmp7 := CT.op machine_width (S (F p)) i1 i2 in
                match tmp7 with
                | None => ret possible_results
                | Some result =>
                    CTR.Set_.add (CTR.Exactly result) possible_results
                end)
             (S p) CTR.Set_.empty).

(* THE GROUPS OF CALL SITES OF SimplifyCallSites.v, by their short
   names. *)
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


(* THE CALL SITES OF THE TEXT. *)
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

(* THE LIST OF RECORD. *)
Definition list_of_record (c : call) : Prop :=
  decl_calls c \/ decl_values c \/ text_values c \/ text_calls c.

(* THE STATES OF RECORD: reached from the starts of Simplify by the
   list of record. The statements that take them are stated over them;
   a form over any record of states, and an Example over a machine of
   its own, are not. *)
Definition record_states (starts : run_start -> Prop) : states :=
  reached_states list_of_record (simplify_start starts)
    (simplify_seed starts).
