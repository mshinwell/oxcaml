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

(* The theorem here, proved in SimplifyUnaryDispatcherStatesProofs.v, is
   about [simplify_unary_primitive] (Simplify_unary_primitive.v lines 1632
   to 1727; the compiler's lines 1036 to 1106), which calls the function
   that simplifies a unary primitive. It states
   [unary_primitive_correct_statement] (SimplifyUnaryKindsSpec.v) in the
   form of the states, at the states of record. README.md explains the terms
   reading, contract, model, Rocq text of Simplify, form of the states and
   states of record.

   Let [original_prim] be [prim] applied to [arg], and let the call start
   from a state with [ok] that holds its inputs and satisfies
   [dispatcher_start]. If the call returns a result, [unary_answer] of the
   primitive holds of it at the readings of the state after, for the term
   [Prim original_prim dbg]. For a primitive that no row of [unary_answer]
   covers, this is [not_covered], which is [True].

   Three groups of cases follow from theorems stated in other files: those
   of [Int_arith] at the seven integer kinds
   (SimplifyUnaryArithSplitStatesSpec.v), of [String_length]
   (SimplifyStringLengthStatesSpec.v) and of [Num_conv] from an integer kind
   to an integer kind (SimplifyNumConvStatesSpec.v). The theorem assumes the
   groups of claims that these take. For six further covered cases it
   assumes [others_answer]. It assumes the unproved claims [prim_maker] and
   [module_kinds]. This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Flambda Flambda_primitive Debuginfo.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Export SimplifyNumConvStatesSpec.
From SimplifyAgainstModel Require SimplifyUnaryKindsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Premises declared here                                                 *)
(* ======================================================================== *)

(* From a state with [ok] that holds [prim] and [dbg], if
   [Named.create_prim prim dbg] returns, its result is [Prim prim dbg]. This
   is [make_prim_ok] of [makers_claims] (SimplifyMakersStatesSpec.v). *)
Record prim_maker (St : states) : Prop := {
  (* Read: terms/flambda.ml 1402. *)
  pm_make_prim :
    forall (prim : P.t) (dbg : Simplify.decl.Debuginfo.t),
      if_returns_ok St (prim, dbg) (Named.create_prim prim dbg)
        (fun _ named _ => named = Simplify.decl.Flambda.Prim prim dbg)
}.

(* The kinds of the seven modules of integers, which the cases of
   [Int_arith] take. These are the fields [kind_is_tagged] of [makers] and
   [kind_naked_immediates] to [kind_nativeints] of [kind_contracts]. *)
Definition module_kinds : Prop :=
  NAI.For_tagged_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Tagged_immediate
  /\ NAI.For_naked_immediates.standard_int_or_float_kind
     = K.Standard_int_or_float.Naked_immediate
  /\ NAI.For_int8s.standard_int_or_float_kind
     = K.Standard_int_or_float.Naked_int8
  /\ NAI.For_int16s.standard_int_or_float_kind
     = K.Standard_int_or_float.Naked_int16
  /\ NAI.For_int32s.standard_int_or_float_kind
     = K.Standard_int_or_float.Naked_int32
  /\ NAI.For_int64s.standard_int_or_float_kind
     = K.Standard_int_or_float.Naked_int64
  /\ NAI.For_nativeints.standard_int_or_float_kind
     = K.Standard_int_or_float.Naked_nativeint.

(* A premise on the start of the callees of [others_answer], chosen by the
   caller of the theorem. It takes the primitive, the inputs of the callee,
   the model simple supplied for the argument, the typing environment and
   the state. *)
Definition other_start : Type :=
  P.unary_primitive -> DA.t -> Named.t -> Simple.t -> T.t -> Bound_var.t ->
  simple -> Typing_env.t -> ocaml_state -> Prop.

(* From every state with [ok] that holds the inputs and satisfies [start]
   at [prim], at every fuel, if [f] returns a result, [unary_answer] of
   [prim] holds of it at the readings of the state after. *)
Definition callee_answers (St : states) (Rs : ocaml_state -> readings)
    (start : other_start) (prim : P.unary_primitive)
    (f : DA.t -> Named.t -> Simple.t -> T.t -> Bound_var.t -> M SPR.t)
    : Prop :=
  forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
    (x : Bound_var.t) (arg_m : simple) (tenv : Typing_env.t),
    if_returns_okp St (start prim dacc term arg arg_ty x arg_m tenv)
      (dacc, term, arg, arg_ty, x)
      (f dacc term arg arg_ty x)
      (fun _ (r : SPR.t) s' =>
         SimplifyUnaryKindsSpec.unary_answer (Rs s') prim arg arg_m term x
           tenv r).

(* [others_answer] assumes [callee_answers] for the six cases below. No
   statement of this folder gives it from the statements about these
   functions in their own files. *)
Definition others_answer (St : states) (Rs : ocaml_state -> readings)
    (start : other_start) : Prop :=
  callee_answers St Rs start P.Tag_immediate U.simplify_tag_immediate
  /\ (forall (k : K.Boxable_number.t)
        (mode : Simplify.decl.Alloc_mode.For_allocations.t),
        callee_answers St Rs start (P.Box_number k mode)
          (U.simplify_box_number k mode))
  /\ (forall v : bool,
        callee_answers St Rs start (P.Is_int v) (U.simplify_is_int v))
  /\ callee_answers St Rs start P.Get_tag U.simplify_get_tag
  /\ (forall (b : bool) (kind : K.t),
        callee_answers St Rs start (P.Opaque_identity b kind)
          (fun dacc => U.simplify_opaque_identity dacc kind))
  /\ callee_answers St Rs start
       (P.Reinterpret_64_bit_word
          P.Reinterpret_64_bit_word.Tagged_int63_as_unboxed_int64)
       (U.simplify_reinterpret_64_bit_word
          P.Reinterpret_64_bit_word.Tagged_int63_as_unboxed_int64).

(* At [s], [split_start] must hold. At every later state with [ok] that
   holds [dacc], [arg], [arg_ty] and [x], [start] must hold for the term
   [Prim original_prim dbg]. *)
Definition dispatcher_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (start : other_start)
    (dacc : DA.t) (original_prim : P.t) (prim : P.unary_primitive)
    (arg : Simple.t) (arg_ty : T.t) (dbg : Simplify.decl.Debuginfo.t)
    (x : Bound_var.t) (arg_m : simple) (tenv : Typing_env.t)
    (s : ocaml_state) : Prop :=
  split_start St Rs Xs dacc x tenv s
  /\ (forall s' : ocaml_state,
        ok St s' -> stays St s s' -> held St s' (dacc, arg, arg_ty, x) ->
        start prim dacc (Simplify.decl.Flambda.Prim original_prim dbg)
          arg arg_ty x arg_m tenv s').

(* ======================================================================== *)
(* 2. The statement                                                          *)
(* ======================================================================== *)

(* [unary_primitive_correct_statement] in the form of the states. *)
Definition unary_primitive_correct_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_arith_laws (record_states starts) Rs ->
    unary_arith_claims (record_states starts) Rs Xs ->
    invalid_maker (record_states starts) ->
    result_maker (record_states starts) ->
    simple_maker (record_states starts) ->
    prim_maker (record_states starts) ->
    naked_immediate_kind ->
    module_kinds ->
    forall start : other_start,
      others_answer (record_states starts) Rs start ->
      forall (dacc : DA.t) (original_prim : P.t) (prim : P.unary_primitive)
        (arg : Simple.t) (arg_ty : T.t) (dbg : Simplify.decl.Debuginfo.t)
        (x : Bound_var.t) (tenv : Typing_env.t) (arg_m : simple),
        original_prim = P.Unary prim arg ->
        if_returns_okp (record_states starts)
          (dispatcher_start (record_states starts) Rs Xs start dacc
             original_prim prim arg arg_ty dbg x arg_m tenv)
          (dacc, original_prim, arg, arg_ty, dbg, x)
          (U.simplify_unary_primitive dacc original_prim prim arg arg_ty dbg
             x)
          (fun _ (r : SPR.t) s' =>
             SimplifyUnaryKindsSpec.unary_answer (Rs s') prim arg arg_m
               (Simplify.decl.Flambda.Prim original_prim dbg) x tenv r).
