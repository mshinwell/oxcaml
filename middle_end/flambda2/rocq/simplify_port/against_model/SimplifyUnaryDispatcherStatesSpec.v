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

(* THE DISPATCHER OF THE UNARY PRIMITIVES ([simplify_unary_primitive],
   Simplify_unary_primitive.v 1632 to 1727; the compiler's 1036 to 1106),
   IN THE FORM OF THE STATES: row 166, [unary_primitive_correct]
   (SimplifyUnaryKindsProofs.v 756; its statement
   SimplifyUnaryKindsSpec.v 1301 to 1323, its table [unary_answer] 1221
   to 1295, at a9a794973a). A FIRST STOP: the statement only, no proof.

   THE CONCLUSION IS THE LANDED ONE, WHOLE: [unary_answer] of the
   primitive, read at the state after ([Rs s']), of the term that the
   dispatcher makes ([Prim original_prim dbg]): for each primitive that
   a row covers, that row's conclusion (with its NOT-SHOWN arms); for
   every other primitive [not_covered], which is [True].

   ITS CASES, BY WHO STATES THE CALLEE AT THE STATES:
   - MINE (to be APPLIED in the proof): [Int_arith] at the seven kinds
     (rows 133 to 139 of rows-a-1, read and counted: the seven
     [int_arith_*_correct_fixed]); [String_length] (row 140,
     [string_length_correct_states]) and [Num_conv] from the seven integer
     kinds to an integer kind (rows 141 to 147, [int_conv_*_correct_states]),
     of rows-b-1, NOT YET READ.
   - NOT MINE (the join writer's): [Opaque_identity] (row 131, counted, in
     its own form), [Reinterpret_64_bit_word] of a tagged int63 (row 148),
     [Tag_immediate] (167), [Box_number] (168), [Is_int] (169) and
     [Get_tag] (170), in work. Each is here AN OPEN HYPOTHESIS BY NAME,
     [others_answer] (below): the callee, from the states that satisfy a
     start [start_other] OF THE CALLER'S CHOOSING (indexed by the
     primitive), returns a result of which [unary_answer] of its
     primitive holds. The dispatcher's start asks [start_other] at the
     states after its call that hold its inputs, at the term it makes.
     When those rows are stated at the states, each discharges its part
     of [others_answer] only if its statement gives it (a bridge to be
     checked then).

   THE PREMISES, AGAINST THE LANDED (in the RECORD, a table): the groups
   narrowed to what the cases that are mine take (those of rows-a-1 and
   rows-b-1 at the right rows), and two more: [prim_maker] (the field
   [make_prim_ok] of SimplifyMakersStatesSpec.v: [Named.create_prim]
   returns the term of the primitive, ASSUMED there: read terms/
   flambda.ml 1402), for the term the dispatcher makes, and
   [module_kinds], the seven landed fields of the modules' kinds, which
   the seven Int_arith rows take. LEFT OUT: [add_variable_no_
   singleton_answer] and [prove_is_int_proved], certified not to hold;
   [accumulator], [unary_provers]: of the cases that are mine none uses
   them (they are inside [others_answer], for the cases that are not).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Flambda Flambda_primitive Debuginfo.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Export SimplifyNumConvStatesSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryKindsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The new premises                                                      *)
(* ======================================================================== *)

(* [Named.create_prim]: the term of the primitive. *)
Record prim_maker (St : states) : Prop := {
  (* ASSUMED. The evidence of [make_prim_ok]. *)
  pm_make_prim :
    forall (prim : P.t) (dbg : SimplifyPort.decl.Debuginfo.t),
      if_returns_ok St (prim, dbg) (Named.create_prim prim dbg)
        (fun _ named _ => named = SimplifyPort.decl.Flambda.Prim prim dbg)
}.

(* THE SEVEN LANDED FIELDS OF THE MODULES' KINDS ([kind_is_tagged] of
   [makers]; [kind_naked_immediates] ... [kind_nativeints] of
   [kind_contracts]): equalities of no state, ASSUMED there. *)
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

(* A START OF THE CALLER'S CHOOSING for the callees that are not mine:
   of the primitive, the inputs of the callee, what the argument reads
   as, the environment, the state. *)
Definition other_start : Type :=
  P.unary_primitive -> DA.t -> Named.t -> Simple.t -> T.t -> Bound_var.t ->
  simple -> Typing_env.t -> ocaml_state -> Prop.

(* THE CALLEE [f] OF THE PRIMITIVE [prim], from the states of the start:
   if it returns, [unary_answer] of [prim] holds of its result, read at
   the state after. *)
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

(* THE OPEN HYPOTHESIS, BY NAME: the six callees that are not mine. *)
Definition others_answer (St : states) (Rs : ocaml_state -> readings)
    (start : other_start) : Prop :=
  callee_answers St Rs start P.Tag_immediate U.simplify_tag_immediate
  /\ (forall (k : K.Boxable_number.t)
        (mode : SimplifyPort.decl.Alloc_mode.For_allocations.t),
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

(* THE START OF THE DISPATCHER, of the state [s] of its call: that of the
   right rows of rows-a-1 and rows-b-1 ([split_start]: the accumulator's
   text reads as [tenv] at the later states that hold it, [tenv] not
   bottom, the variable fresh), and [start_other] at the states after the
   call that hold the inputs, at the term that the dispatcher makes. *)
Definition dispatcher_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (start : other_start)
    (dacc : DA.t) (original_prim : P.t) (prim : P.unary_primitive)
    (arg : Simple.t) (arg_ty : T.t) (dbg : SimplifyPort.decl.Debuginfo.t)
    (x : Bound_var.t) (arg_m : simple) (tenv : Typing_env.t)
    (s : ocaml_state) : Prop :=
  split_start St Rs Xs dacc x tenv s
  /\ (forall s' : ocaml_state,
        ok St s' -> stays St s s' -> held St s' (dacc, arg, arg_ty, x) ->
        start prim dacc (SimplifyPort.decl.Flambda.Prim original_prim dbg)
          arg arg_ty x arg_m tenv s').

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* Row 166: [unary_primitive_correct]. *)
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
        (arg : Simple.t) (arg_ty : T.t) (dbg : SimplifyPort.decl.Debuginfo.t)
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
               (SimplifyPort.decl.Flambda.Prim original_prim dbg) x tenv r).
