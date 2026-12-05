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

(* CR mshinwell: [invalid_answered_calls] and [tagged_invalid_start] ask
   two calls, the typing environment of the accumulator and then the
   prover, in the order of the compiler's text. It is a predicate of
   these proofs, and not a transcription of that text as a function
   (PROVENANCE.md has the row). This file has the MIT header of an
   original file: are more credits owed? *)

(* The theorems stated here, proved in SimplifyUnaryArithInvalidStatesProofs.v,
   are about the branch of [Unary_int_arith.simplify]
   (Simplify_unary_primitive.v, lines 465 to 506) in which the prover answers
   [Invalid]: the text calls [DA.typing_env] on the accumulator, the prover on
   that environment and the type of the argument, and [SPR.create_invalid].
   README.md explains the terms reading, contract, form of the states, states
   of record, nest of premises on calls, keeps the states and over a machine.

   - [unary_arith_invalid_states_statement]: for any prover that keeps the
     states, if the text returns a result, the result is Invalid.
   - [unary_arith_invalid_instances_statement]: the same for the seven
     instances of the function, one for each kind of integer.
   - [unary_arith_invalid_tagged_states_statement]: for tagged immediates, the
     result is Invalid and no tagged integer is possible for a reading of the
     type of the argument ([possible_tagged_immediate]).
   - [unary_arith_invalid_keeps_statement]: for a prover that keeps the
     states, if the text returns, the state after has [ok], comes after the
     start, and holds the result and what the start held.
   - The two premises of section 1 are equivalent to their general forms
     instantiated at the machine of the text.

   The first four take the nest [invalid_answered_calls], except the tagged
   statement, which takes [tagged_invalid_start]. The first three assume the
   contract [invalid_maker]; the tagged one also assumes [type_env_follow] and
   [tagged_invalid_prover]. This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Downwards_acc Flambda Flambda2_types
  Flambda_kind Flambda_primitive Number_adjuncts Simple
  Simplify_primitive_result.
From SimplifyAgainstModel Require Export SimplifyMakersStatesSpec
  SimplifyUnaryArithPremisesStatesSpec SimplifyUnaryArithBindsStatesSpec
  SimplifyUnaryArithInvalidMachineSpec.
Import ListNotations.

Module U := Simplify.Simplify_unary_primitive.
Module NA := Simplify.decl.Number_adjuncts.

(* ======================================================================== *)
(* 1. The nest of the function, and the start of the tagged instance      *)
(* ======================================================================== *)

(* The nest of the function: [DA.typing_env] is asked from the states after
   [s0], and the prover is asked, on the environment answered and [arg_ty],
   from the states after the end of that call: if it returns, it answers
   [Invalid]. *)
Definition invalid_answered_calls (St : states) {A : Type}
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 dacc (DA.typing_env dacc)
    (fun _ te s1 =>
       later_ok St s1 (te, arg_ty) (prover te arg_ty)
         (fun _ answer _ => answer = T.Invalid)).

(* The premise of the tagged statement at the state [s] of the call: [arg_ty]
   has the reading [ty_m] at [s], [ty_m] and the types of [tenv] are well
   formed, and the nest above holds for the prover of tagged immediates, with
   [tenv] a reading of the environment answered. *)
Definition tagged_invalid_start (St : states) (Rs : ocaml_state -> readings)
    (dacc : DA.t) (arg_ty : T.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (ty_m : FlambdaTypeGrammar.flambda_type) (s : ocaml_state) : Prop :=
  type_reads (Rs s) arg_ty ty_m
  /\ FlambdaProversSpec.well_formed_input tenv ty_m
  /\ later_ok St s dacc (DA.typing_env dacc)
       (fun _ te s1 =>
          env_reads (Rs s1) te tenv
          /\ later_ok St s1 (te, arg_ty)
               (NA.For_tagged_immediates.unboxed_prover te arg_ty)
               (fun _ answer _ => answer = T.Invalid)).

(* ======================================================================== *)
(* 2. The statement of the function                                        *)
(* ======================================================================== *)

(* The functions of the module, its prover included, are parameters; the
   prover must keep the states ([prover_keeps]). *)
Definition unary_arith_invalid_states_statement : Prop :=
  forall starts : run_start -> Prop,
    invalid_maker (record_states starts) ->
    forall (cn cs : dcode) (is_empty : dEl cs -> M bool)
      (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
      (swap_byte_endianness not_ : dEl cn -> M (dEl cn))
      (kind : K.Standard_int_or_float.t)
      (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
      (these : dEl cs -> M T.t) (op : P.unary_int_arith_op) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t),
      prover_keeps (record_states starts) cs prover ->
      if_returns_okp (record_states starts)
        (invalid_answered_calls (record_states starts) prover dacc arg_ty)
        (dacc, arg_ty)
        (U.Unary_int_arith.simplify is_empty map swap_byte_endianness not_
           kind prover these op dacc term arg arg_ty x)
        (fun _ (r : SPR.t) _ => is_invalid_result r).

(* The same conclusion for each of the seven instances of the function. Each
   prover is a call of the list of record, which gives [prover_keeps]. *)
Definition unary_arith_invalid_instances_statement : Prop :=
  forall starts : run_start -> Prop,
    invalid_maker (record_states starts) ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t),
      let St := record_states starts in
      let Q := fun (_ : ocaml_state) (r : SPR.t) (_ : ocaml_state) =>
                 is_invalid_result r in
      if_returns_okp St
        (invalid_answered_calls St NA.For_tagged_immediates.unboxed_prover
           dacc arg_ty)
        (dacc, arg_ty)
        (U.Unary_int_arith_tagged_immediate.simplify op dacc term arg arg_ty x)
        Q
      /\ if_returns_okp St
           (invalid_answered_calls St NA.For_naked_immediates.unboxed_prover
              dacc arg_ty)
           (dacc, arg_ty)
           (U.Unary_int_arith_naked_immediate.simplify op dacc term arg arg_ty
              x)
           Q
      /\ if_returns_okp St
           (invalid_answered_calls St NA.For_int8s.unboxed_prover dacc arg_ty)
           (dacc, arg_ty)
           (U.Unary_int_arith_naked_int8.simplify op dacc term arg arg_ty x)
           Q
      /\ if_returns_okp St
           (invalid_answered_calls St NA.For_int16s.unboxed_prover dacc
              arg_ty)
           (dacc, arg_ty)
           (U.Unary_int_arith_naked_int16.simplify op dacc term arg arg_ty x)
           Q
      /\ if_returns_okp St
           (invalid_answered_calls St NA.For_int32s.unboxed_prover dacc
              arg_ty)
           (dacc, arg_ty)
           (U.Unary_int_arith_naked_int32.simplify op dacc term arg arg_ty x)
           Q
      /\ if_returns_okp St
           (invalid_answered_calls St NA.For_int64s.unboxed_prover dacc
              arg_ty)
           (dacc, arg_ty)
           (U.Unary_int_arith_naked_int64.simplify op dacc term arg arg_ty x)
           Q
      /\ if_returns_okp St
           (invalid_answered_calls St NA.For_nativeints.unboxed_prover dacc
              arg_ty)
           (dacc, arg_ty)
           (U.Unary_int_arith_naked_nativeint.simplify op dacc term arg arg_ty
              x)
           Q.

(* ======================================================================== *)
(* 3. The statement of the tagged instance                                 *)
(* ======================================================================== *)

(* [ty_m] is a reading of the type of the argument, and [tenv] a reading of
   the environment that [DA.typing_env] answers ([tagged_invalid_start]). *)
Definition unary_arith_invalid_tagged_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings),
    type_env_follow (record_states starts) Rs ->
    invalid_maker (record_states starts) ->
    tagged_invalid_prover (record_states starts) Rs ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      if_returns_okp (record_states starts)
        (tagged_invalid_start (record_states starts) Rs dacc arg_ty tenv
           ty_m)
        (dacc, arg_ty)
        (U.Unary_int_arith_tagged_immediate.simplify op dacc term arg arg_ty x)
        (fun _ (r : SPR.t) _ =>
           is_invalid_result r
           (* CR-someday mshinwell: This conjunct speaks of the type [ty_m],
              not of a model value of the argument.
              [argument_possible_statement] (FlambdaSimplifyArithSpec.v)
              relates the two only where [argument_type] holds of the
              argument and [ty_m]. *)
           /\ forall i : Z, ~ possible_tagged_immediate tenv ty_m i).

(* ======================================================================== *)
(* 4. The state on return                                                   *)
(* ======================================================================== *)

(* If the text returns, the state after has [ok], holds what the start held
   and the result, and comes after the start. *)
Definition unary_arith_invalid_keeps_statement : Prop :=
  forall (starts : run_start -> Prop) (cn cs : dcode)
    (is_empty : dEl cs -> M bool)
    (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
    (swap_byte_endianness not_ : dEl cn -> M (dEl cn))
    (kind : K.Standard_int_or_float.t)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (these : dEl cs -> M T.t) (op : P.unary_int_arith_op) (dacc : DA.t)
    (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t),
    prover_keeps (record_states starts) cs prover ->
    if_returns_okp (record_states starts)
      (invalid_answered_calls (record_states starts) prover dacc arg_ty)
      (dacc, arg_ty)
      (U.Unary_int_arith.simplify is_empty map swap_byte_endianness not_
         kind prover these op dacc term arg arg_ty x)
      (fun s (r : SPR.t) s' =>
         ok (record_states starts) s'
         /\ grows (record_states starts) s s'
         /\ stays (record_states starts) s s'
         /\ held (record_states starts) s' r).

(* ======================================================================== *)
(* 5. The premises over a machine, at the machine of the text              *)
(* ======================================================================== *)

(* [invalid_answered_calls] over a machine: [gneed_meet_answered]
   (SimplifyUnaryMachineSpec.v) at the machine of the text and the answer
   [Invalid]. *)
Definition port_invalid_answered_calls (St : states) {A : Type}
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (s0 : ocaml_state) : Prop :=
  gneed_meet_answered opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t) DA.typing_env
    prover T.Invalid dacc arg_ty s0.

Definition port_invalid_answered_iff_statement : Prop :=
  forall (St : states) (A : Type)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (s0 : ocaml_state),
    port_invalid_answered_calls St prover dacc arg_ty s0
    <-> invalid_answered_calls St prover dacc arg_ty s0.

(* [tagged_invalid_start] over a machine: [gtagged_invalid_start]
   (SimplifyUnaryArithInvalidMachineSpec.v) at the machine of the text. *)
Definition port_tagged_invalid_start (St : states)
    (Rs : ocaml_state -> readings) (dacc : DA.t) (arg_ty : T.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (ty_m : FlambdaTypeGrammar.flambda_type) (s : ocaml_state) : Prop :=
  gtagged_invalid_start opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) DA.typing_env
    NA.For_tagged_immediates.unboxed_prover T.Invalid dacc arg_ty tenv ty_m
    s.

Definition port_tagged_invalid_start_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (dacc : DA.t)
    (arg_ty : T.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (ty_m : FlambdaTypeGrammar.flambda_type) (s : ocaml_state),
    port_tagged_invalid_start St Rs dacc arg_ty tenv ty_m s
    <-> tagged_invalid_start St Rs dacc arg_ty tenv ty_m s.
