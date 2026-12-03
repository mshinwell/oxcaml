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

(* THE UNIT OF THIS FILE, ON THE KIT OF CODES: the
   branch of [Invalid] of the shared function [Unary_int_arith.simplify]
   of the unary primitives (Simplify_unary_primitive.v 465 to 506), IN
   THE FORM OF THE STATES, with ITS COMPANION (the text keeps the
   states) and ITS JOINT EXAMPLE (SimplifyUnaryArithInvalidJointExample.v).
   Scratch; a draft of a unit.

   WHAT IS ASKED AT EVERY STATE. The premises are claims in the form of
   the states (asked from the states with [ok] that hold the inputs),
   the nest, the start, and two readings that follow the states
   ([type_env_follow], of every two states in [stays] of which the
   first holds the value, with no premise [ok]); the landed
   [accumulator_reads] is in no premise of the statements (the larger
   group of the makers, which reads an accumulator by
   [accumulator_typing_env] in two fields, is not taken; only its field
   of [SPR.create_invalid] is, alone: [invalid_maker]).

   WHAT THE TEXT DOES there: [DA.typing_env] of the accumulator; the
   prover of the module, of that environment and the type of the
   argument; at the answer [Invalid], [SPR.create_invalid] of the
   accumulator.

   TWO STATEMENTS, AND WHY TWO. The group of the provers in the form of
   the states ([provers_claims], SimplifyMakersStatesSpec.v) is of ONE
   prover, that of the tagged
   immediates ([Number_adjuncts.For_tagged_immediates.unboxed_prover]),
   and says what its answer [Invalid] means in the model only for
   tagged immediates ([possible_tagged_immediate]). So:
   1. THE STATEMENT OF THE FUNCTION ([unary_arith_invalid_states_statement]),
      for the prover of any module: IF THE TEXT RETURNS a result, it is
      an Invalid result ([is_invalid_result]). NOTHING ELSE: nothing of
      the accumulator, of a binding or of the flag. Nothing of the model:
      no group says what the answer [Invalid] of another prover means.
      Its seven instances ([unary_arith_invalid_instances_statement])
      are proved from it.
   2. THE STATEMENT OF THE TAGGED INSTANCE
      ([unary_arith_invalid_tagged_states_statement]), of
      [Unary_int_arith_tagged_immediate.simplify]: the result is
      Invalid AND NO TAGGED INTEGER IS POSSIBLE in the model FOR THE
      TYPE [ty_m] THAT THE TYPE OF THE ARGUMENT READS AS, in [tenv]
      ([possible_tagged_immediate tenv ty_m] is false of every
      integer). It is said of that type, not of every argument that the
      environment allows: nothing here ties an argument of the model to
      [ty_m] (FlambdaSimplifyArithSpec.v, [argument_possible_statement],
      would, with the argument's type in [tenv], the satisfaction of the
      environment, its value a tagged immediate and its range). A STATEMENT
      OF THE SAME FORM FOR THE SIX OTHER MODULES NEEDS A CLAIM OF THEIR
      PROVERS' ANSWER [Invalid], with the model's reading of their
      numbers; there is none, and none is written here.

   THE PREMISES, NARROWED TO WHAT THE PROOFS USE, with one exception below.
   - Of both: the claim of [SPR.create_invalid] alone
     ([invalid_maker], SimplifyUnaryArithPremisesStatesSpec.v; the
     larger group [makers_claims] of SimplifyMakersStatesSpec.v gives
     it: [makers_give_invalid_maker]), and the nest.
   - THE NEST OF THE FUNCTION ([invalid_answered_calls]): [DA.typing_env]
     asked from the states after [s], the prover from the states after
     the state at the end of that call, and it answers [Invalid]. Its
     instance over a machine is the nest [gneed_meet_answered]
     (SimplifyUnaryMachineSpec.v; its answer is an argument) at
     [Invalid]. The prover is an ARGUMENT: a premise says that it keeps
     the states ([prover_keeps], SimplifyUnaryArithBindsStatesSpec.v;
     equivalent to its form over a machine). Each instance's prover has
     it, being a call of the list of record ([prover_keeps_of_list]).
   - THE START CONDITION OF THE TAGGED INSTANCE ([tagged_invalid_start]):
     the type of the argument reads as [ty_m] at the state of the call;
     [tenv] and [ty_m] are a well-formed input of a prover of the
     model; and THE NEST WITH THE READING OF THE ENVIRONMENT: at the
     state at the end of [DA.typing_env], the environment answered
     reads as [tenv]. THAT READING IS A PREMISE: no claim of a group
     says what the environment that [DA.typing_env] answers reads as
     (the reading of an accumulator, [accumulator_reads], is of
     [DA.denv] and [DE.typing_env], not of [DA.typing_env]). The
     tagged statement takes the two readings that follow the states
     ([type_env_follow], SimplifyStatesSpec.v; not all [state_laws]); ITS
     PROOF USES ONE OF THEM, [te_type_follows] (the type of the
     argument carried to the state of the prover); the field of the
     environment is taken and not used, so that premise is not
     field-minimal. And the claim of the prover's answer [Invalid]
     alone ([tagged_invalid_prover]; the group [provers_claims] gives
     it: [provers_give_tagged_invalid_prover]).
   - EVERY PREMISE has its form over a machine with the instance at the
     machine of the text proved equivalent to it ([port_invalid_maker_iff],
     [port_tagged_invalid_prover_iff], [type_env_follow_iff] of
     SimplifyStateLawsMachineProofs.v, [port_prover_keeps_iff],
     [port_invalid_answered_iff], [port_tagged_invalid_start_iff]); the
     joint Example proves the forms over a machine together on one toy.
   - The held inputs are the accumulator and the type of the argument:
     the branch gives no other input to a call.

   THE COMPANION ([unary_arith_invalid_keeps_statement]): at the states
   of record, for a prover that keeps the states ([prover_keeps]), from
   a state that holds the inputs and after which the nest holds, if the
   text returns, the state after is of the record, holds what the start
   held, comes after it, and holds the result. Beside [prover_keeps] and
   the nest, no claim, no reading and no law of the states is in it.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Downwards_acc Flambda Flambda2_types
  Flambda_kind Flambda_primitive Number_adjuncts Simple
  Simplify_primitive_result.
From SimplifyPortAgainstModel Require Export SimplifyMakersStatesSpec
  SimplifyUnaryArithPremisesStatesSpec SimplifyUnaryArithBindsStatesSpec
  SimplifyUnaryArithInvalidMachineSpec.
Import ListNotations.

Module U := SimplifyPort.Simplify_unary_primitive.
Module NA := SimplifyPort.decl.Number_adjuncts.

(* ======================================================================== *)
(* 1. The nest of the function, and the start of the tagged instance      *)
(* ======================================================================== *)

(* THE NEST OF THE FUNCTION: from the states after [s0], the typing
   environment of the accumulator; from the states after the state at
   its end, the prover answers [Invalid]. *)
Definition invalid_answered_calls (St : states) {A : Type}
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 dacc (DA.typing_env dacc)
    (fun _ te s1 =>
       later_ok St s1 (te, arg_ty) (prover te arg_ty)
         (fun _ answer _ => answer = T.Invalid)).

(* THE START CONDITION OF THE TAGGED INSTANCE, of the state [s] of the
   call of the text. *)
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

(* THE SEVEN INSTANCES, the same conclusion; the premise on the prover
   is gone (each module's prover is a call of the list, which gives
   it). *)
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
           /\ forall i : Z, ~ possible_tagged_immediate tenv ty_m i).

(* ======================================================================== *)
(* 4. The companion: the text keeps the states                              *)
(* ======================================================================== *)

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

(* THE NEST OF THE FUNCTION over a machine: [gneed_meet_answered]
   (SimplifyUnaryMachineSpec.v) at the answer [Invalid]. *)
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

(* THE START CONDITION OF THE TAGGED INSTANCE over a machine. *)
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
