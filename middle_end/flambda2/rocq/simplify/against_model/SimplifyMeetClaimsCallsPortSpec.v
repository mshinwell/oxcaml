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


(* This file writes each of the two claims of the group [meet_claims]
   (SimplifyEnvironmentsPortSpec.v) as a premise on one call of the
   declared [T.meet], at the machine of the text and in the form of the
   states. A field of [meet_claims] is asked of every call of the meet; a
   premise here is asked of one call, from the states with [ok] that come
   after a given state [s0] and hold the inputs ([later_ok]). [Rs] gives
   a reading at each state.
   README.md explains the terms reading, declared function, over a machine,
   the machine of the text, the form of the states and [stays].
   - [meet_witness_calls], [meet_bottom_calls]: the two premises.
   - [port_meet_witness_calls_iff_statement],
     [port_meet_bottom_calls_iff_statement]: each premise is equivalent to
     the instance of its form over a machine (SimplifyMeetClaimsCallsSpec.v).
   - [meet_claims_give_calls_statement]: [meet_claims] gives both premises,
     for every call and every [s0].
   - [meet_calls_give_claims_statement]: if [stays] is reflexive, the
     converse holds. For every choice of starts, [reached_stays_laws]
     gives reflexivity for [record_states].
   The theorems are proved in SimplifyMeetClaimsCallsPortProofs.v. The
   bodies of the two premises repeat those of the fields [meet_witness_ok]
   and [meet_bottom_ok], with [later_ok] in place of [if_returns_ok] and the
   model's environment and two types quantified after the return. Their
   form follows [meet_terms_calls] and [port_meet_terms_calls]
   (SimplifyTermsCallsPortSpec.v). *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Flambda2_types Name Or_bottom.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyTypingEnvContractsSpec.
From SimplifyAgainstModel Require Export SimplifyReadingsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyEnvironmentsMachineSpec
  SimplifyEnvironmentsPortSpec SimplifyMeetClaimsCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The two premises on a call of the meet                                *)
(* ======================================================================== *)

(* The premise that this call of the meet loses no value: for readings of
   the inputs at the state of the call that satisfy [meet_asked], where the
   call answers a type and an environment, some reading of the two at the
   state after has the properties of the field [meet_witness_ok]. *)
Definition meet_witness_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, ty1, ty2) (T.meet te ty1 ty2)
    (fun s answer s' =>
       forall (tenv : Typing_env.t) (t1 t2 : flambda_type),
         meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
         forall (ty : T.t) (te' : T.Typing_env.t),
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           exists (tenv' : Typing_env.t) (t : flambda_type),
             env_reads (Rs s') te' tenv'
             /\ type_reads (Rs s') ty t
             /\ forall (statics : static_env) (valuation : env)
                  (v : value),
                  meet_valued statics valuation tenv t1 t2 ->
                  type_satisfied statics valuation v t1 ->
                  type_satisfied statics valuation v t2 ->
                  exists valuation' : env,
                    extended_from tenv valuation valuation'
                    /\ typing_env_satisfied_strictly statics valuation'
                         tenv'
                    /\ type_satisfied statics valuation' v t
                    /\ tags_of_blocks valuation' tenv'
                    /\ type_tags_of_blocks valuation' t).

(* The instance of the form over a machine [gmeet_witness_calls]. *)
Definition port_meet_witness_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (s0 : ocaml_state) : Prop :=
  gmeet_witness_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) T.meet te ty1 ty2 s0.

(* The instance is equivalent to [meet_witness_calls]. *)
Definition port_meet_witness_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (s0 : ocaml_state),
    port_meet_witness_calls St Rs te ty1 ty2 s0
    <-> meet_witness_calls St Rs te ty1 ty2 s0.

(* If this call answers [Bottom], then for readings of the inputs that
   satisfy [meet_asked], no value has both input types under any static
   environment and valuation that satisfy [meet_valued]. *)
Definition meet_bottom_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, ty1, ty2) (T.meet te ty1 ty2)
    (fun s answer _ =>
       forall (tenv : Typing_env.t) (t1 t2 : flambda_type),
         meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
         answer = Simplify.decl.Or_bottom.Bottom ->
         forall (statics : static_env) (valuation : env) (v : value),
           meet_valued statics valuation tenv t1 t2 ->
           ~ (type_satisfied statics valuation v t1
              /\ type_satisfied statics valuation v t2)).

(* The instance of the form over a machine [gmeet_bottom_calls]. *)
Definition port_meet_bottom_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (s0 : ocaml_state) : Prop :=
  gmeet_bottom_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) T.meet te ty1 ty2 s0.

(* The instance is equivalent to [meet_bottom_calls]. *)
Definition port_meet_bottom_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (s0 : ocaml_state),
    port_meet_bottom_calls St Rs te ty1 ty2 s0
    <-> meet_bottom_calls St Rs te ty1 ty2 s0.

(* ======================================================================== *)
(* 2. From the group [meet_claims]                                          *)
(* ======================================================================== *)

(* [meet_claims] gives both premises, for every call and every [s0]. *)
Definition meet_claims_give_calls_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    meet_claims St Rs ->
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state),
      meet_witness_calls St Rs te ty1 ty2 s0
      /\ meet_bottom_calls St Rs te ty1 ty2 s0.

(* The converse, where [stays] is reflexive: both premises, for every
   call and every [s0], give [meet_claims]. *)
Definition meet_calls_give_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    (forall s : ocaml_state, stays St s s) ->
    (forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state),
       meet_witness_calls St Rs te ty1 ty2 s0
       /\ meet_bottom_calls St Rs te ty1 ty2 s0) ->
    meet_claims St Rs.
