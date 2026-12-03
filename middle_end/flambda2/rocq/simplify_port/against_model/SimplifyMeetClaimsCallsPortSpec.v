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


(* THE TWO CLAIMS OF A MEET, EACH ASKED AT ONE CALL OF A RUN, AT THE
   MACHINE OF SIMPLIFY'S ROCQ TEXT.

   WHAT IS HERE. The two premises of SimplifyMeetClaimsCallsSpec.v at
   the declared [T.meet] of the port, in the form of the states.
   - [meet_witness_calls], its instance of the form over a machine
     [port_meet_witness_calls], and the statement that the two are
     one. It is the sentence of the field [meet_witness_ok] of the
     group [meet_claims] (SimplifyEnvironmentsPortSpec.v) at one
     call.
   - [meet_bottom_calls], [port_meet_bottom_calls], and the statement
     that the two are one. It is the sentence of the field
     [meet_bottom_ok] at one call.
   - [meet_claims_give_calls_statement]: the group [meet_claims]
     gives the two premises, of each call and at each [s0].
   - [meet_calls_give_claims_statement]: THE CONVERSE, WHERE [stays]
     IS REFLEXIVE ([stays St s s] at each [s]; it is the field
     [stays_refl] of [stays_laws], SimplifyStatesSpec.v): the two
     premises, of each call and at each [s0], give the group.
     THE STATES OF RECORD HAVE THAT PREMISE: [record_states]
     (SimplifyTextCallsSpec.v) is a set of reached states, and
     [reached_stays_laws] (SimplifyReachedSpec.v,
     SimplifyReachedProofs.v) proves [stays_laws] of each such set.
   The statements are proved in SimplifyMeetClaimsCallsPortProofs.v.

   WHAT THE PREMISES SAY OF A RUN: the head of
   SimplifyMeetClaimsCallsSpec.v says it in the words of their
   definitions. Here [gstays] is [stays], the meet is [T.meet], and
   the readings are [env_reads] and [type_reads] at the reading of
   each state ([Rs], a function of the state).

   WHAT MAY NOT HOLD OF THE COMPILER, as far as it is known: the head
   of SimplifyMeetClaimsCallsSpec.v, and the comments at the two
   fields of [meet_claims]. THE MEET IS ASSUMED: each premise is
   taken as given; what is known of the sentence of [meet_witness_ok]
   at the model's meet is said once, at that field, at the words A
   CASE IS KNOWN.

   TESTED: NOT YET, of the premises as they are stated here.

   THE LIMITS: those of the head of SimplifyMeetClaimsCallsSpec.v. In
   short: a premise is not a fact; a premise is of each state with
   [ok] that [s0] stays to and that holds the inputs; what is gained
   is only that a premise is false where it is false of that call;
   the converse is stated only where [stays] is reflexive. THIS FILE
   STATES HELPERS, NOT A CASE OF THE INDUCTION OVER A TERM.

   WHERE THE TEXT IS FROM. The bodies of [meet_witness_calls] and of
   [meet_bottom_calls] repeat the bodies of the fields
   [meet_witness_ok] and [meet_bottom_ok] of [meet_claims]
   (SimplifyEnvironmentsPortSpec.v), with [later_ok] in the place of
   [if_returns_ok] and with the environment and the two types of the
   model taken at the return. The form follows [meet_terms_calls] and
   [port_meet_terms_calls] (SimplifyTermsCallsPortSpec.v).
   No function of the compiler is transcribed in this file. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Flambda2_types Name Or_bottom.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyTypingEnvContractsSpec.
From SimplifyPortAgainstModel Require Export SimplifyReadingsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyEnvironmentsMachineSpec
  SimplifyEnvironmentsPortSpec SimplifyMeetClaimsCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The two premises on a call of the meet                                *)
(* ======================================================================== *)

(* THE PREMISE "THIS MEET LOSES NO VALUE": asked from the states that
   [s0] stays to. On what is asked of a meet at the state of the call
   ([meet_asked]), where it answers a type and an environment, ONE
   reading of the two at the state after has what the field
   [meet_witness_ok] says. *)
Definition meet_witness_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, ty1, ty2) (T.meet te ty1 ty2)
    (fun s answer s' =>
       forall (tenv : Typing_env.t) (t1 t2 : flambda_type),
         meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
         forall (ty : T.t) (te' : T.Typing_env.t),
           answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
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

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared call. *)
Definition port_meet_witness_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (s0 : ocaml_state) : Prop :=
  gmeet_witness_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) T.meet te ty1 ty2 s0.

(* THE INSTANCE IS THE PREMISE IN THE FORM OF THE STATES. *)
Definition port_meet_witness_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (s0 : ocaml_state),
    port_meet_witness_calls St Rs te ty1 ty2 s0
    <-> meet_witness_calls St Rs te ty1 ty2 s0.

(* THE PREMISE "WHERE THIS MEET ANSWERS [Bottom], NO VALUE HAS BOTH
   TYPES": asked from the states that [s0] stays to. It reads the
   inputs only; it has what the field [meet_bottom_ok] says. *)
Definition meet_bottom_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, ty1, ty2) (T.meet te ty1 ty2)
    (fun s answer _ =>
       forall (tenv : Typing_env.t) (t1 t2 : flambda_type),
         meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
         answer = SimplifyPort.decl.Or_bottom.Bottom ->
         forall (statics : static_env) (valuation : env) (v : value),
           meet_valued statics valuation tenv t1 t2 ->
           ~ (type_satisfied statics valuation v t1
              /\ type_satisfied statics valuation v t2)).

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared call. *)
Definition port_meet_bottom_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (s0 : ocaml_state) : Prop :=
  gmeet_bottom_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) T.meet te ty1 ty2 s0.

(* THE INSTANCE IS THE PREMISE IN THE FORM OF THE STATES. *)
Definition port_meet_bottom_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (s0 : ocaml_state),
    port_meet_bottom_calls St Rs te ty1 ty2 s0
    <-> meet_bottom_calls St Rs te ty1 ty2 s0.

(* ======================================================================== *)
(* 2. From the group [meet_claims]                                          *)
(* ======================================================================== *)

(* THE GROUP GIVES THE TWO PREMISES, of each call and at each [s0]. *)
Definition meet_claims_give_calls_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    meet_claims St Rs ->
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state),
      meet_witness_calls St Rs te ty1 ty2 s0
      /\ meet_bottom_calls St Rs te ty1 ty2 s0.

(* THE CONVERSE, WHERE [stays] IS REFLEXIVE: the two premises, of each
   call and at each [s0], give the group. *)
Definition meet_calls_give_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    (forall s : ocaml_state, stays St s s) ->
    (forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state),
       meet_witness_calls St Rs te ty1 ty2 s0
       /\ meet_bottom_calls St Rs te ty1 ty2 s0) ->
    meet_claims St Rs.
