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


(* THE SIMPLES AT THE NORMAL MODE, ASKED AT ONE CALL OF A RUN, AT THE
   MACHINE OF SIMPLIFY'S ROCQ TEXT: the premises and the claim of
   SimplifyTermsCallsSpec.v in the form of the states, each with its
   instance of the form over a machine at the declared call and the
   statement that the two are one.
   - [equation_terms_calls], [port_equation_terms_calls]: the premise
     on a call of [T.Typing_env.add_equation].
   - [meet_terms_calls], [port_meet_terms_calls]: the premise on a
     call of [T.meet].
   - [equation_sound_claims], [port_equation_sound_claims]: the claim
     of the adding of an equation WITHOUT THE SIMPLES: the field
     [equation_ok] of [equation_claims]
     (SimplifyEquationClaimsPortSpec.v) without its third part.
   - [equation_claims_give_sound_statement]: the claim with three
     parts gives the claim with two.
   - [equation_sound_at_call_statement]: at an anchor, the claim with
     two parts and the premise give what [equation_ok] says of the
     call from that anchor.
   The statements are proved in SimplifyTermsCallsPortProofs.v.

   WHAT THE PREMISE SAYS OF A RUN, IN PLAIN WORDS. At THIS call of
   [T.Typing_env.add_equation] (or THIS call of [T.meet]) of the
   text, at each state with [ok] that stays from the anchor and holds
   the inputs, WHERE THE CALL RETURNS (and, for a meet, answers an
   environment), and where the inputs read as the field asks, no
   simple that was a member of the environment given at the normal
   name mode is lost, and none is added: each reading of the
   environment answered, at the state after, has the members of each
   reading of the environment given. What is asked of the inputs, why
   the name of an equation is not asked to read, and why the premise
   is of each reading: the head of SimplifyTermsCallsSpec.v.

   WHY A PREMISE. The fields [equation_terms] and [meet_terms] of the
   group [environments] (SimplifyTypingEnvContractsSpec.v) say the
   same of all states and all inputs, and ARE RECORDED AS NOT HOLDING
   OF THE COMPILER (README.md, the section CLAIMS THAT DO NOT HOLD OF
   THE COMPILER, the entry AN EQUATION OR A MEET AFTER THE CURRENT
   UNIT CHANGES).

   THE LIMITS (in full, with the list of the files: the head of
   SimplifyTermsCallsSpec.v).
   1. A premise is not a fact: nothing here shows it of a call of the
      compiler. A count on runs was made, outside this tree, at the
      four calls of the compiler's loop of the equations of the
      parameters: the head of SimplifyJoinEquationsMachineSpec.v, at
      the words WHAT A COUNT ON RUNS FOUND AT THE CALLS OF THE LOOP,
      says what it found and what it does not show. A count at the
      calls of some programs is not the premise.
   2. [later_ok] asks the call at EACH state with [ok] that stays from
      the anchor and holds the inputs, and the premise is of each
      reading. A count on runs of the compiler is of the states at
      which those runs made the call, and of the compiler's own
      membership, or of one reading or two forms of one.
   3. NOTHING HERE REPAIRS A STATEMENT THAT TAKES THE GROUP
      [environments] WHOLE: the ways down of an [Apply_cont] and of a
      [Switch], the binding of the variable of a result, the binary
      and the unary primitives for the [Let], the way down of a
      [Let], reification, the load marked mutable, the store to a
      field of a block, and the statements of the join in the form
      of all states.
   4. No nest and no group of the folder is changed in this file.
      The first nest of the equations in the form of the states
      ([loop_asks_calls], SimplifyJoinEquationsStatesSpec.v) takes
      [equation_terms_calls] and [meet_terms_calls], and the two
      statements over the nests
      (SimplifyJoinEquationsStatementsSpec.v) take
      [equation_sound_claims]; they are of other files.

   WHERE THE TEXT IS FROM. [equation_sound] repeats the field
   [equation_ok] of SimplifyEquationClaimsPortSpec.v without its third
   part. The body of [meet_terms_calls] repeats the body of
   [ok_answers] of SimplifyTypingEnvContractsSpec.v at the predicate
   of [meet_terms], with the readings at the states. The binders
   follow [equation_keeps_calls] (SimplifyEquationClaimsPortSpec.v)
   and [meet_keeps_calls] (SimplifyJoinEquationsStatesSpec.v).
   This file follows no file of the compiler. *)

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
  SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEquationClaimsPortSpec SimplifyEnvironmentsMachineSpec
  SimplifyTermsCallsSpec.

(* ======================================================================== *)
(* 1. The premise on a call of the adding of an equation                    *)
(* ======================================================================== *)

(* THE PREMISE "THIS EQUATION KEEPS THE SIMPLES AT THE NORMAL MODE",
   for a unit that takes it: asked from the states that stay from
   [s0]. The environment given and the type are read at the state of
   the call, the environment answered at the state after. A PREMISE,
   OF EACH READING BEFORE AND OF EACH READING AFTER. *)
Definition equation_terms_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t) (ty : T.t)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, nm, ty) (T.Typing_env.add_equation te nm ty)
    (fun s te' s' =>
       forall (tenv tenv' : Typing_env.t) (t : flambda_type),
         env_reads (Rs s) te tenv ->
         type_reads (Rs s) ty t ->
         typing_env_fits tenv ->
         type_fits tenv t ->
         env_reads (Rs s') te' tenv' ->
         same_terms tenv tenv').

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared call. *)
Definition port_equation_terms_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (nm : SimplifyPort.decl.Name.t) (ty : T.t) (s0 : ocaml_state) : Prop :=
  gequation_terms_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of T.t) (fun s => port_readings (Rs s)) T.Typing_env.add_equation
    te nm ty s0.

(* THE INSTANCE IS THE PREMISE IN THE FORM OF THE STATES. *)
Definition port_equation_terms_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (nm : SimplifyPort.decl.Name.t) (ty : T.t) (s0 : ocaml_state),
    port_equation_terms_calls St Rs te nm ty s0
    <-> equation_terms_calls St Rs te nm ty s0.

(* ======================================================================== *)
(* 2. The premise on a call of the meet                                     *)
(* ======================================================================== *)

(* THE PREMISE "THIS MEET KEEPS THE SIMPLES AT THE NORMAL MODE": asked
   from the states that stay from [s0]. On what is asked of a meet at
   the state of the call ([meet_asked]), where it answers a type and
   an environment, each reading of the two at the state after has
   the members of the environment given. *)
Definition meet_terms_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, ty1, ty2) (T.meet te ty1 ty2)
    (fun s answer s' =>
       forall (tenv : Typing_env.t) (t1 t2 : flambda_type),
         meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
         forall (ty : T.t) (te' : T.Typing_env.t) (tenv' : Typing_env.t)
           (t : flambda_type),
           answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
           env_reads (Rs s') te' tenv' ->
           type_reads (Rs s') ty t ->
           same_terms tenv tenv').

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared call. *)
Definition port_meet_terms_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (s0 : ocaml_state) : Prop :=
  gmeet_terms_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) T.meet te ty1 ty2 s0.

(* THE INSTANCE IS THE PREMISE IN THE FORM OF THE STATES. *)
Definition port_meet_terms_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (s0 : ocaml_state),
    port_meet_terms_calls St Rs te ty1 ty2 s0
    <-> meet_terms_calls St Rs te ty1 ty2 s0.

(* ======================================================================== *)
(* 3. The claim of an equation without the simples                          *)
(* ======================================================================== *)

(* THE CLAIM IS ASSUMED, NOT PROVED. *)
Record equation_sound_claims (St : states) (Rs : ocaml_state -> readings)
    {D : Type} (tn : table_view SimplifyPort.decl.Name.t D)
    (nr : D -> name -> Prop) : Prop := {
  (* ONE CLAIM ON [T.Typing_env.add_equation]. On what is asked of an
     equation (the environment and the type read and fit, the name
     reads through the view of the names, at the state of the call),
     THERE IS an environment of the model that the environment
     answered reads as, at the state after, that loses no valuation
     in which the name has a value of the type ([equation_loses_none]
     of SimplifyTermsCallsSpec.v, ALL OF IT: the valuation given back
     agrees with the one given on what the environment given knew,
     satisfies the environment answered strictly, AND HAS NO IMMEDIATE
     UNDER A [Get_tag] RELATION OF THE ENVIRONMENT ANSWERED; the
     comment at that Definition says the guards, and that the tree
     has no evidence for the last part). NOTHING OF THE SIMPLES AT
     THE NORMAL MODE: that is [equation_terms_calls], a premise on a
     call. *)
  (* ASSUMED. The evidence of the field [equation_ok] of
     [equation_claims] (SimplifyEquationClaimsPortSpec.v), which says
     this and one part more. *)
  equation_sound :
    forall (te : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t) (ty : T.t)
      (tenv : Typing_env.t) (n : name) (t : flambda_type),
      if_returns_ok St (te, nm, ty) (T.Typing_env.add_equation te nm ty)
        (fun s te' s' =>
           env_reads (Rs s) te tenv
           /\ reads_at tn nr s nm n
           /\ type_reads (Rs s) ty t
           /\ typing_env_fits tenv
           /\ type_fits tenv t ->
           exists tenv' : Typing_env.t,
             env_reads (Rs s') te' tenv'
             /\ equation_loses_none tenv n t tenv')
}.

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared call. *)
Definition port_equation_sound_claims (St : states)
    (Rs : ocaml_state -> readings) {D : Type}
    (tn : table_view SimplifyPort.decl.Name.t D) (nr : D -> name -> Prop)
    : Prop :=
  gequation_sound_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of T.t) (fun s => port_readings (Rs s)) tn nr
    T.Typing_env.add_equation.

(* THE INSTANCE IS THE CLAIM IN THE FORM OF THE STATES. *)
Definition port_equation_sound_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (D : Type)
    (tn : table_view SimplifyPort.decl.Name.t D) (nr : D -> name -> Prop),
    port_equation_sound_claims St Rs tn nr
    <-> equation_sound_claims St Rs tn nr.

(* ======================================================================== *)
(* 4. What is proved of the two forms                                       *)
(* ======================================================================== *)

(* THE CLAIM WITH THREE PARTS GIVES THE CLAIM WITH TWO. *)
Definition equation_claims_give_sound_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (D : Type)
    (tn : table_view SimplifyPort.decl.Name.t D) (nr : D -> name -> Prop),
    equation_claims St Rs tn nr -> equation_sound_claims St Rs tn nr.

(* AT AN ANCHOR, THE CLAIM WITH TWO PARTS AND THE PREMISE GIVE WHAT
   [equation_ok] SAYS OF THE CALL: from the states that stay from
   [s0], on what is asked of the equation, there is one reading of
   the environment answered that loses no valuation and has the
   members of the environment given. *)
Definition equation_sound_at_call_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (D : Type)
    (tn : table_view SimplifyPort.decl.Name.t D) (nr : D -> name -> Prop),
    equation_sound_claims St Rs tn nr ->
    forall (te : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t) (ty : T.t)
      (tenv : Typing_env.t) (n : name) (t : flambda_type)
      (s0 : ocaml_state),
      equation_terms_calls St Rs te nm ty s0 ->
      later_ok St s0 (te, nm, ty) (T.Typing_env.add_equation te nm ty)
        (fun s te' s' =>
           env_reads (Rs s) te tenv
           /\ reads_at tn nr s nm n
           /\ type_reads (Rs s) ty t
           /\ typing_env_fits tenv
           /\ type_fits tenv t ->
           exists tenv' : Typing_env.t,
             env_reads (Rs s') te' tenv'
             /\ equation_loses_none tenv n t tenv'
             /\ same_terms tenv tenv').
