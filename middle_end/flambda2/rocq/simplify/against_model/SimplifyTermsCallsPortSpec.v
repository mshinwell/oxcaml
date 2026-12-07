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


(* This file holds the premises and the claim of SimplifyTermsCallsSpec.v
   on [T.Typing_env.add_equation] and [T.meet] in the form of the states, at
   the machine of the Rocq text of Simplify. Each has its instance of the
   form over a machine, with a statement that the two agree; the proofs are
   in SimplifyTermsCallsPortProofs.v. README.md explains the terms reading,
   contract, form of the states, over a machine and Rocq text of Simplify.

   [equation_terms_calls] and [meet_terms_calls] are premises on one call,
   asked at every fuel and every state after an anchor [s0] with [ok] that
   holds the inputs. Where the call returns, and under the conditions on
   readings that each states, the readings of the environment given and of
   the environment answered have the same simples at the normal name mode.

   [equation_sound_claims] is a group of one contract: what the field
   [equation_ok] of [equation_claims] (SimplifyEquationClaimsPortSpec.v)
   states, apart from its part on the simples.
   [equation_sound_at_call_statement] shows that, with
   [equation_terms_calls], it gives what [equation_ok] says of a call.

   The body of [meet_terms_calls] repeats that of [ok_answers]
   (SimplifyTypingEnvContractsSpec.v) at the predicate of [meet_terms], with
   the readings at the states. The binders follow [equation_keeps_calls]
   (SimplifyEquationClaimsPortSpec.v) and [meet_keeps_calls]
   (SimplifyJoinEquationsStatesSpec.v). This file follows no file of the
   compiler. *)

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
  SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEquationClaimsPortSpec SimplifyEnvironmentsMachineSpec
  SimplifyTermsCallsSpec.

(* ======================================================================== *)
(* 1. The premise on a call of the adding of an equation                    *)
(* ======================================================================== *)

(* At each call of [T.Typing_env.add_equation] that [later_ok] asks from
   [s0], if the call returns: for each reading of the environment given at
   which [typing_env_fits] holds and each reading of the type that fits it
   ([type_fits]), each reading of the environment answered has the same
   simples at the normal name mode ([same_terms]). *)
Definition equation_terms_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (nm : Simplify.decl.Name.t) (ty : T.t)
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

(* This is [gequation_terms_calls] at the machine of the text and at the
   declared [T.Typing_env.add_equation]. *)
Definition port_equation_terms_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (nm : Simplify.decl.Name.t) (ty : T.t) (s0 : ocaml_state) : Prop :=
  gequation_terms_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of Simplify.decl.Name.t)
    (dcode_of T.t) (fun s => port_readings (Rs s)) T.Typing_env.add_equation
    te nm ty s0.

(* The two forms of the premise agree. *)
Definition port_equation_terms_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (nm : Simplify.decl.Name.t) (ty : T.t) (s0 : ocaml_state),
    port_equation_terms_calls St Rs te nm ty s0
    <-> equation_terms_calls St Rs te nm ty s0.

(* ======================================================================== *)
(* 2. The premise on a call of the meet                                     *)
(* ======================================================================== *)

(* At each call of [T.meet] that [later_ok] asks from [s0]: for readings of
   the inputs with [meet_asked], where the meet returns an environment and a
   type that has a reading, each reading of that environment has the same
   simples at the normal name mode ([same_terms]) as the one given. *)
Definition meet_terms_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (ty1 ty2 : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, ty1, ty2) (T.meet te ty1 ty2)
    (fun s answer s' =>
       forall (tenv : Typing_env.t) (t1 t2 : flambda_type),
         meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
         forall (ty : T.t) (te' : T.Typing_env.t) (tenv' : Typing_env.t)
           (t : flambda_type),
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           env_reads (Rs s') te' tenv' ->
           type_reads (Rs s') ty t ->
           same_terms tenv tenv').

(* This is [gmeet_terms_calls] at the machine of the text and at the
   declared [T.meet]. *)
Definition port_meet_terms_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (s0 : ocaml_state) : Prop :=
  gmeet_terms_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) T.meet te ty1 ty2 s0.

(* The two forms of the premise agree. *)
Definition port_meet_terms_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (s0 : ocaml_state),
    port_meet_terms_calls St Rs te ty1 ty2 s0
    <-> meet_terms_calls St Rs te ty1 ty2 s0.

(* ======================================================================== *)
(* 3. The claim of an equation without the simples                          *)
(* ======================================================================== *)

(* A group of one contract on [T.Typing_env.add_equation]. *)
Record equation_sound_claims (St : states) (Rs : ocaml_state -> readings)
    {D : Type} (tn : table_view Simplify.decl.Name.t D)
    (nr : D -> name -> Prop) : Prop := {
  (* Where [T.Typing_env.add_equation] returns from a state with [ok] that
     holds its inputs, and the input conditions below hold, the
     environment answered has a reading at the state after with
     [equation_loses_none] (SimplifyTermsCallsSpec.v). *)
  equation_sound :
    forall (te : T.Typing_env.t) (nm : Simplify.decl.Name.t) (ty : T.t)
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

(* This is [gequation_sound_claims] at the machine of the text and at the
   declared [T.Typing_env.add_equation]. *)
Definition port_equation_sound_claims (St : states)
    (Rs : ocaml_state -> readings) {D : Type}
    (tn : table_view Simplify.decl.Name.t D) (nr : D -> name -> Prop)
    : Prop :=
  gequation_sound_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of Simplify.decl.Name.t)
    (dcode_of T.t) (fun s => port_readings (Rs s)) tn nr
    T.Typing_env.add_equation.

(* The two forms of the claim agree. *)
Definition port_equation_sound_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (D : Type)
    (tn : table_view Simplify.decl.Name.t D) (nr : D -> name -> Prop),
    port_equation_sound_claims St Rs tn nr
    <-> equation_sound_claims St Rs tn nr.

(* ======================================================================== *)
(* 4. The statements                                                        *)
(* ======================================================================== *)

(* [equation_claims] gives [equation_sound_claims]. *)
Definition equation_claims_give_sound_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (D : Type)
    (tn : table_view Simplify.decl.Name.t D) (nr : D -> name -> Prop),
    equation_claims St Rs tn nr -> equation_sound_claims St Rs tn nr.

(* Under [equation_sound_claims] and [equation_terms_calls] at [s0]: where a
   call that [later_ok] asks from [s0] returns, under the input conditions
   below, the environment answered has one reading with both
   [equation_loses_none] and [same_terms]. *)
Definition equation_sound_at_call_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (D : Type)
    (tn : table_view Simplify.decl.Name.t D) (nr : D -> name -> Prop),
    equation_sound_claims St Rs tn nr ->
    forall (te : T.Typing_env.t) (nm : Simplify.decl.Name.t) (ty : T.t)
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
