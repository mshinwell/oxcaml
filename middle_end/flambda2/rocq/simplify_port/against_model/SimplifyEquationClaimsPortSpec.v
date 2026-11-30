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

(* THE CLAIM OF THE ADDING OF AN EQUATION
   ([T.Typing_env.add_equation]) AT THE MACHINE OF SIMPLIFY'S ROCQ TEXT:
   the claim in the form of the states ([equation_claims]), the
   instance of the form over a machine at the declared call
   ([port_equation_claims]: [gequation_claims] of
   SimplifyEquationClaimsSpec.v at [port_machine], the codes of the
   declared types and the readings of each state), and that the two
   are one ([port_equation_claims_iff_statement]). THE PREMISE "THIS
   EQUATION KEEPS", the same way: [equation_keeps_calls], its
   instance [port_equation_keeps_calls] and
   [port_equation_keeps_calls_iff_statement].

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Flambda2_types Name.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyReadingsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyMachineReadingsSpec
  SimplifyEquationClaimsSpec.

(* THE CLAIM IS ASSUMED, NOT PROVED. *)
Record equation_claims (St : states) (Rs : ocaml_state -> readings)
    {D : Type} (tn : table_view SimplifyPort.decl.Name.t D)
    (nr : D -> name -> Prop) : Prop := {
  (* ONE CLAIM ON [T.Typing_env.add_equation]. On what is asked of an
     equation (the environment and the type read and fit, the name
     reads through the view of the names, at the state of the call),
     THERE IS an environment of the model that the environment
     answered reads as, at the state after, that loses no valuation
     in which the name has a value of the type, and in which the same
     simples may occur in terms. *)
  (* ASSUMED. The evidence of three fields of the group [environments]
     ([equation_answer_reads], [equation_ok], [equation_terms],
     SimplifyTypingEnvContractsSpec.v), which say the last two parts
     of EVERY environment that the answer reads as: in this form they
     give this claim, and this claim does not give them. OF A VARIABLE
     OF ANOTHER UNIT: the head of SimplifyEquationClaimsSpec.v. *)
  equation_ok :
    forall (te : SimplifyPort.decl.Flambda2_types.Typing_env.t)
      (nm : SimplifyPort.decl.Name.t)
      (ty : SimplifyPort.decl.Flambda2_types.t) (tenv : Typing_env.t)
      (n : name) (t : flambda_type),
      if_returns_ok St (te, nm, ty)
        (SimplifyPort.decl.Flambda2_types.Typing_env.add_equation te nm ty)
        (fun s te' s' =>
           env_reads (Rs s) te tenv
           /\ reads_at tn nr s nm n
           /\ type_reads (Rs s) ty t
           /\ typing_env_fits tenv
           /\ type_fits tenv t ->
           exists tenv' : Typing_env.t,
             env_reads (Rs s') te' tenv'
             /\ (forall (statics : static_env) (valuation : env)
                   (w : value),
                   statics_valid statics ->
                   typing_env_satisfied_strictly statics valuation tenv ->
                   tags_of_blocks valuation tenv ->
                   type_tags_of_blocks valuation t ->
                   value_of_name valuation n = Some w ->
                   type_satisfied statics valuation w t ->
                   exists valuation' : env,
                     extended_from tenv valuation valuation'
                     /\ typing_env_satisfied_strictly statics valuation'
                          tenv'
                     /\ tags_of_blocks valuation' tenv')
             /\ forall s0 : simple,
                  Typing_env.mem_simple
                    (Some FlambdaBindingTime.Name_mode.normal) tenv' s0
                  = Typing_env.mem_simple
                      (Some FlambdaBindingTime.Name_mode.normal) tenv s0)
}.

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared call. *)
Definition port_equation_claims (St : states)
    (Rs : ocaml_state -> readings) {D : Type}
    (tn : table_view SimplifyPort.decl.Name.t D) (nr : D -> name -> Prop)
    : Prop :=
  gequation_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Flambda2_types.t)
    (fun s => port_readings (Rs s)) tn nr
    SimplifyPort.decl.Flambda2_types.Typing_env.add_equation.

(* THE INSTANCE IS THE CLAIM IN THE FORM OF THE STATES. *)
Definition port_equation_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (D : Type)
    (tn : table_view SimplifyPort.decl.Name.t D) (nr : D -> name -> Prop),
    port_equation_claims St Rs tn nr <-> equation_claims St Rs tn nr.

(* THE PREMISE "THIS EQUATION KEEPS", for every unit that takes it:
   asked from the states that follow [s0]. The environment given is
   read at the state of the call, the one answered at the state
   after. A PREMISE, OF EVERY READING BEFORE AND OF EVERY READING
   AFTER. *)
Definition equation_keeps_calls (St : states) (Rs : ocaml_state -> readings)
    (te : SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (nm : SimplifyPort.decl.Name.t)
    (ty : SimplifyPort.decl.Flambda2_types.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, nm, ty)
    (SimplifyPort.decl.Flambda2_types.Typing_env.add_equation te nm ty)
    (fun s te' s' =>
       forall tenv tenv' : Typing_env.t,
         env_reads (Rs s) te tenv ->
         env_reads (Rs s') te' tenv' ->
         typing_env_kept tenv tenv').

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared call. *)
Definition port_equation_keeps_calls (St : states)
    (Rs : ocaml_state -> readings)
    (te : SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (nm : SimplifyPort.decl.Name.t)
    (ty : SimplifyPort.decl.Flambda2_types.t) (s0 : ocaml_state) : Prop :=
  gequation_keeps_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Flambda2_types.t)
    (fun s => port_readings (Rs s))
    SimplifyPort.decl.Flambda2_types.Typing_env.add_equation te nm ty s0.

(* THE INSTANCE IS THE PREMISE IN THE FORM OF THE STATES. *)
Definition port_equation_keeps_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (te : SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (nm : SimplifyPort.decl.Name.t)
    (ty : SimplifyPort.decl.Flambda2_types.t) (s0 : ocaml_state),
    port_equation_keeps_calls St Rs te nm ty s0
    <-> equation_keeps_calls St Rs te nm ty s0.
