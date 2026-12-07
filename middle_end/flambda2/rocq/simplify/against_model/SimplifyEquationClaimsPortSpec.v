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

(* This file states two things about [T.Typing_env.add_equation] at the
   machine of the Rocq text of Simplify ([port_machine]): the contract
   [equation_claims] on what the call returns, and the premise
   [equation_keeps_calls] that the call keeps the typing environment.
   Each is written in the form of the states, and again as the instance of
   its form over a machine (SimplifyEquationClaimsSpec.v) at
   [port_machine], at the codes of the declared types and the reading of
   each state. Two statements say that the two forms are equivalent:
   - [port_equation_claims_iff_statement], for the contract;
   - [port_equation_keeps_calls_iff_statement], for the premise.

   The field of [equation_claims] is an unproved claim. README.md explains
   the terms reading, contract, Rocq text of Simplify, codes, the form of
   the states and over a machine.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Flambda2_types Name.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyReadingsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyMachineReadingsSpec
  SimplifyEquationClaimsSpec.

(* This is the contract on [T.Typing_env.add_equation], in the form of
   the states. *)
Record equation_claims (St : states) (Rs : ocaml_state -> readings)
    {D : Type} (tn : table_view Simplify.decl.Name.t D)
    (nr : D -> name -> Prop) : Prop := {
  (* Take a return of [T.Typing_env.add_equation te nm ty] from an [ok]
     state that holds its inputs, at which [te], [nm] and [ty] have the
     readings [tenv], [n] and [t] ([nm] through the view [tn]), with
     [typing_env_fits] of [tenv] and [type_fits] of [t]. Then the answer
     has a reading [tenv'] at the state after, with two properties. For
     each valuation that meets the conditions below and gives [n] a value
     of type [t], there is one that agrees with it on the variables that
     [tenv] binds ([extended_from]), satisfies [tenv'] strictly and meets
     [tags_of_blocks]. And [tenv'] has the same simples as [tenv] at the
     normal name mode. *)
  (* Evidence: that of the fields [equation_answer_reads], [equation_ok]
     and [equation_terms] of [environments]
     (SimplifyTypingEnvContractsSpec.v). They are stated at one reading
     [R] and say the two properties of every reading of the answer. *)
  equation_ok :
    forall (te : Simplify.decl.Flambda2_types.Typing_env.t)
      (nm : Simplify.decl.Name.t)
      (ty : Simplify.decl.Flambda2_types.t) (tenv : Typing_env.t)
      (n : name) (t : flambda_type),
      if_returns_ok St (te, nm, ty)
        (Simplify.decl.Flambda2_types.Typing_env.add_equation te nm ty)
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

(* This is [gequation_claims] at [port_machine], for the declared
   [T.Typing_env.add_equation]. *)
Definition port_equation_claims (St : states)
    (Rs : ocaml_state -> readings) {D : Type}
    (tn : table_view Simplify.decl.Name.t D) (nr : D -> name -> Prop)
    : Prop :=
  gequation_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Flambda2_types.Typing_env.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Flambda2_types.t)
    (fun s => port_readings (Rs s)) tn nr
    Simplify.decl.Flambda2_types.Typing_env.add_equation.

(* [port_equation_claims] is equivalent to [equation_claims]. *)
Definition port_equation_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (D : Type)
    (tn : table_view Simplify.decl.Name.t D) (nr : D -> name -> Prop),
    port_equation_claims St Rs tn nr <-> equation_claims St Rs tn nr.

(* The premise that [T.Typing_env.add_equation] keeps the typing
   environment ([later_ok]): from every [ok] state after [s0] that holds
   the inputs, if the call returns, [typing_env_kept] relates every
   reading of [te] at the state of the call to every reading of the
   answer at the state after. *)
Definition equation_keeps_calls (St : states) (Rs : ocaml_state -> readings)
    (te : Simplify.decl.Flambda2_types.Typing_env.t)
    (nm : Simplify.decl.Name.t)
    (ty : Simplify.decl.Flambda2_types.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, nm, ty)
    (Simplify.decl.Flambda2_types.Typing_env.add_equation te nm ty)
    (fun s te' s' =>
       forall tenv tenv' : Typing_env.t,
         env_reads (Rs s) te tenv ->
         env_reads (Rs s') te' tenv' ->
         typing_env_kept tenv tenv').

(* This is [gequation_keeps_calls] at [port_machine], for the declared
   [T.Typing_env.add_equation]. *)
Definition port_equation_keeps_calls (St : states)
    (Rs : ocaml_state -> readings)
    (te : Simplify.decl.Flambda2_types.Typing_env.t)
    (nm : Simplify.decl.Name.t)
    (ty : Simplify.decl.Flambda2_types.t) (s0 : ocaml_state) : Prop :=
  gequation_keeps_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Flambda2_types.Typing_env.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Flambda2_types.t)
    (fun s => port_readings (Rs s))
    Simplify.decl.Flambda2_types.Typing_env.add_equation te nm ty s0.

(* [port_equation_keeps_calls] is equivalent to
   [equation_keeps_calls]. *)
Definition port_equation_keeps_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (te : Simplify.decl.Flambda2_types.Typing_env.t)
    (nm : Simplify.decl.Name.t)
    (ty : Simplify.decl.Flambda2_types.t) (s0 : ocaml_state),
    port_equation_keeps_calls St Rs te nm ty s0
    <-> equation_keeps_calls St Rs te nm ty s0.
