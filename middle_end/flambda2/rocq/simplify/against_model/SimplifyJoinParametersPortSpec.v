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


(* This file defines [parameter_claims], the contracts about the
   parameters of a continuation, stated over the states of the Rocq text
   of Simplify (SimplifyStatesSpec.v). It also defines
   [port_parameter_claims], the group [gparameter_claims] of
   SimplifyJoinParametersMachineSpec.v taken at the machine of the Rocq
   text, [port_machine], and at its declared calls. It states that the two
   are equivalent ([port_parameter_claims_iff_statement], proved in
   SimplifyJoinParametersPortProofs.v). README.md explains the terms
   reading, contract, model and Rocq text of Simplify.

   The fields of [parameter_claims] are unproved claims. The evidence of
   [params_to_list_ok] is that of [params_to_list] in [parameters]
   (SimplifyJoinContractsSpec.v), and likewise for each field. Each field
   uses [if_returns_ok St x m Q]: for every fuel and every state [s] at
   which [ok St] holds and which holds the input [x], if the call [m]
   returns [a] at a state [s'], [Q s a s'] holds. So a reading of the
   input is taken at the state of the call, and a reading of the answer at
   the state after.

   The readings [params_of J] and [param_parts J] do not depend on the
   state. A variable identifier or a name has a reading at a state if its
   lookup in the table that [tv] or [tn] views succeeds and [vr] or [nr]
   relates the entry to that reading ([reads_at]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Bound_parameter Bound_parameters
  Flambda2_types Flambda_kind Name Variable_.
From SimplifyAgainstModel Require Export SimplifyJoinContractsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyJoinParametersMachineSpec.
Import ListNotations.

(* [subkind_of X] and [kind_of] give the readings of kinds, which do not
   depend on the state, since a kind holds no identifier. *)
Record parameter_claims (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> FlambdaIdentifiers.variable -> Prop)
    (tn : table_view Simplify.decl.Name.t Dn)
    (nr : Dn -> FlambdaTypeGrammar.name -> Prop) : Prop := {
  (* [Bound_parameters.to_list params'] returns the list
     [params_of J params'] of the parameters. *)
  params_to_list_ok :
    forall params' : Simplify.decl.Bound_parameters.t,
      if_returns_ok St params'
        (Simplify.decl.Bound_parameters.to_list params')
        (fun _ l _ => l = params_of J params');
  (* For every reading [x] of the identifier [fst (param_parts J p)]
     through [tv] and [vr] at the state of the call, [Bound_parameter.name p]
     returns a name with the reading [Name_var x] through [tn] and [nr] at
     the state after. *)
  param_name_ok :
    forall p : Simplify.decl.Bound_parameter.t,
      if_returns_ok St p (Simplify.decl.Bound_parameter.name p)
        (fun s nm s' =>
           forall x : FlambdaIdentifiers.variable,
             reads_at tv vr s (fst (param_parts J p)) x ->
             reads_at tn nr s' nm (FlambdaTypeGrammar.Name_var x));
  (* [Bound_parameter.kind p] returns the kind with a subkind
     [snd (param_parts J p)]. *)
  param_kind_ok :
    forall p : Simplify.decl.Bound_parameter.t,
      if_returns_ok St p (Simplify.decl.Bound_parameter.kind p)
        (fun _ ks _ => ks = snd (param_parts J p));
  (* If [subkind_of X] gives [ks] a reading with the kind [k], then
     [K.With_subkind.kind ks] returns a kind whose reading by [kind_of]
     is [k]. *)
  subkind_kind_ok :
    forall (ks : K.With_subkind.t) (k : FlambdaKind.flambda_kind)
      (sk : FlambdaKind.param_subkind),
      subkind_of X ks = Some (k, sk) ->
      if_returns_ok St ks (K.With_subkind.kind ks)
        (fun _ k' _ => kind_of k' = k);
  (* [T.bottom k'] returns a type that has, under the readings of the
     state after the call, the model's bottom type of the kind
     [kind_of k'] as a reading. *)
  bottom_reads_ok :
    forall k' : K.t,
      if_returns_ok St k' (T.bottom k')
        (fun _ ty s' =>
           type_reads (Rs s') ty (FlambdaTypeGrammar.bottom (kind_of k')))
}.

(* These are the readings [gparam_readings] at the declared types of the
   Rocq text, given by [params_of J] and [param_parts J]. *)
Definition port_param_readings (J : join_readings)
    : gparam_readings Simplify.decl.Bound_parameters.t
        Simplify.decl.Bound_parameter.t
        Simplify.decl.Variable_.t
        Simplify.decl.Flambda_kind.With_subkind.t :=
  {| r_params := params_of J;
     r_param_id := fun p => fst (param_parts J p);
     r_param_ks := fun p => snd (param_parts J p) |}.

(* This is [gparameter_claims] at [port_machine] and the declared calls,
   with the readings [port_readings] at each state, [port_param_readings J]
   and, for the types of the inputs, the codes ([dcode_of]) that represent
   the declared types. *)
Definition port_parameter_claims (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> FlambdaIdentifiers.variable -> Prop)
    (tn : table_view Simplify.decl.Name.t Dn)
    (nr : Dn -> FlambdaTypeGrammar.name -> Prop) : Prop :=
  gparameter_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of K.With_subkind.t) (dcode_of K.t)
    (fun s => port_readings (Rs s)) (port_param_readings J) tv vr tn nr
    (subkind_of X) kind_of Simplify.decl.Bound_parameters.to_list
    Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind K.With_subkind.kind T.bottom.

(* [port_parameter_claims] holds exactly when [parameter_claims]
   holds. *)
Definition port_parameter_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> FlambdaIdentifiers.variable -> Prop)
    (tn : table_view Simplify.decl.Name.t Dn)
    (nr : Dn -> FlambdaTypeGrammar.name -> Prop),
    port_parameter_claims St Rs X J tv vr tn nr
    <-> parameter_claims St Rs X J tv vr tn nr.
