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


(* A DRAFT, ON THE KIT OF CODES. THE CLAIMS OF THE PARAMETERS OF A
   CONTINUATION AT THE MACHINE OF SIMPLIFY'S ROCQ TEXT: the group in
   the form of the states ([parameter_claims]), its instance of the
   form over a machine at the declared calls
   ([port_parameter_claims]: [gparameter_claims] of
   SimplifyJoinParametersMachineSpec.v at [port_machine], the codes
   of the declared types, the readings of each state and the
   readings of a parameter of the folder, [port_param_readings]),
   and that the two are one ([port_parameter_claims_iff_statement];
   proved in SimplifyJoinParametersPortProofs.v).

   THE CLAIMS ARE ASSUMED, NOT PROVED. Each is asked only from a state
   of the record of states given that holds the input of the call
   ([if_returns_ok]); THE INPUT IS READ AT THE STATE OF THE CALL AND
   THE ANSWER AT THE STATE AFTER. What is read from the value alone
   ([params_of J], [param_parts J]) is of no state; the variable of a
   parameter and a name are read at a state, each through a view of
   its table ([tv] with [vr], [tn] with [nr]). THE GROUP HAS NO FIELD
   THAT SAYS THAT WHAT IS READ IS READ THE SAME LATER, and none that
   says that the two views read one entry alike: [param_name_ok] is
   the claim of one call across the two views. [param_name_ok] says
   nothing of an identifier that the view of the variables does not
   read; [subkind_kind_ok] nothing of a kind with a subkind that
   [subkind_of X] does not read; [bottom_reads_ok] has no such guard.
   The head of SimplifyJoinParametersMachineSpec.v says the rest.

   NOT IN THIS FILE: what the landed group [parameters] gives, an
   Example.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_parameter Bound_parameters
  Flambda2_types Flambda_kind Name Variable_.
From SimplifyPortAgainstModel Require Export SimplifyJoinContractsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyJoinParametersMachineSpec.
Import ListNotations.

(* THE CLAIMS ARE ASSUMED, NOT PROVED. [subkind_of X] and [kind_of] are
   readings of no state: a kind, with or without a subkind, holds no
   identifier. *)
Record parameter_claims (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> FlambdaModel.variable -> Prop)
    (tn : table_view SimplifyPort.decl.Name.t Dn)
    (nr : Dn -> FlambdaTypeGrammar.name -> Prop) : Prop := {
  (* The list of the parameters is the list that the parameters read
     as. *)
  (* ASSUMED. The evidence of [params_to_list] of [parameters]. *)
  params_to_list_ok :
    forall params' : SimplifyPort.decl.Bound_parameters.t,
      if_returns_ok St params'
        (SimplifyPort.decl.Bound_parameters.to_list params')
        (fun _ l _ => l = params_of J params');
  (* The name of a parameter reads, at the state after, as every
     variable that the identifier of the variable of the parameter
     reads as at the state of the call. *)
  (* ASSUMED. The evidence of [param_name] of [parameters]. *)
  param_name_ok :
    forall p : SimplifyPort.decl.Bound_parameter.t,
      if_returns_ok St p (SimplifyPort.decl.Bound_parameter.name p)
        (fun s nm s' =>
           forall x : FlambdaModel.variable,
             reads_at tv vr s (fst (param_parts J p)) x ->
             reads_at tn nr s' nm (FlambdaTypeGrammar.Name_var x));
  (* The kind with a subkind of a parameter is the one that the
     parameter reads as. *)
  (* ASSUMED. The evidence of [param_kind] of [parameters]. *)
  param_kind_ok :
    forall p : SimplifyPort.decl.Bound_parameter.t,
      if_returns_ok St p (SimplifyPort.decl.Bound_parameter.kind p)
        (fun _ ks _ => ks = snd (param_parts J p));
  (* The kind of a kind with a subkind that reads is the kind of the
     reading. *)
  (* ASSUMED. The evidence of [subkind_kind] of [parameters]. *)
  subkind_kind_ok :
    forall (ks : K.With_subkind.t) (k : FlambdaKindModel.flambda_kind)
      (sk : FlambdaKindModel.param_subkind),
      subkind_of X ks = Some (k, sk) ->
      if_returns_ok St ks (K.With_subkind.kind ks)
        (fun _ k' _ => kind_of k' = k);
  (* The bottom type of a kind reads, at the state after, as the
     model's bottom type of the kind. *)
  (* ASSUMED. The evidence of [bottom_reads] of [parameters]. *)
  bottom_reads_ok :
    forall k' : K.t,
      if_returns_ok St k' (T.bottom k')
        (fun _ ty s' =>
           type_reads (Rs s') ty (FlambdaTypeGrammar.bottom (kind_of k')))
}.

(* THE READINGS OF A PARAMETER AT THE DECLARED TYPES: those of the
   folder. *)
Definition port_param_readings (J : join_readings)
    : gparam_readings SimplifyPort.decl.Bound_parameters.t
        SimplifyPort.decl.Bound_parameter.t
        SimplifyPort.decl.Variable_.t
        SimplifyPort.decl.Flambda_kind.With_subkind.t :=
  {| r_params := params_of J;
     r_param_id := fun p => fst (param_parts J p);
     r_param_ks := fun p => snd (param_parts J p) |}.

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared calls. *)
Definition port_parameter_claims (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> FlambdaModel.variable -> Prop)
    (tn : table_view SimplifyPort.decl.Name.t Dn)
    (nr : Dn -> FlambdaTypeGrammar.name -> Prop) : Prop :=
  gparameter_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of K.With_subkind.t) (dcode_of K.t)
    (fun s => port_readings (Rs s)) (port_param_readings J) tv vr tn nr
    (subkind_of X) kind_of SimplifyPort.decl.Bound_parameters.to_list
    SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind K.With_subkind.kind T.bottom.

(* THE INSTANCE IS THE GROUP IN THE FORM OF THE STATES. *)
Definition port_parameter_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> FlambdaModel.variable -> Prop)
    (tn : table_view SimplifyPort.decl.Name.t Dn)
    (nr : Dn -> FlambdaTypeGrammar.name -> Prop),
    port_parameter_claims St Rs X J tv vr tn nr
    <-> parameter_claims St Rs X J tv vr tn nr.
