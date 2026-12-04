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


(* This file defines [gparameter_claims], the contracts about the
   parameters of a continuation, over a machine (SimplifyMachineSpec.v)
   and with codes for the types of the inputs (SimplifyCodesSpec.v). The
   fields are unproved claims. The evidence for each is that of the field
   of [parameters] (SimplifyJoinContractsSpec.v) with the same name
   without the prefix g_. README.md explains the terms reading, contract,
   model and Rocq text of Simplify.

   Each field has the form [gif_returns_ok St x m Q]: for every fuel and
   every state [s] at which [gok St] holds and which holds the input [x]
   ([gheld]), if the call [m] returns [a] at a state [s'], [Q s a s']
   holds. The type of each input is [El] of a code that the group takes
   as a parameter.

   The readings of [gparam_readings] do not depend on the state. In
   [g_param_name], [tv] looks up the identifier of the variable at the
   state of the call and [tn] the name returned at the state after; [vr]
   and [nr] relate the entries found to their readings ([greads_at]).

   The statements about the equations on the parameters assume the group
   as part of [gequations_groups] (SimplifyJoinEquationsPremiseSpec.v).
   Its instance at the Rocq text of Simplify is [port_parameter_claims]
   (SimplifyJoinParametersPortSpec.v).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The readings of a parameter that do not depend on the state           *)
(* ======================================================================== *)

Record gparam_readings (Bps Bp V Ks : Type) : Type := {
  (* The parameters of a continuation, in their order. *)
  r_params : Bps -> list Bp;
  (* The variable of a parameter, as an identifier of the table of
     variables. *)
  r_param_id : Bp -> V;
  (* The kind with a subkind of a parameter. *)
  r_param_ks : Bp -> Ks
}.

Arguments r_params {Bps Bp V Ks} _ _.
Arguments r_param_id {Bps Bp V Ks} _ _.
Arguments r_param_ks {Bps Bp V Ks} _ _.

(* ======================================================================== *)
(* 2. The group                                                             *)
(* ======================================================================== *)

Section Parameter_claims.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  (* [subkind_of] and [kind_of] give the readings of kinds, which do not
     depend on the state, since a kind holds no identifier. *)
  Record gparameter_claims (St : gstates) (bps_c bp_c ks_c kd_c : code)
      {Dacc Te Ty Smp BVar V Nm Dv Dn : Type}
      (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
      (Jr : gparam_readings (El bps_c) (El bp_c) V (El ks_c))
      (tv : gtable_view MC V Dv) (vr : Dv -> FlambdaModel.variable -> Prop)
      (tn : gtable_view MC Nm Dn)
      (nr : Dn -> FlambdaTypeGrammar.name -> Prop)
      (subkind_of :
         El ks_c ->
         option
           (FlambdaKindModel.flambda_kind * FlambdaKindModel.param_subkind))
      (kind_of : El kd_c -> FlambdaKindModel.flambda_kind)
      (to_list : El bps_c -> m_comp MC (list (El bp_c)))
      (name : El bp_c -> m_comp MC Nm)
      (kind : El bp_c -> m_comp MC (El ks_c))
      (kind_of_subkind : El ks_c -> m_comp MC (El kd_c))
      (bottom : El kd_c -> m_comp MC Ty) : Prop := {
    (* [to_list] returns the list [r_params Jr params'] of the
       parameters. *)
    g_params_to_list :
      forall params' : El bps_c,
        gif_returns_ok St params' (to_list params')
          (fun _ l _ => l = r_params Jr params');
    (* For every variable [x] that is a reading of [r_param_id Jr p]
       through [tv] and [vr] at the state of the call, the name returned
       by [name p] has the reading [Name_var x] at the state after. *)
    g_param_name :
      forall p : El bp_c,
        gif_returns_ok St p (name p)
          (fun s nm s' =>
             forall x : FlambdaModel.variable,
               greads_at tv vr s (r_param_id Jr p) x ->
               greads_at tn nr s' nm (FlambdaTypeGrammar.Name_var x));
    (* [kind p] returns the kind with a subkind [r_param_ks Jr p]. *)
    g_param_kind :
      forall p : El bp_c,
        gif_returns_ok St p (kind p) (fun _ ks _ => ks = r_param_ks Jr p);
    (* If [subkind_of] gives [ks] a reading with the kind [k], then
       [kind_of_subkind ks] returns a kind whose reading by [kind_of] is
       [k]. *)
    g_subkind_kind :
      forall (ks : El ks_c) (k : FlambdaKindModel.flambda_kind)
        (sk : FlambdaKindModel.param_subkind),
        subkind_of ks = Some (k, sk) ->
        gif_returns_ok St ks (kind_of_subkind ks)
          (fun _ k' _ => kind_of k' = k);
    (* [bottom k'] returns a type whose reading at the state after the
       call is the model's bottom type of the kind [kind_of k']. *)
    g_bottom_reads :
      forall k' : El kd_c,
        gif_returns_ok St k' (bottom k')
          (fun _ ty s' =>
             r_type (Rs s') ty
             = Some (FlambdaTypeGrammar.bottom (kind_of k')))
  }.

End Parameter_claims.
