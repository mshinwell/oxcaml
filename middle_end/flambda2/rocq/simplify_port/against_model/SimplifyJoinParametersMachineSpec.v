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


(* MACHINE FORMS; NOTHING IS PROVED HERE. THE TWO STATEMENTS OF THE
   UNIT OF THE EQUATIONS ON THE PARAMETERS TAKE THE GROUP: over a
   machine as a part of [gequations_groups]
   (SimplifyJoinEquationsPremiseSpec.v), at Simplify's Rocq text
   through its instance (SimplifyJoinParametersPortSpec.v). THE
   CLAIMS OF THE PARAMETERS OF A CONTINUATION OVER A MACHINE AND OVER
   CODES: the group
   [gparameter_claims] of the sealed unit equations-states-4 (its file
   of this name, sha256 914b4514...95a4, on the kit before the codes)
   stated again on the kit of codes (SimplifyMachineSpec.v,
   SimplifyCodesSpec.v), with the readings of
   SimplifyMachineReadingsSpec.v. FIVE FIELDS, EACH WITH THE TEXT THAT
   IT HAD, with [El] of a code where the type of an input stood.

   THE CODES. What is held is asked of a value of a type that has a
   code: [gif_returns_ok St x m Q] finds the code of the type of [x]
   from its text. So EVERY TYPE OF AN INPUT OF A CALL OF THE GROUP IS
   [El] OF A CODE THAT THE GROUP TAKES: the parameters of a
   continuation, a parameter, a kind with a subkind, a kind. A type
   that no claim asks to be held stays an ordinary type that the
   group takes: the identifier of a variable and a name (read
   through a view, and not given to a call of the group), a type
   (answered, and read). No field quantifies over an instance of the
   class of the codes.

   WHAT IS READ FROM THE VALUE ALONE, AND WHAT THROUGH A TABLE, as
   before the codes. [gparam_readings], of no state: the parameters
   of a continuation as their list; a parameter as the identifier of
   its variable and as its kind with a subkind. THE VARIABLE OF A
   PARAMETER AND A NAME READ AT A STATE, each through a view of its
   table ([tv] with [vr], [tn] with [nr]; [greads_at]). THE GROUP HAS
   NO FIELD THAT SAYS THAT WHAT IS READ IS READ THE SAME LATER, and
   none that says that the two views read the same entry alike:
   [g_param_name] is the claim of ONE call across the two views (of
   every variable that the identifier of the parameter reads as at
   the state of the call, the name answered reads as its name at the
   state after).

   THE RULE OF EVERY CLAIM. Every field is a claim about a call,
   asked only from a state with [gok] that holds the input of the
   call. THE INPUT IS READ AT THE STATE OF THE CALL AND THE ANSWER AT
   THE STATE AFTER. A CLAIM IS ASSUMED, NOT PROVED; the evidence of
   each is that of the field of [parameters]
   (SimplifyJoinContractsSpec.v) of the name given, and is not
   repeated here. NO CLAIM SAYS THAT A CALL KEEPS THE STATES. WHERE A
   GUARD OF A FIELD DOES NOT HOLD THE FIELD SAYS NOTHING:
   [g_param_name] of an identifier that the view of the variables
   does not read, [g_subkind_kind] of a kind with a subkind that
   [subkind_of] does not read. [g_bottom_reads] has no such guard:
   the bottom type answered must read, and as the model's.

   NOT IN THIS FILE: the instance at Simplify's Rocq text
   ([port_param_readings], [port_parameter_claims]); what the group
   [parameters] gives; an Example (the group holds at the toy of the
   Example of the unit of the equations,
   SimplifyJoinEquationsJointExample.v, where the readings of the
   parameters answer a variable that a call of the toy made).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is read of the parameters from the value alone                   *)
(* ======================================================================== *)

Record gparam_readings (Bps Bp V Ks : Type) : Type := {
  (* The parameters of a continuation, in their order. *)
  r_params : Bps -> list Bp;
  (* The variable of a parameter: an identifier of the table of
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

  (* [subkind_of] and [kind_of] are readings of no state: a kind, with
     or without a subkind, holds no identifier. *)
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
    (* The list of the parameters is the list that the parameters read
       as. *)
    (* ASSUMED. The evidence of [params_to_list] of [parameters]. *)
    g_params_to_list :
      forall params' : El bps_c,
        gif_returns_ok St params' (to_list params')
          (fun _ l _ => l = r_params Jr params');
    (* The name of a parameter reads, at the state after, as every
       variable that the identifier of the variable of the parameter
       reads as at the state of the call. *)
    (* ASSUMED. The evidence of [param_name] of [parameters]. *)
    g_param_name :
      forall p : El bp_c,
        gif_returns_ok St p (name p)
          (fun s nm s' =>
             forall x : FlambdaModel.variable,
               greads_at tv vr s (r_param_id Jr p) x ->
               greads_at tn nr s' nm (FlambdaTypeGrammar.Name_var x));
    (* The kind with a subkind of a parameter is the one that the
       parameter reads as. *)
    (* ASSUMED. The evidence of [param_kind] of [parameters]. *)
    g_param_kind :
      forall p : El bp_c,
        gif_returns_ok St p (kind p) (fun _ ks _ => ks = r_param_ks Jr p);
    (* The kind of a kind with a subkind that reads is the kind of the
       reading. *)
    (* ASSUMED. The evidence of [subkind_kind] of [parameters]. *)
    g_subkind_kind :
      forall (ks : El ks_c) (k : FlambdaKindModel.flambda_kind)
        (sk : FlambdaKindModel.param_subkind),
        subkind_of ks = Some (k, sk) ->
        gif_returns_ok St ks (kind_of_subkind ks)
          (fun _ k' _ => kind_of k' = k);
    (* The bottom type of a kind reads, at the state after, as the
       model's bottom type of the kind. *)
    (* ASSUMED. The evidence of [bottom_reads] of [parameters]. *)
    g_bottom_reads :
      forall k' : El kd_c,
        gif_returns_ok St k' (bottom k')
          (fun _ ty s' =>
             r_type (Rs s') ty
             = Some (FlambdaTypeGrammar.bottom (kind_of k')))
  }.

End Parameter_claims.
