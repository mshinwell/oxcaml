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


(* A DRAFT, ON THE KIT OF CODES. THE WHOLE PREMISE OF EACH OF THE TWO
   STATEMENTS OF THE UNIT OF THE EQUATIONS ON THE PARAMETERS OF A
   CONTINUATION, AS ONE DEFINITION OVER A MACHINE AND OVER CODES
   ([gequations_premise], [gequations_names_premise]), so that the
   statements are said with no premise in a form over the machine of
   Simplify's Rocq text ([equations_on_params_machine_statement],
   [equations_names_machine_statement],
   SimplifyJoinEquationsStatementsSpec.v), and so that the Example
   (SimplifyJoinEquationsJointExample.v) shows the whole premise at
   a toy machine. NOTHING IS PROVED HERE.

   WHAT A PREMISE IS MADE OF.
   - [gequations_groups]: what both statements take of the laws and
     of the claims: the law of the readings; that the two views
     follow the states ([gview_follows], of the kit); the claims of
     a meet ([gmeet_claims]), of the adding of an equation
     ([gequation_sound_claims], SimplifyTermsCallsSpec.v: the claim
     [gequation_claims] of SimplifyEquationClaimsSpec.v without its
     part of the simples at the normal name mode, which is asked of
     the calls of the first nest), of the unknown type of a subkind
     ([gsubkind_claims]) and of the parameters ([gparameter_claims]).
     THE LAW OF THE READINGS IS ITS FIRST PART, in the kit's form over
     a machine ([gtype_env_follow], SimplifyStateLawsMachineSpec.v):
     the reading of a type held and the readings of an environment
     held are the same at a later state. For that form the readings
     are over codes: the types of an accumulator, of a simple and of
     a bound variable, which the unit does not read, are [El] of
     three codes that the definitions take.
   - Of the state [s] of the call of the text: it has [gok], it holds
     the inputs, and THE START CONDITION ([gequations_start];
     [gequations_names_start] for the second statement): the
     environment reads, the parameters read ([gparams_read_at]: the
     variable of each through the view of the variables, at that
     state), the types of the arguments read as aliases
     ([garg_types_read]), the inputs fit ([gequations_inputs_fit]),
     and THE NEST ([gloop_asks_calls]; and [gloop_adds_no_name_calls]
     for the second), asked from the states that follow [s].
   The three definitions of what is read at the start have the text
   of [params_read_at] (SimplifyJoinEquationsStatesSpec.v), of the
   landed [arg_types_read] (SimplifyExprReadingsSpec.v) and of the
   landed [equations_inputs_fit] (SimplifyJoinEquationsSpec.v), with
   the readings over a machine.

   This file follows no file of the compiler.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Or_bottom.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEnvironmentsMachineSpec SimplifyJoinParametersMachineSpec
  SimplifyJoinEquationsMachineSpec SimplifyStateLawsMachineSpec.
Import ListNotations.

Section Premise.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Variable St : gstates.
  Variables te_c ty_c bps_c bp_c nm_c ks_c kd_c mw_c am_c : code.
  Variables dacc_c smp_c bvar_c : code.
  Variables V Dv Dn : Type.
  Variable Rs :
    m_state MC ->
    greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c).
  Variable Jr : gparam_readings (El bps_c) (El bp_c) V (El ks_c).
  Variable tv : gtable_view MC V Dv.
  Variable vr : Dv -> variable -> Prop.
  Variable tn : gtable_view MC (El nm_c) Dn.
  Variable nr : Dn -> FlambdaTypeGrammar.name -> Prop.
  Variable subkind_of : El ks_c -> option (flambda_kind * param_subkind).
  Variable kind_of : El kd_c -> flambda_kind.
  Variable to_list : El bps_c -> m_comp MC (list (El bp_c)).
  Variable name : El bp_c -> m_comp MC (El nm_c).
  Variable kind : El bp_c -> m_comp MC (El ks_c).
  Variable has_useful_subkind_info : El ks_c -> m_comp MC bool.
  Variable kind_of_subkind : El ks_c -> m_comp MC (El kd_c).
  Variable machine_width : El te_c -> m_comp MC (El mw_c).
  Variable mw64 : El mw_c.
  Variable unknown_with_subkind :
    option (El am_c) -> El mw_c -> El ks_c -> m_comp MC (El ty_c).
  Variable meet :
    El te_c -> El ty_c -> El ty_c ->
    m_comp MC (SimplifyPort.decl.Or_bottom.t (El ty_c * El te_c)).
  Variable bottom : El kd_c -> m_comp MC (El ty_c).
  Variable add_equation :
    El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c).

  (* ====================================================================== *)
  (* 1. What is read at the start                                           *)
  (* ====================================================================== *)

  (* THE PARAMETERS READ, AT A STATE, as the variables [params], in
     their order, and as the kinds and the subkinds [kinds], one for
     each: the variable of each parameter is read through the view of
     the table of variables, at that state. *)
  Definition gparams_read_at (s : m_state MC) (params' : El bps_c)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) : Prop :=
    Forall2 (fun p x => greads_at tv vr s (r_param_id Jr p) x)
      (r_params Jr params') params
    /\ Forall2 (fun p k => subkind_of (r_param_ks Jr p) = Some k)
         (r_params Jr params') kinds.

  (* The types read, at a state, as the aliases of the arguments. *)
  Definition garg_types_read (s : m_state MC) (tys : list (El ty_c))
      (args : list simple) : Prop :=
    Forall2
      (fun ty s_m =>
         exists ty_m : flambda_type,
           r_type (Rs s) ty = Some ty_m /\ get_alias_opt ty_m = Some s_m)
      tys args.

  (* The inputs fit: the environment; the parameters are defined in
     it; what each type reads as fits it and is of the kind of its
     parameter. *)
  Definition gequations_inputs_fit (s : m_state MC) (tenv : Typing_env.t)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind))
      (tys : list (El ty_c)) : Prop :=
    typing_env_fits tenv
    /\ Forall (fun x => Typing_env.mem None tenv (Name_var x) = true) params
    /\ Forall2
         (fun ty k =>
            forall t : flambda_type,
              r_type (Rs s) ty = Some t ->
              type_fits tenv t /\ FlambdaTypeGrammar.kind t = fst k)
         tys kinds.

  (* ====================================================================== *)
  (* 2. The start conditions                                                *)
  (* ====================================================================== *)

  (* THE START CONDITION OF THE FIRST STATEMENT, of the state [s] of
     the call of the text. *)
  Definition gequations_start (te : El te_c) (params' : El bps_c)
      (tys : list (El ty_c)) (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (args : list simple)
      (s : m_state MC) : Prop :=
    r_env (Rs s) te tenv
    /\ gparams_read_at s params' params kinds
    /\ garg_types_read s tys args
    /\ gequations_inputs_fit s tenv params kinds tys
    /\ gloop_asks_calls O El_o O1 El_o1 MC St te_c ty_c bp_c nm_c ks_c kd_c
         mw_c am_c (El dacc_c) (El smp_c) (El bvar_c) Rs name kind
         has_useful_subkind_info kind_of_subkind machine_width mw64
         unknown_with_subkind meet bottom add_equation te
         (r_params Jr params') tys s.

  (* THE START CONDITION OF THE SECOND STATEMENT: that of the first,
     and the second nest. *)
  Definition gequations_names_start (te : El te_c) (params' : El bps_c)
      (tys : list (El ty_c)) (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (args : list simple)
      (s : m_state MC) : Prop :=
    gequations_start te params' tys tenv params kinds args s
    /\ gloop_adds_no_name_calls O El_o O1 El_o1 MC St te_c ty_c bp_c nm_c
         ks_c kd_c mw_c am_c (El dacc_c) (El smp_c) (El bvar_c) Rs name
         kind has_useful_subkind_info kind_of_subkind machine_width
         unknown_with_subkind meet bottom add_equation te
         (r_params Jr params') tys s.

  (* ====================================================================== *)
  (* 3. The whole premises                                                  *)
  (* ====================================================================== *)

  (* WHAT BOTH STATEMENTS TAKE OF THE LAWS AND OF THE CLAIMS. *)
  Definition gequations_groups : Prop :=
    gtype_env_follow O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c St Rs
    /\ gview_follows St tv
    /\ gview_follows St tn
    /\ gmeet_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet
    /\ gequation_sound_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tn nr
         add_equation
    /\ gsubkind_claims O El_o O1 El_o1 MC St am_c mw_c ks_c Rs subkind_of
         mw64 unknown_with_subkind
    /\ gparameter_claims O El_o O1 El_o1 MC St bps_c bp_c ks_c kd_c Rs Jr tv
         vr tn nr subkind_of kind_of to_list name kind kind_of_subkind
         bottom.

  (* THE WHOLE PREMISE OF THE FIRST STATEMENT, of the inputs of a call
     of the text and of the state [s] of that call. *)
  Definition gequations_premise (te : El te_c) (params' : El bps_c)
      (tys : list (El ty_c)) (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (args : list simple)
      (s : m_state MC) : Prop :=
    gequations_groups
    /\ gok St s
    /\ gheld St s (te, params', tys)
    /\ gequations_start te params' tys tenv params kinds args s.

  (* THE WHOLE PREMISE OF THE SECOND STATEMENT. *)
  Definition gequations_names_premise (te : El te_c) (params' : El bps_c)
      (tys : list (El ty_c)) (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (args : list simple)
      (s : m_state MC) : Prop :=
    gequations_groups
    /\ gok St s
    /\ gheld St s (te, params', tys)
    /\ gequations_names_start te params' tys tenv params kinds args s.

End Premise.
