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


(* This file defines the whole premise of each of the two statements about
   [add_equations_on_params] (Join_points.v), which adds to a typing
   environment the equations on the parameters of a continuation:
   [gequations_premise] for the first and [gequations_names_premise] for
   the second. Each is the one premise of its statement at the machine of
   the text: [equations_on_params_machine_statement] and
   [equations_names_machine_statement] in
   SimplifyJoinEquationsStatementsSpec.v. The premises range over a machine
   and over codes, so that SimplifyJoinEquationsJointExample.v can show them
   at a toy machine. Nothing is proved here. README.md explains the terms
   reading, codes, over a machine, held, ok, stays, anchored and nest of
   premises on calls.

   A premise has two parts. The first, [gequations_groups], holds the laws
   and the contracts that both statements assume. The second is about the
   state [s] of the call: [s] has [gok], holds the inputs and satisfies the
   start condition, [gequations_start] for the first statement and
   [gequations_names_start] for the second. The start condition gives, at
   [s], a reading [tenv] of the environment and readings of the parameters
   and of the argument types, and asks [gequations_inputs_fit] of them. It
   ends with a nest of premises on the calls of the loop: the first call is
   anchored at [s], and each later call at the state after the call before.

   README.md says, at the words "WHICH JOIN AND WHICH MEET", which join and
   which meet this file means. This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From Simplify.decl Require Or_bottom.
From SimplifyAgainstModel Require Export SimplifyMachineSpec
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
  (* [gtype_env_follow] takes readings over codes, so these three codes give
     the types of the accumulator, of simples and of bound variables; the
     statements here use no reading of them. *)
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
    m_comp MC (Simplify.decl.Or_bottom.t (El ty_c * El te_c)).
  Variable bottom : El kd_c -> m_comp MC (El ty_c).
  Variable add_equation :
    El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c).

  (* ====================================================================== *)
  (* 1. The readings at the start                                           *)
  (* ====================================================================== *)

  (* At [s], the parameters [params'] have the variables [params] as
     readings through the view [tv], in order, and [subkind_of] maps
     their kinds with subkinds to [kinds], as in [params_read_at]. *)
  Definition gparams_read_at (s : m_state MC) (params' : El bps_c)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) : Prop :=
    Forall2 (fun p x => greads_at tv vr s (r_param_id Jr p) x)
      (r_params Jr params') params
    /\ Forall2 (fun p k => subkind_of (r_param_ks Jr p) = Some k)
         (r_params Jr params') kinds.

  (* At [s], each type of [tys] has a reading whose alias is the argument at
     its place in [args]: [arg_types_read] (SimplifyExprReadingsSpec.v)
     over a machine. *)
  Definition garg_types_read (s : m_state MC) (tys : list (El ty_c))
      (args : list simple) : Prop :=
    Forall2
      (fun ty s_m =>
         exists ty_m : flambda_type,
           r_type (Rs s) ty = Some ty_m /\ get_alias_opt ty_m = Some s_m)
      tys args.

  (* [typing_env_fits] holds of [tenv], which binds each variable of
     [params], and the reading at [s] of each type, if any, fits [tenv]
     ([type_fits]) and has the kind at its place in [kinds]. *)
  Definition gequations_inputs_fit (s : m_state MC) (tenv : Typing_env.t)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind))
      (tys : list (El ty_c)) : Prop :=
    typing_env_fits tenv
    /\ Forall (fun x => Typing_env.mem None tenv (Name_var x) = true) params
    (* CR-someday mshinwell: This asks one kind for each argument type, so
       it leaves out a call with more argument types than parameters, which
       the loop of Join_points.v accepts for a recursive continuation. *)
    /\ Forall2
         (fun ty k =>
            forall t : flambda_type,
              r_type (Rs s) ty = Some t ->
              (* CR-someday mshinwell: [type_fits] does not hold, and so the
                 start is left out, for a reading of the start environment
                 that has no entry for a symbol of another compilation unit
                 that an argument type names
                 (SimplifyJoinEquationsMachineSpec.v, at the first nest). *)
              type_fits tenv t /\ FlambdaTypeGrammar.kind t = fst k)
         tys kinds.

  (* ====================================================================== *)
  (* 2. The start conditions                                                *)
  (* ====================================================================== *)

  (* This is the start condition of the first statement, at the state [s]
     of the call: [tenv] is a reading of [te], the three conditions above
     hold, and so does the nest [gloop_asks_calls] of the calls of the loop. *)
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

  (* This is the start condition of the second statement: that of the
     first, and the nest [gloop_adds_no_name_calls], which asks that the
     meets and the equations add no name. *)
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

  (* These are the laws and contracts that both statements assume. Here
     [gequation_sound_claims] is [gequation_claims] without its part on
     keeping the simples at the normal name mode; the first nest asks it. *)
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

  (* This is the whole premise of the first statement, about the inputs of
     a call and the state [s] of that call. *)
  Definition gequations_premise (te : El te_c) (params' : El bps_c)
      (tys : list (El ty_c)) (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (args : list simple)
      (s : m_state MC) : Prop :=
    gequations_groups
    /\ gok St s
    /\ gheld St s (te, params', tys)
    /\ gequations_start te params' tys tenv params kinds args s.

  (* This is the whole premise of the second statement. *)
  Definition gequations_names_premise (te : El te_c) (params' : El bps_c)
      (tys : list (El ty_c)) (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (args : list simple)
      (s : m_state MC) : Prop :=
    gequations_groups
    /\ gok St s
    /\ gheld St s (te, params', tys)
    /\ gequations_names_start te params' tys tenv params kinds args s.

End Premise.
