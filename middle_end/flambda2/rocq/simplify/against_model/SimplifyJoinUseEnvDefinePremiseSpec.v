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



(* This file states that, where [gdefine_params_gives] holds of the machine,
   the premise [guse_env_premise_with_definition] of
   [compute_use_env_with_ids] (Join_points.v), the function of the Rocq text
   of Simplify that computes the environment at a use of a continuation,
   gives the premise [guse_env_premise] (SimplifyJoinUseEnvPremiseSpec.v).
   Each is the whole premise of the function up to its call of
   [add_equations_on_params], over a machine and codes. README.md explains
   the terms machine, codes and Rocq text of Simplify.

   [guse_env_premise] assumes [gdefine_params_gives], the statement that the
   theorem about [DE.define_parameters] gives. The premise of this file
   assumes instead the laws and claims that this theorem takes
   ([gdefine_groups], SimplifyJoinDefineMachineSpec.v), three of which are
   also in [gequations_groups]. It does not assume the conditions at the
   entry of [DE.define_parameters]: [gdefine_params_gives] takes them as
   hypotheses, and the proof about the caller establishes them. The premise
   of this file takes the typing environment of a text as [guse_de_te].

   The statement is [guse_definition_gives_premise_statement], proved in
   SimplifyJoinUseEnvDefinePremiseLemmas.v. At the states of record,
   [define_params_gives] (SimplifyJoinDefineStatesProofs.v) gives
   [gdefine_params_gives] from [gdefine_groups]. The toy machine of
   SimplifyJoinHandlerOneUseJointExample.v satisfies [gdefine_params_gives].
   This file follows no file of the compiler. *)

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
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyEquationClaimsSpec SimplifyEnvironmentsMachineSpec
  SimplifyJoinParametersMachineSpec SimplifyJoinEquationsMachineSpec
  SimplifyJoinEquationsPremiseSpec SimplifyJoinUseEnvPremiseSpec
  SimplifyDefinitionsMachineSpec SimplifyReturnsAsTextSpec
  SimplifyJoinDefineMachineSpec.
Import ListNotations.

Section UseDefinePremise.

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
  (* The codes of an environment, of a use and of a replay history. *)
  Variables denv_c use_c rh_c : code.
  (* The codes of the record of the text of an environment, of a
     variable, of a debugging identifier and of a bound name. *)
  Variables det_c var_c uid_c bname_c : code.
  Variables Dv Dn Mode : Type.
  Variable Rs :
    m_state MC ->
    greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c).
  Variable Jr : gparam_readings (El bps_c) (El bp_c) (El var_c) (El ks_c).
  Variable tv : gtable_view MC (El var_c) Dv.
  Variable vr : Dv -> variable -> Prop.
  Variable tn : gtable_view MC (El nm_c) Dn.
  Variable nr : Dn -> FlambdaTypeGrammar.name -> Prop.
  Variable Vs : m_state MC -> El var_c -> variable.
  Variable subkind_of : El ks_c -> option (flambda_kind * param_subkind).
  Variable kind_of : El kd_c -> flambda_kind.
  Variable normal : Mode.
  (* The readings of a text. *)
  Variable de_text : m_state MC -> El denv_c -> El det_c.
  Variable det_te : El det_c -> El te_c.
  Variable u_env : m_state MC -> El use_c -> El denv_c.
  Variable u_tys : m_state MC -> El use_c -> list (El ty_c).
  (* The calls of the equations. *)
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
  (* The calls of the caller before the equations. *)
  Variable env_at_use : El use_c -> m_comp MC (El denv_c).
  Variable arg_types : El use_c -> m_comp MC (list (El ty_c)).
  Variable with_replay_history :
    option (El rh_c * bool) -> El denv_c -> m_comp MC (El denv_c).
  Variable define_parameters :
    bool -> El denv_c -> El bps_c -> m_comp MC (El denv_c).
  (* The calls of the definition of the parameters. *)
  Variable var_and_uid : El bp_c -> m_comp MC (El var_c * El uid_c).
  Variable bv_create :
    El var_c -> El uid_c -> Mode -> m_comp MC (El bvar_c).
  Variable bv_var : El bvar_c -> m_comp MC (El var_c).
  Variable bv_name_mode : El bvar_c -> m_comp MC Mode.
  Variable create_var : El bvar_c -> m_comp MC (El bname_c).
  Variable add_definition :
    El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c).
  (* The text of the definition, the fold of that text and the fold
     from the first element. *)
  Variable define_text :
    bool -> El det_c -> El bps_c -> m_comp MC (El det_c).
  Variable fold :
    bool -> El det_c -> list (El bp_c) -> m_comp MC (El det_c).
  Variable fold_text :
    bool -> El det_c -> list (El bp_c) -> m_comp MC (El det_c).

  (* The typing environment of the text of an environment at a state: the
     projection [det_te] of the record of that text. *)
  Definition guse_de_te (s : m_state MC) (denv : El denv_c) : El te_c :=
    det_te (de_text s denv).

  (* The laws and claims that the caller takes: those of the equations,
     the three parts that the caller adds, and, instead of
     [gdefine_params_gives], those of the definition of the parameters. *)
  Definition guse_env_groups_with_definition : Prop :=
    gequations_groups O El_o O1 El_o1 MC St te_c ty_c bps_c bp_c nm_c ks_c
      kd_c mw_c am_c dacc_c smp_c bvar_c (El var_c) Dv Dn Rs Jr tv vr tn nr
      subkind_of kind_of to_list name kind kind_of_subkind mw64
      unknown_with_subkind meet bottom add_equation
    /\ guse_parts_claims O El_o O1 El_o1 MC St ty_c denv_c use_c u_env
         u_tys env_at_use arg_types
    /\ guse_text_laws O El_o O1 El_o1 MC St te_c ty_c denv_c use_c
         guse_de_te u_env u_tys
    /\ gwith_replay_keeps_te O El_o O1 El_o1 MC St te_c denv_c rh_c
         guse_de_te with_replay_history
    /\ gdefine_groups O El_o O1 El_o1 MC St te_c ty_c bps_c bp_c nm_c ks_c
         kd_c dacc_c smp_c bvar_c denv_c det_c var_c uid_c bname_c Dv Dn
         Mode Rs Jr tv vr tn nr Vs subkind_of kind_of normal de_text
         to_list name kind kind_of_subkind bottom var_and_uid bv_create
         bv_var bv_name_mode create_var add_definition define_parameters
         define_text fold fold_text.

  (* The premise of the caller up to the equations, at a call with these
     inputs from the state [s]. Its start is
     [guse_env_start] (SimplifyJoinUseEnvPremiseSpec.v) with [guse_de_te]. *)
  Definition guse_env_premise_with_definition
      (replay : option (El rh_c * bool)) (params' : El bps_c)
      (use : El use_c) (tenv_use : Typing_env.t) (args : list simple)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s : m_state MC)
      : Prop :=
    guse_env_groups_with_definition
    /\ gok St s
    /\ gheld St s (replay, params', use)
    /\ guse_env_start O El_o O1 El_o1 MC St te_c ty_c bps_c bp_c nm_c ks_c
         kd_c mw_c am_c dacc_c smp_c bvar_c denv_c use_c rh_c (El var_c) Dv
         Rs Jr tv vr subkind_of guse_de_te u_env u_tys name kind
         has_useful_subkind_info kind_of_subkind machine_width mw64
         unknown_with_subkind meet bottom add_equation env_at_use
         arg_types with_replay_history define_parameters replay params'
         use tenv_use args params kinds s.

  (* Where [gdefine_params_gives] holds of the machine,
     [guse_env_premise_with_definition] gives [guse_env_premise], of the
     same inputs and the same state. *)
  Definition guse_definition_gives_premise_statement : Prop :=
    gdefine_params_gives O El_o O1 El_o1 MC St te_c ty_c bps_c bp_c ks_c
      dacc_c smp_c bvar_c denv_c (El var_c) Dv Rs Jr tv vr subkind_of
      guse_de_te define_parameters ->
    forall (replay : option (El rh_c * bool)) (params' : El bps_c)
      (use : El use_c) (tenv_use : Typing_env.t) (args : list simple)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s : m_state MC),
      guse_env_premise_with_definition replay params' use tenv_use args
        params kinds s ->
      guse_env_premise O El_o O1 El_o1 MC St te_c ty_c bps_c bp_c nm_c ks_c
        kd_c mw_c am_c dacc_c smp_c bvar_c denv_c use_c rh_c (El var_c) Dv
        Dn Rs Jr tv vr tn nr subkind_of kind_of guse_de_te u_env u_tys
        to_list name kind has_useful_subkind_info kind_of_subkind
        machine_width mw64 unknown_with_subkind meet bottom add_equation
        env_at_use arg_types with_replay_history define_parameters replay
        params' use tenv_use args params kinds s.

End UseDefinePremise.
