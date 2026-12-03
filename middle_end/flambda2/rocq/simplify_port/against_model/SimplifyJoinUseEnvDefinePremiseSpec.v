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



(* THE CALLER OF THE EQUATIONS ON
   THE PARAMETERS OF A CONTINUATION, THE ENVIRONMENT OF A USE
   ([compute_use_env_with_ids]): ITS WHOLE PREMISE UP TO THE
   EQUATIONS, WITH WHAT THE DEFINITION OF THE PARAMETERS TAKES OF THE
   LAWS AND OF THE CLAIMS IN THE PLACE OF THE OWED STATEMENT
   ([guse_env_premise_with_definition]), as one definition over a
   machine and over codes. THE START OF THE DEFINITION IS NOT ASKED: the
   owed statement has it as its hypotheses, and the proof of the
   caller gives it. NOTHING IS PROVED HERE
   (SimplifyJoinUseEnvDefinePremiseLemmas.v).

   WHAT CHANGED AGAINST [guse_env_premise]
   (SimplifyJoinUseEnvPremiseSpec.v), which stays as it is.
   - LOST: [gdefine_params_gives], THE PREMISE THAT STOOD FOR A UNIT:
     what the theorem of the definition of the parameters had to
     give. The definition of the parameters is now on this kit, and
     its theorem gives it at Simplify's Rocq text
     ([define_params_gives], SimplifyJoinDefineStatesProofs.v).
   - GAINED: [gdefine_groups] (SimplifyJoinDefineMachineSpec.v), the
     eight parts of what that unit takes of the laws and of the
     claims, each ASSUMED:
     * the law of the readings ([gtype_env_follow]) and that the view
       of the variables follows the states ([gview_follows]): THE
       CALLER HAD BOTH ALREADY, in [gequations_groups];
     * the group of the parameters ([gparameter_claims]): THE CALLER
       HAD IT ALREADY, there too;
     * FIVE THAT ARE NEW TO THE CALLER: the record of the text of an
       environment held is held; the reading of a variable at a
       state is the reading through the view
       ([gvariables_by_view]); the group of a
       definition ([gdefinitions_claims], two fields); the variable
       of a parameter ([gparam_variable_claims], one field); the two
       claims of text of the definition ([gdefine_text_claims], two
       fields, in the form local to that unit).
     So three parts are in the conjunction twice. Nothing is asked
     twice of the compiler by that: each is one claim.
   - THE READINGS AND THE CALLS THAT COME WITH THEM: the reading [Vs]
     of a variable at a state; the reading [de_text] of an
     environment as the record of its text, and the projection
     [det_te] of its typing environment; the six calls of a
     definition and of the variable of a parameter; the text of the
     definition and its two folds. THE IDENTIFIER OF A VARIABLE IS NOW
     [El] OF A CODE (it was an ordinary type): the making of a bound
     variable asks it held.
   - THE READING OF THE TYPING ENVIRONMENT OF THE TEXT OF AN
     ENVIRONMENT IS NO LONGER GIVEN: it is the projection of the
     record of the text ([guse_de_te]). The laws of the texts, the
     keeping of the replay history and the start of the caller are
     of that reading.
   NOT CHANGED: what is asked of the state of the caller's call (ok;
   that it holds the history given, the parameters and the use; the
   start with its nest, [guse_env_start]); the four other parts of
   the groups.

   WHAT IS STATED HERE ([guse_definition_gives_premise_statement]),
   over any machine: WHERE THE OWED STATEMENT HOLDS OF THE MACHINE
   ([gdefine_params_gives], now a fact to be given and no part of the
   premise), THE NEW PREMISE GIVES THE OLD ONE, of the same inputs
   and the same state. So the two theorems of the composition
   (SimplifyJoinUseEnvPremiseLemmas.v) apply to the new premise
   wherever the owed statement is a theorem: at Simplify's Rocq text
   by the theorem of the definition; at the toy of the Example
   (SimplifyJoinHandlerOneUseJointExample.v) by a lemma of the model
   alone. OVER AN ARBITRARY MACHINE NOTHING GIVES THE OWED STATEMENT:
   the theorem of the definition walks the text of Simplify's
   function, and the theorem stated here does not use the eight
   parts.

   This file follows no file of the compiler. *)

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
    m_comp MC (SimplifyPort.decl.Or_bottom.t (El ty_c * El te_c)).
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
  (* The text of the definition, the fold of the text and the fold
     from the first element. *)
  Variable define_text :
    bool -> El det_c -> El bps_c -> m_comp MC (El det_c).
  Variable fold :
    bool -> El det_c -> list (El bp_c) -> m_comp MC (El det_c).
  Variable fold_text :
    bool -> El det_c -> list (El bp_c) -> m_comp MC (El det_c).

  (* THE TYPING ENVIRONMENT OF THE TEXT OF AN ENVIRONMENT, at a state:
     the projection of the record of the text. *)
  Definition guse_de_te (s : m_state MC) (denv : El denv_c) : El te_c :=
    det_te (de_text s denv).

  (* WHAT THE CALLER TAKES OF THE LAWS AND OF THE CLAIMS: what the
     equations take; the four parts that the caller adds; and what
     the definition of the parameters takes, IN THE PLACE OF THE OWED
     STATEMENT. *)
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

  (* THE WHOLE PREMISE OF THE CALLER, UP TO THE EQUATIONS, WITH WHAT THE
     DEFINITION TAKES: of the inputs of a call of the caller and of
     the state [s] of that call. The start is the start of
     [guse_env_premise], at the reading [guse_de_te]. *)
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

  (* WHERE THE OWED STATEMENT HOLDS OF THE MACHINE, THE NEW PREMISE GIVES
     THE OLD ONE, of the same inputs and the same state. *)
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
