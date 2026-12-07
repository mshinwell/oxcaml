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



(* This file defines, as one definition over a machine and over codes,
   [gdefine_premise]: the whole premise of the statement about
   [DE.define_parameters], which defines the parameters of a continuation in
   an environment. README.md explains the terms model, Rocq text of Simplify,
   reading, contract, over a machine, codes and held.

   The statement that takes this premise, about the Rocq text of Simplify, is
   in SimplifyJoinDefineStatesSpec.v; [joint_define_premise]
   (SimplifyJoinHandlerOneUseJointExample.v) shows the premise at a toy machine.

   The premise is [gdefine_groups] and three conditions on the state [s] of
   the call: [gok], that [s] holds the environment and the parameters, and
   [gdefine_start]. [gdefine_groups] is four laws and four groups of
   contracts. The laws say that the readings of types and typing environments
   held follow the states ([gtype_env_follow]); that at a state with [gok],
   the record of the text of an environment held is held ([creading_held]);
   that the view of the table of variables, a lookup in that table at each
   state, follows the states ([gview_follows]); the fourth is
   [gvariables_by_view]. The contracts are [gdefinitions_claims]
   (SimplifyDefinitionsMachineSpec.v), [gparameter_claims]
   (SimplifyJoinParametersMachineSpec.v), and [gparam_variable_claims] and
   [gdefine_text_claims], whose fields, declared here, are unproved claims.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyJoinParametersMachineSpec SimplifyJoinEquationsPremiseSpec
  SimplifyDefinitionsMachineSpec SimplifyReturnsAsTextSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The variable of a parameter; the reading of a variable                *)
(* ======================================================================== *)

Section Param_variable.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  (* The contract on the variable of a parameter. [param_var_and_uid]
     (SimplifyJoinDefineContractsSpec.v) asks it of every state. *)
  Record gparam_variable_claims (St : gstates) (bps_c bp_c ks_c : code)
      {V Uid : Type} (Jr : gparam_readings (El bps_c) (El bp_c) V (El ks_c))
      (var_and_uid : El bp_c -> m_comp MC (V * Uid)) : Prop := {
    (* If [var_and_uid] returns from a state with [gok] that holds [p], the
       first part of its answer is [r_param_id Jr p], the variable that the
       readings of a parameter give [p]. Read:
       bound_identifiers/bound_parameter.ml 19 to 23 and 73, the two fields
       of the record. *)
    g_param_var_and_uid :
      forall p : El bp_c,
        gif_returns_ok St p (var_and_uid p)
          (fun _ answer _ => fst answer = r_param_id Jr p)
  }.

  (* Where an identifier has the reading [x] through the view [tv] of the
     table of variables at a state with [gok], the reading [Vs] of that state
     gives it [x]. A statement that takes this assumes it. *)
  Definition gvariables_by_view (St : gstates) {V Dv : Type}
      (Vs : m_state MC -> V -> variable) (tv : gtable_view MC V Dv)
      (vr : Dv -> variable -> Prop) : Prop :=
    forall (s : m_state MC) (v : V) (x : variable),
      gok St s -> greads_at tv vr s v x -> Vs s v = x.

End Param_variable.

(* ======================================================================== *)
(* 2. The whole premise                                                     *)
(* ======================================================================== *)

Section Define_premise.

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
  Variables te_c ty_c bps_c bp_c nm_c ks_c kd_c : code.
  Variables dacc_c smp_c bvar_c : code.
  (* The codes of an environment, of the record of its text, of a variable,
     of a debugging identifier and of a bound name. *)
  Variables denv_c det_c var_c uid_c bname_c : code.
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
  (* [de_text] gives, at a state, an environment as the record of its text;
     [det_te] gives the typing environment of such a record, at no state. *)
  Variable de_text : m_state MC -> El denv_c -> El det_c.
  Variable det_te : El det_c -> El te_c.
  (* The calls of [gparameter_claims]. *)
  Variable to_list : El bps_c -> m_comp MC (list (El bp_c)).
  Variable name : El bp_c -> m_comp MC (El nm_c).
  Variable kind : El bp_c -> m_comp MC (El ks_c).
  Variable kind_of_subkind : El ks_c -> m_comp MC (El kd_c).
  Variable bottom : El kd_c -> m_comp MC (El ty_c).
  (* The call of [gparam_variable_claims]. *)
  Variable var_and_uid : El bp_c -> m_comp MC (El var_c * El uid_c).
  (* The calls of [gdefinitions_claims]. *)
  Variable bv_create :
    El var_c -> El uid_c -> Mode -> m_comp MC (El bvar_c).
  Variable bv_var : El bvar_c -> m_comp MC (El var_c).
  Variable bv_name_mode : El bvar_c -> m_comp MC Mode.
  Variable create_var : El bvar_c -> m_comp MC (El bname_c).
  Variable add_definition :
    El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c).
  (* The call, its text, the fold in the text and the fold from the first
     element. Over a machine these are given, since a machine has no [bind]. *)
  Variable define_parameters :
    bool -> El denv_c -> El bps_c -> m_comp MC (El denv_c).
  Variable define_text :
    bool -> El det_c -> El bps_c -> m_comp MC (El det_c).
  Variable fold :
    bool -> El det_c -> list (El bp_c) -> m_comp MC (El det_c).
  Variable fold_text :
    bool -> El det_c -> list (El bp_c) -> m_comp MC (El det_c).

  (* The two contracts of text. A call returns as a text
     ([greturns_as_text], SimplifyReturnsAsTextSpec.v) when, from a state with
     [gok] that holds the inputs, if the call returns an answer, the text
     returns at the same fuel, in the state where the call ends, the reading
     of that answer at that state. *)
  Record gdefine_text_claims : Prop := {
    (* [define_parameters] returns as [define_text] applied to the record of
       the text of [denv] at the state of the call; its answer is read by
       [de_text]. At the Rocq text of Simplify, the text is
       [define_parameters] and [define_variable0], which it calls, in
       env/Downwards_env.v; they follow simplify/env/downwards_env.ml 479 to
       486 and 196 to 232. *)
    g_define_parameters_as_text :
      forall (extra : bool) (denv : El denv_c) (params' : El bps_c),
        greturns_as_text St (denv, params')
          (define_parameters extra denv params')
          (fun s' denv' => de_text s' denv')
          (fun s => define_text extra (de_text s denv) params');
    (* [fold] returns as [fold_text], the fold from the first element. At the
       Rocq text of Simplify, [fold] is the declared [List.fold_left] at the
       function that the text gives it for each flag, and [fold_text] is
       [fold_of_list] (SimplifyContractsSpec.v) of that function. Read:
       stdlib/list.ml 126 to 129. *)
    g_define_fold_as_text :
      forall (extra : bool) (t : El det_c) (l : list (El bp_c)),
        greturns_as_text St (t, l) (fold extra t l) (fun _ r => r)
          (fun _ => fold_text extra t l)
  }.

  (* The laws and the contracts of the premise. *)
  Definition gdefine_groups : Prop :=
    gtype_env_follow O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c St Rs
    /\ creading_held St denv_c det_c de_text
    /\ gview_follows St tv
    /\ gvariables_by_view O El_o O1 El_o1 MC St Vs tv vr
    /\ gdefinitions_claims O El_o O1 El_o1 MC St te_c bvar_c var_c uid_c
         bname_c kd_c Rs Vs kind_of normal bv_create bv_var bv_name_mode
         create_var add_definition
    /\ gparameter_claims O El_o O1 El_o1 MC St bps_c bp_c ks_c kd_c Rs Jr tv
         vr tn nr subkind_of kind_of to_list name kind kind_of_subkind
         bottom
    /\ gparam_variable_claims O El_o O1 El_o1 MC St bps_c bp_c ks_c Jr
         var_and_uid
    /\ gdefine_text_claims.

  (* The start, at the state [s] of the call: [tenv] is a reading of the
     typing environment of the record of the text of [denv]; in order, the
     variables of the parameters have the readings [params] through [tv], and
     their kinds with subkinds the readings [kinds] ([gparams_read_at]); and
     [typing_env_fits] holds of [tenv], the parameters are distinct, and
     [tenv] does not bind any of them. *)
  Definition gdefine_start (denv : El denv_c) (params' : El bps_c)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s : m_state MC)
      : Prop :=
    r_env (Rs s) (det_te (de_text s denv)) tenv
    /\ gparams_read_at O El_o O1 El_o1 MC bps_c bp_c ks_c (El var_c) Dv Jr
         tv vr subkind_of s params' params kinds
    /\ typing_env_fits tenv
    /\ NoDup params
    /\ Forall (fun x => Typing_env.mem None tenv (Name_var x) = false)
         params.

  (* The whole premise, of the inputs of a call and of its state [s]. *)
  Definition gdefine_premise (denv : El denv_c) (params' : El bps_c)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s : m_state MC)
      : Prop :=
    gdefine_groups
    /\ gok St s
    /\ gheld St s (denv, params')
    /\ gdefine_start denv params' tenv params kinds s.

End Define_premise.
