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



(* THE DEFINITION OF THE PARAMETERS
   OF A CONTINUATION ([DE.define_parameters]): THE WHOLE PREMISE OF
   ITS STATEMENT, AS ONE DEFINITION OVER A MACHINE AND OVER CODES
   ([gdefine_premise]), with the two groups that the unit adds: the
   variable of a parameter ([gparam_variable_claims], one field) and
   the two claims of text ([gdefine_text_claims]). NOTHING IS PROVED
   HERE, AND NO STATEMENT IS IN THIS FILE: the statement is of
   Simplify's Rocq text (SimplifyJoinDefineStatesSpec.v), because
   its proof walks the text of the function; over a machine there
   is the premise only, so that an Example can show the whole of it
   at one toy machine. (IN THE UNIT IN WHICH THIS FILE WAS FIRST
   SEALED, define-params-codes-1, no such Example was built. One is
   among the files that this file is now sealed with:
   [joint_define_premise], SimplifyJoinHandlerOneUseJointExample.v.)

   WHAT THE PREMISE IS MADE OF.
   - [gdefine_groups], the laws and the claims:
     * THE LAW OF THE READINGS ([gtype_env_follow], of the kit): the
       reading of a type held and the readings of an environment
       held are the same at a later state. The proof uses the
       second only;
     * ONE LAW OF THE TEXT: the record of the text of an environment
       held is held ([creading_held], of the kit, of [de_text]);
     * THE VIEW OF THE TABLE OF VARIABLES FOLLOWS THE STATES
       ([gview_follows], of the kit);
     * THE READING OF A VARIABLE AT A STATE IS THE READING THROUGH THE
       VIEW ([gvariables_by_view]): the claims of a definition read
       a variable by a reading [Vs] of each state, and the
       parameters are read through the view; this says that the two
       agree where the view reads;
     * THE CLAIMS OF A DEFINITION ([gdefinitions_claims],
       SimplifyDefinitionsMachineSpec.v: THE FIRST WRITER'S GROUP,
       that file by the bytes of the unit binding-codes-5; two
       fields: a bound variable made reads from the states after
       its making; and ONE reading of the environment that the
       definition answers has the four properties of
       [definition_holds]), OF THE PARAMETERS ([gparameter_claims],
       SimplifyJoinParametersMachineSpec.v) and OF THE VARIABLE OF A
       PARAMETER;
     * THE TWO CLAIMS OF TEXT.
     ASSUMED, each of the eight.
   - Of the state [s] of the call: [gok]; that it holds the
     environment and the parameters; and THE START
     ([gdefine_start]): the typing environment of the text of the
     environment reads as [tenv]; the parameters read
     ([gparams_read_at], SimplifyJoinEquationsPremiseSpec.v: the
     variable of each through the view, at that state); and, of the
     model alone, [tenv] fits, the parameters are distinct, and
     [tenv] knows none of them.
   THE START HAS NO NEST: no call is asked from the states that
   follow the state of the call of the function. Each claim of a
   group is asked from the states with [gok] that hold the input of
   its call; the claims of a definition, from the states that
   follow the state in which the making of the bound variable
   ended. The calls of the text of which no group has a claim are
   not in the premise at all.

   THE READINGS OF THE TEXT. [de_text], of a state: an environment
   as the record of its text. [det_te], of no state: the typing
   environment of that record, a projection. The typing environment
   of the text of an environment, at a state, is
   [det_te (de_text s denv)].

   THE TWO CLAIMS OF TEXT, each in the form that reads the answer at
   the state after ([greturns_as_text],
   SimplifyReturnsAsTextSpec.v: A FORM LOCAL TO THIS UNIT, not the
   kit's), asked only from the states with [gok] that hold the
   inputs, and only where the call returns:
   - the call ([define_parameters]) returns as its text
     ([define_text]) on the text of the environment;
   - the fold of the text ([fold], of a flag, a record of the text
     and a list of parameters) returns as the fold from the first
     element ([fold_text]). OVER A MACHINE THE TWO COMPUTATIONS ARE
     GIVEN: a machine has no [bind]. At Simplify's Rocq text the
     first is the declared [List.fold_left] AT THE ONE FAMILY OF
     FUNCTIONS THAT THE TEXT GIVES IT (one for each flag), the
     second the landed fold of a list from its first element
     ([fold_of_list], SimplifyContractsSpec.v) of that function.
   WHAT CHANGED AGAINST THE FORM BEFORE THE CODES: the claim of the
   fold was OF EVERY STATE, EVERY TYPE AND EVERY FUNCTION, with no
   guard. It is now of that one family, from the states with [gok]
   that hold the record and the list. THE GUARDED FORM USED BY THE
   PROOF.

   THE VARIABLE OF A PARAMETER ([gparam_variable_claims]): the group
   of the sealed unit define-params-states-2 (its file of this name,
   on the kit before the codes), with [El] of a code where the type
   of the parameter stood. The identifier of a variable and the
   debugging identifier are two ordinary types in the group; in the
   premise they are [El] of two codes, because the making of a
   bound variable asks them held. What it says is the same: the
   first part of what the call answers is the identifier of the
   variable of the parameter, as the readings of a parameter give
   it from the value alone ([r_param_id]). It reads no table: an
   identifier is compared with an identifier.

   NOT IN THIS FILE: the instances at Simplify's Rocq text and the
   statement (SimplifyJoinDefineStatesSpec.v); an Example.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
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

  Record gparam_variable_claims (St : gstates) (bps_c bp_c ks_c : code)
      {V Uid : Type} (Jr : gparam_readings (El bps_c) (El bp_c) V (El ks_c))
      (var_and_uid : El bp_c -> m_comp MC (V * Uid)) : Prop := {
    (* The first part of what the call answers is the identifier of
       the variable of the parameter. *)
    (* ASSUMED. Read: bound_identifiers/bound_parameter.ml 19 to 23 and
       73 (the two fields of the record). Tested, of the claim
       [param_var_and_uid] of every state, outside this tree: on 120
       parameters of 6 kinds, the first part is the variable that
       the parameter was made of. *)
    g_param_var_and_uid :
      forall p : El bp_c,
        gif_returns_ok St p (var_and_uid p)
          (fun _ answer _ => fst answer = r_param_id Jr p)
  }.

  (* THE READING OF A VARIABLE AT A STATE IS THE READING THROUGH THE
     VIEW: where an identifier reads through the view of the table of
     variables as [x], at a state with [gok], the reading [Vs] of
     that state gives [x]. *)
  (* ASSUMED, where a statement takes it. *)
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
  (* The codes of an environment and of the record of its text; of a
     variable, of a debugging identifier and of a bound name. *)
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
  (* The readings of the text. *)
  Variable de_text : m_state MC -> El denv_c -> El det_c.
  Variable det_te : El det_c -> El te_c.
  (* The calls of the group of the parameters. *)
  Variable to_list : El bps_c -> m_comp MC (list (El bp_c)).
  Variable name : El bp_c -> m_comp MC (El nm_c).
  Variable kind : El bp_c -> m_comp MC (El ks_c).
  Variable kind_of_subkind : El ks_c -> m_comp MC (El kd_c).
  Variable bottom : El kd_c -> m_comp MC (El ty_c).
  (* The call of the variable of a parameter. *)
  Variable var_and_uid : El bp_c -> m_comp MC (El var_c * El uid_c).
  (* The calls of the group of a definition. *)
  Variable bv_create :
    El var_c -> El uid_c -> Mode -> m_comp MC (El bvar_c).
  Variable bv_var : El bvar_c -> m_comp MC (El var_c).
  Variable bv_name_mode : El bvar_c -> m_comp MC Mode.
  Variable create_var : El bvar_c -> m_comp MC (El bname_c).
  Variable add_definition :
    El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c).
  (* The call, its text, the fold of the text and the fold from the
     first element. *)
  Variable define_parameters :
    bool -> El denv_c -> El bps_c -> m_comp MC (El denv_c).
  Variable define_text :
    bool -> El det_c -> El bps_c -> m_comp MC (El det_c).
  Variable fold :
    bool -> El det_c -> list (El bp_c) -> m_comp MC (El det_c).
  Variable fold_text :
    bool -> El det_c -> list (El bp_c) -> m_comp MC (El det_c).

  (* THE TWO CLAIMS OF TEXT. *)
  Record gdefine_text_claims : Prop := {
    (* The call, where it returns from a state that holds the
       environment and the parameters, returns as its text: the text
       on the record of the text of the environment, read at the
       state of the call, returns the record of the text of the
       environment answered, read at the state after. *)
    (* ASSUMED. At Simplify's Rocq text: the text is
       env/Downwards_env.v, [define_parameters] and
       [define_variable0], which it calls; the original:
       simplify/env/downwards_env.ml 479 to 486 and 196 to 232.
       Tested, of the claim [text_de_define_parameters] of every
       state, outside this tree: the compiler's function and the
       OCaml that Rocq extracts from the text answer the same
       environment, on 224 and on 132 inputs. EVERY TEST WAS OF ONE
       STATE AND ONE READING: none read the answer by a reading of
       the state after. *)
    g_define_parameters_as_text :
      forall (extra : bool) (denv : El denv_c) (params' : El bps_c),
        greturns_as_text St (denv, params')
          (define_parameters extra denv params')
          (fun s' denv' => de_text s' denv')
          (fun s => define_text extra (de_text s denv) params');
    (* The fold of the text, where it returns from a state that holds
       the record and the list, returns as the fold from the first
       element, with the same fuel. *)
    (* ASSUMED. At Simplify's Rocq text: read, stdlib/list.ml 126 to
       129. Tested, of the claim [fold_left_inv] of every state,
       outside this tree: on 15 folds (5 lists of up to 100
       elements, 3 functions) the declared fold answers what a fold
       from the first element on answers, and calls the function on
       the elements in their order. THE WORDS OF THAT TEST DO NOT SAY
       THAT THE FUNCTION OF THE TEXT WAS AMONG THE THREE. Not with
       every fuel and from every state. *)
    g_define_fold_as_text :
      forall (extra : bool) (t : El det_c) (l : list (El bp_c)),
        greturns_as_text St (t, l) (fold extra t l) (fun _ r => r)
          (fun _ => fold_text extra t l)
  }.

  (* WHAT THE STATEMENT TAKES OF THE LAWS AND OF THE CLAIMS. *)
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

  (* THE START, of the state [s] of the call: the typing environment
     of the text of the environment reads; the parameters read; and,
     of the model alone, the environment fits, the parameters are
     distinct, and the environment knows none of them. *)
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

  (* THE WHOLE PREMISE, of the inputs of a call and of the state [s] of
     that call. *)
  Definition gdefine_premise (denv : El denv_c) (params' : El bps_c)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s : m_state MC)
      : Prop :=
    gdefine_groups
    /\ gok St s
    /\ gheld St s (denv, params')
    /\ gdefine_start denv params' tenv params kinds s.

End Define_premise.
