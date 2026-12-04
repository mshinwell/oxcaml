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



(* THE ENVIRONMENT OF A USE
   ([compute_use_env_with_ids]) AT THE MACHINE OF SIMPLIFY'S ROCQ TEXT,
   WITH WHAT THE DEFINITION OF THE PARAMETERS TAKES OF THE LAWS AND OF
   THE CLAIMS IN THE PLACE OF THE OWED STATEMENT. Proofs:
   SimplifyJoinUseEnvDefinePortProofs.v.

   WHAT IS HERE.
   - THE CALLER'S PREMISE UP TO THE EQUATIONS, WITH THE DEFINITION
     ([port_use_env_premise_with_definition]): the instance, at the
     machine of the text, the codes of the declared types and the
     declared calls, of [guse_env_premise_with_definition]
     (SimplifyJoinUseEnvDefinePremiseSpec.v, whose head says what the
     premise gained and lost). THE OWED STATEMENT IS NOT IN IT.
   - [use_definition_gives_premise_statement]: AT THE STATES OF RECORD
     THAT PREMISE GIVES THE CALLER'S PREMISE OF BEFORE
     ([port_use_env_premise], SimplifyJoinUseEnvPortSpec.v), of the
     same inputs and the same state. The owed statement is given by
     the theorem of the definition of the parameters
     ([define_params_gives], SimplifyJoinDefineStatesProofs.v), from
     the last part of the groups.
   - THE STATEMENT OF THE CALLER ([use_env_with_definition_statement]):
     [use_env_machine_statement] (SimplifyJoinUseEnvPortSpec.v) with
     the new premise in the place of the old one. It concludes the
     same: the typing environment of the text of the environment
     answered reads, AT THE STATE AFTER, as an environment of the
     model of which [use_made] holds. Its whole premise
     ([port_use_env_whole_premise_with_definition]) is the guarded
     form of the claim of text of [DE.map_typing_env]
     ([port_use_map_runs_function]) and the new premise; beside it,
     the separate hypothesis of the model alone, as before.
   - THE SAME FROM THE CLAIM OF TEXT ITSELF
     ([use_env_text_with_definition_statement]).

   WHAT THE CALLER STILL ASSUMES, in the new premise: the groups of
   the equations (handed on); the two claims of the parts of a use;
   the five laws of the readings of a text; the keeping of the
   typing environment by the replay history; THE EIGHT PARTS OF THE
   DEFINITION OF THE PARAMETERS (three of them the caller had: the
   law of the readings, the view of the variables, the group of the
   parameters; five are new to it); and, for the statement, the
   guarded form of the claim of text. THE CONDITIONS THAT THE
   EQUATIONS ASK OF THEIR CALLS ARE RELAYED, as before: they are the
   innermost level of the nest of the start.

   NOT SAID: that the function returns; anything of an exception.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env
  SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Alloc_mode Apply_cont_rewrite_id Bound_name
  Bound_parameter Bound_parameters Bound_var Continuation_use_kind
  Downwards_env Flambda2_types Flambda_debug_uid Flambda_kind Int_ids Name
  Name_mode One_continuation_use Or_bottom Replay_history Simple
  Target_system Variable_.
From SimplifyPortAgainstModel Require Export SimplifyJoinUseEnvSpec
  SimplifyJoinUseEnvPremiseSpec SimplifyJoinUseEnvTextsSpec
  SimplifyJoinUseEnvPortSpec SimplifyJoinDefineMachineSpec
  SimplifyJoinDefineStatesSpec SimplifyJoinUseEnvDefinePremiseSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The instances at the machine of the text                              *)
(* ======================================================================== *)

(* THE CALLER'S PREMISE UP TO THE EQUATIONS, WITH WHAT THE DEFINITION
   TAKES, AT THE MACHINE OF THE TEXT: the instance of
   [guse_env_premise_with_definition] at the codes of the declared
   types, the readings of each state, the readings of the parameters
   of the folder, the two views, the reading of a variable at a
   state, the readings of a text, and the declared calls. The
   reading of the typing environment of the text of an environment
   is the projection of the record of the text: it is [port_de_te]
   (SimplifyJoinUseEnvTextsSpec.v), by unfolding. *)
Definition port_use_env_premise_with_definition (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (use : SimplifyPort.decl.One_continuation_use.t)
    (tenv_use : Typing_env.t) (args : list simple) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state) : Prop :=
  guse_env_premise_with_definition opaque0 El_o0 opaque1 El_o1 port_machine
    St (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of SimplifyPort.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.decl.One_continuation_use.t)
    (dcode_of SimplifyPort.decl.Replay_history.t)
    (dcode_of SimplifyPort.env.Downwards_env.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Flambda_debug_uid.t)
    (dcode_of SimplifyPort.decl.Bound_name.t) Dv Dn
    SimplifyPort.decl.Name_mode.t (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr tnm nmr Vs (subkind_of X) kind_of
    SimplifyPort.decl.Name_mode.normal (port_de_text Xs)
    SimplifyPort.env.Downwards_env.typing_env (port_u_env Xs)
    (port_u_tys Xs) SimplifyPort.decl.Bound_parameters.to_list
    SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation
    SimplifyPort.decl.One_continuation_use.env_at_use
    SimplifyPort.decl.One_continuation_use.arg_types
    SimplifyPort.decl.Downwards_env.with_replay_history
    SimplifyPort.decl.Downwards_env.define_parameters
    SimplifyPort.decl.Bound_parameter.var_and_uid
    SimplifyPort.decl.Bound_var.create SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    SimplifyPort.env.Downwards_env.define_parameters define_fold
    define_fold_text replay params' use tenv_use args params kinds s.

(* THE STATEMENT OVER A MACHINE, AT THE MACHINE OF THE TEXT: the instance
   of [guse_definition_gives_premise_statement]. *)
Definition port_use_definition_gives_statement (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable) : Prop :=
  guse_definition_gives_premise_statement opaque0 El_o0 opaque1 El_o1
    port_machine St (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Bound_parameter.t)
    (dcode_of SimplifyPort.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.decl.One_continuation_use.t)
    (dcode_of SimplifyPort.decl.Replay_history.t)
    (dcode_of SimplifyPort.env.Downwards_env.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Flambda_debug_uid.t)
    (dcode_of SimplifyPort.decl.Bound_name.t) Dv Dn
    SimplifyPort.decl.Name_mode.t (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr tnm nmr Vs (subkind_of X) kind_of
    SimplifyPort.decl.Name_mode.normal (port_de_text Xs)
    SimplifyPort.env.Downwards_env.typing_env (port_u_env Xs)
    (port_u_tys Xs) SimplifyPort.decl.Bound_parameters.to_list
    SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation
    SimplifyPort.decl.One_continuation_use.env_at_use
    SimplifyPort.decl.One_continuation_use.arg_types
    SimplifyPort.decl.Downwards_env.with_replay_history
    SimplifyPort.decl.Downwards_env.define_parameters
    SimplifyPort.decl.Bound_parameter.var_and_uid
    SimplifyPort.decl.Bound_var.create SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    SimplifyPort.env.Downwards_env.define_parameters define_fold
    define_fold_text.

(* THE WHOLE PREMISE OF THE STATEMENT OF THE CALLER, WITH THE DEFINITION:
   the guarded form of the claim of text, and the premise up to the
   equations. *)
Definition port_use_env_whole_premise_with_definition (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (use : SimplifyPort.decl.One_continuation_use.t)
    (tenv_use : Typing_env.t) (args : list simple) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state) : Prop :=
  port_use_map_runs_function St Xs
  /\ port_use_env_premise_with_definition St Rs X Xs J tv vr tnm nmr Vs
       replay params' use tenv_use args params kinds s.

(* ======================================================================== *)
(* 2. The statements                                                        *)
(* ======================================================================== *)

(* AT THE STATES OF RECORD THE PREMISE WITH THE DEFINITION GIVES THE
   CALLER'S PREMISE OF BEFORE, of the same inputs and the same state:
   the theorem of the definition of the parameters gives the owed
   statement. *)
Definition use_definition_gives_premise_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (use : SimplifyPort.decl.One_continuation_use.t)
    (tenv_use : Typing_env.t) (args : list simple) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state),
    port_use_env_premise_with_definition (record_states starts) Rs X Xs J
      tv vr tnm nmr Vs replay params' use tenv_use args params kinds s ->
    port_use_env_premise (record_states starts) Rs X Xs J tv vr tnm nmr
      replay params' use tenv_use args params kinds s.

(* THE STATEMENT OF THE CALLER, AT THE STATES OF RECORD, WITH WHAT THE
   DEFINITION TAKES IN THE PLACE OF THE OWED STATEMENT. *)
Definition use_env_with_definition_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (good : Typing_env.t -> static_env -> env -> Prop),
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       good tenv statics valuation -> use_good tenv statics valuation) ->
    forall (replay : option (SimplifyPort.decl.Replay_history.t * bool))
      (is_recursive : bool)
      (params' : SimplifyPort.decl.Bound_parameters.t)
      (use : SimplifyPort.decl.One_continuation_use.t)
      (tenv_use : Typing_env.t) (args : list simple)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (n : nat)
      (s : ocaml_state),
      port_use_env_whole_premise_with_definition (record_states starts) Rs X
        Xs J tv vr tnm nmr Vs replay params' use tenv_use args params kinds
        s ->
      wp
        (SimplifyPort.Join_points.compute_use_env_with_ids replay
           is_recursive params' use)
        (use_env_answer good Rs Xs tenv_use params kinds args) any_exn n s.

(* THE SAME FROM THE CLAIM OF TEXT ITSELF, which is asked at every fuel
   and from every state, with the kit's laws of the readings of
   expressions. *)
Definition use_env_text_with_definition_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (good : Typing_env.t -> static_env -> env -> Prop),
    expr_state_laws (record_states starts) Xs Us Ws ->
    use_map_typing_env_text Xs ->
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       good tenv statics valuation -> use_good tenv statics valuation) ->
    forall (replay : option (SimplifyPort.decl.Replay_history.t * bool))
      (is_recursive : bool)
      (params' : SimplifyPort.decl.Bound_parameters.t)
      (use : SimplifyPort.decl.One_continuation_use.t)
      (tenv_use : Typing_env.t) (args : list simple)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (n : nat)
      (s : ocaml_state),
      port_use_env_premise_with_definition (record_states starts) Rs X Xs J
        tv vr tnm nmr Vs replay params' use tenv_use args params kinds s ->
      wp
        (SimplifyPort.Join_points.compute_use_env_with_ids replay
           is_recursive params' use)
        (use_env_answer good Rs Xs tenv_use params kinds args) any_exn n s.
