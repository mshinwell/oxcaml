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



(* The statements here, proved in SimplifyJoinUseEnvDefinePortProofs.v, are
   about [compute_use_env_with_ids], which makes the environment of a use of a
   continuation, at the machine of the text. README.md explains the terms
   reading, contract, Rocq text of Simplify, machine of the text, states of
   record, claim of text and nest of premises on calls.

   The caller's statement [use_env_machine_statement]
   (SimplifyJoinUseEnvPortSpec.v) takes as a premise [gdefine_params_gives]
   (SimplifyJoinUseEnvPremiseSpec.v), the statement of [DE.define_parameters].
   The premise here takes instead [gdefine_groups]
   (SimplifyJoinDefineMachineSpec.v): eight laws and groups of contracts from
   which the theorem [define_params_gives] (SimplifyJoinDefineStatesProofs.v)
   proves it.
   - [use_definition_gives_premise_statement]: at the states of record, the
     premise here gives that of the caller, [port_use_env_premise].
   - [use_env_with_definition_statement]: [use_env_machine_statement] with the
     premise here. On return, the first component is an environment. In the
     final state its [port_de_te] has a model reading that satisfies
     [use_made] (SimplifyJoinUseEnvSpec.v).
   - [use_env_text_with_definition_statement]: the same, from the claim of
     text of [DE.map_typing_env] itself.
   Like [port_use_env_premise], it assumes the groups of the equations
   [add_equations_on_params], and the conditions that they ask of their calls
   are the innermost level of its nest of premises on calls. This file
   follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points Simplify.env.Downwards_env
  Simplify.env.One_continuation_use.
From Simplify.decl Require Alloc_mode Apply_cont_rewrite_id Bound_name
  Bound_parameter Bound_parameters Bound_var Continuation_use_kind
  Downwards_env Flambda2_types Flambda_debug_uid Flambda_kind Int_ids Name
  Name_mode One_continuation_use Or_bottom Replay_history Simple
  Target_system Variable_.
From SimplifyAgainstModel Require Export SimplifyJoinUseEnvSpec
  SimplifyJoinUseEnvPremiseSpec SimplifyJoinUseEnvTextsSpec
  SimplifyJoinUseEnvPortSpec SimplifyJoinDefineMachineSpec
  SimplifyJoinDefineStatesSpec SimplifyJoinUseEnvDefinePremiseSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The instances at the machine of the text                              *)
(* ======================================================================== *)

(* The instance of [guse_env_premise_with_definition] at the machine of the
   text. The projection [typing_env] of [port_de_text Xs s denv] is
   [port_de_te Xs s denv] (SimplifyJoinUseEnvTextsSpec.v). *)
Definition port_use_env_premise_with_definition (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (params' : Simplify.decl.Bound_parameters.t)
    (use : Simplify.decl.One_continuation_use.t)
    (tenv_use : Typing_env.t) (args : list simple) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state) : Prop :=
  guse_env_premise_with_definition opaque0 El_o0 opaque1 El_o1 port_machine
    St (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of Simplify.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Alloc_mode.For_types.t)
    (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.decl.One_continuation_use.t)
    (dcode_of Simplify.decl.Replay_history.t)
    (dcode_of Simplify.env.Downwards_env.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Flambda_debug_uid.t)
    (dcode_of Simplify.decl.Bound_name.t) Dv Dn
    Simplify.decl.Name_mode.t (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr tnm nmr Vs (subkind_of X) kind_of
    Simplify.decl.Name_mode.normal (port_de_text Xs)
    Simplify.env.Downwards_env.typing_env (port_u_env Xs)
    (port_u_tys Xs) Simplify.decl.Bound_parameters.to_list
    Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    Simplify.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation
    Simplify.decl.One_continuation_use.env_at_use
    Simplify.decl.One_continuation_use.arg_types
    Simplify.decl.Downwards_env.with_replay_history
    Simplify.decl.Downwards_env.define_parameters
    Simplify.decl.Bound_parameter.var_and_uid
    Simplify.decl.Bound_var.create Simplify.decl.Bound_var.var
    Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    Simplify.env.Downwards_env.define_parameters define_fold
    define_fold_text replay params' use tenv_use args params kinds s.

(* The instance of [guse_definition_gives_premise_statement] at the machine
   of the text. *)
Definition port_use_definition_gives_statement (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable) : Prop :=
  guse_definition_gives_premise_statement opaque0 El_o0 opaque1 El_o1
    port_machine St (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Bound_parameter.t)
    (dcode_of Simplify.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Alloc_mode.For_types.t)
    (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.decl.One_continuation_use.t)
    (dcode_of Simplify.decl.Replay_history.t)
    (dcode_of Simplify.env.Downwards_env.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Flambda_debug_uid.t)
    (dcode_of Simplify.decl.Bound_name.t) Dv Dn
    Simplify.decl.Name_mode.t (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr tnm nmr Vs (subkind_of X) kind_of
    Simplify.decl.Name_mode.normal (port_de_text Xs)
    Simplify.env.Downwards_env.typing_env (port_u_env Xs)
    (port_u_tys Xs) Simplify.decl.Bound_parameters.to_list
    Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    Simplify.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation
    Simplify.decl.One_continuation_use.env_at_use
    Simplify.decl.One_continuation_use.arg_types
    Simplify.decl.Downwards_env.with_replay_history
    Simplify.decl.Downwards_env.define_parameters
    Simplify.decl.Bound_parameter.var_and_uid
    Simplify.decl.Bound_var.create Simplify.decl.Bound_var.var
    Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    Simplify.env.Downwards_env.define_parameters define_fold
    define_fold_text.

(* The premise above, and the claim about returns of [DE.map_typing_env]
   from the states with [ok] that hold the inputs. The caller assumes
   besides that [good] implies [use_good]. *)
Definition port_use_env_whole_premise_with_definition (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (params' : Simplify.decl.Bound_parameters.t)
    (use : Simplify.decl.One_continuation_use.t)
    (tenv_use : Typing_env.t) (args : list simple) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state) : Prop :=
  port_use_map_runs_function St Xs
  /\ port_use_env_premise_with_definition St Rs X Xs J tv vr tnm nmr Vs
       replay params' use tenv_use args params kinds s.

(* ======================================================================== *)
(* 2. The statements                                                        *)
(* ======================================================================== *)

(* At the states of record, the premise here gives [port_use_env_premise],
   of the same inputs and the same state; the proof takes the statement of
   [DE.define_parameters] from [define_params_gives]. *)
Definition use_definition_gives_premise_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (params' : Simplify.decl.Bound_parameters.t)
    (use : Simplify.decl.One_continuation_use.t)
    (tenv_use : Typing_env.t) (args : list simple) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state),
    port_use_env_premise_with_definition (record_states starts) Rs X Xs J
      tv vr tnm nmr Vs replay params' use tenv_use args params kinds s ->
    port_use_env_premise (record_states starts) Rs X Xs J tv vr tnm nmr
      replay params' use tenv_use args params kinds s.

(* The caller's statement at the states of record, with the premise here. *)
Definition use_env_with_definition_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (good : Typing_env.t -> static_env -> env -> Prop),
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       good tenv statics valuation -> use_good tenv statics valuation) ->
    forall (replay : option (Simplify.decl.Replay_history.t * bool))
      (is_recursive : bool)
      (params' : Simplify.decl.Bound_parameters.t)
      (use : Simplify.decl.One_continuation_use.t)
      (tenv_use : Typing_env.t) (args : list simple)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (n : nat)
      (s : ocaml_state),
      port_use_env_whole_premise_with_definition (record_states starts) Rs X
        Xs J tv vr tnm nmr Vs replay params' use tenv_use args params kinds
        s ->
      wp
        (Simplify.Join_points.compute_use_env_with_ids replay
           is_recursive params' use)
        (use_env_answer good Rs Xs tenv_use params kinds args) any_exn n s.

(* This replaces [port_use_map_runs_function] with [expr_state_laws] and
   [use_map_typing_env_text]. The latter claim applies at every fuel and
   from every state. *)
Definition use_env_text_with_definition_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (good : Typing_env.t -> static_env -> env -> Prop),
    expr_state_laws (record_states starts) Xs Us Ws ->
    use_map_typing_env_text Xs ->
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       good tenv statics valuation -> use_good tenv statics valuation) ->
    forall (replay : option (Simplify.decl.Replay_history.t * bool))
      (is_recursive : bool)
      (params' : Simplify.decl.Bound_parameters.t)
      (use : Simplify.decl.One_continuation_use.t)
      (tenv_use : Typing_env.t) (args : list simple)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (n : nat)
      (s : ocaml_state),
      port_use_env_premise_with_definition (record_states starts) Rs X Xs J
        tv vr tnm nmr Vs replay params' use tenv_use args params kinds s ->
      wp
        (Simplify.Join_points.compute_use_env_with_ids replay
           is_recursive params' use)
        (use_env_answer good Rs Xs tenv_use params kinds args) any_exn n s.
