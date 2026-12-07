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



(* The theorems stated here, proved in SimplifyJoinUseEnvPortProofs.v, are
   about [compute_use_env_with_ids] (Join_points.v lines 441 to 458 of the
   Rocq text of Simplify; join_points.ml lines 305 to 315), which makes the
   environment of a use of a continuation. README.md explains the terms
   reading, claim of text, the machine of the text, the form of the states,
   states of record, nest of premises on calls and keeps the states.

   [use_env_machine_statement] restates [compute_use_env_with_ids_statement]
   (SimplifyJoinUseEnvSpec.v) in the form of the states, at the states of
   record. Its conclusion is the same, [use_made], of a reading of the typing
   environment of the answer, taken at the state after the call. It takes
   one premise on the inputs and the state of the call,
   [port_use_env_whole_premise], and assumes that [good] implies
   [use_good]. The premise includes the nests of premises on the calls that
   the equations on the parameters make; the theorem passes them on to its
   caller.

   [use_env_text_statement] is the same theorem from the claim of text
   [use_map_typing_env_text] and the laws [expr_state_laws], in place of
   [port_use_map_runs_function]. [use_env_keeps_statement] says that, where
   the function returns from a state with [ok] that holds its inputs, the
   state after has [ok], holds what the state before held, comes after it
   and holds each part of the answer.

   This file follows no file of the compiler. *)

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
From Simplify.decl Require Alloc_mode Apply_cont_rewrite_id
  Bound_parameter Bound_parameters Continuation_use_kind Downwards_env
  Flambda2_types Flambda_kind Int_ids Name One_continuation_use Or_bottom
  Replay_history Simple Target_system Variable_.
From SimplifyAgainstModel Require Export SimplifyJoinUseEnvSpec
  SimplifyJoinEquationsStatementsSpec SimplifyJoinUseEnvPremiseSpec
  SimplifyJoinUseEnvTextsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The instances at the machine of the text                              *)
(* ======================================================================== *)

(* This is the instance of [guse_env_premise]
   (SimplifyJoinUseEnvPremiseSpec.v) at the machine of the text: the premise
   up to the call of the equations. The reading of subkinds, [subkind_of X],
   does not depend on the state. *)
Definition port_use_env_premise (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (params' : Simplify.decl.Bound_parameters.t)
    (use : Simplify.decl.One_continuation_use.t)
    (tenv_use : Typing_env.t) (args : list simple) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state) : Prop :=
  guse_env_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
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
    Simplify.decl.Variable_.t Dv Dn
    (fun st => port_readings (Rs st)) (port_param_readings J) tv vr tnm nmr
    (subkind_of X) kind_of (port_de_te Xs) (port_u_env Xs) (port_u_tys Xs)
    Simplify.decl.Bound_parameters.to_list
    Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind
    K.With_subkind.has_useful_subkind_info K.With_subkind.kind
    T.Typing_env.machine_width
    Simplify.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind T.meet T.bottom T.Typing_env.add_equation
    Simplify.decl.One_continuation_use.env_at_use
    Simplify.decl.One_continuation_use.arg_types
    Simplify.decl.Downwards_env.with_replay_history
    Simplify.decl.Downwards_env.define_parameters replay params' use
    tenv_use args params kinds s.

(* This is the instance of [guse_calls_keep] at the machine of the text:
   the four calls before the equations keep the states. *)
Definition port_use_calls_keep (St : states) : Prop :=
  guse_calls_keep opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.t) (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.decl.One_continuation_use.t)
    (dcode_of Simplify.decl.Replay_history.t)
    Simplify.decl.One_continuation_use.env_at_use
    Simplify.decl.One_continuation_use.arg_types
    Simplify.decl.Downwards_env.with_replay_history
    Simplify.decl.Downwards_env.define_parameters.

(* At the states of record the four calls keep the states: each is a call
   of the list of record. *)
Definition record_use_calls_keep_statement : Prop :=
  forall starts : run_start -> Prop,
    port_use_calls_keep (record_states starts).

(* This is the instance of [guse_site_gives_equations_premise_statement]
   (SimplifyJoinUseEnvPremiseSpec.v), where the call given the function is
   [DE.map_typing_env] and the equations are [add_equations_on_params]. *)
Definition port_use_site_gives_statement (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    : Prop :=
  guse_site_gives_equations_premise_statement opaque0 El_o0 opaque1 El_o1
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
    Simplify.decl.Variable_.t Dv Dn
    (fun st => port_readings (Rs st)) (port_param_readings J) tv vr tnm nmr
    (subkind_of X) kind_of (port_de_te Xs) (port_u_env Xs) (port_u_tys Xs)
    Simplify.decl.Bound_parameters.to_list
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
    (fun is_recursive params' use denv =>
       Simplify.decl.Downwards_env.map_typing_env denv
         (Use_env_sites.add_or_meet is_recursive params' use))
    Simplify.Join_points.add_equations_on_params.

(* The premise of [use_env_machine_statement]: [port_use_env_premise] and
   [port_use_map_runs_function] (SimplifyJoinUseEnvTextsSpec.v), a guarded
   property of [DE.map_typing_env] at the states where it returns. *)
Definition port_use_env_whole_premise (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (params' : Simplify.decl.Bound_parameters.t)
    (use : Simplify.decl.One_continuation_use.t)
    (tenv_use : Typing_env.t) (args : list simple) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state) : Prop :=
  port_use_map_runs_function St Xs
  /\ port_use_env_premise St Rs X Xs J tv vr tnm nmr replay params' use
       tenv_use args params kinds s.

(* ======================================================================== *)
(* 2. The statements                                                        *)
(* ======================================================================== *)

(* What the function answers: at the state [s'] after the call, the typing
   environment of the text of the environment answered has a reading of
   which [use_made] holds (SimplifyJoinUseEnvSpec.v). *)
Definition use_env_answer
    (good : Typing_env.t -> static_env -> env -> Prop)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (tenv_use : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (r : tuple3 Simplify.decl.Downwards_env.t
           Simplify.decl.Apply_cont_rewrite_id.t
           Simplify.decl.Continuation_use_kind.t)
    (s' : ocaml_state) : Prop :=
  match r with
  | T3 denv' _ _ =>
    exists tenv' : Typing_env.t,
      env_reads (Rs s') (port_de_te Xs s' denv') tenv'
      /\ use_made good tenv_use params kinds args tenv'
  end.

(* The statement of the function at the states of record, with
   [port_use_env_whole_premise] as its premise on the inputs and the state. *)
Definition use_env_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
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
      port_use_env_whole_premise (record_states starts) Rs X Xs J tv vr tnm
        nmr replay params' use tenv_use args params kinds s ->
      wp
        (Simplify.Join_points.compute_use_env_with_ids replay
           is_recursive params' use)
        (use_env_answer good Rs Xs tenv_use params kinds args) any_exn n s.

(* This is the same statement from the claim of text
   [use_map_typing_env_text], which is asked at every fuel and from every
   state, and the laws [expr_state_laws]. *)
Definition use_env_text_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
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
      port_use_env_premise (record_states starts) Rs X Xs J tv vr tnm nmr
        replay params' use tenv_use args params kinds s ->
      wp
        (Simplify.Join_points.compute_use_env_with_ids replay
           is_recursive params' use)
        (use_env_answer good Rs Xs tenv_use params kinds args) any_exn n s.

(* The function keeps the states of record: where it returns from a state
   with [ok] that holds its inputs, the state after has [ok], holds what the
   state before held, comes after it and holds each part of the answer. *)
Definition use_env_keeps_statement : Prop :=
  forall (starts : run_start -> Prop)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (is_recursive : bool) (params' : Simplify.decl.Bound_parameters.t)
    (use : Simplify.decl.One_continuation_use.t),
    if_returns_ok (record_states starts) (replay, params', use)
      (Simplify.Join_points.compute_use_env_with_ids replay is_recursive
         params' use)
      (fun s r s' =>
         ok (record_states starts) s'
         /\ grows (record_states starts) s s'
         /\ stays (record_states starts) s s'
         /\ match r with
            | T3 denv' id kind =>
              held (record_states starts) s' denv'
              /\ held (record_states starts) s' id
              /\ held (record_states starts) s' kind
            end).
