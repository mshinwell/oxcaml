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


(* This file states two claims of text on which [compute_use_env_with_ids]
   (Join_points.v) relies, and for each claim a theorem that derives from it,
   at the machine of the text, a premise of the composition with the
   equations on the parameters (SimplifyJoinUseEnvPremiseSpec.v). The proofs
   are in SimplifyJoinUseEnvTextsProofs.v. README.md explains the terms
   reading, contract, claim of text, the machine of the text and the states
   of record. [DE] is the declared module of the downwards environment.

   The two claims are unproved, and the theorems assume them. Each is stated
   at every fuel and from every state ([runs_as_text]), for the reading
   [de_text] taken at any state:
   - [with_replay_history_text]: [DE.with_replay_history] runs as its text;
   - [use_map_typing_env_text]: [DE.map_typing_env] runs as its text at the
     functions that [compute_use_env_with_ids] gives it. The contract
     [text_de_map_typing_env] (SimplifyJoinUseEnvContractsSpec.v) states
     this of every function.

   The composition uses a weaker form of each, asked only from the states
   with [ok] that hold the inputs, and only where the call returns:
   [port_with_replay_keeps_te] and [port_use_map_runs_function]. At the
   states of record, under [expr_state_laws], [with_replay_text_gives_statement]
   gives the first from the first claim, and [use_map_text_gives_statement]
   the second from the second.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points Simplify.env.Downwards_env
  Simplify.env.One_continuation_use.
From Simplify.decl Require Bound_parameters Downwards_env
  Flambda2_types One_continuation_use Replay_history.
From SimplifyAgainstModel Require Export SimplifyExprContractsSpec
  SimplifyExprReadingsSpec SimplifyExprUpReadingsSpec
  SimplifyExprRewriteReadingsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec
  SimplifyCallSites SimplifyTextCallsSpec SimplifyExprStateLawsSpec
  SimplifyJoinUseEnvPremiseSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The readings of a text at a state                                     *)
(* ======================================================================== *)

(* At a state [s]: [port_de_te] is the typing environment of the text of an
   environment ([denv_typing_env]); [port_u_env] and [port_u_tys] are the
   environment and the argument types of the text of a use. *)
Definition port_de_te (Xs : ocaml_state -> expr_readings) (s : ocaml_state)
    (denv : Simplify.decl.Downwards_env.t)
    : Simplify.decl.Flambda2_types.Typing_env.t :=
  denv_typing_env (Xs s) denv.

Definition port_u_env (Xs : ocaml_state -> expr_readings) (s : ocaml_state)
    (use : Simplify.decl.One_continuation_use.t)
    : Simplify.decl.Downwards_env.t :=
  Simplify.env.One_continuation_use.env (ocu_text (Xs s) use).

Definition port_u_tys (Xs : ocaml_state -> expr_readings) (s : ocaml_state)
    (use : Simplify.decl.One_continuation_use.t)
    : list Simplify.decl.Flambda2_types.t :=
  Simplify.env.One_continuation_use.arg_types (ocu_text (Xs s) use).

(* ======================================================================== *)
(* 2. The two claims of text                                                *)
(* ======================================================================== *)

(* [DE.with_replay_history] runs as its text, for the reading [de_text] at
   any state [sx]. Text: env/Downwards_env.v 1941 to 1950; the original:
   simplify/env/downwards_env.ml 773 to 782. The contract
   [text_de_with_replay_history] (SimplifyJoinUseEnvContractsSpec.v) states
   the same for a reading that does not depend on a state. *)
Definition with_replay_history_text (Xs : ocaml_state -> expr_readings)
    : Prop :=
  forall (sx : ocaml_state)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (denv : Simplify.decl.Downwards_env.t),
    runs_as_text
      (Simplify.decl.Downwards_env.with_replay_history replay denv)
      (de_text (Xs sx))
      (Simplify.env.Downwards_env.with_replay_history replay
         (de_text (Xs sx) denv)).

(* [DE.map_typing_env] runs as its text, for the reading [de_text] at any
   state [sx], at the functions that [compute_use_env_with_ids] gives it
   (Join_points.v 445 to 449, given at 456): one function for each recursion
   flag, parameters and use. Text: env/Downwards_env.v 1172 to 1175, and 1167
   to 1169 for [with_typing_env], which it calls; the original:
   simplify/env/downwards_env.ml 544 and 542. *)
Definition use_map_typing_env_text (Xs : ocaml_state -> expr_readings)
    : Prop :=
  forall (sx : ocaml_state) (is_recursive : bool)
    (params' : Simplify.decl.Bound_parameters.t)
    (use : Simplify.decl.One_continuation_use.t)
    (denv : Simplify.decl.Downwards_env.t),
    runs_as_text
      (Simplify.decl.Downwards_env.map_typing_env denv
         (Use_env_sites.add_or_meet is_recursive params' use))
      (de_text (Xs sx))
      (Simplify.env.Downwards_env.map_typing_env (de_text (Xs sx) denv)
         (Use_env_sites.add_or_meet is_recursive params' use)).

(* ======================================================================== *)
(* 3. What the composition uses of each, at the machine of the text         *)
(* ======================================================================== *)

(* The instance of [gwith_replay_keeps_te] (SimplifyJoinUseEnvPremiseSpec.v)
   at [DE.with_replay_history]: from a state with [ok] that holds the inputs,
   if the call returns, [port_de_te] of its answer at the state after is
   [port_de_te] of the environment given at the state of the call. *)
Definition port_with_replay_keeps_te (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  gwith_replay_keeps_te opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Flambda2_types.Typing_env.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.decl.Replay_history.t) (port_de_te Xs)
    Simplify.decl.Downwards_env.with_replay_history.

(* The instance of [guse_map_runs_function] (SimplifyJoinUseEnvPremiseSpec.v)
   at the declared calls. If [DE.map_typing_env] at
   [Use_env_sites.add_or_meet] returns from a state with [ok] that holds the
   inputs, then, at the same fuel, [arg_types] of the use returns from that
   state, [add_equations_on_params] then returns on [port_de_te] of the
   environment given at that state, and [port_de_te] of the answer at the
   state after is what the equations return. *)
Definition port_use_map_runs_function (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  guse_map_runs_function opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Flambda2_types.Typing_env.t)
    (dcode_of Simplify.decl.Flambda2_types.t)
    (dcode_of Simplify.decl.Bound_parameters.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.decl.One_continuation_use.t) (port_de_te Xs)
    Simplify.decl.One_continuation_use.arg_types
    (fun is_recursive params' use denv =>
       Simplify.decl.Downwards_env.map_typing_env denv
         (Use_env_sites.add_or_meet is_recursive params' use))
    Simplify.Join_points.add_equations_on_params.

(* At the states of record, under [expr_state_laws], each claim of text gives
   its weaker form above. The proofs use [de_text_follows] and that each call
   is in the list of record, the second at [Use_env_sites.site_use_env]. *)
Definition with_replay_text_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings),
    expr_state_laws (record_states starts) Xs Us Ws ->
    with_replay_history_text Xs ->
    port_with_replay_keeps_te (record_states starts) Xs.

Definition use_map_text_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings),
    expr_state_laws (record_states starts) Xs Us Ws ->
    use_map_typing_env_text Xs ->
    port_use_map_runs_function (record_states starts) Xs.
