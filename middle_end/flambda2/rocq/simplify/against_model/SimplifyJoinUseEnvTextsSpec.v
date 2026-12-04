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


(* THE TWO CLAIMS OF TEXT THAT THE
   ENVIRONMENT OF A USE ([compute_use_env_with_ids]) LEANS ON, AT THE
   MACHINE OF SIMPLIFY'S ROCQ TEXT, AND WHAT EACH GIVES TO THE
   COMPOSITION WITH THE EQUATIONS ON THE PARAMETERS
   (SimplifyJoinUseEnvPremiseSpec.v). Proofs:
   SimplifyJoinUseEnvTextsProofs.v.

   THE UNIT IS A DRAFT BECAUSE OF THESE TWO. EACH IS ASKED AT EVERY
   FUEL AND FROM EVERY STATE, by its form ([runs_as_text],
   SimplifyExprContractsSpec.v): with every fuel and from every
   state, the declared call, followed by the reading of its answer,
   ends as the text ends (the same state after, the same exception,
   an answer that reads as the text's answer). And each is of the
   text read AT ANY STATE [sx].
   - [with_replay_history_text]: [DE.with_replay_history] runs as its
     text. It is the landed claim [text_de_with_replay_history]
     (SimplifyJoinUseEnvContractsSpec.v), with the reading of a
     state.
   - [use_map_typing_env_text]: [DE.map_typing_env] runs as its text
     AT THE FUNCTIONS THAT THE TEXT GIVES IT in
     [compute_use_env_with_ids]: ONE FAMILY, a function for each
     recursion flag, parameters and use ([Use_env_sites.add_or_meet]
     of the kit's SimplifyCallSites.v: the types of the arguments of
     the use, then the equations on the parameters). The landed
     claim [text_de_map_typing_env] is of EVERY function; this one
     is of that family only, which is all that the composition uses.
   WHAT A CLAIM OF TEXT ASSUMES: that the compiler's function and the
   Rocq text of Simplify for it are one computation as far as a run
   shows, where the declared type is read as the text's record field
   for field. The evidence is that of the two landed claims, with
   their limits, and is not repeated here.

   WHAT THE COMPOSITION USES OF EACH IS LESS, AND IS ASKED WITH A
   GUARD: the two forms over a machine of
   SimplifyJoinUseEnvPremiseSpec.v, asked only from the states with
   [ok] that hold the inputs, and only where the call returns.
   - [gwith_replay_keeps_te]: the typing environment of the text is
     kept. Its instance here: [port_with_replay_keeps_te].
   - [guse_map_runs_function]: the call ran the function from the
     state of its call, on the typing environment of the text of
     the environment given, and the typing environment of the text
     of its answer is what the function answered. Its instance
     here: [port_use_map_runs_function].
   EACH CLAIM OF TEXT GIVES ITS FORM AT THE STATES OF RECORD
   ([with_replay_text_gives_statement],
   [use_map_text_gives_statement], proved), with the law that the
   text of an environment held follows the states
   ([de_text_follows] of the kit's [expr_state_laws]) and the
   keeping of the call (each is in the list of record: the second
   at its call site, [Use_env_sites.site_use_env]). No converse is
   stated.

   THE READINGS OF A TEXT AT THE MACHINE OF THE TEXT, each of a state:
   [port_de_te], the typing environment of the text of an
   environment (the landed [denv_typing_env] at the reading of a
   state); [port_u_env] and [port_u_tys], the environment and the
   types of the arguments of the text of a use.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env
  SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Bound_parameters Downwards_env
  Flambda2_types One_continuation_use Replay_history.
From SimplifyPortAgainstModel Require Export SimplifyExprContractsSpec
  SimplifyExprReadingsSpec SimplifyExprUpReadingsSpec
  SimplifyExprRewriteReadingsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec
  SimplifyCallSites SimplifyTextCallsSpec SimplifyExprStateLawsSpec
  SimplifyJoinUseEnvPremiseSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The readings of a text, of a state                                    *)
(* ======================================================================== *)

Definition port_de_te (Xs : ocaml_state -> expr_readings) (s : ocaml_state)
    (denv : SimplifyPort.decl.Downwards_env.t)
    : SimplifyPort.decl.Flambda2_types.Typing_env.t :=
  denv_typing_env (Xs s) denv.

Definition port_u_env (Xs : ocaml_state -> expr_readings) (s : ocaml_state)
    (use : SimplifyPort.decl.One_continuation_use.t)
    : SimplifyPort.decl.Downwards_env.t :=
  SimplifyPort.env.One_continuation_use.env (ocu_text (Xs s) use).

Definition port_u_tys (Xs : ocaml_state -> expr_readings) (s : ocaml_state)
    (use : SimplifyPort.decl.One_continuation_use.t)
    : list SimplifyPort.decl.Flambda2_types.t :=
  SimplifyPort.env.One_continuation_use.arg_types (ocu_text (Xs s) use).

(* ======================================================================== *)
(* 2. The two claims of text                                                *)
(* ======================================================================== *)

(* [DE.with_replay_history] runs as its text, the text of the
   environment read at any state [sx]. *)
(* ASSUMED. ASKED AT EVERY FUEL AND FROM EVERY STATE. Text:
   env/Downwards_env.v 1941 to 1950; the original:
   simplify/env/downwards_env.ml 773 to 782. The evidence and the
   limits are those of the landed [text_de_with_replay_history]
   (SimplifyJoinUseEnvContractsSpec.v): EVERY TEST WAS OF ONE STATE
   AND ONE READING. *)
Definition with_replay_history_text (Xs : ocaml_state -> expr_readings)
    : Prop :=
  forall (sx : ocaml_state)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (denv : SimplifyPort.decl.Downwards_env.t),
    runs_as_text
      (SimplifyPort.decl.Downwards_env.with_replay_history replay denv)
      (de_text (Xs sx))
      (SimplifyPort.env.Downwards_env.with_replay_history replay
         (de_text (Xs sx) denv)).

(* [DE.map_typing_env] runs as its text AT THE FUNCTION THAT THE TEXT
   GIVES IT in [compute_use_env_with_ids] (Join_points.v 445 to 449,
   given at 456; a family: one function for each recursion flag,
   parameters and use), the text of the environment read at any
   state [sx]. *)
(* ASSUMED. ASKED AT EVERY FUEL AND FROM EVERY STATE. Text:
   env/Downwards_env.v 1172 to 1175, and 1167 to 1169 for
   [with_typing_env], which it calls; the original:
   simplify/env/downwards_env.ml 544 and 542. The evidence and the
   limits are those of the landed [text_de_map_typing_env]
   (SimplifyJoinUseEnvContractsSpec.v), which is of every function:
   the functions of its tests were five; ITS WORDS DO NOT SAY THAT
   THIS ONE WAS AMONG THEM. *)
Definition use_map_typing_env_text (Xs : ocaml_state -> expr_readings)
    : Prop :=
  forall (sx : ocaml_state) (is_recursive : bool)
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (use : SimplifyPort.decl.One_continuation_use.t)
    (denv : SimplifyPort.decl.Downwards_env.t),
    runs_as_text
      (SimplifyPort.decl.Downwards_env.map_typing_env denv
         (Use_env_sites.add_or_meet is_recursive params' use))
      (de_text (Xs sx))
      (SimplifyPort.env.Downwards_env.map_typing_env (de_text (Xs sx) denv)
         (Use_env_sites.add_or_meet is_recursive params' use)).

(* ======================================================================== *)
(* 3. What the composition uses of each, at the machine of the text         *)
(* ======================================================================== *)

(* The instance of [gwith_replay_keeps_te]
   (SimplifyJoinUseEnvPremiseSpec.v) at the declared call. *)
Definition port_with_replay_keeps_te (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  gwith_replay_keeps_te opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.decl.Replay_history.t) (port_de_te Xs)
    SimplifyPort.decl.Downwards_env.with_replay_history.

(* The instance of [guse_map_runs_function] at the declared calls: the
   call that is given the function is [DE.map_typing_env] at the
   function of the text; the equations are
   [add_equations_on_params]. *)
Definition port_use_map_runs_function (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  guse_map_runs_function opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (dcode_of SimplifyPort.decl.Flambda2_types.t)
    (dcode_of SimplifyPort.decl.Bound_parameters.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.decl.One_continuation_use.t) (port_de_te Xs)
    SimplifyPort.decl.One_continuation_use.arg_types
    (fun is_recursive params' use denv =>
       SimplifyPort.decl.Downwards_env.map_typing_env denv
         (Use_env_sites.add_or_meet is_recursive params' use))
    SimplifyPort.Join_points.add_equations_on_params.

(* EACH CLAIM OF TEXT GIVES ITS FORM, at the states of record, with the
   laws of the readings of expressions (of which the proofs use that
   the text of an environment held follows the states). *)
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
