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


(* This file states [handler_one_use_made_statement], proved in
   SimplifyJoinHandlerOneUseMadeStatesProofs.v, about [compute_handler_env]
   (Join_points.v, lines 463 to 614) in the case of lines 547 to 611: the
   continuation is not recursive and has one use, which is inlinable. It
   follows no file of the compiler. README.md explains the terms reading,
   states of record, form of the states and Rocq text of Simplify.

   The statement puts [handler_env_made_of_one_use_statement]
   (SimplifyJoinHandlerOneUseMadeSpec.v) in the form of the states, as
   [handler_one_use_statement] (SimplifyJoinHandlerOneUseStatesSpec.v) does
   for [compute_handler_env_one_use_statement]. It takes the premises of
   [handler_one_use_statement]: [port_handler_one_use_premise] at the state
   of the call, and that [good] implies [use_good].

   If the function returns, the result is the case of one inlinable use with
   the extra parameters and arguments given, and at the state after, the
   typing environment of its handler environment has a reading [target] with
   [use_made] (SimplifyJoinUseEnvSpec.v). This ends with [use_shown]
   (FlambdaModelJoinExitsSpec.v) where [one_use_made] ends with
   [application_starts]: [use_shown] binds the parameters to the values of
   the arguments in the valuation of the use, and asks for a valuation that
   satisfies [target] and agrees with the result on the parameters and on
   every variable that the environment of the use knows.
   [handler_one_use_of_made], in the file of the proof, derives
   [handler_one_use_statement] from this statement. *)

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
  Bound_parameter Bound_parameters Bound_var
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Flambda2_types Flambda_debug_uid Flambda_kind Inlining_history
  Inlining_state Int_ids Lifted_constant_state List Name Name_mode
  One_continuation_use Or_bottom Replay_history Scope Simple Target_system
  Variable_.
From SimplifyAgainstModel Require Import SimplifyJoinHandlerOneUseSpec.
From SimplifyAgainstModel Require Export
  SimplifyJoinHandlerOneUseStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The statement                                                            *)
(* ======================================================================== *)

(* The statement is [handler_one_use_statement]
   (SimplifyJoinHandlerOneUseStatesSpec.v) with [use_made] in place of
   [one_use_made] in its conclusion. *)
Definition handler_one_use_made_statement : Prop :=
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
      (cut_after : option Simplify.decl.Scope.t) (use : Ud.t)
      (env_at_fork : DEd.t) (lifted : LCS.t) (params' : BPsd.t)
      (extra : EPA.t) (tenv_use : Typing_env.t) (args : list simple)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (n : nat)
      (s : ocaml_state),
      port_handler_one_use_premise (record_states starts) Rs X Xs J tv vr
        tnm nmr Vs replay params' use env_at_fork lifted extra tenv_use args
        params kinds s ->
      wp
        (Simplify.Join_points.compute_handler_env replay cut_after [use]
           false env_at_fork lifted params' extra)
        (fun result s' =>
           Simplify.Join_points.is_single_inlinable_use result = true
           /\ Simplify.Join_points.extra_params_and_args result = extra
           /\ exists target : Typing_env.t,
                env_reads (Rs s')
                  (port_de_te Xs s'
                     (Simplify.Join_points.handler_env result))
                  target
                /\ use_made good tenv_use params kinds args target)
        any_exn n s.
