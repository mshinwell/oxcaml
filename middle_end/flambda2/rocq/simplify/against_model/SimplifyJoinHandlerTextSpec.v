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

(* This file states that the declared function
   [Join_points.compute_handler_env] (decl/Join_points.v) runs as its Rocq
   text in Join_points.v, and what follows from that. README.md explains the
   terms declared function, contract and Rocq text of Simplify.

   On the way down a [Let_cont], Simplify calls the declared function
   ([prepare_dacc_for_handlers], Simplify_let_cont_expr.v lines 1946 to
   1947; the OCaml original is simplify/simplify_let_cont_expr.ml, within
   lines 1341 to 1437). The statements about the environment of a handler
   (SimplifyJoinHandlerJoinSpec.v, SimplifyJoinHandlerJoinNWaySpec.v and
   SimplifyJoinHandlerOneUseSpec.v) are about the text. The record
   [handler_env_texts] holds one unproved claim that links the two: with
   every fuel and from every state, the declared function, followed by
   [result_text], has the same outcome as the text.

   The theorem [compute_handler_env_declared_correct], proved in
   SimplifyJoinHandlerTextProofs.v, assumes this claim. It concludes that a
   property that holds of every result of the text also holds of every
   result of the declared function on the same arguments, once converted by
   [result_text]. So such properties hold of the call that Simplify
   makes. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points.
From Simplify.decl Require Bound_parameters
  Continuation_extra_params_and_args Downwards_env Join_points
  Lifted_constant_state One_continuation_use Replay_history Scope.
From SimplifyAgainstModel Require Import SimplifyExprContractsSpec.
Import ListNotations.

Module JPd := Simplify.decl.Join_points.
Module JPt := Simplify.Join_points.

(* [result_text] converts the record that the declared function returns into
   the record of the text, field for field. *)
Definition result_text (r : JPd.result) : JPt.result :=
  {| JPt.handler_env := JPd.handler_env r;
     JPt.extra_params_and_args := JPd.extra_params_and_args r;
     JPt.is_single_inlinable_use := JPd.is_single_inlinable_use r;
     JPt.escapes := JPd.escapes r |}.

Record handler_env_texts : Prop := {
  (* The two whole calls have the same outcome ([runs_as_text],
     SimplifyExprContractsSpec.v). The text is Join_points.v lines 462 to 614;
     the OCaml source is simplify/join_points.ml lines 317 to 442. *)
  text_compute_handler_env :
    forall (replay : option (Simplify.decl.Replay_history.t * bool))
      (cut_after : option Simplify.decl.Scope.t)
      (uses : list Simplify.decl.One_continuation_use.t)
      (is_recursive : bool)
      (env_at_fork : Simplify.decl.Downwards_env.t)
      (lifted : Simplify.decl.Lifted_constant_state.t)
      (params : Simplify.decl.Bound_parameters.t)
      (extra : Simplify.decl.Continuation_extra_params_and_args.t),
      runs_as_text
        (JPd.compute_handler_env replay cut_after uses is_recursive
           env_at_fork lifted params extra)
        result_text
        (JPt.compute_handler_env replay cut_after uses is_recursive
           env_at_fork lifted params extra)
}.

Definition compute_handler_env_declared_correct_statement : Prop :=
  handler_env_texts ->
  forall (replay : option (Simplify.decl.Replay_history.t * bool))
    (cut_after : option Simplify.decl.Scope.t)
    (uses : list Simplify.decl.One_continuation_use.t)
    (is_recursive : bool) (env_at_fork : Simplify.decl.Downwards_env.t)
    (lifted : Simplify.decl.Lifted_constant_state.t)
    (params : Simplify.decl.Bound_parameters.t)
    (extra : Simplify.decl.Continuation_extra_params_and_args.t)
    (Q : JPt.result -> Prop),
    if_returns
      (JPt.compute_handler_env replay cut_after uses is_recursive env_at_fork
         lifted params extra)
      Q ->
    if_returns
      (JPd.compute_handler_env replay cut_after uses is_recursive env_at_fork
         lifted params extra)
      (fun r => Q (result_text r)).
