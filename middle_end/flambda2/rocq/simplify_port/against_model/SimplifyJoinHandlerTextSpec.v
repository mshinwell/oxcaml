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

(* THE DECLARED [Join_points.compute_handler_env] ANSWERS AS ITS TEXT:
   one assumed contract ([handler_env_texts]), and what it gives.

   WHY. Simplify's way down of a [Let_cont] (Simplify_let_cont_expr.v,
   [prepare_dacc_for_handlers], 1946 to 1947; the OCaml original:
   simplify/simplify_let_cont_expr.ml, within 1341 to 1437) calls the DECLARED
   function (decl/Join_points.v). The statements of the environment of
   a handler (SimplifyJoinHandlerJoinSpec.v,
   SimplifyJoinHandlerJoinNWaySpec.v, SimplifyJoinHandlerOneUseSpec.v)
   are of the TEXT (Join_points.v). The contract joins the two: the
   declared function, followed by the reading of its record as the
   record of the text, field for field ([result_text]), ends as the
   text ends, with every fuel and from every state.

   WHAT IT GIVES ([compute_handler_env_declared_correct]): what holds,
   wherever the text returns, of what it returns, holds, wherever the
   declared function returns on the same arguments, of the reading of
   what it returns. So every statement of the text is had of the call
   that Simplify makes; its four fields are read by [result_text].

   NOT SAID: anything that the statements of the text do not say. The
   proofs are in SimplifyJoinHandlerTextProofs.v. This file writes no
   program of the text: [result_text] is the conversion of the
   declared record to the text's, field for field.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points.
From SimplifyPort.decl Require Bound_parameters
  Continuation_extra_params_and_args Downwards_env Join_points
  Lifted_constant_state One_continuation_use Replay_history Scope.
From SimplifyPortAgainstModel Require Import SimplifyExprContractsSpec.
Import ListNotations.

Module JPd := SimplifyPort.decl.Join_points.
Module JPt := SimplifyPort.Join_points.

(* The declared record, as the record of the text. *)
Definition result_text (r : JPd.result) : JPt.result :=
  {| JPt.handler_env := JPd.handler_env r;
     JPt.extra_params_and_args := JPd.extra_params_and_args r;
     JPt.is_single_inlinable_use := JPd.is_single_inlinable_use r;
     JPt.escapes := JPd.escapes r |}.

Record handler_env_texts : Prop := {
  (* [Join_points.compute_handler_env] runs as its text. *)
  (* ASSUMED. Text: Join_points.v 462 to 614 (with the functions of
     that file that it calls); the original:
     simplify/join_points.ml 317 to 442.
     MAY FAIL IF the text no longer follows the original (the Git blob
     in its head), or if a function that the text calls and that is
     declared (decl/) does not answer as the compiler's: the contract
     is of the whole function, so it is tested as such.
     TESTED outside this tree, by the extraction (eight sets). *)
  text_compute_handler_env :
    forall (replay : option (SimplifyPort.decl.Replay_history.t * bool))
      (cut_after : option SimplifyPort.decl.Scope.t)
      (uses : list SimplifyPort.decl.One_continuation_use.t)
      (is_recursive : bool)
      (env_at_fork : SimplifyPort.decl.Downwards_env.t)
      (lifted : SimplifyPort.decl.Lifted_constant_state.t)
      (params : SimplifyPort.decl.Bound_parameters.t)
      (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t),
      runs_as_text
        (JPd.compute_handler_env replay cut_after uses is_recursive
           env_at_fork lifted params extra)
        result_text
        (JPt.compute_handler_env replay cut_after uses is_recursive
           env_at_fork lifted params extra)
}.

Definition compute_handler_env_declared_correct_statement : Prop :=
  handler_env_texts ->
  forall (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (cut_after : option SimplifyPort.decl.Scope.t)
    (uses : list SimplifyPort.decl.One_continuation_use.t)
    (is_recursive : bool) (env_at_fork : SimplifyPort.decl.Downwards_env.t)
    (lifted : SimplifyPort.decl.Lifted_constant_state.t)
    (params : SimplifyPort.decl.Bound_parameters.t)
    (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
    (Q : JPt.result -> Prop),
    if_returns
      (JPt.compute_handler_env replay cut_after uses is_recursive env_at_fork
         lifted params extra)
      Q ->
    if_returns
      (JPd.compute_handler_env replay cut_after uses is_recursive env_at_fork
         lifted params extra)
      (fun r => Q (result_text r)).
