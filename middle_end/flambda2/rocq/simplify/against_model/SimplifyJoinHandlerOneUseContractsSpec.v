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

(* This file declares three groups of contracts that the theorem of
   [compute_handler_env] for one inlinable use
   (SimplifyJoinHandlerOneUseSpec.v) takes, beside groups declared elsewhere.
   The fields are unproved claims about the compiler. README.md explains the
   terms contract, reading and Rocq text of Simplify.

   [typing_env_texts] repeats two fields of [texts]
   (SimplifyExprContractsSpec.v), so that a theorem about a handler does not
   take the other claims of that group. [setter_texts] is about four setters
   of the downwards environment, and [param_definitions] about adding the
   definitions of an empty list of parameters. In the first two groups a
   declared function runs as its text ([runs_as_text]); [de_text], the
   reading of a declared downwards environment as the text's record, relates
   the two. Each field cites the lines that were read. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_env.
From Simplify.decl Require Bound_parameters Downwards_env
  Flambda2_types Inlining_history Inlining_state.
From SimplifyAgainstModel Require Export SimplifyExprContractsSpec
  SimplifyJoinReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The typing environment of a downwards environment: two repeats       *)
(* ======================================================================== *)

Record typing_env_texts (X : expr_readings) : Prop := {
  (* [DE.typing_env] runs as its text, the projection of its field. Text:
     env/Downwards_env.v 186 to 200; the original:
     simplify/env/downwards_env.ml 284. *)
  text_de_typing_env :
    forall denv : Simplify.decl.Downwards_env.t,
      runs_as_text (Simplify.decl.Downwards_env.typing_env denv)
        (fun te => te) (ret (denv_typing_env X denv));
  (* [DE.with_typing_env] runs as its text. Text: env/Downwards_env.v 1166
     to 1169; the original: simplify/env/downwards_env.ml 542. *)
  text_de_with_typing_env :
    forall (denv : Simplify.decl.Downwards_env.t)
      (te : Simplify.decl.Flambda2_types.Typing_env.t),
      runs_as_text (Simplify.decl.Downwards_env.with_typing_env denv te)
        (de_text X)
        (Simplify.env.Downwards_env.with_typing_env (de_text X denv) te)
}.

(* ======================================================================== *)
(* 2. Four setters of the downwards environment, as their texts             *)
(* ======================================================================== *)

Record setter_texts (X : expr_readings) : Prop := {
  (* [DE.set_inlining_state] runs as its text. Text: env/Downwards_env.v 659
     to 661, with the update of the record at 624 to 656; the original:
     simplify/env/downwards_env.ml 316. *)
  text_de_set_inlining_state :
    forall (denv : Simplify.decl.Downwards_env.t)
      (inlining_state : Simplify.decl.Inlining_state.t),
      runs_as_text
        (Simplify.decl.Downwards_env.set_inlining_state denv
           inlining_state)
        (de_text X)
        (Simplify.env.Downwards_env.set_inlining_state (de_text X denv)
           inlining_state);
  (* [DE.set_inlining_history_tracker] runs as its text. Text:
     env/Downwards_env.v 706 to 709, with the update of the record at 669 to
     703; the original: simplify/env/downwards_env.ml 323 to 324. *)
  text_de_set_inlining_history_tracker :
    forall (tracker : Simplify.decl.Inlining_history.Tracker.t)
      (denv : Simplify.decl.Downwards_env.t),
      runs_as_text
        (Simplify.decl.Downwards_env.set_inlining_history_tracker tracker
           denv)
        (de_text X)
        (Simplify.env.Downwards_env.set_inlining_history_tracker tracker
           (de_text X denv));
  (* [DE.set_inlined_debuginfo] runs as its text, with [de_text] applied to
     both environments; the field is taken from the second. Text:
     env/Downwards_env.v 1646 to 1648, with the update of the record at 1610
     to 1643; the original: simplify/env/downwards_env.ml 670 to 671. *)
  text_de_set_inlined_debuginfo :
    forall denv from : Simplify.decl.Downwards_env.t,
      runs_as_text
        (Simplify.decl.Downwards_env.set_inlined_debuginfo denv from)
        (de_text X)
        (Simplify.env.Downwards_env.set_inlined_debuginfo (de_text X denv)
           (de_text X from));
  (* [DE.set_at_unit_toplevel_state] runs as its text. Text:
     env/Downwards_env.v 610 to 612, with the update of the record at 575 to
     607; the original: simplify/env/downwards_env.ml 307. *)
  text_de_set_at_unit_toplevel_state :
    forall (denv : Simplify.decl.Downwards_env.t)
      (at_unit_toplevel : bool),
      runs_as_text
        (Simplify.decl.Downwards_env.set_at_unit_toplevel_state denv
           at_unit_toplevel)
        (de_text X)
        (Simplify.env.Downwards_env.set_at_unit_toplevel_state
           (de_text X denv) at_unit_toplevel)
}.

(* ======================================================================== *)
(* 3. The definitions of no parameter                                       *)
(* ======================================================================== *)

Record param_definitions (J : join_readings) : Prop := {
  (* If [TE.add_definitions_of_params] returns for parameters of which
     [params_of] gives the empty list, it returns the environment that it was
     given. Read: types/env/typing_env.ml 896 to 904, a fold over the
     parameters that starts from the given environment. *)
  definitions_of_no_param :
    forall (te : Simplify.decl.Flambda2_types.Typing_env.t)
      (params : Simplify.decl.Bound_parameters.t),
      params_of J params = [] ->
      if_returns
        (Simplify.decl.Flambda2_types.Typing_env.add_definitions_of_params
           te params)
        (fun te' => te' = te)
}.
