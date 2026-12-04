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

(* THE CONTRACTS OF THE ENVIRONMENT OF A HANDLER FOR ONE INLINABLE USE:
   the claims about the compiler that the theorem of that case of
   [compute_handler_env] (SimplifyJoinHandlerOneUseSpec.v) takes,
   beside the groups that the theorems before it take. THREE NEW
   GROUPS: [typing_env_texts], [setter_texts], [param_definitions].
   They change no other group.
   THE TWO FIELDS OF [typing_env_texts] ARE REPEATS:
   [text_de_typing_env] and [text_de_with_typing_env] are, word for
   word, the fields of those names of the group [texts]
   (SimplifyExprContractsSpec.v). They are stated again here, in a
   group of their own, so that a theorem about a handler does not
   take the eight other claims of that group, which are about an
   accumulator and the uses of a continuation. Each is one claim,
   tested once.

   A CONTRACT IS ASSUMED, NOT PROVED. Each field has one line of what
   it says and one line of evidence that begins ASSUMED. The lines of
   the OCaml original are under middle_end/flambda2/ of the tree of
   this commit; the lines of the Rocq text of Simplify, under its
   folder.

   THE TEXTS. As in SimplifyExprContractsSpec.v: a declared function of
   an environment RUNS AS ITS TEXT through the reading [de_text]
   ([runs_as_text] of that file); what the function does is then proved
   from the text. WHAT WAS CHECKED: the Rocq text of each function of
   [setter_texts], with the update of the record that it makes, was
   read beside its OCaml original, line for line, for this file: they
   do the same. NOT CHECKED: that the reading [de_text] is the
   compiler's value field for field.

   NO FIELD IS A GENERAL CLAIM THAT A FUNCTION RETURNS. A field that
   says that a declared function runs as its text says that it ends as
   the text ends: so it returns where the text returns, and no more.
   LIMITS: those of SimplifyContractsSpec.v.

   This file follows no file of the compiler: the lines that it names
   as read are named, and none is taken. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_parameters Downwards_env
  Flambda2_types Inlining_history Inlining_state.
From SimplifyPortAgainstModel Require Export SimplifyExprContractsSpec
  SimplifyJoinReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The typing environment of a downwards environment: two repeats       *)
(* ======================================================================== *)

Record typing_env_texts (X : expr_readings) : Prop := {
  (* [DE.typing_env] is the projection of its field. A REPEAT: word
     for word the field [text_de_typing_env] of the group [texts]
     (SimplifyExprContractsSpec.v). *)
  (* ASSUMED. Text: env/Downwards_env.v 186 to 200 (the projection);
     the original: simplify/env/downwards_env.ml 284.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head).
     Tested for the field of [texts]: the head of that file says what
     was tested and the limits of it. *)
  text_de_typing_env :
    forall denv : SimplifyPort.decl.Downwards_env.t,
      runs_as_text (SimplifyPort.decl.Downwards_env.typing_env denv)
        (fun te => te) (ret (denv_typing_env X denv));
  (* [DE.with_typing_env] runs as its text. A REPEAT: word for word
     the field [text_de_with_typing_env] of the group [texts]
     (SimplifyExprContractsSpec.v). *)
  (* ASSUMED. Text: env/Downwards_env.v 1166 to 1169; the original:
     simplify/env/downwards_env.ml 542.
     MAY FAIL IF: as above. Tested for the field of [texts]: as above. *)
  text_de_with_typing_env :
    forall (denv : SimplifyPort.decl.Downwards_env.t)
      (te : SimplifyPort.decl.Flambda2_types.Typing_env.t),
      runs_as_text (SimplifyPort.decl.Downwards_env.with_typing_env denv te)
        (de_text X)
        (SimplifyPort.env.Downwards_env.with_typing_env (de_text X denv) te)
}.

(* ======================================================================== *)
(* 2. Four setters of the downwards environment, as their texts             *)
(* ======================================================================== *)

Record setter_texts (X : expr_readings) : Prop := {
  (* [DE.set_inlining_state] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_env.v 659 to 661, with the update of
     the record, 624 to 656; the original:
     simplify/env/downwards_env.ml 316.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head).
     Tested: by a test outside this tree, test 61, on 27 November
     2026, on inputs built by hand: the compiler's function against
     this text, the same outcome on 16 inputs (what is returned,
     compared as data, or the exception caught on each side, compared
     as strings; the state after is not compared); a control differs
     on 4 of 4. Not a run of Simplify on a term. *)
  text_de_set_inlining_state :
    forall (denv : SimplifyPort.decl.Downwards_env.t)
      (inlining_state : SimplifyPort.decl.Inlining_state.t),
      runs_as_text
        (SimplifyPort.decl.Downwards_env.set_inlining_state denv
           inlining_state)
        (de_text X)
        (SimplifyPort.env.Downwards_env.set_inlining_state (de_text X denv)
           inlining_state);
  (* [DE.set_inlining_history_tracker] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_env.v 706 to 709, with the update of
     the record, 669 to 703; the original:
     simplify/env/downwards_env.ml 323 to 324.
     MAY FAIL IF: as above. Tested: by a test outside this tree, test
     61, on 27 November 2026, on inputs built by hand: the same
     outcome on 24 inputs (what is returned, compared as data, or the
     exception caught on each side, compared as strings; the state
     after is not compared); a control differs on 4 of 4. Not a run of
     Simplify on a term. *)
  text_de_set_inlining_history_tracker :
    forall (tracker : SimplifyPort.decl.Inlining_history.Tracker.t)
      (denv : SimplifyPort.decl.Downwards_env.t),
      runs_as_text
        (SimplifyPort.decl.Downwards_env.set_inlining_history_tracker tracker
           denv)
        (de_text X)
        (SimplifyPort.env.Downwards_env.set_inlining_history_tracker tracker
           (de_text X denv));
  (* [DE.set_inlined_debuginfo] runs as its text: the second
     environment, from which the field is taken, is read as the text's
     record too. *)
  (* ASSUMED. Text: env/Downwards_env.v 1646 to 1648, with the update
     of the record, 1610 to 1643; the original:
     simplify/env/downwards_env.ml 670 to 671.
     MAY FAIL IF: as above. Tested: by a test outside this tree, test
     61, on 27 November 2026, on inputs built by hand: the same
     outcome on 36 inputs (what is returned, compared as data, or the
     exception caught on each side, compared as strings; the state
     after is not compared); a control differs on 4 of 4. Not a run of
     Simplify on a term. *)
  text_de_set_inlined_debuginfo :
    forall denv from : SimplifyPort.decl.Downwards_env.t,
      runs_as_text
        (SimplifyPort.decl.Downwards_env.set_inlined_debuginfo denv from)
        (de_text X)
        (SimplifyPort.env.Downwards_env.set_inlined_debuginfo (de_text X denv)
           (de_text X from));
  (* [DE.set_at_unit_toplevel_state] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_env.v 610 to 612, with the update of
     the record, 575 to 607; the original:
     simplify/env/downwards_env.ml 307.
     MAY FAIL IF: as above. Tested: by a test outside this tree, test
     61, on 27 November 2026, on inputs built by hand: the same
     outcome on 8 inputs (what is returned, compared as data, or the
     exception caught on each side, compared as strings; the state
     after is not compared); a control differs on 8 of 8. Not a run of
     Simplify on a term. *)
  text_de_set_at_unit_toplevel_state :
    forall (denv : SimplifyPort.decl.Downwards_env.t)
      (at_unit_toplevel : bool),
      runs_as_text
        (SimplifyPort.decl.Downwards_env.set_at_unit_toplevel_state denv
           at_unit_toplevel)
        (de_text X)
        (SimplifyPort.env.Downwards_env.set_at_unit_toplevel_state
           (de_text X denv) at_unit_toplevel)
}.

(* ======================================================================== *)
(* 3. The definitions of no parameter                                       *)
(* ======================================================================== *)

Record param_definitions (J : join_readings) : Prop := {
  (* [TE.add_definitions_of_params] of parameters that are none:
     WHERE IT RETURNS, it returns the environment that it was given.
     It is not claimed to return. *)
  (* ASSUMED. Read: types/env/typing_env.ml 896 to 904 (a fold over
     the list of the parameters, from the environment given: of no
     parameter it is that environment). Tested: by a test outside
     this tree, test 61, on 27 November 2026, on inputs built by
     hand: on 4 environments the environment returned is physically
     the one given; a control (one parameter) is equal on 0 of 4.
     Not a run of Simplify on a term. *)
  definitions_of_no_param :
    forall (te : SimplifyPort.decl.Flambda2_types.Typing_env.t)
      (params : SimplifyPort.decl.Bound_parameters.t),
      params_of J params = [] ->
      if_returns
        (SimplifyPort.decl.Flambda2_types.Typing_env.add_definitions_of_params
           te params)
        (fun te' => te' = te)
}.
