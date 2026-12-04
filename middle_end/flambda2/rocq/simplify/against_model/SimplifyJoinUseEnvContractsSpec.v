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

(* THE CONTRACTS OF THE ENVIRONMENT OF A USE: the claims about the
   compiler that the theorem about [compute_use_env_with_ids] of
   Join_points.v (SimplifyJoinUseEnvSpec.v) takes, beside the groups of
   SimplifyJoinContractsSpec.v and SimplifyJoinDefineContractsSpec.v.
   TWO NEW GROUPS: [use_texts], [use_denv_texts]. They change no other
   group.

   A CONTRACT IS ASSUMED, NOT PROVED. Each field has one line of what
   it says and one line of evidence that begins ASSUMED. The lines of
   the OCaml original are under middle_end/flambda2/ of the tree of
   this commit; the lines of the Rocq text of Simplify, under its
   folder.

   THE TEXTS. As in SimplifyExprContractsSpec.v. The two fields of
   [use_texts] say what a declared function of a use returns, in the
   record that the reading [ocu_text] gives; they say nothing of the
   state. The two fields of [use_denv_texts] say that a declared
   function of a downwards environment RUNS AS ITS TEXT through the
   reading [de_text] ([runs_as_text] of that file). WHAT WAS CHECKED:
   the Rocq text of each of the four was read beside its OCaml
   original, line for line, for this file: they do the same. NOT
   CHECKED: the functions that those texts call, which are declared
   names with contracts of their own; that the readings are the
   compiler's values field for field.

   NO FIELD IS A GENERAL CLAIM THAT A FUNCTION RETURNS. A field that
   says that a declared function runs as its text says that it ends as
   the text ends: so it returns where the text returns, and no more.
   LIMITS: those of SimplifyContractsSpec.v.

   This file follows no file of the compiler: the lines that it names
   as read are named, and none is taken. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Downwards_env Flambda2_types
  One_continuation_use Replay_history.
From SimplifyPortAgainstModel Require Export SimplifyExprContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. A use, as its text                                                    *)
(* ======================================================================== *)

Record use_texts (X : expr_readings) : Prop := {
  (* [One_continuation_use.env_at_use] returns the environment of the
     text's record. *)
  (* ASSUMED. Text: env/One_continuation_use.v 81 (the projection);
     the original: simplify/env/one_continuation_use.ml 44.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field.
     Tested, outside the tree: on 495 uses (11 environments, 3 kinds
     of use, 5 lists of types) the compiler's function and the text
     answer the same; it is the environment that the use was made
     with. *)
  use_env_at_use :
    forall u : SimplifyPort.decl.One_continuation_use.t,
      if_returns (SimplifyPort.decl.One_continuation_use.env_at_use u)
        (fun denv =>
           denv = SimplifyPort.env.One_continuation_use.env (ocu_text X u));
  (* [One_continuation_use.arg_types] returns the types of the text's
     record. *)
  (* ASSUMED. Text: env/One_continuation_use.v 42 (the field of the
     record; 76 to 78 say that the text has no function for it); the
     original: simplify/env/one_continuation_use.ml 42.
     MAY FAIL IF: as above.
     Tested, outside the tree: on the same 495 uses the two answer the
     same; it is the list of types that the use was made with. *)
  use_arg_types :
    forall u : SimplifyPort.decl.One_continuation_use.t,
      if_returns (SimplifyPort.decl.One_continuation_use.arg_types u)
        (fun tys =>
           tys
           = SimplifyPort.env.One_continuation_use.arg_types (ocu_text X u))
}.

(* ======================================================================== *)
(* 2. Two functions of the downwards environment, as their texts            *)
(* ======================================================================== *)

Record use_denv_texts (X : expr_readings) : Prop := {
  (* [DE.with_replay_history] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_env.v 1941 to 1950; the original:
     simplify/env/downwards_env.ml 773 to 782.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head).
     Tested, outside the tree: on 99 inputs (4 histories, each with
     the two flags, and none; 11 environments) the compiler's function
     and the OCaml that Rocq extracts from the text answer the same;
     in 22 of them neither returns. Not seen: a history made by a
     pass of Simplify. *)
  text_de_with_replay_history :
    forall (replay : option (SimplifyPort.decl.Replay_history.t * bool))
      (denv : SimplifyPort.decl.Downwards_env.t),
      runs_as_text
        (SimplifyPort.decl.Downwards_env.with_replay_history replay denv)
        (de_text X)
        (SimplifyPort.env.Downwards_env.with_replay_history replay
           (de_text X denv));
  (* [DE.map_typing_env] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_env.v 1172 to 1175, and 1167 to 1169
     for [with_typing_env], which it calls; the original:
     simplify/env/downwards_env.ml 544 and 542.
     MAY FAIL IF: as above.
     Tested, outside the tree: on 55 inputs (11 environments, 5
     functions) the two answer the same, and call the function the
     same number of times; in 12 of them neither returns. *)
  text_de_map_typing_env :
    forall (denv : SimplifyPort.decl.Downwards_env.t)
      (f : SimplifyPort.decl.Flambda2_types.Typing_env.t ->
           M SimplifyPort.decl.Flambda2_types.Typing_env.t),
      runs_as_text (SimplifyPort.decl.Downwards_env.map_typing_env denv f)
        (de_text X)
        (SimplifyPort.env.Downwards_env.map_typing_env (de_text X denv) f)
}.
