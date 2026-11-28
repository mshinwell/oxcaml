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

(* THE CONTRACTS OF THE ENVIRONMENT OF A HANDLER: the claims about the
   compiler that the theorems about [compute_handler_env] of
   Join_points.v take (the first: SimplifyJoinHandlerNoJoinSpec.v),
   beside the groups that the theorems before them take. TWO NEW
   GROUPS: [handler_texts], [maps]. They change no other group.
   ONE FIELD IS A REPEAT: [text_de_mark_as_cold] of [handler_texts] is,
   word for word, the field of that name of the group [switches]
   (SimplifySwitchContractsSpec.v). It is stated again here so that a
   theorem about a handler does not take the twenty other claims of
   that group, which are about a Switch. It is one claim, tested once.

   A CONTRACT IS ASSUMED, NOT PROVED. Each field has one line of what
   it says and one line of evidence that begins ASSUMED. The lines of
   the OCaml original are under middle_end/flambda2/ of the tree of
   this commit (stdlib/ is at its root); the lines of the Rocq text of
   Simplify, under its folder.

   THE TEXTS. As in SimplifyExprContractsSpec.v: a declared function of
   an environment RUNS AS ITS TEXT through the reading [de_text]
   ([runs_as_text] of that file); what the function does is then proved
   from the text. WHAT WAS CHECKED: the Rocq text of each function of
   [handler_texts] was read beside its OCaml original, line for line,
   for this file: they do the same. NOT CHECKED: that the reading
   [de_text] is the compiler's value field for field.

   NO FIELD IS A GENERAL CLAIM THAT A FUNCTION RETURNS. A field that
   says that a declared function runs as its text says that it ends as
   the text ends: so it returns where the text returns, and no more.
   LIMITS: those of SimplifyContractsSpec.v.

   This file follows no file of the compiler: the lines that it names
   as read are named, and none is taken. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Apply_cont_rewrite_id Downwards_env
  Flambda2_types List.
From SimplifyPortAgainstModel Require Export SimplifyExprContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Two functions of the downwards environment, as their texts            *)
(* ======================================================================== *)

Record handler_texts (X : expr_readings) : Prop := {
  (* [DE.with_join_analysis] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_env.v 1935 to 1938, with the update
     of the record, 1899 to 1932; the original:
     simplify/env/downwards_env.ml 769.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head).
     Tested: by a test outside this tree, test 61, on 27 November
     2026, on inputs built by hand: the compiler's function against
     this text, the same outcome on 4 inputs (what is returned,
     compared as data, or the exception caught on each side, compared
     as strings; the state after is not compared), WITH NO ANALYSIS
     ONLY (the test made no value of an analysis). THE TEST HAS NO
     CONTROL FOR THIS FIELD. Not a run of Simplify on a term. *)
  text_de_with_join_analysis :
    forall
      (join_analysis :
         option
           (SimplifyPort.decl.Flambda2_types.Join_analysis.t
              SimplifyPort.decl.Apply_cont_rewrite_id.t))
      (denv : SimplifyPort.decl.Downwards_env.t),
      runs_as_text
        (SimplifyPort.decl.Downwards_env.with_join_analysis join_analysis
           denv)
        (de_text X)
        (SimplifyPort.env.Downwards_env.with_join_analysis join_analysis
           (de_text X denv));
  (* [DE.mark_as_cold] runs as its text. A REPEAT: word for word the
     field [text_de_mark_as_cold] of the group [switches]
     (SimplifySwitchContractsSpec.v). *)
  (* ASSUMED. Text: env/Downwards_env.v 2234 to 2238, with the update
     of the record, 2199 to 2231; the original:
     simplify/env/downwards_env.ml 880.
     MAY FAIL IF: as above. Tested, outside the tree, for the field of
     [switches]: 11 inputs, none against it. *)
  text_de_mark_as_cold :
    forall denv : SimplifyPort.decl.Downwards_env.t,
      runs_as_text (SimplifyPort.decl.Downwards_env.mark_as_cold denv)
        (de_text X)
        (SimplifyPort.env.Downwards_env.mark_as_cold (de_text X denv))
}.

(* ======================================================================== *)
(* 2. A function over each element of a list                                *)
(* ======================================================================== *)

Record maps : Prop := {
  (* [List.map]: what holds of what each call returns, for the element
     at one place, holds of the element returned at that place. So the
     list returned has the length of the list given. *)
  (* ASSUMED. Read: stdlib/list.ml 86 to 94. Tested: by a test
     outside this tree, test 61, on 27 November 2026, on inputs built
     by hand: it holds on 6 lists; a control differs on 4 of 4. Not a
     run of Simplify on a term. *)
  map_inv :
    forall (A B : Type) (f : A -> M B) (l : list A)
      (holds : A -> B -> Prop),
      (forall a : A, In a l -> if_returns (f a) (holds a)) ->
      if_returns (SimplifyPort.decl.List.map f l)
        (fun l' => Forall2 holds l l')
}.
