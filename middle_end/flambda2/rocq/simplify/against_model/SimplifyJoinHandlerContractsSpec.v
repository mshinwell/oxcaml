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

(* [handler_texts] and [maps] are groups of unproved claims about the
   compiler. For example, the no-join statement for [compute_handler_env]
   in SimplifyJoinHandlerNoJoinSpec.v assumes both groups. README.md
   explains the terms contract, reading, claim of text and Rocq text of
   Simplify.

   [handler_texts] says that two functions of the downwards environment
   run as their Rocq texts through the reading [de_text] ([runs_as_text],
   SimplifyExprContractsSpec.v): each ends as its text ends, so it returns
   where the text returns. Its field [text_de_mark_as_cold] is word for
   word the field of that name of [switches]
   (SimplifySwitchContractsSpec.v), repeated so that a theorem about a
   handler does not take the other claims of [switches], which are about a
   Switch.

   Each field cites the lines that were read: those of the OCaml source
   are under middle_end/flambda2/ (stdlib/ is at the root of the tree),
   those of the Rocq text under its folder. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_env.
From Simplify.decl Require Apply_cont_rewrite_id Downwards_env
  Flambda2_types List.
From SimplifyAgainstModel Require Export SimplifyExprContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Two functions of the downwards environment, as their texts            *)
(* ======================================================================== *)

Record handler_texts (X : expr_readings) : Prop := {
  (* [DE.with_join_analysis] runs as its text, env/Downwards_env.v 1935 to
     1938 with the update of the record at 1899 to 1932. The OCaml source
     is simplify/env/downwards_env.ml 769. *)
  text_de_with_join_analysis :
    forall
      (join_analysis :
         option
           (Simplify.decl.Flambda2_types.Join_analysis.t
              Simplify.decl.Apply_cont_rewrite_id.t))
      (denv : Simplify.decl.Downwards_env.t),
      runs_as_text
        (Simplify.decl.Downwards_env.with_join_analysis join_analysis
           denv)
        (de_text X)
        (Simplify.env.Downwards_env.with_join_analysis join_analysis
           (de_text X denv));
  (* [DE.mark_as_cold] runs as its text, env/Downwards_env.v 2234 to 2238
     with the update of the record at 2199 to 2231. The OCaml source is
     simplify/env/downwards_env.ml 880. *)
  text_de_mark_as_cold :
    forall denv : Simplify.decl.Downwards_env.t,
      runs_as_text (Simplify.decl.Downwards_env.mark_as_cold denv)
        (de_text X)
        (Simplify.env.Downwards_env.mark_as_cold (de_text X denv))
}.

(* ======================================================================== *)
(* 2. A function over each element of a list                                *)
(* ======================================================================== *)

Record maps : Prop := {
  (* Suppose that for each [a] in [l], every result [b] of [f a] satisfies
     [holds a b]. Then any result of [List.map f l] has the length of [l],
     and [holds] relates each input to its output. See stdlib/list.ml 86 to
     94. *)
  map_inv :
    forall (A B : Type) (f : A -> M B) (l : list A)
      (holds : A -> B -> Prop),
      (forall a : A, In a l -> if_returns (f a) (holds a)) ->
      if_returns (Simplify.decl.List.map f l)
        (fun l' => Forall2 holds l l')
}.
