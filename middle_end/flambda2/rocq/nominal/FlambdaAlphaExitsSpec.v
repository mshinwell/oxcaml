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

(* The exits of two alpha-equivalent terms, with their static environments.

   This file is to be reviewed: [statics_code_match], [world_match] and the
   statement.

   Alpha-equivalent terms have the same behaviours
   ([alpha_equivalent_sound_statement]), but a behaviour carries no static
   environment. The world of an exit carries one, and it may differ between
   two alpha-equivalent terms: [Alpha_code] renames the binders of closed
   code bound by a [Let_static], and that code is in the static environment
   of every later exit. [exits_world_match_statement] says that, from the
   same start, an exit of one term gives an exit of the other whose world
   matches ([world_match]). Code is matched by [code_eqb], which uses
   [expr_eqb] on code bodies. On expressions, [expr_eqb] accepts some pairs
   that are not alpha-equivalent ([expr_eqb_repeated_parameter_statement],
   [expr_eqb_open_code_statement]).

   The README.md of middle_end/flambda2/rocq/ explains the terms
   alpha-equivalent, behaviour and world of an exit. The proof is in
   FlambdaAlphaExitsProofs.v. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaExitWorldSpec FlambdaAlphaSpec
  FlambdaCompareSpec.
Import ListNotations.

(* The code of two static environments matches when its entries pair up in
   order, each pair with the same id and accepted by [code_eqb]. *)
Definition statics_code_match (statics statics' : static_env) : Prop :=
  Forall2
    (fun ic ic' => fst ic = fst ic' /\ code_eqb (snd ic) (snd ic') = true)
    (static_code statics) (static_code statics').

(* Two exit worlds match when they have the same continuation, values, heap
   and read record, the same statically allocated values, and code that
   [statics_code_match] pairs. *)
Definition world_match (w w' : exit_world) : Prop :=
  exit_cont w = exit_cont w'
  /\ exit_values w = exit_values w'
  /\ exit_heap w = exit_heap w'
  /\ exit_reads w = exit_reads w'
  /\ static_values (exit_statics w) = static_values (exit_statics w')
  /\ statics_code_match (exit_statics w) (exit_statics w').

(* From the same start, an exit of a term gives an exit of an
   alpha-equivalent term in a matching world. [Alpha_sym] gives the
   converse. *)
Definition exits_world_match_statement : Prop :=
  forall (e e' : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) (w : exit_world),
    alpha_equivalent e e' ->
    exits_world (State e vars conts statics hp rd) w ->
    exists w' : exit_world,
      exits_world (State e' vars conts statics hp rd) w'
      /\ world_match w w'.
