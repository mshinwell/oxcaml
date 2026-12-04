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


(* The theorem here, proved in FlambdaPortIntArithExactlyKernelProofs.v, is
   about [simplify_check_possible_results] of [Tagged_arith]
   (Simplify_binary_primitive.v, lines 496 to 550), which checks the possible
   results of an integer operation on two tagged immediates. It is about the
   Rocq text of Simplify alone. README.md explains the terms contract,
   declared function and Rocq text of Simplify.

   For every relation [num_simple] between numbers and simples, if the check
   returns a result [r] on the set of the one possible result [Exactly i],
   then [r] contains the term [Simple s] for some [s] with [num_simple i s]
   ([is_simple_result s r]).

   On that set the text calls the declared [term_unboxed i], keeps the numbers
   of the set with [List.filter_map], and checks that [List.length] of them
   equals the cardinal of the set. It then makes a set of the numbers with
   [of_list] and calls [these] (lines 800 to 812), which calls
   [these_unboxed] and [get_singleton] and, if [get_singleton] answers a
   number, [to_const] and [Simple.const]. If [these] returns a simple, the
   result is made of it by [Named.create_simple] and the maker of results
   [SPR.create]; otherwise it is made of what [term_unboxed i] returned.

   The theorem assumes the contracts [length_is_its_text] and
   [filter_map_is_its_text] (contracts/List.v), the claims
   [create_simple_is_simple] and [create_of_simple_is_simple]
   (FlambdaPortIntArithOtherSideResultSpec.v), and the three unproved claims
   about declared functions below. *)

From Stdlib Require Import List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.contracts Require List.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda_kind Flambda_primitive Number_adjuncts
  Simple Simplify_primitive_result.
From SimplifyAgainstModel Require Export
  FlambdaPortIntArithOtherSideResultSpec.
Import ListNotations.

(* [Tagged_arith] is the module of the tagged immediates in the Rocq text of
   Simplify, and [Possible_result] its possible results. [P] and [Num] come
   from FlambdaPortIntArithTableSpec.v; [Num] is the declared module of the
   numbers of the tagged immediates. [Simplify.contracts.List] and
   [Simplify.decl.Simple] are written in full because other modules have
   those names. *)

(* ======================================================================== *)
(* Three claims about declared functions                                    *)
(* ======================================================================== *)

(* The three claims follow these lines of the compiler. For the sets:
   middle_end/flambda2/simplify/number_adjuncts.ml, line 199;
   middle_end/flambda2/numbers/target_ocaml_int.ml, lines 601 to 613;
   middle_end/flambda2/algorithms/container_types.ml, lines 268 to 270, 278
   to 282 and 299 to 312; and this tree's stdlib/set.ml, lines 148, 186 to
   189, 249, 385 to 388 and 433. For the term and the constant:
   number_adjuncts.ml, lines 288 to 289 and 256;
   middle_end/flambda2/terms/flambda.ml, line 1398;
   middle_end/flambda2/identifiers/reg_width_const.ml, line 17; and
   middle_end/flambda2/identifiers/int_ids.ml, lines 361 to 378 (in
   particular 366, 374 and 378) and 743. The Rocq text of these two functions
   is in Number_adjuncts.v, lines 438 to 441 and 374 to 375. *)

(* If [of_list] returns a set for the list of the one number [i], then
   [get_singleton] on that set answers [None] or [Some i] whenever it
   returns, from any state and at any fuel. *)
Definition set_of_one_number : Prop :=
  forall i : Num.t,
    if_returns (Num.Set_.of_list [i])
      (fun nums : Num.Set_.t =>
         if_returns (Num.Set_.get_singleton nums)
           (fun answer : option Num.t => answer = None \/ answer = Some i)).

(* If [term_unboxed i] returns, it returns [Simple s] for some [s] with
   [num_simple i s]. *)
Definition term_of_a_number (num_simple : Num.t -> Simple.t -> Prop)
    : Prop :=
  forall i : Num.t,
    if_returns
      (Simplify.decl.Number_adjuncts.For_tagged_immediates.term_unboxed
         i)
      (fun named : Named.t =>
         exists s : Simple.t,
           named = Simplify.decl.Flambda.Simple s /\ num_simple i s).

(* If [to_const i] returns a constant and [Simple.const] then returns [s] on
   that constant, [num_simple i s] holds (Simplify_binary_primitive.v, lines
   807 and 808). *)
Definition constant_of_a_number (num_simple : Num.t -> Simple.t -> Prop)
    : Prop :=
  forall i : Num.t,
    if_returns (bind (Num.to_const i) Simplify.decl.Simple.const)
      (fun s : Simple.t => num_simple i s).

(* ======================================================================== *)
(* The check on the set of the one element [Exactly i]                      *)
(* ======================================================================== *)

(* The caller chooses [num_simple], meant to relate a number to the simples
   of its constant. The check does not call [result_invalid] on this input. *)
Definition check_of_one_number_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  Simplify.contracts.List.length_is_its_text ->
  Simplify.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  forall (op : P.binary_int_arith_op) (dacc : DA.t)
    (original_term : Named.t) (dbg : Debuginfo.t)
    (result_var : Bound_var.t) (denv : DE.t) (kind : K.t)
    (result_invalid : unit -> M SPR.t) (i : Num.t),
    if_returns
      (Tagged_arith.simplify_check_possible_results op dacc original_term
         dbg result_var denv kind result_invalid
         [Possible_result.Exactly i])
      (fun r : SPR.t =>
         exists s : Simple.t, num_simple i s /\ is_simple_result s r).
