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


(* THE ARITHMETIC OF TAGGED IMMEDIATES IS RIGHT: one statement of the
   whole function [simplify] of Simplify's [Binary_arith_like], at the
   integer operations of the tagged immediates
   ([Binary_int_arith_tagged_immediate.simplify]).

   Under the readings and five groups of contracts
   (SimplifyReadingsSpec.v, SimplifyContractsSpec.v): if the inputs read
   as the model's, and [simplify] returns, its result reads as a
   decision that is right of the model's term of the operation
   (SimplifyOutcomeSpec.v). For every answer of the two provers, and
   for any sets of known numbers on which [simplify] returns (of a set
   that is empty: NOT SAID, below).

   NOT COVERED: a run on which a prover answers a number that does not
   fit (the two premises [answer_fits], one for the type of each
   argument). That the numbers in the types of an environment have the
   width of the machine is an invariant that nothing here checks; the
   landed statements of this folder have it as a premise too.
   NOT COVERED: an accumulator whose typing environment is bottom
   (the premise [is_bottom tenv = false]). By the model's
   [bottom_not_satisfied_statement] no state satisfies such an
   environment, and by its [bottom_refines_under_statement] nothing has
   to be kept under it. But a typing environment of the compiler that
   is bottom answers the bottom type for every name, and the claim
   about [DA.add_variable] is not made there
   (SimplifyContractsSpec.v, [make_variable]).
   NOT COVERED: a variable of the result for which the accumulator has
   a type already (the premise [type_of_variable R dacc x = None]).
   The binders of Simplify are meant to be fresh; the model's statement
   for a [Let] whose variable gets a type
   ([let_int_arith_tagged_these_statement]) has the same premise on the
   model's side.

   NOT SAID: that [simplify] returns. At three places the text of
   Simplify asserts that a set of known numbers is not empty
   (Simplify_binary_primitive.v, lines 692 to 695, 725 to 726 and 738
   to 739). A run in which such an assertion fails does not return, and
   the statement says nothing of it.
   NOT SAID: the type that Simplify gives the variable of the result
   where the term becomes a simple, and where the result is Invalid.
   The reading of a result does not read that type there
   (SimplifyReadingsSpec.v, at [result_reads]).
   NOT SAID: what the caller does with the result.
   NOT SAID: that the answer of Simplify is the answer of the model's
   own function. The two differ: where Simplify answers the negation or
   the bitwise complement of the other argument, the model's function
   answers that it cannot simplify (the comment of the model's
   deprecated/simplify/FlambdaSimplifyPassSpec.v, lines 401 to 403).
   The limits of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes
   [num_minus_one] of [numbers]; [make_constant_of_number] and
   [make_zero] of [makers], which cannot all hold of the compiler, with
   no condition on the reading (README.md, the section CLAIMS THAT DO
   NOT HOLD OF THE COMPILER).

   ON RUNS: reach not shown. By a count outside this tree (version 7 of
   the table of reach, row simplify_arith_tagged_binds), on runs of
   Simplify on the tree's test units the cited checker reports no
   failure among its selected checks on 1861 of the 1931 calls of the
   dispatcher on an arithmetic of tagged immediates that it checked (of
   1995; 1861 and 1931 as version 21 of the table of reach gives them,
   with the bound 33000 on the checker's work in a unit). THE ROW COUNTS
   THE PREMISES OF THE LATER STATEMENT of the same function
   (SimplifyIntArithTaggedBindsSpec.v). Of the premises of this one it
   checks the readings of the environment, of the two simples and of the
   two types, [width_is_64], [answer_fits], [argument_type] and
   [well_formed_input]; it does not check what is asked of the term
   given, that the environment is not bottom, nor [type_of_variable].

   The proof is in SimplifyIntArithTaggedProofs.v. This file follows no
   file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_primitive Simple Simplify_primitive_result.
From SimplifyPortAgainstModel Require Export SimplifyContractsSpec.

(* [term] is the term that Simplify is given, [x] the variable of the
   result. The model's term is the operation [op] on what the two
   arguments read as. FOR THE 64-BIT WIDTH ONLY: the premise
   [width_is_64] (decision D17 of the model, which is open). The four
   premises after it: the numbers that the prover answers for each
   argument fit, the environment is not bottom, and the variable of the
   result is fresh. *)
Definition simplify_arith_tagged_correct_statement : Prop :=
  forall R : readings,
    numbers R -> sets R -> lists -> makers R -> provers R ->
    forall (op : P.binary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg1_m : FlambdaModel.simple)
      (ty1_m : FlambdaTypeGrammar.flambda_type)
      (arg2_m : FlambdaModel.simple)
      (ty2_m : FlambdaTypeGrammar.flambda_type),
      inputs_read R dacc term arg1 arg1_ty arg2 arg2_ty tenv
        (arith op arg1_m arg2_m) arg1_m ty1_m arg2_m ty2_m ->
      width_is_64 dacc ->
      answer_fits R dacc arg1_ty ->
      answer_fits R dacc arg2_ty ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      if_returns
        (Tagged_arith.simplify op dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun r : SPR.t =>
           exists a : decision,
             result_reads R term x r a
             /\ decision_correct tenv (arith op arg1_m arg2_m) a).
