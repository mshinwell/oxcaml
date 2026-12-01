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


(* THE COMPARISON OF TAGGED IMMEDIATES IS RIGHT: one statement of the
   whole function [simplify] of Simplify's [Binary_arith_like], at the
   comparisons of the tagged immediates
   ([Binary_int_comp_tagged_immediate.simplify]). BOTH FORMS OF A
   COMPARISON: the one that yields a boolean, and the one that behaves
   as the compare functions do. It is not [recover_comparison_primitive].

   Under the readings and seven groups of contracts
   (SimplifyReadingsSpec.v, SimplifyContractsSpec.v,
   SimplifyIntCompContractsSpec.v), AND UNDER ALL THE PREMISES OF THE
   STATEMENT: if [simplify] returns, its result reads as a decision
   that is right of the model's term of the comparison
   (SimplifyOutcomeSpec.v). For every answer of the two provers, and
   for any sets of known numbers on which [simplify] returns (of a set
   that is empty: NOT SAID, below).

   THE PREMISES. The inputs read as the model's; the 64-bit width; the
   numbers that the provers answer fit; the environment is not bottom;
   the variable of the result is fresh. AND FOUR PREMISES OF THE MODEL,
   WHICH THE READING OF THE INPUTS DOES NOT GIVE: the type of each
   argument is the type that the environment answers for it
   ([argument_type], twice), and that type and the types of the
   environment are well formed ([well_formed_input], twice). A caller
   has to show them.

   WHAT A RESULT CAN BE HERE. Invalid; the constant of a naked
   immediate; or the term stays and its variable has the type of the
   naked immediates of a list. Where both provers answer sets and
   neither set has more numbers than the bound of Simplify's text
   ([max_num_possible_results]), the list has the results of the
   comparison on the pairs. Where nothing more is known, and where a
   set has more numbers than the bound, it has 0 and 1 for a comparison
   that yields a boolean, and -1, 0 and 1 for the other form. The
   model's own function gives the last form the kind only: that the
   answer of Simplify is the answer of the model's function is NOT
   SAID.

   THE LIST COVERS THE RESULTS, AND MAY HAVE MORE. The claims about the
   sets of result numbers ([result_all_bools],
   [result_zero_one_and_minus_one] and [result_set_of_list] of
   SimplifyIntCompContractsSpec.v) say which numbers a set has, and not
   that it has no other. So the statement does NOT say that the list is
   the results exactly, nor that it is the least list: a list with
   more numbers gives a type that every value of the comparison has
   too. (Of one number the model's type of the naked immediates of a
   list is the alias type of that constant, and of no number the bottom
   type, as the compiler's: FlambdaTypeGrammar.v,
   [these_naked_immediates]. The statement does not say how many
   numbers the list has.)

   NOT COVERED: a run on which a prover answers a number that does not
   fit (the two premises [answer_fits], one for the type of each
   argument). That the numbers in the types of an environment have the
   width of the machine is an invariant that nothing here checks.
   NOT COVERED: an accumulator whose typing environment is bottom
   (the premise [is_bottom tenv = false]): the claim about
   [DA.add_variable] is not made there (SimplifyContractsSpec.v,
   [make_variable]).
   NOT COVERED: a variable of the result for which the accumulator has
   a type already (the premise [type_of_variable R dacc x = None]).

   NOT SAID: that [simplify] returns. At three places the text of
   Simplify asserts that a set of known numbers is not empty
   (Simplify_binary_primitive.v, lines 692 to 695, 725 to 726 and 738
   to 739). A run in which such an assertion fails does not return, and
   the statement says nothing of it.
   NOT SAID: the type that Simplify gives the variable of the result
   where the term becomes a constant, and where the result is Invalid.
   The reading of a result does not read that type there
   (SimplifyReadingsSpec.v, at [result_reads]).
   NOT SAID: what the caller does with the result.
   The limits of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes
   [make_constant_of_number] and [make_zero] of [makers];
   [make_naked_constant] of [result_makers], which cannot all hold of
   the compiler, with no condition on the reading (README.md, the
   section CLAIMS THAT DO NOT HOLD OF THE COMPILER).

   ON RUNS: reach not shown. By a count outside this tree (version 7 of
   the table of reach, row simplify_comp_tagged_binds), on runs of
   Simplify on the tree's test units the cited checker reports no
   failure among its selected checks on 541 of the 564 calls of the
   dispatcher on a comparison of tagged immediates that it checked (of
   765; 541 and 564 as version 21 of the table of reach gives them, with
   the bound 33000 on the checker's work in a unit). Version 21 reports
   541 of 564 checked calls with no failure among its selected checks.
   In each of two reported default-flag runs of version 25, with the
   same work bound, 537 calls have no failure among its selected checks.
   The tester's comparison attributes the difference to four calls
   failing the added row-admissibility check L1, with no failure among
   the older checks. L1 requires recovery of a comparison to answer no
   primitive; it is a limit of the checker row, not a formal premise of
   the theorem of the comparison. At those four calls the checker's copy
   of recovery returns a primitive. These counts do not assert every
   premise of the theorem. The following description is of version 21,
   not its version 25 extension. THE ROW COUNTS THE PREMISES OF THE
   LATER STATEMENT of the same function
   (SimplifyIntCompTaggedBindsSpec.v). Of the premises of this one it
   checks the readings of the environment, of the two simples and of the
   two types, [width_is_64], [answer_fits], [argument_type] and
   [well_formed_input]; it does not check what is asked of the term
   given, that the environment is not bottom, nor [type_of_variable].

   The proof is in SimplifyIntCompTaggedProofs.v. This file follows no
   file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_primitive Simple Simplify_primitive_result.
From SimplifyPortAgainstModel Require Export SimplifyIntCompContractsSpec.

(* [term] is the term that Simplify is given, [x] the variable of the
   result. The model's term is the comparison [behaviour] of what the
   two arguments read as. FOR THE 64-BIT WIDTH ONLY: the premise
   [width_is_64] (decision D17 of the model, which is open). The four
   premises after it: the numbers that the prover answers for each
   argument fit, the environment is not bottom, and the variable of the
   result is fresh. THE LAST FOUR PREMISES ARE THE MODEL'S, and the
   reading of the inputs does not give them: the type of each argument
   is the one that the environment answers for it, and it and the types
   of the environment are well formed. *)
Definition simplify_comp_tagged_correct_statement : Prop :=
  forall (R : readings) (Q : result_readings),
    sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    forall (behaviour : P.comparison_behaviour P.signed_or_unsigned)
      (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
      (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg1_m : FlambdaModel.simple)
      (ty1_m : FlambdaTypeGrammar.flambda_type)
      (arg2_m : FlambdaModel.simple)
      (ty2_m : FlambdaTypeGrammar.flambda_type),
      int_comp_inputs_read R dacc term behaviour arg1 arg1_ty arg2
        arg2_ty tenv arg1_m ty1_m arg2_m ty2_m ->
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
        (Tagged_comp.simplify behaviour dacc term dbg arg1 arg1_ty arg2
           arg2_ty x)
        (fun r : SPR.t =>
           exists a : decision,
             result_reads R term x r a
             /\ decision_correct tenv (comparison behaviour arg1_m arg2_m) a).
