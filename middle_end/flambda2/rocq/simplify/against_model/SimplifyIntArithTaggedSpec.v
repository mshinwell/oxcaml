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


(* The theorem here, proved in SimplifyIntArithTaggedProofs.v, is about
   [Tagged_arith.simplify], the function [simplify] of
   [Binary_int_arith_tagged_immediate] (Simplify_binary_primitive.v), which
   simplifies the integer arithmetic of two tagged immediates. README.md
   explains the terms reading, contract, model, Rocq text of Simplify and
   [if_returns].

   If the function returns a result [r], then some decision [a] is a reading
   of [r] ([result_reads], SimplifyReadingsSpec.v), and [decision_correct]
   holds of [a] for the model's term [arith op arg1_m arg2_m]. A decision
   (SimplifyOutcomeSpec.v) is one of the model's outcomes, or a new term
   together with a type for its variable.

   The theorem assumes five groups of contracts: [numbers], [sets],
   [lists], [makers] and [provers] (SimplifyContractsSpec.v). It assumes
   [inputs_read]: [tenv] is a reading of [dacc], the arguments and their
   types have readings, and [term] has the reading
   [arith op arg1_m arg2_m]. It assumes that the environment of [dacc]
   gives the machine width 64 bits if the calls that fetch it return, and
   that each number that the prover of tagged immediates answers for an
   argument type satisfies [fits] ([answer_fits]). It assumes that [tenv]
   is not bottom and that the accumulator has no type for the result
   variable. Of each argument it assumes [argument_type]
   (FlambdaSimplifyPrimitivesSpec.v): the argument may occur in terms and
   its type is the one that [tenv] gives it at the normal name mode. Last,
   it assumes [well_formed_input]: the types of [tenv] and the argument
   types are well formed. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_primitive Simple Simplify_primitive_result.
From SimplifyAgainstModel Require Export SimplifyContractsSpec.

(* [term] is the term given to Simplify and [x] the result variable. *)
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
      (* CR-someday mshinwell: the next three premises leave out runs whose
         machine width is not 64 bits, and runs in which the prover of tagged
         immediates answers a number that does not fit. *)
      width_is_64 dacc ->
      answer_fits R dacc arg1_ty ->
      answer_fits R dacc arg2_ty ->
      (* CR-someday mshinwell: the next two premises leave out a reading
         [tenv] that is bottom and a result variable for which the
         accumulator already has a type. The contract [make_variable]
         (SimplifyContractsSpec.v) is not made for either. *)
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
