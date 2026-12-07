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


(* The theorem here, proved in SimplifyPhysEqualProofs.v, is about
   [simplify_phys_equal] (Simplify_binary_primitive.v), which simplifies a
   physical equality [op] of two arguments. README.md explains the terms
   reading, contract, model, accumulator and Rocq text of Simplify.

   If the function returns [r], [r] has a reading ([result_reads],
   SimplifyReadingsSpec.v) that is a correct decision for the model's term
   [phys_equal op arg1_m arg2_m] ([decision_correct], SimplifyOutcomeSpec.v).
   A decision records a model outcome, or a replacement primitive and the
   result variable's type. On [Proved b], equality simplifies to the constant
   for [b] and inequality to the constant for its negation. On [Unknown] the
   function keeps the term and gives the result variable the type of the two
   booleans.

   The theorem assumes the groups of contracts [makers], [accumulator] and
   [physical_equality] (SimplifyPhysEqualContractsSpec.v). It assumes
   [phys_equal_inputs_read]: [dacc] has [tenv] as a reading, the arguments
   and their types have readings, and [term] is the physical equality [op]
   of two simples with the readings [arg1_m] and [arg2_m]. It assumes
   [argument_type] of each argument (FlambdaSimplifyPrimitivesSpec.v): [tenv]
   has the argument and gives it its type at the normal name mode. It assumes
   that the argument types and the types of [tenv] are well formed
   ([well_formed_input]), that the argument types are not both the alias type
   of the poison constant of one kind, that [tenv] is not bottom, and that
   [type_of_variable] gives no type for [x] in [dacc]. *)

From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_primitive Simple Simplify_primitive_result.
From SimplifyAgainstModel Require Export
  SimplifyAccumulatorContractsSpec SimplifyPhysEqualContractsSpec.

(* [term] is the term given to Simplify, and [x] the result variable. *)
Definition simplify_phys_equal_correct_statement : Prop :=
  forall R : readings,
    makers R -> accumulator R -> physical_equality R ->
    forall (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg1_m : FlambdaIdentifiers.simple)
      (ty1_m : FlambdaTypeGrammar.flambda_type)
      (arg2_m : FlambdaIdentifiers.simple)
      (ty2_m : FlambdaTypeGrammar.flambda_type),
      phys_equal_inputs_read R dacc term op arg1 arg1_ty arg2 arg2_ty tenv
        arg1_m ty1_m arg2_m ty2_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      (* CR-someday mshinwell: This premise leaves out two arguments whose types
         are both the alias type of the poison constant of one kind. The comment
         on [two_poisons_of_one_kind] (SimplifyPhysEqualContractsSpec.v) says
         how the compiler and the model differ there. *)
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      (* CR-someday mshinwell: This premise leaves out the accumulators whose
         typing environment is bottom. *)
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      if_returns
        (Simplify.Simplify_binary_primitive.simplify_phys_equal op dacc
           term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun r : SPR.t =>
           exists a : decision,
             result_reads R term x r a
             /\ decision_correct tenv (phys_equal op arg1_m arg2_m) a).
