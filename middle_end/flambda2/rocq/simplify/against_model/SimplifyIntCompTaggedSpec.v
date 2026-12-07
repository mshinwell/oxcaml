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


(* The theorem here is about [Tagged_comp.simplify]: the function
   [simplify] of Simplify's functor [Binary_arith_like] at the comparisons
   of tagged immediates ([Binary_int_comp_tagged_immediate]), in both
   forms, the one that yields a boolean and the one that behaves as the
   compare functions do. The proof is in SimplifyIntCompTaggedProofs.v;
   this file follows no file of the compiler. README.md explains the terms
   reading, contract, model and Rocq text of Simplify.

   If the function returns a result, the result has a reading as a
   [decision] ([result_reads]) that [decision_correct] (SimplifyOutcomeSpec.v)
   accepts for the model's comparison of the readings of the arguments under
   [tenv], a reading of the typing environment of [dacc].

   The theorem assumes seven groups of contracts, from SimplifyContractsSpec.v
   and SimplifyIntCompContractsSpec.v. It assumes [int_comp_inputs_read]: the
   arguments and their types have readings, and [term] is the comparison
   [behaviour] of tagged immediates on two simples with the readings of the
   arguments. It assumes that the machine width is 64 bits, that the numbers
   that the prover of tagged immediates answers for each argument type fit
   ([answer_fits]), that [tenv] is not bottom, and that the reading gives the
   result variable no type in [dacc]. For each argument it assumes
   [argument_type] (FlambdaSimplifyPrimitivesSpec.v): the argument may occur in
   terms and its type is the one that [tenv] answers for it at the normal name
   mode. Last, it assumes [well_formed_input] of each argument type: that type
   and the types of [tenv] are well formed. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_primitive Simple Simplify_primitive_result.
From SimplifyAgainstModel Require Export SimplifyIntCompContractsSpec.

(* [term] is the term given to Simplify and [x] the result variable. The
   model's term is [comparison behaviour arg1_m arg2_m]. *)
Definition simplify_comp_tagged_correct_statement : Prop :=
  forall (R : readings) (Q : result_readings),
    sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    forall (behaviour : P.comparison_behaviour P.signed_or_unsigned)
      (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
      (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg1_m : FlambdaIdentifiers.simple)
      (ty1_m : FlambdaTypeGrammar.flambda_type)
      (arg2_m : FlambdaIdentifiers.simple)
      (ty2_m : FlambdaTypeGrammar.flambda_type),
      int_comp_inputs_read R dacc term behaviour arg1 arg1_ty arg2
        arg2_ty tenv arg1_m ty1_m arg2_m ty2_m ->
      (* CR-someday mshinwell: The next three premises leave out runs whose
         machine width is not 64 bits (decision D17 of the model, which is
         open), and runs in which the prover of tagged immediates answers a
         number that does not fit. *)
      width_is_64 dacc ->
      answer_fits R dacc arg1_ty ->
      answer_fits R dacc arg2_ty ->
      (* CR-someday mshinwell: The next two premises leave out runs where
         [tenv] is bottom and runs where the reading already gives the result
         variable a type in [dacc]. The claim [make_variable] about
         [DA.add_variable] (SimplifyContractsSpec.v) is made only under
         them. *)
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
