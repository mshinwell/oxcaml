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


(* The arithmetic of tagged immediates where the primitive stays: its
   value is one of the results. A lemma of the model.

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. It
   is in this folder because nothing lands outside the folder until the
   model's stage 140 has landed. After that it moves to the model,
   beside simplify/FlambdaSimplifyArithSpec.v, which it continues, and
   its owner is the owner of that file.

   This file is to be reviewed: the one statement.

   What Simplify does. Where both provers of the tagged immediates
   answer numbers and the operation has more than one result on the
   pairs of them, the primitive stays and its variable is given the
   type of the tagged immediates of those results
   (middle_end/flambda2/simplify/simplify_binary_primitive.ml, the
   local function [check_possible_results] of [Binary_arith_like]).

   What is here. [int_arith_tagged_these_typed_statement]: in a state
   that satisfies the environment strictly, every value that a run of
   the arithmetic gives satisfies the type of the tagged immediates of
   a list, FOR ANY LIST THAT HAS EVERY RESULT of the operation on the
   numbers that the two arguments may be ([possible_tagged_immediate]).
   The list may have a number twice, and it may have numbers that are
   no result.

   How it stands to the statements of the model.
   - [FlambdaSimplifyArithSpec.let_int_arith_tagged_these_statement] is
     about the [Let]: with the variable given that type, a body that is
     refined under the environment so extended gives a [Let] that is
     refined. This statement is the fact about the value alone. The
     proof of that one shows the same fact on its way, without a name.
   - It is the third branch of [outcome_sound]
     (simplify/FlambdaSimplifyPassProofs.v) at the outcome
     [Stays_with_type (these_tagged_immediates results)]: the proof
     says so to Rocq. The model's function [check_possible_results]
     (simplify/FlambdaSimplifyPassSpec.v) answers an outcome of that
     form only where every possible result is a number and two of them
     differ; where they are all the same number, even several times,
     it answers the constant. This statement is for every list.
   - It says nothing of the term: not that the primitive stays.

   What is assumed is what FlambdaSimplifyArithSpec.v assumes: the
   states satisfy the environment strictly (decision D26); the types
   asked about and the types of the environment are well formed
   (decision D32); the width of the tagged immediates is that of a
   64-bit target (decision D17).

   The proof is in FlambdaModelIntArithTheseTypedProofs.v, which needs
   no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaPrimitiveModel FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvExamplesSpec
  FlambdaTypingEnvRefinementSpec FlambdaProvers
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec FlambdaSimplifyArithSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* [Simplify_binary_primitive], for [Int_arith] on tagged immediates,
   where the primitive stays with the type of the results: every value
   of the primitive has the type of the tagged immediates of a list
   that has every result. *)
Definition int_arith_tagged_these_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (op : binary_int_arith_op) (arg1 arg2 : simple)
    (ty1 ty2 : flambda_type) (results : list Z),
    argument_type tenv arg1 ty1 ->
    argument_type tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    (∀ i1 i2 r : Z,
      possible_tagged_immediate tenv ty1 i1 ->
      possible_tagged_immediate tenv ty2 i2 ->
      eval_int_arith tagged_width op i1 i2 = Some r ->
      r ∈ results) ->
    let arith :=
      Prim (Binary (Int_arith Standard_tagged_immediate op)) [arg1; arg2]
    in
    ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
      (vars : env) (v : value),
      env_satisfies_strictly tenv statics vars ->
      exec_named statics hp rd vars arith = Some (v, hp', rd') ->
      type_satisfied statics vars v (these_tagged_immediates results).
