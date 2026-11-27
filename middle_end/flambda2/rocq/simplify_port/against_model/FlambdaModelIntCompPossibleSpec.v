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


(* The comparison of tagged immediates, over the numbers that its two
   arguments may be: the three answers. A lemma of the model.

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. It
   is in this folder because nothing lands outside the folder until the
   model's stage 140 has landed. After that it moves to the model,
   beside simplify/FlambdaSimplifyPrimitivesSpec.v, which it continues,
   and its owner is the owner of that file.

   This file is to be reviewed: the four statements.

   What Simplify does. At a comparison of two tagged immediates it
   asks [Provers.meet_equals_tagged_immediates] about the type of each
   argument (middle_end/flambda2/simplify/simplify_binary_primitive.ml,
   the functor [Binary_arith_like] at [Int_ops_for_binary_comp]).
   - Where either answers that the type has no tagged immediate, the
     term is [Invalid].
   - Where both answer numbers (no more than ten each), it computes
     the comparison on every pair. If there is one result, the
     primitive is that constant. If there are several, the primitive
     stays and its variable is given the type of the naked immediates
     of those results.
   - Otherwise the primitive stays, and its variable is given the type
     of the naked immediates 0 and 1, for a comparison that yields a
     boolean, or of -1, 0 and 1, for one that behaves as the compare
     functions do ([unknown] of that functor).

   What is here. Three statements in terms of the comparison on the
   numbers that the two arguments may be ([possible_tagged_immediate]
   of FlambdaSimplifyArithSpec.v: the numbers in range that the prover
   answers, or any number in range if it does not know, or none), as
   [FlambdaSimplifyArithSpec.let_int_arith_tagged_statement] is for
   the arithmetic. None goes by cases on the answer of the prover.
   - [let_int_comp_tagged_none_statement]: if there is no pair of
     such numbers, the [Let] of the comparison is equivalent to
     [Invalid].
   - [let_int_comp_tagged_one_statement]: if the comparison is one
     number on every pair, the [Let] of the comparison refines the
     [Let] of that constant, a naked immediate. Where there is no
     pair this holds of every number.
   - [int_comp_tagged_these_typed_statement]: in a state that
     satisfies the environment strictly, every value that a run of
     the comparison gives satisfies the type of the naked immediates
     of a list, FOR ANY LIST THAT HAS THE RESULT of the comparison on
     every pair. The list may have a number twice, in any order, and
     it may have numbers that are no result.
   And one about the numbers alone.
   - [int_comp_values_statement]: what the comparison of two integers
     can be, at any width: 0 or 1 where it yields a boolean; -1, 0 or
     1 where it behaves as the compare functions do.
   With it, a list that has 0 and 1 serves every comparison that
   yields a boolean, and a list that has -1, 0 and 1 serves every one
   that behaves as the compare functions do, whatever the provers
   answer.

   The comparison is of the numbers at the width of the tagged
   immediates, [tagged_width] of FlambdaSimplifyArithSpec.v, which is
   [int_width Standard_tagged_immediate] by its definition. It has a
   result on every two integers, so "no result" is "no pair". The
   primitive has a value only on two tagged immediates in range.

   How they stand to the statements of the model.
   - [FlambdaSimplifyPrimitivesSpec.let_int_comp_tagged_statement]
     has the first two conclusions by cases on the answers of the
     model's prover: [Invalid] where either answers [Invalid], the
     constant where both answer numbers. The first two statements
     here are over the numbers that may be, and so hold also where a
     prover does not know.
   - The model's own function
     ([FlambdaSimplifyPassSpec.simplify_int_comp_tagged]) gives the
     variable of a comparison that is not decided the type of the two
     booleans where it yields a boolean, and the kind only where it
     behaves as the compare functions do. It has no answer with the
     type of several results. The third statement is for all three.
   - The three are the three branches of [outcome_sound]
     (simplify/FlambdaSimplifyPassProofs.v) at [Becomes_invalid], at
     [Becomes_simple] of the constant and at
     [Stays_with_type (these_naked_immediates results)]: the proofs
     say so to Rocq.
   - THE TYPE OF A LIST OF ONE NUMBER IS AN ALIAS:
     [these_naked_immediates] of one number is [this_naked_immediate]
     of it, the alias type of the constant; of two numbers or more,
     even of one number twice, it is no alias.
   - The third says nothing of the term: not that the primitive
     stays.

   What is assumed is what FlambdaSimplifyPrimitivesSpec.v assumes for
   [let_int_comp_tagged_statement]: the states satisfy the environment
   strictly (decision D26); the types asked about and the types of the
   environment are well formed (decision D32); the width of the tagged
   immediates is that of a 64-bit target (decision D17).

   The proofs are in FlambdaModelIntCompPossibleProofs.v, which needs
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

(* What a comparison of two integers can be, at the width of any kind
   of integer and for every two integers: 0 or 1 where it yields a
   boolean; -1, 0 or 1 where it behaves as the compare functions do. *)
Definition int_comp_values_statement : Prop :=
  ∀ (width : Z) (behaviour : int_comparison_behaviour) (a b : Z),
    let result := eval_int_comp width behaviour a b in
    match behaviour with
    | Yielding_bool _ => result = 0 ∨ result = 1
    | Yielding_int_like_compare_functions _ =>
      result = -1 ∨ result = 0 ∨ result = 1
    end.

(* [Simplify_binary_primitive], for [Int_comp] on tagged immediates:
   if there is no pair of numbers that the two arguments may be, the
   term is [Invalid]. *)
Definition let_int_comp_tagged_none_statement : Prop :=
  ∀ (tenv : Typing_env.t) (behaviour : int_comparison_behaviour)
    (arg1 arg2 : simple) (ty1 ty2 : flambda_type),
    argument_type tenv arg1 ty1 ->
    argument_type tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    (∀ i1 i2 : Z,
      possible_tagged_immediate tenv ty1 i1 ->
      possible_tagged_immediate tenv ty2 i2 ->
      False) ->
    let comparison :=
      Prim (Binary (Int_comp Standard_tagged_immediate behaviour))
        [arg1; arg2]
    in
    ∀ (x : variable) (declared : flambda_kind) (body : expr),
      expr_equivalent_under tenv (Let x declared comparison body) Invalid.

(* If the comparison is one number on every pair of numbers that the
   two arguments may be, the primitive is that constant. *)
Definition let_int_comp_tagged_one_statement : Prop :=
  ∀ (tenv : Typing_env.t) (behaviour : int_comparison_behaviour)
    (arg1 arg2 : simple) (ty1 ty2 : flambda_type) (c : Z),
    argument_type tenv arg1 ty1 ->
    argument_type tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    (∀ i1 i2 : Z,
      possible_tagged_immediate tenv ty1 i1 ->
      possible_tagged_immediate tenv ty2 i2 ->
      eval_int_comp tagged_width behaviour i1 i2 = c) ->
    let comparison :=
      Prim (Binary (Int_comp Standard_tagged_immediate behaviour))
        [arg1; arg2]
    in
    ∀ (x : variable) (declared : flambda_kind) (body : expr),
      expr_refines_under tenv (Let x declared comparison body)
        (Let x declared (Simple (Const (Naked_immediate c))) body).

(* Where the primitive stays with the type of the results: every value
   of the primitive has the type of the naked immediates of a list
   that has every result. *)
Definition int_comp_tagged_these_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (behaviour : int_comparison_behaviour)
    (arg1 arg2 : simple) (ty1 ty2 : flambda_type) (results : list Z),
    argument_type tenv arg1 ty1 ->
    argument_type tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    (∀ i1 i2 : Z,
      possible_tagged_immediate tenv ty1 i1 ->
      possible_tagged_immediate tenv ty2 i2 ->
      eval_int_comp tagged_width behaviour i1 i2 ∈ results) ->
    let comparison :=
      Prim (Binary (Int_comp Standard_tagged_immediate behaviour))
        [arg1; arg2]
    in
    ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
      (vars : env) (v : value),
      env_satisfies_strictly tenv statics vars ->
      exec_named statics hp rd vars comparison = Some (v, hp', rd') ->
      type_satisfied statics vars v (these_naked_immediates results).
