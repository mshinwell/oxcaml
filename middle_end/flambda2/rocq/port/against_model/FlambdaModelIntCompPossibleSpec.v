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


(* Four lemmas of the model on [Int_comp] of two tagged immediates, proved in
   FlambdaModelIntCompPossibleProofs.v. README.md explains the terms model and
   strictly satisfies.

   Simplify asks [Provers.meet_equals_tagged_immediates] about each type
   (middle_end/flambda2/simplify/simplify_binary_primitive.ml,
   [Binary_arith_like] at [Int_ops_for_binary_comp]). If either answer is
   [Invalid], the term is [Invalid]. If both are sets of at most ten numbers
   and all pairs give one result, it is that constant; else the primitive stays.

   Three lemmas are over the numbers that an argument may be: those in range
   that the prover gives, all in range if it does not know, and none if it
   answers [Invalid] ([possible_tagged_immediate], FlambdaSimplifyArithSpec.v).
   - [let_int_comp_tagged_none_statement]: with no possible pair, the [Let] of
     the comparison is equivalent to [Invalid].
   - [let_int_comp_tagged_one_statement]: if the comparison gives one number
     on every possible pair, the [Let] refines the [Let] of that constant.
   - [int_comp_tagged_these_typed_statement]: each value of the comparison has
     the type of the naked immediates of any list that holds every result.
   They use 63-bit tagged immediates (D17). They assume that [tenv] gives both
   arguments a type at the normal name mode ([argument_type]) and that the
   argument types and the types of [tenv] are well formed (D32). Their
   conclusions are about states that strictly satisfy [tenv] (D26).
   [int_comp_values_statement] bounds a comparison at any width: 0 or 1 for a
   boolean, and -1, 0 or 1 for one that behaves as the compare functions do. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvExamplesSpec
  FlambdaTypingEnvRefinementSpec FlambdaProvers
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec FlambdaSimplifyArithSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* At any width, a comparison of two integers gives 0 or 1 where it yields a
   boolean, and -1, 0 or 1 where it behaves as the compare functions do. *)
Definition int_comp_values_statement : Prop :=
  ∀ (width : Z) (behaviour : int_comparison_behaviour) (a b : Z),
    let result := eval_int_comp width behaviour a b in
    match behaviour with
    | Yielding_bool _ => result = 0 ∨ result = 1
    | Yielding_int_like_compare_functions _ =>
      result = -1 ∨ result = 0 ∨ result = 1
    end.

(* If no pair of numbers is possible for the two arguments, the [Let] of the
   comparison is equivalent to [Invalid] under [tenv]. *)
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

(* If the comparison gives [c] on every pair of numbers possible for the two
   arguments, the [Let] of the comparison refines the [Let] of the naked
   immediate [c]. *)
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

(* If [results] holds the comparison of every possible pair, each value of
   a run of the comparison, from a state that strictly satisfies [tenv], has
   the type of the naked immediates of [results]. *)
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
