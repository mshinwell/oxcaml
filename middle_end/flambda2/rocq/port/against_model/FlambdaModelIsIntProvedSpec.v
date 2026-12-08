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


(* Two lemmas of the model about [Is_int] without [variant_only], where
   [Provers.prove_is_int] proves a boolean. They name the model only, and no
   file of the Rocq text of Simplify. README.md explains the terms model,
   Rocq text of Simplify and strictly satisfies. The proofs are in
   FlambdaModelIsIntProvedProofs.v.

   There Simplify keeps the primitive and gives its variable the type
   [this_naked_immediate] of 1 or 0
   (middle_end/flambda2/simplify/simplify_unary_primitive.ml,
   [simplify_is_int]). The lemmas assume that [ty] is the type of the
   argument ([argument_type], FlambdaSimplifyPrimitivesSpec.v) and that the
   state strictly satisfies the typing environment (decision D26). Then
   every value of the primitive is that naked immediate
   ([is_int_proved_value_statement]) and has that type
   ([is_int_proved_typed_statement], which follows from the first by
   [this_const_satisfied_statement]). [let_is_int_proved_statement] is the
   matching statement about the [Let]. *)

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
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* Where the prover proves [b], every value of the primitive is [b] as a
   naked immediate: 1 for [true] and 0 for [false]. *)
Definition is_int_proved_value_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type) (b : bool),
    argument_type tenv arg ty ->
    Provers.prove_is_int tenv ty = Some (Proof_of_property.Proved b) ->
    let is_int := Prim (Unary (Is_int false)) [arg] in
    ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
      (vars : env) (v : value),
      env_satisfies_strictly tenv statics vars ->
      exec_named statics hp rd vars is_int = Some (v, hp', rd') ->
      v = Value_const (Naked_immediate (if b then 1 else 0)).

(* Every value of the primitive then has the type that Simplify gives its
   variable. *)
Definition is_int_proved_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type) (b : bool),
    argument_type tenv arg ty ->
    Provers.prove_is_int tenv ty = Some (Proof_of_property.Proved b) ->
    let is_int := Prim (Unary (Is_int false)) [arg] in
    ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
      (vars : env) (v : value),
      env_satisfies_strictly tenv statics vars ->
      exec_named statics hp rd vars is_int = Some (v, hp', rd') ->
      type_satisfied statics vars v
        (this_naked_immediate (if b then 1 else 0)).
