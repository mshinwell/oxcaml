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


(* [Is_int] of an argument that a prover proves to be a tagged
   immediate, or not to be one, where the primitive stays: its value is
   the boolean, and has the type of the boolean. A lemma of the model.

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. It
   is in this folder because nothing lands outside the folder until the
   model's stage 140 has landed. After that it moves to the model,
   beside simplify/FlambdaSimplifyPrimitivesSpec.v, which it continues,
   and its owner is the owner of that file.

   This file is to be reviewed: the two statements.

   What Simplify does. At [Is_int] without [variant_only] it asks
   [Provers.prove_is_int] about the type of the argument. Where the
   prover proves a boolean, the primitive stays in the term and its
   variable is given the type of that boolean as a naked immediate,
   [this_naked_immediate] of 1 or of 0
   (middle_end/flambda2/simplify/simplify_unary_primitive.ml,
   [simplify_is_int]).

   What is here. In a state that satisfies the environment strictly,
   of every value that a run of the primitive gives:
   - [is_int_proved_value_statement]: it is the constant, the naked
     immediate 1 if the prover proved [true] and 0 if it proved
     [false];
   - [is_int_proved_typed_statement]: it satisfies
     [this_naked_immediate] of that number.
   The second follows from the first: a value has that type exactly
   when it is that constant
   (FlambdaTypeMeaningSpec.this_const_satisfied_statement).

   How they stand to the statements of the model.
   - [FlambdaSimplifyPrimitivesSpec.let_is_int_proved_statement] is
     about the [Let]: the [Let] of the primitive refines the [Let] of
     the constant. Its head says how that stands to what Simplify
     does. These two are the facts about the value alone. The proof
     of that one shows the first on its way, without a name.
   - The second is the third branch of [outcome_sound]
     (simplify/FlambdaSimplifyPassProofs.v) at the outcome
     [Stays_with_type (this_naked_immediate n)]: the proof says so to
     Rocq.
   - THE TYPE IS AN ALIAS: [this_naked_immediate n] is the alias type
     of the constant (types/grammar/FlambdaTypeGrammar.v,
     [this_const]), so [get_alias_opt] of it is the constant.
   - Nothing is said of the term: not that the primitive stays.

   What is assumed is what FlambdaSimplifyPrimitivesSpec.v assumes for
   [let_is_int_proved_statement]: the states satisfy the environment
   strictly (decision D26). Nothing is asked of the form of the types.

   Not here: [Is_int] with [variant_only], which Simplify treats as a
   relation; [Get_tag]; the answer of the prover that it does not
   know.

   The proofs are in FlambdaModelIsIntProvedProofs.v, which needs no
   review. *)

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
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* [Simplify_unary_primitive.simplify_is_int], without [variant_only],
   where the prover proves a boolean: every value of the primitive is
   that boolean, as a naked immediate. *)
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

(* So every value of the primitive has the type that Simplify gives
   its variable. *)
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
