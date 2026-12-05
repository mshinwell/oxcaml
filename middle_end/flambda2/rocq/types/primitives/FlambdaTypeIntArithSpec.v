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


(* The type of the result of an arithmetic primitive on two tagged
   immediates.

   For every binary integer operation [op], the statements are of a run
   of [Int_arith Standard_tagged_immediate op] on two simples, each a
   variable, a symbol or a constant, as a defining expression
   (FlambdaEvalSpec.exec_named), on any static environment, heap, read
   record and values of the variables.
   - Where the primitive has a value, each of its two arguments has for
     its value a tagged immediate in range, and the value of the
     primitive is the tagged immediate of the result of the operation
     on the two numbers (FlambdaPrimitiveSpec.eval_int_arith).
   - So the value has the type [any_tagged_immediate], under any
     values of the variables.
   The value is then of kind [Value]
   (FlambdaTypeMeaningSpec.type_satisfied_kind_statement). The primitive
   does not read the heap, so the heap and the read record after the
   run are those before it
   (FlambdaSemanticsLawsSpec.exec_named_eval_named_statement).

   For this primitive and the type [any_tagged_immediate], the second
   statement gives the premise on the defining expression of
   FlambdaTypingEnvRefinementSpec.let_typed_refines_under_statement,
   which is of a [Let] whose variable has a type in the typing
   environment of the body.
   The proofs are in FlambdaTypeIntArithProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaPrimitiveSpec FlambdaHeapSpec FlambdaEvalSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec.
Import ListNotations.

(* Where a run of the primitive gives the value [v]: each argument has
   for its value a tagged immediate, of a number in the range of
   tagged immediates; the operation has a result on the two numbers;
   and [v] is the tagged immediate of that result. *)
Definition int_arith_tagged_value_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (op : binary_int_arith_op) (arg1 arg2 : simple) (v : value),
    exec_named statics hp rd vars
      (Prim (Binary (Int_arith Standard_tagged_immediate op)) [arg1; arg2])
    = Some (v, hp', rd') ->
    ∃ i1 i2 result : Z,
      eval_simple vars arg1 = Some (Value_const (Tagged_immediate i1))
      ∧ eval_simple vars arg2 = Some (Value_const (Tagged_immediate i2))
      ∧ in_range (int_width Standard_tagged_immediate) i1 = true
      ∧ in_range (int_width Standard_tagged_immediate) i2 = true
      ∧ eval_int_arith (int_width Standard_tagged_immediate) op i1 i2
        = Some result
      ∧ v = Value_const (Tagged_immediate result).

(* So, where a run of the primitive gives the value [v], [v] has the
   type [any_tagged_immediate], under the static environment of the
   run and any values [vars'] of the variables. *)
Definition int_arith_tagged_any_typed_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars vars' : env) (op : binary_int_arith_op) (arg1 arg2 : simple)
    (v : value),
    exec_named statics hp rd vars
      (Prim (Binary (Int_arith Standard_tagged_immediate op)) [arg1; arg2])
    = Some (v, hp', rd') ->
    type_satisfied statics vars' v any_tagged_immediate.
