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


(* Lemmas of the model about the run of a [Block_load], the load of a field
   of a block, for the theorem about [simplify_mutable_block_load]
   (Simplify_unary_primitive.v). README.md explains the terms model and
   Rocq text of Simplify. Of a load marked [Mutable] from a constant,
   Simplify answers [Invalid]; of any other such load, it keeps the term and
   gives the result variable the unknown type of the result's kind
   (middle_end/flambda2/simplify/simplify_unary_primitive.ml).

   - [load_of_constant_no_value_statement]: a load from a constant has no
     value, whatever its access kind, field and mark: a load reads only a
     block, a symbol or a location (FlambdaPrimitiveSpec.eval_block_load;
     FlambdaHeapSpec.exec_unary_on_cell).
   - [load_of_constant_never_runs_statement]: the same, as [never_runs].
     From it, [FlambdaSimplifyPrimitivesSpec.let_invalid_statement] and
     [FlambdaModelPrimitiveRunsSpec.never_runs_let_statement] give that the
     [Let] of such a load is equivalent to [Invalid].
   - [block_load_runs_typed_statement]: in a state that strictly satisfies
     the typing environment, any value the load returns is of kind [Value].
   - [unknown_fits_statement]: the unknown type of a kind satisfies
     [type_fits] in every typing environment.
   - [block_load_witnesses_statement]: two runs with given inputs, which
     show that the first statement depends on the argument.

   The statements assume no contracts. The proofs are in
   FlambdaModelBlockLoadRunsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive FlambdaHeapSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaMeetSpec.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* The model's term of a load: the field [field] of the block [arg], with
   the access kind [kind] and the mark [mut]. *)
Definition block_load (kind : block_access_kind) (mut : mutability)
    (field : Z) (arg : simple) : named :=
  Prim (Unary (Block_load kind mut field)) [arg].

(* A load from a constant has no value, in every state of the machine and
   on every heap. *)
Definition load_of_constant_no_value_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (kind : block_access_kind) (mut : mutability) (field : Z) (c : const),
    exec_named statics hp rd vars (block_load kind mut field (Const c))
    = None.

(* The case of a constant argument in
   [Simplify_unary_primitive.simplify_mutable_block_load]: the load never
   runs, for every typing environment. *)
Definition load_of_constant_never_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (kind : block_access_kind) (mut : mutability)
    (field : Z) (c : const),
    never_runs tenv (block_load kind mut field (Const c)).

(* In a state that strictly satisfies [tenv], any value the load returns
   has the unknown type of kind [Value]. *)
Definition block_load_runs_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (kind : block_access_kind) (mut : mutability)
    (field : Z) (arg : simple),
    runs_typed tenv (block_load kind mut field arg) (unknown Value).

(* The unknown type of a kind satisfies [type_fits] in every typing
   environment. *)
Definition unknown_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (k : flambda_kind), type_fits tenv (unknown k).

(* The access kind of the two runs below: it fixes neither the tag nor the
   size of the block, and it accepts any field of kind [Value]. *)
Definition any_value_field : block_access_kind :=
  Block_access_values None None Any_value.

Definition one_cell_heap : heap :=
  [(1%positive, Cell_block Cell_mutable 0 [Value_const (Tagged_immediate 7)])].

(* The load of field 0 from the constant 5 has no value on the empty heap.
   From a variable bound to location 1, which holds a mutable block with
   the one field 7, it gives 7 and leaves the heap and the record unchanged. *)
Definition block_load_witnesses_statement : Prop :=
  exec_named empty_static_env empty_heap no_reads []
    (block_load any_value_field Mutable 0 (Const (Tagged_immediate 5)))
  = None
  ∧ exec_named empty_static_env one_cell_heap no_reads
      [(1%positive, Value_location 1%positive)]
      (block_load any_value_field Mutable 0 (Var 1%positive))
    = Some (Value_const (Tagged_immediate 7), one_cell_heap, no_reads).
