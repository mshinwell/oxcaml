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


(* The load of a field of a block on runs: two facts about the run of
   a [Block_load] that a proof about Simplify's function for a load
   marked [Mutable] takes, and one fact about the unknown type of a
   kind. Lemmas of the model.

   THIS FILE IMPORTS THE MODEL ONLY, and one file that moves to the
   model with it (FlambdaModelPrimitiveRunsSpec.v, for [never_runs]
   and [runs_typed]). It imports no file of Simplify in Rocq, and its
   statements are about the model alone; where a comment names a
   function of Simplify, it says where the fact is used. It is in
   this folder with the theorem that uses it. It moves to the model,
   beside heap/FlambdaHeapSpec.v, and its owner is the owner of that
   file.

   This file is to be reviewed: the five statements.

   What Simplify does. Of a load marked [Mutable], Simplify knows
   nothing of the value: it keeps the term and gives the variable the
   unknown type of the kind of the result. Before that it looks at the
   argument: where the argument is a constant, the result is [Invalid]
   (middle_end/flambda2/simplify/simplify_unary_primitive.ml,
   [simplify_mutable_block_load]).

   What is here.
   - [load_of_constant_no_value_statement]: a [Block_load] whose
     argument is a constant has no value, in every state of the
     machine, on every heap: whatever the access kind, the field and
     the mark of the load. A constant is no block, no symbol and no
     location, and those are the three things that a load reads
     (FlambdaPrimitiveSpec.eval_block_load;
     FlambdaHeapSpec.exec_unary_on_cell).
   - [load_of_constant_never_runs_statement]: the same, in the
     form that the model's rule for a [Let] that goes wrong takes
     ([never_runs]). It asks nothing of the environment.
   - [block_load_runs_typed_statement]: every value that a run of a
     [Block_load] gives has the unknown type of the kind of the values
     ([runs_typed]): it is of that kind. So it is for every primitive
     and its result kind (FlambdaHeapSpec.exec_prim_result_kind_statement);
     this is the case of a load, of which the result kind is that of
     the values (the access kinds of the model are of blocks of
     values).
   - [unknown_fits_statement]: the unknown type of a kind fits every
     environment (FlambdaMeetSpec.type_fits): it names nothing.
   - [block_load_witnesses_statement]: two runs, so that the first
     statement is seen to be about the argument. The load of field 0
     from the constant 5 has no value on the empty heap. The same
     load, marked [Mutable], from a variable bound to a location whose
     cell is a mutable block with the one field 7, has the value 7,
     and leaves the heap and the record as they came.

   How it stands to the statements of the model.
   - [FlambdaSimplifyPrimitivesSpec.let_invalid_statement] and
     [FlambdaModelPrimitiveRunsSpec.never_runs_let_statement] give,
     from the second statement, that the [Let] of such a load is
     equivalent to [Invalid].
   - A load with another mark from a constant has no value either:
     the first statement is of every mark. For a load that is not
     marked [Mutable] the dispatcher of Simplify calls another
     function, and the theorem of the dispatcher of the unary
     primitives, in this folder, does not cover that case (its
     reason: through the meet). Nothing of that way is said here.

   What is assumed: nothing. That a load from a constant is undefined
   is how the machine is defined: no decision of the model is about
   it.

   Not here: that Simplify makes the test, and on which inputs; any
   type of the value that says more than its kind. NO GENERAL LAW IS
   HERE of what a load marked [Mutable] reads from a location (those
   are the laws of heap/FlambdaHeapSpec.v,
   [exec_prim_load_statement]): the second run of the witness shows
   one such read, and no more.

   The proofs are in FlambdaModelBlockLoadRunsProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaPrimitiveModel FlambdaHeapSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaMeetSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* The model's term of a load: the field [field] of the block [arg],
   read with the access kind [kind] and the mark [mut]. *)
Definition block_load (kind : block_access_kind) (mut : mutability)
    (field : Z) (arg : simple) : named :=
  Prim (Unary (Block_load kind mut field)) [arg].

(* A load from a constant has no value, in every state of the machine
   and on every heap. *)
Definition load_of_constant_no_value_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (kind : block_access_kind) (mut : mutability) (field : Z) (c : const),
    exec_named statics hp rd vars (block_load kind mut field (Const c))
    = None.

(* [Simplify_unary_primitive.simplify_mutable_block_load]: where the
   argument is a constant, the load has no value. *)
Definition load_of_constant_never_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (kind : block_access_kind) (mut : mutability)
    (field : Z) (c : const),
    never_runs tenv (block_load kind mut field (Const c)).

(* Every value of a load is of the kind of the values. *)
Definition block_load_runs_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (kind : block_access_kind) (mut : mutability)
    (field : Z) (arg : simple),
    runs_typed tenv (block_load kind mut field arg) (unknown Value).

(* The unknown type of a kind fits every environment. *)
Definition unknown_fits_statement : Prop :=
  ∀ (tenv : Typing_env.t) (k : flambda_kind), type_fits tenv (unknown k).

(* Two runs. The access kind says nothing of the tag and of the size,
   and takes any value in the field. *)
Definition any_value_field : block_access_kind :=
  Block_access_values None None Any_value.

Definition one_cell_heap : heap :=
  [(1%positive, Cell_block Cell_mutable 0 [Value_const (Tagged_immediate 7)])].

Definition block_load_witnesses_statement : Prop :=
  exec_named empty_static_env empty_heap no_reads []
    (block_load any_value_field Mutable 0 (Const (Tagged_immediate 5)))
  = None
  ∧ exec_named empty_static_env one_cell_heap no_reads
      [(1%positive, Value_location 1%positive)]
      (block_load any_value_field Mutable 0 (Var 1%positive))
    = Some (Value_const (Tagged_immediate 7), one_cell_heap, no_reads).
