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


(* The store to a field of a block on runs: the value of a
   [Block_set], and the type that every such value has. Lemmas of the
   model.

   THIS FILE IMPORTS THE MODEL ONLY, and one file that moves to the
   model with it (FlambdaModelPrimitiveRunsSpec.v, for [runs_typed]).
   It imports no file of Simplify in Rocq, and its statements are
   about the model alone; where a comment names a function of
   Simplify, it says where the fact is used. It is in this folder
   with the theorem that uses it. It moves to the model, beside
   heap/FlambdaHeapSpec.v, and its owner is the owner of that file.

   This file is to be reviewed: the three statements.

   What Simplify does. Of a store, Simplify keeps the term and gives
   the variable the type of the one tagged immediate 0, which is how
   the compiler writes the unit value
   (middle_end/flambda2/simplify/simplify_binary_primitive.ml,
   [simplify_block_set]; simplify/simplify_primitive_result.ml,
   [create_unit]).

   What is here.
   - [block_set_value_statement]: every value that a run of a
     [Block_set] gives is the unit constant
     (FlambdaHeapSpec.unit_value, the tagged immediate 0): in every
     state of the machine, on every heap, whatever the access kind,
     the field, the mark of the store and the arguments.
   - [block_set_runs_typed_statement]: so every such value has the
     type of that one constant ([runs_typed] of
     [this_tagged_immediate 0]).
   - [block_set_witness_statement]: one run, so that the first
     statement is seen to be about a store that runs. On a heap that
     binds a location to a mutable block with the one field 7, the
     store of 9 to field 0 of that location has the value unit, and
     the heap after has, in front, the location bound to the block
     with the field 9.

   How it stands to the statements of the model.
   - [FlambdaHeapSpec.exec_prim_adds_statement] says of every
     primitive of the heap what it adds to the heap, and that the
     value of a write is unit. The first statement here is that fact
     for [Block_set], said of [exec_named].
   - THE FIRST TWO STATEMENTS SAY NOTHING OF THE HEAP AFTER A STORE,
     NOR THAT A STORE RUNS: no general law of either is here. The
     witness shows one store that runs, with its heap after, and no
     more. A store has no value on anything but a location whose
     cell is a block made [Mutable] (the comment before
     [FlambdaHeapSpec.exec_heap_primitive], which says what the
     compiler's stores are).

   What is assumed: nothing.

   Not here: that Simplify keeps the store; that the type that the
   compiler makes reads as [this_tagged_immediate 0].

   The proofs are in FlambdaModelBlockSetRunsProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaPrimitiveModel FlambdaHeapSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Import FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* The model's term of a store: [new] is stored to the field [field]
   of the block [block], with the access kind [kind] and the mark
   [init]. *)
Definition block_set (kind : block_access_kind) (init : init_or_assign)
    (field : Z) (block new : simple) : named :=
  Prim (Heap (Block_set kind init field)) [block; new].

(* Every value of a store is the unit constant. It is said of any
   arguments: a store of other than two has no value. *)
Definition block_set_value_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (kind : block_access_kind) (init : init_or_assign)
    (field : Z) (args : list simple) (v : value),
    exec_named statics hp rd vars
      (Prim (Heap (Block_set kind init field)) args)
    = Some (v, hp', rd') ->
    v = unit_value.

(* [Simplify_binary_primitive.simplify_block_set]: every value of a
   store has the type of the tagged immediate 0. *)
Definition block_set_runs_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (kind : block_access_kind) (init : init_or_assign)
    (field : Z) (block new : simple),
    runs_typed tenv (block_set kind init field block new)
      (this_tagged_immediate 0).

(* One run. The access kind says nothing of the tag and of the size,
   and takes any value in the field. *)
Definition cell_with_field (field : Z) : location * cell :=
  (1%positive,
   Cell_block Cell_mutable 0 [Value_const (Tagged_immediate field)]).

Definition block_set_witness_statement : Prop :=
  exec_named empty_static_env [cell_with_field 7] no_reads
    [(1%positive, Value_location 1%positive)]
    (block_set (Block_access_values None None Any_value) Assignment 0
       (Var 1%positive) (Const (Tagged_immediate 9)))
  = Some (unit_value, [cell_with_field 9; cell_with_field 7], no_reads).
