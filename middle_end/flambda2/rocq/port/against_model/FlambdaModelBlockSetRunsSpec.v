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


(* Lemmas of the model about the store to a field of a block: the value
   that a run of a [Block_set] gives, and the type that every such value
   has. The file imports the model and FlambdaModelPrimitiveRunsSpec.v,
   for [runs_typed], and no file of the Rocq text of Simplify; it is in
   this folder with the theorem that uses it. README.md explains the terms
   model and Rocq text of Simplify. Nothing is assumed.

   Of a store, Simplify keeps the term and gives the variable the type of
   the one tagged immediate 0, which is how the compiler writes the unit
   value (middle_end/flambda2/simplify/simplify_binary_primitive.ml,
   [simplify_block_set]; simplify/simplify_primitive_result.ml,
   [create_unit]).

   - [block_set_value_statement]: every value that a run of a [Block_set]
     gives is the unit constant [FlambdaHeapSpec.unit_value]. The heap law
     [FlambdaHeapLawsSpec.exec_prim_adds_statement] also gives the value
     of a write.
   - [block_set_runs_typed_statement]: from a state that strictly
     satisfies the typing environment, every value of a store satisfies
     [this_tagged_immediate 0].
   - [block_set_witness_statement]: one run of a store, with the heap
     after, so that the first statement is seen to be about a store that
     runs.

   The proofs are in FlambdaModelBlockSetRunsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive FlambdaHeapSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* The model's term of a store: [new] is stored to the field [field]
   of [block], with the access kind [kind] and the mark [init], which
   says whether the store initializes the field or assigns it. *)
Definition block_set (kind : block_access_kind) (init : init_or_assign)
    (field : Z) (block new : simple) : named :=
  Prim (Heap (Block_set kind init field)) [block; new].

(* Every value that a run of a store gives is the unit constant, in any
   state, on any heap and for any list of arguments; a store with other
   than two arguments has no value. *)
Definition block_set_value_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (kind : block_access_kind) (init : init_or_assign)
    (field : Z) (args : list simple) (v : value),
    exec_named statics hp rd vars
      (Prim (Heap (Block_set kind init field)) args)
    = Some (v, hp', rd') ->
    v = unit_value.

(* If the starting state strictly satisfies the typing environment, every
   value of a store satisfies the type of the tagged immediate 0. The
   theorem about
   [Simplify_binary_primitive.simplify_block_set] uses this. *)
Definition block_set_runs_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (kind : block_access_kind) (init : init_or_assign)
    (field : Z) (block new : simple),
    runs_typed tenv (block_set kind init field block new)
      (this_tagged_immediate 0).

(* A cell of the witness: a mutable block of tag 0 at location 1, whose
   one field is [field]. A store has a value only on a mutable block (the
   comment before [FlambdaHeapSpec.exec_heap_primitive]). *)
Definition cell_with_field (field : Z) : location * cell :=
  (1%positive,
   Cell_block Cell_mutable 0 [Value_const (Tagged_immediate field)]).

(* Variable 1 names location 1. Storing 9 in field 0 returns unit and puts
   the updated cell before the old one in the heap. The access kind fixes
   neither tag nor size and accepts any new value of kind [Value]. *)
Definition block_set_witness_statement : Prop :=
  exec_named empty_static_env [cell_with_field 7] no_reads
    [(1%positive, Value_location 1%positive)]
    (block_set (Block_access_values None None Any_value) Assignment 0
       (Var 1%positive) (Const (Tagged_immediate 9)))
  = Some (unit_value, [cell_with_field 9; cell_with_field 7], no_reads).
