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

(* The validation computed on two pairs of units that share a read.
   The sharing of reads (FlambdaSharedReadsSpec.share_static_reads) makes
   it accept the first pair; it refuses the second.

   This file is to be reviewed: the two units and the two statements.

   Each unit binds [x] and [y] to [Opaque_identity] of 1 and of 2, which
   nothing folds, then one group of static bindings: the code [reader], a
   closure of it at the symbol [closure] whose value slot holds [x], and a
   block at the symbol [block]. The unit exits with what a call of [reader]
   returns. In the term before, the code returns the value slot and the
   first field of the block, read through the two symbols; in the term
   after, it returns the value slot twice, as Simplify does where the two
   places hold one variable.

   - Where the field holds [x], the validation accepts the pair
     ([shared_reads_validated_statement]); no other rewrite of the
     validation removes either read of the term before.
   - Where the field holds [y], the term after is another program, and
     the validation refuses the pair ([wrong_sharing_refused_statement]).

   The README.md of middle_end/flambda2/rocq/ explains the validation and
   the terms before and after. Nothing here is used by the validation.
   The proofs are in FlambdaSharedReadsPairsProofs.v, which needs no
   review: each is a computation. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaWellFormedSpec FlambdaUnusedStaticsSpec
  FlambdaLiftSpec FlambdaValidateSpec.
Import ListNotations.

Section Pairs.

Let x : variable := 1%positive.
Let y : variable := 2%positive.
Let arg : variable := 3%positive.
Let my_closure : variable := 4%positive.
Let first_read : variable := 5%positive.
Let second_read : variable := 6%positive.
Let ret : continuation := 1%positive.
Let exn : continuation := 2%positive.
Let done : continuation := 3%positive.
Let failed : continuation := 4%positive.
Let reader : code_id := 1%positive.
Let closure : symbol := 1%positive.
Let block : symbol := 2%positive.
Let slot : value_slot := 1%positive.

(* The load of the first field of the block, from its symbol. *)
Definition pair_field_read : named :=
  Prim
    (Unary (Block_load (Block_access_values None None Any_value) Immutable 0))
    [Symbol block].

(* The code [reader]: it projects the value slot of the closure, through
   its symbol, binds [second_read] to [second], and returns the two
   results. *)
Definition pair_code (second : named) : code :=
  Code [arg] my_closure ret exn
    (make_code_metadata [Singleton Value] [Singleton Value; Singleton Value])
    (Let first_read Value (Project_value_slot slot (Symbol closure))
       (Let second_read Value second
          (Apply_cont
             (Apply_cont_expr ret [Var first_read; Var second_read] None)))).

(* The unit calls [reader] and exits with its results. The closure's slot
   holds [x], the block's first field holds [in_field], and [reader] uses
   [second] for its second result. *)
Definition pair_unit (second : named) (in_field : simple) : expr :=
  Let x Value
    (Prim (Unary (Opaque_identity Value)) [Const (Tagged_immediate 1)])
    (Let y Value
       (Prim (Unary (Opaque_identity Value)) [Const (Tagged_immediate 2)])
       (Let_static
          [Bind_code reader (pair_code second);
           Bind_symbol closure
             (Static_const_set_of_closures reader [(slot, Var x)]);
           Bind_symbol block
             (Static_const_block 0 [in_field; Symbol closure])]
          (Apply
             (Apply_expr (Some (Symbol closure)) (Direct reader)
                [Const (Tagged_immediate 0)] done failed []
                [Singleton Value] [Singleton Value; Singleton Value])))).

(* The second read of the term after: the variable of the first read. *)
Definition pair_shared : named := Simple (Var first_read).

(* The validation of a pair: at most ten rounds, no static binding or value
   slot to remove, a lifting that lifts nothing, and calls of [reader] not
   inlined, as the test of middle_end/flambda2/tests/semantics/ gives them. *)
Definition validate_pair (before after : expr) : validation :=
  validate_unit 10 (Dropped [] []) [] []
    [Lifting (Unit_interface done failed) [] [] [] [] [] [] [] [] false
       false]
    [reader]
    before after.

(* Where the value slot and the field both hold [x], the validation
   accepts the pair by the comparison of the lifted terms, and each unit,
   run on its own, exits with 1 and 1 within 7 steps. *)
Definition shared_reads_validated_statement : Prop :=
  validate_pair (pair_unit pair_field_read (Var x))
    (pair_unit pair_shared (Var x))
  = Same_once_lifted
  ∧ run 7
      (State (pair_unit pair_field_read (Var x)) [] [] empty_static_env
         empty_heap no_reads)
    = Exit done
        [Value_const (Tagged_immediate 1); Value_const (Tagged_immediate 1)]
        empty_heap no_reads
  ∧ run 7
      (State (pair_unit pair_shared (Var x)) [] [] empty_static_env
         empty_heap no_reads)
    = Exit done
        [Value_const (Tagged_immediate 1); Value_const (Tagged_immediate 1)]
        empty_heap no_reads.

(* Where the field holds [y], the validation refuses the pair: the unit
   before exits with 1 and 2, and the term after with 1 and 1. *)
Definition wrong_sharing_refused_statement : Prop :=
  validate_pair (pair_unit pair_field_read (Var y))
    (pair_unit pair_shared (Var y))
  = Not_validated
  ∧ run 7
      (State (pair_unit pair_field_read (Var y)) [] [] empty_static_env
         empty_heap no_reads)
    = Exit done
        [Value_const (Tagged_immediate 1); Value_const (Tagged_immediate 2)]
        empty_heap no_reads
  ∧ run 7
      (State (pair_unit pair_shared (Var y)) [] [] empty_static_env
         empty_heap no_reads)
    = Exit done
        [Value_const (Tagged_immediate 1); Value_const (Tagged_immediate 1)]
        empty_heap no_reads.

End Pairs.
