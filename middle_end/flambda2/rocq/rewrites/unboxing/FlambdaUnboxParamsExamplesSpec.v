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


(* Three examples of Simplify unboxing the parameter of a join.

   This file is to be reviewed: the bodies, against what the test tool
   prints of the sources below; the round; and the statements.

   All three examples use [round_with_unboxing], a round of the term before
   that has [unbox_known_params]; [pair_computed] and [int64_built] also use
   the validation's round, [normalise_expr_before], which does not. The
   bodies are written by hand from what the test tool prints of the two
   terms that the validation compares: the term of the function before
   Simplify, after the validation's rounds, and the term after
   (middle_end/flambda2/tests/tools/flsemantics.ml, with
   FLSEMANTICS_PRINT_TERMS set). Names are numbered in the order in which
   they are bound.

   The README.md of middle_end/flambda2/rocq/ explains the term before. The
   proofs are in FlambdaUnboxParamsExamplesProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKindModel FlambdaModel
  FlambdaPrimitiveModel FlambdaSemanticsSpec FlambdaCompareSpec
  FlambdaNormaliseSpec FlambdaBlockLoadSpec FlambdaLoopAliasesSpec
  FlambdaShortcutSpec FlambdaSinkContsSpec FlambdaUnboxSpec
  FlambdaUnusedContsSpec FlambdaUnusedParamsSpec FlambdaValidateSpec
  FlambdaUnboxParamsSpec.
From OxCamlFlambda2Types Require Import FlambdaAliasesSpec.
Import ListNotations.
Open Scope positive_scope.

(* ======================================================================== *)
(* The round                                                                *)
(* ======================================================================== *)

(* A round of the term before, for these examples only. It runs
   [unbox_known_params] after the passes that follow aliases and before those
   that remove unused bindings and parameters. *)
Definition round_with_unboxing (e : expr) : expr :=
  let e :=
    shortcut_switches
      (thread_switches
         (inline_tail_conts
            (sink_let_conts
               (remove_unused_conts (collapse_switches (fold_constants e))))))
  in
  let e :=
    unbox_known_params
      (follow_aliases_in_loops []
         (follow_aliases [] (unbox_known_numbers (load_known_blocks e))))
  in
  drop_unused_params
    (remove_unused_defined_lets [] (remove_unused_lets (fold_constants e))).

(* ======================================================================== *)
(* What the bodies are made of                                              *)
(* ======================================================================== *)

(* An application with no trap action. *)
Definition jump (k : continuation) (args : list simple) : apply_cont :=
  Apply_cont_expr k args None.

Definition tagged (i : Z) : simple := Const (Tagged_immediate i).

Definition naked_immediate : flambda_kind :=
  Naked_number Kind_naked_immediate.

Definition naked_int64 : flambda_kind := Naked_number Kind_naked_int64.

(* The load that the front end makes of [fst] and [snd]: marked
   [Immutable], with nothing said of the tag or the size. *)
Definition field (i : Z) (block : variable) : named :=
  Prim (Unary (Block_load (Block_access_values None None Any_value)
                 Immutable i))
    [Var block].

Definition pair (first second : simple) : named :=
  Prim (Variadic (Make_block (Block_kind_values 0))) [first; second].

Definition add_tagged (a b : simple) : named :=
  Prim (Binary (Int_arith Standard_tagged_immediate Add)) [a; b].

Definition untag (s : simple) : named := Prim (Unary Untag_immediate) [s].

Definition unbox_int64 (s : simple) : named :=
  Prim (Unary (Unbox_number Boxable_naked_int64)) [s].

Definition box_int64 (s : simple) : named :=
  Prim (Unary (Box_number Boxable_naked_int64)) [s].

Definition int64_arith (op : binary_int_arith_op) (a b : simple) : named :=
  Prim (Binary (Int_arith Standard_naked_int64 op)) [a; b].

(* The return continuation of the code is 1. The continuation of the
   join is 2, and those of the two branches are 3 and 4. *)

(* ======================================================================== *)
(* A pair computed on both paths                                            *)
(* ======================================================================== *)

(* The source is

     let[@inline never] sum : bool -> int -> int =
      fun c x ->
       let p = if c then x + 1, 1 else 2, x + 2 in
       fst p + snd p

   where [fst] and [snd] are %field0_immut and %field1_immut. The parameters
   of the code are [c], 1, and [x], 2. Each branch makes a pair and jumps to
   the join, which loads the two fields. *)
Definition pair_computed_before : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let 4 Value (field 1 3)
          (Let 5 Value (field 0 3)
             (Let 6 Value (add_tagged (Var 5) (Var 4))
                (Apply_cont (jump 1 [Var 6]))))))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 7 Value (add_tagged (Var 2) (tagged 2))
             (Let 8 Value (pair (tagged 2) (Var 7))
                (Apply_cont (jump 2 [Var 8])))))
       (Let_cont_non_recursive 4
          (Handler [] (make_handler_metadata [])
             (Let 9 Value (add_tagged (Var 2) (tagged 1))
                (Let 10 Value (pair (Var 9) (tagged 1))
                   (Apply_cont (jump 2 [Var 10])))))
          (Let 11 naked_immediate (untag (Var 1))
             (Switch (Var 11) [(0%Z, jump 3 []); (1%Z, jump 4 [])])))).

(* Simplify gives the join the two fields as parameters in place of the
   pair, and no block is made. *)
Definition pair_computed_after : expr :=
  Let_cont_non_recursive 2
    (Handler [4; 5] (make_handler_metadata [Value; Value])
       (Let 6 Value (add_tagged (Var 5) (Var 4))
          (Apply_cont (jump 1 [Var 6]))))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 7 Value (add_tagged (Var 2) (tagged 2))
             (Apply_cont (jump 2 [Var 7; tagged 2]))))
       (Let_cont_non_recursive 4
          (Handler [] (make_handler_metadata [])
             (Let 9 Value (add_tagged (Var 2) (tagged 1))
                (Apply_cont (jump 2 [tagged 1; Var 9]))))
          (Let 11 naked_immediate (untag (Var 1))
             (Switch (Var 11) [(0%Z, jump 3 []); (1%Z, jump 4 [])])))).

(* After at most five rounds of [round_with_unboxing], the comparison
   accepts the body before and the body after as the same up to bound names. *)
Definition pair_computed_validated_statement : Prop :=
  expr_eqb [] [] (iterate 5 round_with_unboxing pair_computed_before)
    pair_computed_after
  = true.

(* After at most five rounds of [normalise_expr_before], which does not
   unbox parameters, the comparison rejects the two bodies. *)
Definition pair_computed_not_validated_today_statement : Prop :=
  expr_eqb [] [] (iterate 5 normalise_expr_before pair_computed_before)
    pair_computed_after
  = false.

Definition pair_computed_refines_statement : Prop :=
  expr_refines pair_computed_before pair_computed_after.

(* ======================================================================== *)
(* A pair built on both paths                                               *)
(* ======================================================================== *)

(* The source is that of [pair_computed] with [x, 1] and [2, x] for the two
   pairs. *)
Definition pair_built_before : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let 4 Value (field 1 3)
          (Let 5 Value (field 0 3)
             (Let 6 Value (add_tagged (Var 5) (Var 4))
                (Apply_cont (jump 1 [Var 6]))))))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 7 Value (pair (tagged 2) (Var 2))
             (Apply_cont (jump 2 [Var 7]))))
       (Let_cont_non_recursive 4
          (Handler [] (make_handler_metadata [])
             (Let 8 Value (pair (Var 2) (tagged 1))
                (Apply_cont (jump 2 [Var 8]))))
          (Let 9 naked_immediate (untag (Var 1))
             (Switch (Var 9) [(0%Z, jump 3 []); (1%Z, jump 4 [])])))).

(* The body after Simplify. Once the pair is unboxed, each branch is only a
   jump, and Simplify makes each arm of the [Switch] jump to the join. *)
Definition pair_built_after : expr :=
  Let_cont_non_recursive 2
    (Handler [4; 5] (make_handler_metadata [Value; Value])
       (Let 6 Value (add_tagged (Var 5) (Var 4))
          (Apply_cont (jump 1 [Var 6]))))
    (Let 9 naked_immediate (untag (Var 1))
       (Switch (Var 9)
          [(0%Z, jump 2 [Var 2; tagged 2]); (1%Z, jump 2 [tagged 1; Var 2])])).

(* [pair_built_after] with each arm going through the continuation of its
   branch. *)
Definition pair_built_unboxed : expr :=
  Let_cont_non_recursive 2
    (Handler [4; 5] (make_handler_metadata [Value; Value])
       (Let 6 Value (add_tagged (Var 5) (Var 4))
          (Apply_cont (jump 1 [Var 6]))))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Apply_cont (jump 2 [Var 2; tagged 2])))
       (Let_cont_non_recursive 4
          (Handler [] (make_handler_metadata [])
             (Apply_cont (jump 2 [tagged 1; Var 2])))
          (Let 9 naked_immediate (untag (Var 1))
             (Switch (Var 9) [(0%Z, jump 3 []); (1%Z, jump 4 [])])))).

(* After at most five rounds of [round_with_unboxing], the join takes the two
   fields, and each arm of the [Switch] still jumps through the handler of its
   branch. *)
Definition pair_built_unboxed_statement : Prop :=
  iterate 5 round_with_unboxing pair_built_before = pair_built_unboxed.

(* The round makes an arm jump past a handler that is a single jump only
   where the [Switch] is directly under its [Let_cont] ([shortcut_switches],
   FlambdaShortcutSpec.v); here a [Let] and a [Let_cont] stand between. *)
Definition pair_built_not_validated_statement : Prop :=
  expr_eqb [] [] (iterate 5 round_with_unboxing pair_built_before)
    pair_built_after
  = false.

(* ======================================================================== *)
(* A number boxed on both paths                                             *)
(* ======================================================================== *)

(* The source is

     let[@inline never] f : bool -> int64 -> int64 -> int64 =
      fun c a b ->
       let x = if c then add a b else sub a b in
       add x 1L

   where [add] and [sub] are %int64_add and %int64_sub. The parameters of the
   code are [c], 1, [a], 2, and [b], 3. Each branch boxes its result, and the
   join unboxes it. *)
Definition int64_built_before : expr :=
  Let_cont_non_recursive 2
    (Handler [4] (make_handler_metadata [Value])
       (Let 5 naked_int64 (unbox_int64 (Var 4))
          (Let 6 naked_int64 (int64_arith Add (Var 5) (Const (Naked_int64 1)))
             (Let 7 Value (box_int64 (Var 6))
                (Apply_cont (jump 1 [Var 7]))))))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 8 naked_int64 (unbox_int64 (Var 3))
             (Let 9 naked_int64 (unbox_int64 (Var 2))
                (Let 10 naked_int64 (int64_arith Sub (Var 9) (Var 8))
                   (Let 11 Value (box_int64 (Var 10))
                      (Apply_cont (jump 2 [Var 11])))))))
       (Let_cont_non_recursive 4
          (Handler [] (make_handler_metadata [])
             (Let 12 naked_int64 (unbox_int64 (Var 3))
                (Let 13 naked_int64 (unbox_int64 (Var 2))
                   (Let 14 naked_int64 (int64_arith Add (Var 13) (Var 12))
                      (Let 15 Value (box_int64 (Var 14))
                         (Apply_cont (jump 2 [Var 15])))))))
          (Let 16 naked_immediate (untag (Var 1))
             (Switch (Var 16) [(0%Z, jump 3 []); (1%Z, jump 4 [])])))).

(* Simplify gives the join the number unboxed, and neither branch
   boxes. *)
Definition int64_built_after : expr :=
  Let_cont_non_recursive 2
    (Handler [5] (make_handler_metadata [naked_int64])
       (Let 6 naked_int64 (int64_arith Add (Var 5) (Const (Naked_int64 1)))
          (Let 7 Value (box_int64 (Var 6))
             (Apply_cont (jump 1 [Var 7])))))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 8 naked_int64 (unbox_int64 (Var 3))
             (Let 9 naked_int64 (unbox_int64 (Var 2))
                (Let 10 naked_int64 (int64_arith Sub (Var 9) (Var 8))
                   (Apply_cont (jump 2 [Var 10]))))))
       (Let_cont_non_recursive 4
          (Handler [] (make_handler_metadata [])
             (Let 12 naked_int64 (unbox_int64 (Var 3))
                (Let 13 naked_int64 (unbox_int64 (Var 2))
                   (Let 14 naked_int64 (int64_arith Add (Var 13) (Var 12))
                      (Apply_cont (jump 2 [Var 14]))))))
          (Let 16 naked_immediate (untag (Var 1))
             (Switch (Var 16) [(0%Z, jump 3 []); (1%Z, jump 4 [])])))).

(* After at most five rounds of [round_with_unboxing], the comparison
   accepts the body before and the body after as the same up to bound names. *)
Definition int64_built_validated_statement : Prop :=
  expr_eqb [] [] (iterate 5 round_with_unboxing int64_built_before)
    int64_built_after
  = true.

(* After at most five rounds of [normalise_expr_before], which does not
   unbox parameters, the comparison rejects the two bodies. *)
Definition int64_built_not_validated_today_statement : Prop :=
  expr_eqb [] [] (iterate 5 normalise_expr_before int64_built_before)
    int64_built_after
  = false.

Definition int64_built_refines_statement : Prop :=
  expr_refines int64_built_before int64_built_after.
