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


(* Examples of the unboxing of parameters of joins and loops.

   This file is to be reviewed: the bodies, against the sources below;
   the round; and the statements.

   The comment above each body before gives its OCaml source, or the term
   that it models. The first seven bodies are written by hand from the
   terms that the compiler prints ([-drawfexpr-to] and [-dfexpr-to]), with
   numbered names and without the binding of the depth variable of the
   code, which the model does not have. Their units are in
   middle_end/flambda2/tests/semantics/ocaml/ ([option_heap.ml] and the
   others).

   Each example but [constant_below_code], which the rounds leave as it
   is, states that at most five rounds take the body before to the body
   after, up to bound names: rounds of [round_with_variants] for the first
   seven, and of [normalise_expr_params] on bodies or
   [normalise_params_round] on whole terms for the others. It also states
   that the body after refines the body before, under all environments.
   The first seven state that at most five rounds of
   [normalise_expr_before], which does not unbox parameters, do not take
   the body before to the body after. The README.md of
   middle_end/flambda2/rocq/ explains the terms refinement, round and the
   term before.

   The proofs are in FlambdaUnboxVariantsExamplesProofs.v, which needs
   no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKindModel FlambdaModel
  FlambdaPrimitiveModel FlambdaSemanticsSpec FlambdaCompareSpec
  FlambdaNormaliseSpec FlambdaBlockLoadSpec FlambdaLoopAliasesSpec
  FlambdaShortcutSpec FlambdaSinkContsSpec FlambdaUnboxSpec
  FlambdaUnusedContsSpec FlambdaUnusedParamsSpec FlambdaValidateSpec
  FlambdaUnboxParamsSpec FlambdaUnboxParamsExamplesSpec
  FlambdaUnboxVariantsSpec FlambdaUnboxInScopeSpec.
From OxCamlFlambda2Types Require Import FlambdaAliasesSpec.
Import ListNotations.
Open Scope positive_scope.

(* ======================================================================== *)
(* The round                                                                *)
(* ======================================================================== *)

(* The round of FlambdaUnboxParamsExamplesSpec.v, [round_with_unboxing],
   with [unbox_variant_params] in the place of [unbox_known_params]. The
   statements of the examples use it; the validation does not. *)
Definition round_with_variants (e : expr) : expr :=
  let e :=
    shortcut_switches
      (thread_switches
         (inline_tail_conts
            (sink_let_conts
               (remove_unused_conts (collapse_switches (fold_constants e))))))
  in
  let e :=
    unbox_variant_params
      (follow_aliases_in_loops []
         (follow_aliases [] (unbox_known_numbers (load_known_blocks e))))
  in
  drop_unused_params
    (remove_unused_defined_lets [] (remove_unused_lets (fold_constants e))).

(* ======================================================================== *)
(* What the bodies are made of                                              *)
(* ======================================================================== *)

(* The test of whether a value is an immediate. *)
Definition is_int (s : simple) : named := Prim (Unary (Is_int true)) [s].

Definition tag_immediate (s : simple) : named :=
  Prim (Unary Tag_immediate) [s].

Definition block_of_one (contents : simple) : named :=
  Prim (Variadic (Make_block (Block_kind_values 0))) [contents].

Definition naked (i : Z) : simple := Const (Naked_immediate i).

Definition poison_value : simple := Const (Poison Value).

(* In the first seven bodies the parameters of the code are [c], 1, and
   [x], 2, and its return continuation is 1. The continuation of the join
   is 2, its parameter is 3, and the continuations of the branch that
   makes a block are 3 and 4. *)

(* ======================================================================== *)
(* An option                                                                *)
(* ======================================================================== *)

(* The body of the function of

     external on_heap : 'a -> 'a = "%identity"

     let[@inline never] f : bool -> int -> int =
      fun c x ->
       let v = if c then Some (x + 1) else None in
       match on_heap v with None -> 0 | Some y -> y + 2

   [on_heap] keeps the option out of a region, as the model has no
   regions; the front end removes it. One branch makes the block of [Some]
   and the other gives [None]; the handler of the join tests whether its
   parameter is an immediate and, where it is not, loads the field.
   Simplify gives the join two parameters instead of the option: whether
   it is an immediate, and the field. The branch of [Some] gives 0 and what
   it computed, and makes no block; the branch of [None] gives 1 and
   [poison] of the kind of values. *)
Definition option_heap_before : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let_cont_non_recursive 5
          (Handler [] (make_handler_metadata [])
             (Let 4 Value (field 0 3)
                (Let 5 Value (add_tagged (Var 4) (tagged 2))
                   (Apply_cont (jump 1 [Var 5])))))
          (Let 6 naked_immediate (is_int (Var 3))
             (Let 7 Value (tag_immediate (Var 6))
                (Let_cont_non_recursive 6
                   (Handler [] (make_handler_metadata [])
                      (Apply_cont (jump 5 [])))
                   (Let 8 naked_immediate (untag (Var 7))
                      (Switch (Var 8)
                         [(0%Z, jump 6 []); (1%Z, jump 1 [tagged 0])])))))))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 9 Value (add_tagged (Var 2) (tagged 1))
             (Let 10 Value (block_of_one (Var 9))
                (Apply_cont (jump 2 [Var 10])))))
       (Let_cont_non_recursive 4
          (Handler [] (make_handler_metadata []) (Apply_cont (jump 3 [])))
          (Let 11 naked_immediate (untag (Var 1))
             (Switch (Var 11) [(0%Z, jump 2 [tagged 0]); (1%Z, jump 4 [])])))).

Definition option_heap_after : expr :=
  Let_cont_non_recursive 2
    (Handler [6; 4] (make_handler_metadata [naked_immediate; Value])
       (Let_cont_non_recursive 5
          (Handler [] (make_handler_metadata [])
             (Let 5 Value (add_tagged (Var 4) (tagged 2))
                (Apply_cont (jump 1 [Var 5]))))
          (Switch (Var 6) [(0%Z, jump 5 []); (1%Z, jump 1 [tagged 0])])))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 9 Value (add_tagged (Var 2) (tagged 1))
             (Apply_cont (jump 2 [naked 0; Var 9]))))
       (Let 11 naked_immediate (untag (Var 1))
          (Switch (Var 11)
             [(0%Z, jump 2 [naked 1; poison_value]); (1%Z, jump 3 [])]))).

Definition option_heap_validated_statement : Prop :=
  expr_eqb [] [] (iterate 5 round_with_variants option_heap_before)
    option_heap_after
  = true.

Definition option_heap_not_validated_today_statement : Prop :=
  expr_eqb [] [] (iterate 5 normalise_expr_before option_heap_before)
    option_heap_after
  = false.

Definition option_heap_refines_statement : Prop :=
  expr_refines option_heap_before option_heap_after.

(* ======================================================================== *)
(* A list                                                                   *)
(* ======================================================================== *)

(* As [option_heap_before], of a list: the value is [[x + 1]] or [[]],
   matched by [[] -> x + 3 | y :: _ -> y + 2]. Both arms of the match are
   continuations, and only the head of the list is loaded. *)
Definition list_heap_before : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let_cont_non_recursive 5
          (Handler [] (make_handler_metadata [])
             (Let 9 Value (add_tagged (Var 2) (tagged 3))
                (Apply_cont (jump 1 [Var 9]))))
          (Let_cont_non_recursive 6
             (Handler [] (make_handler_metadata [])
                (Let 7 Value (field 0 3)
                   (Let 8 Value (add_tagged (Var 7) (tagged 2))
                      (Apply_cont (jump 1 [Var 8])))))
             (Let 4 naked_immediate (is_int (Var 3))
                (Let 5 Value (tag_immediate (Var 4))
                   (Let_cont_non_recursive 7
                      (Handler [] (make_handler_metadata [])
                         (Apply_cont (jump 6 [])))
                      (Let_cont_non_recursive 8
                         (Handler [] (make_handler_metadata [])
                            (Apply_cont (jump 5 [])))
                         (Let 6 naked_immediate (untag (Var 5))
                            (Switch (Var 6)
                               [(0%Z, jump 7 []); (1%Z, jump 8 [])])))))))))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 10 Value (add_tagged (Var 2) (tagged 1))
             (Let 11 Value (pair (Var 10) (tagged 0))
                (Apply_cont (jump 2 [Var 11])))))
       (Let_cont_non_recursive 4
          (Handler [] (make_handler_metadata []) (Apply_cont (jump 3 [])))
          (Let 12 naked_immediate (untag (Var 1))
             (Switch (Var 12) [(0%Z, jump 2 [tagged 0]); (1%Z, jump 4 [])])))).

Definition list_heap_after : expr :=
  Let_cont_non_recursive 2
    (Handler [4; 7] (make_handler_metadata [naked_immediate; Value])
       (Let_cont_non_recursive 6
          (Handler [] (make_handler_metadata [])
             (Let 8 Value (add_tagged (Var 7) (tagged 2))
                (Apply_cont (jump 1 [Var 8]))))
          (Let_cont_non_recursive 5
             (Handler [] (make_handler_metadata [])
                (Let 9 Value (add_tagged (Var 2) (tagged 3))
                   (Apply_cont (jump 1 [Var 9]))))
             (Switch (Var 4) [(0%Z, jump 6 []); (1%Z, jump 5 [])]))))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 10 Value (add_tagged (Var 2) (tagged 1))
             (Apply_cont (jump 2 [naked 0; Var 10]))))
       (Let 12 naked_immediate (untag (Var 1))
          (Switch (Var 12)
             [(0%Z, jump 2 [naked 1; poison_value]); (1%Z, jump 3 [])]))).

Definition list_heap_validated_statement : Prop :=
  expr_eqb [] [] (iterate 5 round_with_variants list_heap_before)
    list_heap_after
  = true.

Definition list_heap_not_validated_today_statement : Prop :=
  expr_eqb [] [] (iterate 5 normalise_expr_before list_heap_before)
    list_heap_after
  = false.

Definition list_heap_refines_statement : Prop :=
  expr_refines list_heap_before list_heap_after.

(* ======================================================================== *)
(* Two constant constructors and a pair                                     *)
(* ======================================================================== *)

(* The body of the function of

     type shape = Empty | Full | Pair of int * int

     let[@inline never] f : bool -> int -> int =
      fun c x ->
       let v = if c then Pair (x + 1, x) else Full in
       match on_heap v with Empty -> 0 | Full -> 1 | Pair (a, b) -> a + b

   The front end returns the value itself for the two constant
   constructors, so the parameter stays and the block is still made.
   Simplify gives the join three more parameters, whether the value is an
   immediate and the two fields; the branch of [Full] gives [poison] for
   both fields. *)
Definition shape_heap_before : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let_cont_non_recursive 5
          (Handler [] (make_handler_metadata [])
             (Apply_cont (jump 1 [Var 3])))
          (Let_cont_non_recursive 6
             (Handler [] (make_handler_metadata [])
                (Let 7 Value (field 1 3)
                   (Let 8 Value (field 0 3)
                      (Let 9 Value (add_tagged (Var 8) (Var 7))
                         (Apply_cont (jump 1 [Var 9]))))))
             (Let 4 naked_immediate (is_int (Var 3))
                (Let 5 Value (tag_immediate (Var 4))
                   (Let_cont_non_recursive 7
                      (Handler [] (make_handler_metadata [])
                         (Apply_cont (jump 6 [])))
                      (Let_cont_non_recursive 8
                         (Handler [] (make_handler_metadata [])
                            (Apply_cont (jump 5 [])))
                         (Let 6 naked_immediate (untag (Var 5))
                            (Switch (Var 6)
                               [(0%Z, jump 7 []); (1%Z, jump 8 [])])))))))))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 10 Value (add_tagged (Var 2) (tagged 1))
             (Let 11 Value (pair (Var 10) (Var 2))
                (Apply_cont (jump 2 [Var 11])))))
       (Let_cont_non_recursive 4
          (Handler [] (make_handler_metadata []) (Apply_cont (jump 3 [])))
          (Let 12 naked_immediate (untag (Var 1))
             (Switch (Var 12) [(0%Z, jump 2 [tagged 1]); (1%Z, jump 4 [])])))).

Definition shape_heap_after : expr :=
  Let_cont_non_recursive 2
    (Handler [3; 4; 7; 8]
       (make_handler_metadata [Value; naked_immediate; Value; Value])
       (Let_cont_non_recursive 6
          (Handler [] (make_handler_metadata [])
             (Let 9 Value (add_tagged (Var 8) (Var 7))
                (Apply_cont (jump 1 [Var 9]))))
          (Switch (Var 4) [(0%Z, jump 6 []); (1%Z, jump 1 [Var 3])])))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 10 Value (add_tagged (Var 2) (tagged 1))
             (Let 11 Value (pair (Var 10) (Var 2))
                (Apply_cont (jump 2 [Var 11; naked 0; Var 2; Var 10])))))
       (Let 12 naked_immediate (untag (Var 1))
          (Switch (Var 12)
             [(0%Z, jump 2 [tagged 1; naked 1; poison_value; poison_value]);
              (1%Z, jump 3 [])]))).

Definition shape_heap_validated_statement : Prop :=
  expr_eqb [] [] (iterate 5 round_with_variants shape_heap_before)
    shape_heap_after
  = true.

Definition shape_heap_not_validated_today_statement : Prop :=
  expr_eqb [] [] (iterate 5 normalise_expr_before shape_heap_before)
    shape_heap_after
  = false.

Definition shape_heap_refines_statement : Prop :=
  expr_refines shape_heap_before shape_heap_after.

(* ======================================================================== *)
(* Two constant constructors that are told apart, and a pair                *)
(* ======================================================================== *)

(* [shape_heap_before] with [Empty -> 10 | Full -> x + 20]. The handler
   then untags its parameter, under the test that it is an immediate, to
   tell the two constant constructors apart. Simplify makes that untagging
   a parameter too, the first, and the branch of [Pair] gives 0 for it.
   The value is no longer a parameter and no block is made. *)
Definition shape2_heap_before : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let_cont_non_recursive 5
          (Handler [] (make_handler_metadata [])
             (Let_cont_non_recursive 9
                (Handler [] (make_handler_metadata [])
                   (Let 11 Value (add_tagged (Var 2) (tagged 20))
                      (Apply_cont (jump 1 [Var 11]))))
                (Let_cont_non_recursive 10
                   (Handler [] (make_handler_metadata [])
                      (Apply_cont (jump 9 [])))
                   (Let 10 naked_immediate (untag (Var 3))
                      (Switch (Var 10)
                         [(0%Z, jump 1 [tagged 10]); (1%Z, jump 10 [])])))))
          (Let_cont_non_recursive 6
             (Handler [] (make_handler_metadata [])
                (Let 7 Value (field 1 3)
                   (Let 8 Value (field 0 3)
                      (Let 9 Value (add_tagged (Var 8) (Var 7))
                         (Apply_cont (jump 1 [Var 9]))))))
             (Let 4 naked_immediate (is_int (Var 3))
                (Let 5 Value (tag_immediate (Var 4))
                   (Let_cont_non_recursive 7
                      (Handler [] (make_handler_metadata [])
                         (Apply_cont (jump 6 [])))
                      (Let_cont_non_recursive 8
                         (Handler [] (make_handler_metadata [])
                            (Apply_cont (jump 5 [])))
                         (Let 6 naked_immediate (untag (Var 5))
                            (Switch (Var 6)
                               [(0%Z, jump 7 []); (1%Z, jump 8 [])])))))))))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 12 Value (add_tagged (Var 2) (tagged 1))
             (Let 13 Value (pair (Var 12) (Var 2))
                (Apply_cont (jump 2 [Var 13])))))
       (Let_cont_non_recursive 4
          (Handler [] (make_handler_metadata []) (Apply_cont (jump 3 [])))
          (Let 14 naked_immediate (untag (Var 1))
             (Switch (Var 14) [(0%Z, jump 2 [tagged 1]); (1%Z, jump 4 [])])))).

Definition shape2_heap_after : expr :=
  Let_cont_non_recursive 2
    (Handler [10; 4; 7; 8]
       (make_handler_metadata
          [naked_immediate; naked_immediate; Value; Value])
       (Let_cont_non_recursive 6
          (Handler [] (make_handler_metadata [])
             (Let 9 Value (add_tagged (Var 8) (Var 7))
                (Apply_cont (jump 1 [Var 9]))))
          (Let_cont_non_recursive 5
             (Handler [] (make_handler_metadata [])
                (Let_cont_non_recursive 9
                   (Handler [] (make_handler_metadata [])
                      (Let 11 Value (add_tagged (Var 2) (tagged 20))
                         (Apply_cont (jump 1 [Var 11]))))
                   (Switch (Var 10)
                      [(0%Z, jump 1 [tagged 10]); (1%Z, jump 9 [])])))
             (Switch (Var 4) [(0%Z, jump 6 []); (1%Z, jump 5 [])]))))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 12 Value (add_tagged (Var 2) (tagged 1))
             (Apply_cont (jump 2 [naked 0; naked 0; Var 2; Var 12]))))
       (Let 14 naked_immediate (untag (Var 1))
          (Switch (Var 14)
             [(0%Z, jump 2 [naked 1; naked 1; poison_value; poison_value]);
              (1%Z, jump 3 [])]))).

Definition shape2_heap_validated_statement : Prop :=
  expr_eqb [] [] (iterate 5 round_with_variants shape2_heap_before)
    shape2_heap_after
  = true.

Definition shape2_heap_not_validated_today_statement : Prop :=
  expr_eqb [] [] (iterate 5 normalise_expr_before shape2_heap_before)
    shape2_heap_after
  = false.

Definition shape2_heap_refines_statement : Prop :=
  expr_refines shape2_heap_before shape2_heap_after.

(* ======================================================================== *)
(* An option of a pair                                                      *)
(* ======================================================================== *)

(* An option of a pair, [Some (x + 1, x)] or [None], matched by
   [None -> 0 | Some (a, b) -> a + b]. Simplify unboxes the option and then
   the pair: the join gets whether the value is an immediate and the two
   fields of the pair, and the branch of [None] gives [poison] for both.
   On the term before, the pass first makes the pair a parameter, which the
   branch of [None] gives [poison], and then the two fields loaded from
   it, as a load has no value on [poison] either. *)
Definition nested_heap_before : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let_cont_non_recursive 5
          (Handler [] (make_handler_metadata [])
             (Let 7 Value (field 0 3)
                (Let 8 Value (field 1 7)
                   (Let 9 Value (field 0 7)
                      (Let 10 Value (add_tagged (Var 9) (Var 8))
                         (Apply_cont (jump 1 [Var 10])))))))
          (Let 4 naked_immediate (is_int (Var 3))
             (Let 5 Value (tag_immediate (Var 4))
                (Let_cont_non_recursive 6
                   (Handler [] (make_handler_metadata [])
                      (Apply_cont (jump 5 [])))
                   (Let 6 naked_immediate (untag (Var 5))
                      (Switch (Var 6)
                         [(0%Z, jump 6 []); (1%Z, jump 1 [tagged 0])])))))))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 11 Value (add_tagged (Var 2) (tagged 1))
             (Let 12 Value (pair (Var 11) (Var 2))
                (Let 13 Value (block_of_one (Var 12))
                   (Apply_cont (jump 2 [Var 13]))))))
       (Let_cont_non_recursive 4
          (Handler [] (make_handler_metadata []) (Apply_cont (jump 3 [])))
          (Let 14 naked_immediate (untag (Var 1))
             (Switch (Var 14) [(0%Z, jump 2 [tagged 0]); (1%Z, jump 4 [])])))).

Definition nested_heap_after : expr :=
  Let_cont_non_recursive 2
    (Handler [4; 8; 9] (make_handler_metadata [naked_immediate; Value; Value])
       (Let_cont_non_recursive 5
          (Handler [] (make_handler_metadata [])
             (Let 10 Value (add_tagged (Var 9) (Var 8))
                (Apply_cont (jump 1 [Var 10]))))
          (Switch (Var 4) [(0%Z, jump 5 []); (1%Z, jump 1 [tagged 0])])))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 11 Value (add_tagged (Var 2) (tagged 1))
             (Apply_cont (jump 2 [naked 0; Var 2; Var 11]))))
       (Let 14 naked_immediate (untag (Var 1))
          (Switch (Var 14)
             [(0%Z, jump 2 [naked 1; poison_value; poison_value]);
              (1%Z, jump 3 [])]))).

Definition nested_heap_validated_statement : Prop :=
  expr_eqb [] [] (iterate 5 round_with_variants nested_heap_before)
    nested_heap_after
  = true.

Definition nested_heap_not_validated_today_statement : Prop :=
  expr_eqb [] [] (iterate 5 normalise_expr_before nested_heap_before)
    nested_heap_after
  = false.

Definition nested_heap_refines_statement : Prop :=
  expr_refines nested_heap_before nested_heap_after.

(* ======================================================================== *)
(* Two constructors that hold fields                                        *)
(* ======================================================================== *)

Definition get_tag (s : simple) : named := Prim (Unary Get_tag) [s].

Definition block_of_two (tag : Z) (first second : simple) : named :=
  Prim (Variadic (Make_block (Block_kind_values tag))) [first; second].

(* The body of the function of

     type either = Left of int | Right of int * int

     let[@inline never] f : bool -> int -> int =
      fun c x ->
       let v = if c then Left (x + 1) else Right (x, x + 2) in
       match on_heap v with Left y -> y + 3 | Right (y, z) -> y + z

   Both branches make a block, the two of different tags, and the handler of
   the join goes by the tag to the continuation of one constructor, which
   loads its fields. Simplify gives the join the tag and the fields of both
   constructors, those of [Right] first, and each branch gives [poison] for
   the fields of the other. These loads do not test the tag, so the load of
   the field of [Left] has a value on the block of [Right]; the pass gives
   [poison] there because, with the tag 1, the handler does not come to the
   continuation of [Left] ([never_reads], FlambdaUnboxVariantsSpec.v). *)
Definition either_heap_before : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let_cont_non_recursive 7
          (Handler [] (make_handler_metadata [])
             (Let 10 Value (field 0 3)
                (Let 11 Value (add_tagged (Var 10) (tagged 3))
                   (Apply_cont (jump 1 [Var 11])))))
          (Let_cont_non_recursive 8
             (Handler [] (make_handler_metadata [])
                (Let 7 Value (field 1 3)
                   (Let 8 Value (field 0 3)
                      (Let 9 Value (add_tagged (Var 8) (Var 7))
                         (Apply_cont (jump 1 [Var 9]))))))
             (Let 4 naked_immediate (get_tag (Var 3))
                (Let 5 Value (tag_immediate (Var 4))
                   (Let 6 naked_immediate (untag (Var 5))
                      (Switch (Var 6)
                         [(0%Z, jump 7 []); (1%Z, jump 8 [])])))))))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 12 Value (add_tagged (Var 2) (tagged 1))
             (Let 13 Value (block_of_one (Var 12))
                (Apply_cont (jump 2 [Var 13])))))
       (Let_cont_non_recursive 4
          (Handler [] (make_handler_metadata [])
             (Let 14 Value (add_tagged (Var 2) (tagged 2))
                (Let 15 Value (block_of_two 1 (Var 2) (Var 14))
                   (Apply_cont (jump 2 [Var 15])))))
          (Let_cont_non_recursive 5
             (Handler [] (make_handler_metadata [])
                (Apply_cont (jump 4 [])))
             (Let_cont_non_recursive 6
                (Handler [] (make_handler_metadata [])
                   (Apply_cont (jump 3 [])))
                (Let 16 naked_immediate (untag (Var 1))
                   (Switch (Var 16)
                      [(0%Z, jump 5 []); (1%Z, jump 6 [])])))))).

Definition either_heap_after : expr :=
  Let_cont_non_recursive 2
    (Handler [4; 7; 8; 10]
       (make_handler_metadata [naked_immediate; Value; Value; Value])
       (Let_cont_non_recursive 7
          (Handler [] (make_handler_metadata [])
             (Let 11 Value (add_tagged (Var 10) (tagged 3))
                (Apply_cont (jump 1 [Var 11]))))
          (Let_cont_non_recursive 8
             (Handler [] (make_handler_metadata [])
                (Let 9 Value (add_tagged (Var 8) (Var 7))
                   (Apply_cont (jump 1 [Var 9]))))
             (Switch (Var 4) [(0%Z, jump 7 []); (1%Z, jump 8 [])]))))
    (Let_cont_non_recursive 4
       (Handler [] (make_handler_metadata [])
          (Let 14 Value (add_tagged (Var 2) (tagged 2))
             (Apply_cont (jump 2 [naked 1; Var 14; Var 2; poison_value]))))
       (Let_cont_non_recursive 3
          (Handler [] (make_handler_metadata [])
             (Let 12 Value (add_tagged (Var 2) (tagged 1))
                (Apply_cont
                   (jump 2 [naked 0; poison_value; poison_value; Var 12]))))
          (Let 16 naked_immediate (untag (Var 1))
             (Switch (Var 16) [(0%Z, jump 4 []); (1%Z, jump 3 [])])))).

Definition either_heap_validated_statement : Prop :=
  expr_eqb [] [] (iterate 5 round_with_variants either_heap_before)
    either_heap_after
  = true.

Definition either_heap_not_validated_today_statement : Prop :=
  expr_eqb [] [] (iterate 5 normalise_expr_before either_heap_before)
    either_heap_after
  = false.

Definition either_heap_refines_statement : Prop :=
  expr_refines either_heap_before either_heap_after.

(* ======================================================================== *)
(* An option of a boxed number                                              *)
(* ======================================================================== *)

Definition poison_int64 : simple := Const (Poison naked_int64).

(* The body of the function of

     let[@inline never] f : bool -> int64 -> int64 =
      fun c x ->
       let v = if c then Some (add x 1L) else None in
       match on_heap v with None -> 0L | Some y -> add y 2L

   with the arithmetic of %int64_add. The branch of [Some] boxes a number
   and makes the block of it; the handler of the join loads the field and
   unboxes it. Simplify unboxes the option and then the number: the join
   gets whether the value is an immediate and the number, the branch of
   [Some] boxes nothing, and the branch of [None] gives [poison] of the
   kind of the number. On the term before, the pass makes the field a
   parameter, and then its unboxing, which is under the test
   ([made_number], FlambdaUnboxVariantsSpec.v). The constants [1L] and
   [2L] are symbols bound to boxed numbers, which the body unboxes; they
   are written here as the numbers, and the boxed [0L] that the branch of
   [None] returns is the symbol 1. *)
Definition int64_option_heap_before : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let_cont_non_recursive 5
          (Handler [] (make_handler_metadata [])
             (Let 4 Value (field 0 3)
                (Let 12 naked_int64 (unbox_int64 (Var 4))
                   (Let 13 naked_int64
                      (int64_arith Add (Var 12) (Const (Naked_int64 2)))
                      (Let 5 Value (box_int64 (Var 13))
                         (Apply_cont (jump 1 [Var 5])))))))
          (Let 6 naked_immediate (is_int (Var 3))
             (Let 7 Value (tag_immediate (Var 6))
                (Let_cont_non_recursive 6
                   (Handler [] (make_handler_metadata [])
                      (Apply_cont (jump 5 [])))
                   (Let 8 naked_immediate (untag (Var 7))
                      (Switch (Var 8)
                         [(0%Z, jump 6 []); (1%Z, jump 1 [Symbol 1])])))))))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 14 naked_int64 (unbox_int64 (Var 2))
             (Let 15 naked_int64
                (int64_arith Add (Var 14) (Const (Naked_int64 1)))
                (Let 9 Value (box_int64 (Var 15))
                   (Let 10 Value (block_of_one (Var 9))
                      (Apply_cont (jump 2 [Var 10])))))))
       (Let_cont_non_recursive 4
          (Handler [] (make_handler_metadata []) (Apply_cont (jump 3 [])))
          (Let 11 naked_immediate (untag (Var 1))
             (Switch (Var 11) [(0%Z, jump 2 [tagged 0]); (1%Z, jump 4 [])])))).

Definition int64_option_heap_after : expr :=
  Let_cont_non_recursive 2
    (Handler [6; 12] (make_handler_metadata [naked_immediate; naked_int64])
       (Let_cont_non_recursive 5
          (Handler [] (make_handler_metadata [])
             (Let 13 naked_int64
                (int64_arith Add (Var 12) (Const (Naked_int64 2)))
                (Let 5 Value (box_int64 (Var 13))
                   (Apply_cont (jump 1 [Var 5])))))
          (Switch (Var 6) [(0%Z, jump 5 []); (1%Z, jump 1 [Symbol 1])])))
    (Let_cont_non_recursive 3
       (Handler [] (make_handler_metadata [])
          (Let 14 naked_int64 (unbox_int64 (Var 2))
             (Let 15 naked_int64
                (int64_arith Add (Var 14) (Const (Naked_int64 1)))
                (Apply_cont (jump 2 [naked 0; Var 15])))))
       (Let 11 naked_immediate (untag (Var 1))
          (Switch (Var 11)
             [(0%Z, jump 2 [naked 1; poison_int64]); (1%Z, jump 3 [])]))).

Definition int64_option_heap_validated_statement : Prop :=
  expr_eqb [] [] (iterate 5 round_with_variants int64_option_heap_before)
    int64_option_heap_after
  = true.

Definition int64_option_heap_not_validated_today_statement : Prop :=
  expr_eqb [] [] (iterate 5 normalise_expr_before int64_option_heap_before)
    int64_option_heap_after
  = false.

Definition int64_option_heap_refines_statement : Prop :=
  expr_refines int64_option_heap_before int64_option_heap_after.

(* ======================================================================== *)
(* The bodies of the other file                                             *)
(* ======================================================================== *)

(* At most five rounds of [round_with_variants] take two of the bodies of
   FlambdaUnboxParamsExamplesSpec.v to their bodies after, as rounds of
   [round_with_unboxing] do. *)
Definition earlier_examples_validated_statement : Prop :=
  expr_eqb [] [] (iterate 5 round_with_variants pair_computed_before)
    pair_computed_after
  = true
  ∧ expr_eqb [] [] (iterate 5 round_with_variants int64_built_before)
      int64_built_after
    = true.

(* ======================================================================== *)
(* The round of the validation                                              *)
(* ======================================================================== *)

(* At most five rounds of [normalise_expr_params] (FlambdaValidateSpec.v),
   which has the pass, take the body before to the body after, up to bound
   names. *)
Definition validated_by_first_phase (before after : expr) : Prop :=
  expr_eqb [] [] (iterate 5 normalise_expr_params before) after = true.

(* At most five rounds of [normalise_expr_params] take each of the seven
   bodies above, and the three of FlambdaUnboxParamsExamplesSpec.v, to their
   bodies after. The round of that file does not do so for
   [pair_built_before]. *)
Definition bodies_validated_by_first_phase_statement : Prop :=
  validated_by_first_phase option_heap_before option_heap_after
  ∧ validated_by_first_phase list_heap_before list_heap_after
  ∧ validated_by_first_phase shape_heap_before shape_heap_after
  ∧ validated_by_first_phase shape2_heap_before shape2_heap_after
  ∧ validated_by_first_phase nested_heap_before nested_heap_after
  ∧ validated_by_first_phase either_heap_before either_heap_after
  ∧ validated_by_first_phase int64_option_heap_before int64_option_heap_after
  ∧ validated_by_first_phase pair_computed_before pair_computed_after
  ∧ validated_by_first_phase int64_built_before int64_built_after
  ∧ validated_by_first_phase pair_built_before pair_built_after.

(* ======================================================================== *)
(* A number that was tagged                                                 *)
(* ======================================================================== *)

Definition less_tagged (a b : simple) : named :=
  Prim
    (Binary
       (Int_comp Standard_tagged_immediate (Yielding_bool (Int_lt Signed))))
    [a; b].

(* The handler of the loop of

     let result =
       let n = opaque 10 in
       let i = ref 0 in
       let s = ref 0 in
       while !i < n && !s < 20 do
         s := !s + !i;
         i := !i + 1
       done;
       !s

   The [&&] is a join: its handler takes a boolean, which the first test
   gives as the constant [false] and the second as its comparison, tagged,
   and untags it for its [Switch]. Simplify gives the join the number
   untagged: 0 from the first test, the comparison itself from the second.
   On the term before, the untagging is not the first thing in the handler
   of the join, as the continuation of the body of the loop is bound above
   it; so the pass must know which naked immediate the untagging gives: the
   constant, and the number that the second test tagged ([made_number]).
   [round_with_variants] does not take this body to the body after, as it
   does not bind a parameter that every application gives the same thing.

   The front end has made the two references parameters of the loop, 1
   and 2, and of the continuations 3, 4 and 5; [n] is the variable 3, the loop
   is the continuation 2, and its exit is the continuation 1, which is
   given the result alone. The join is the continuation 3, with the
   parameters 4, the boolean, 5 and 6; the second test is 4, with the
   parameters 12 and 13; the body of the loop is 5, with the parameters 7
   and 8; and 6 and 7 are the continuations of the arms that go to the
   body and to the second test. *)
Definition while_two_tests_before : expr :=
  Let_cont_non_recursive 3
    (Handler [4; 5; 6] (make_handler_metadata [Value; Value; Value])
       (Let_cont_non_recursive 5
          (Handler [7; 8] (make_handler_metadata [Value; Value])
             (Let 9 Value (add_tagged (Var 8) (Var 7))
                (Let 10 Value (add_tagged (Var 7) (tagged 1))
                   (Apply_cont (jump 2 [Var 10; Var 9])))))
          (Let_cont_non_recursive 6
             (Handler [] (make_handler_metadata [])
                (Apply_cont (jump 5 [Var 5; Var 6])))
             (Let 11 naked_immediate (untag (Var 4))
                (Switch (Var 11)
                   [(0%Z, jump 1 [Var 6]); (1%Z, jump 6 [])])))))
    (Let_cont_non_recursive 4
       (Handler [12; 13] (make_handler_metadata [Value; Value])
          (Let 14 naked_immediate (less_tagged (Var 13) (tagged 20))
             (Let 15 Value (tag_immediate (Var 14))
                (Apply_cont (jump 3 [Var 15; Var 12; Var 13])))))
       (Let 16 naked_immediate (less_tagged (Var 1) (Var 3))
          (Let 17 Value (tag_immediate (Var 16))
             (Let_cont_non_recursive 7
                (Handler [] (make_handler_metadata [])
                   (Apply_cont (jump 4 [Var 1; Var 2])))
                (Let 18 naked_immediate (untag (Var 17))
                   (Switch (Var 18)
                      [(0%Z, jump 3 [tagged 0; Var 1; Var 2]);
                       (1%Z, jump 7 [])])))))).

Definition while_two_tests_after : expr :=
  Let_cont_non_recursive 3
    (Handler [4] (make_handler_metadata [naked_immediate])
       (Let_cont_non_recursive 5
          (Handler [] (make_handler_metadata [])
             (Let 9 Value (add_tagged (Var 2) (Var 1))
                (Let 10 Value (add_tagged (Var 1) (tagged 1))
                   (Apply_cont (jump 2 [Var 10; Var 9])))))
          (Switch (Var 4) [(0%Z, jump 1 [Var 2]); (1%Z, jump 5 [])])))
    (Let 16 naked_immediate (less_tagged (Var 1) (Var 3))
       (Let_cont_non_recursive 4
          (Handler [] (make_handler_metadata [])
             (Let 14 naked_immediate (less_tagged (Var 2) (tagged 20))
                (Apply_cont (jump 3 [Var 14]))))
          (Switch (Var 16) [(0%Z, jump 3 [naked 0]); (1%Z, jump 4 [])]))).

Definition while_two_tests_validated_statement : Prop :=
  validated_by_first_phase while_two_tests_before while_two_tests_after.

Definition while_two_tests_refines_statement : Prop :=
  expr_refines while_two_tests_before while_two_tests_after.

(* ======================================================================== *)
(* A symbol where there is nothing to untag                                 *)
(* ======================================================================== *)

(* The body of a unit that has, outside any function,

     type shape = Empty | Full | Box of int

     let v = if c then Box 8 else Empty in
     match v with Empty -> 1 | Full -> 2 | Box y -> y

   The block [Box 8] is a constant, so the unit binds a symbol to it, and
   the join is given that symbol or [Empty]. Simplify gives the join whether
   the value is an immediate and the field, 8 from the symbol and [poison]
   from [Empty]; it finds the constant constructor to be the first on both
   paths. On the term before, the untagging of the value is under the test
   of whether it is an immediate, and a symbol is never an immediate
   ([no_value_on]), so the path of the symbol gives 0, as the other does;
   the parameter is then bound to 0 and the [Switch] on it folded. As for
   [while_two_tests_before], [round_with_variants] does not take this body
   to the body after. The load is given the field of the symbol by what is
   known of the static block in scope.

   The condition is the variable 1, the return continuation is 1 and the
   symbol is 1; its binding, which nothing uses in the end, stays in both
   bodies. The join is the continuation 2, with the parameter 3; 3 is the
   continuation that loads the field and 4 the one that untags the
   constant constructor. *)
Definition shape_constant_before : expr :=
  Let_static [Bind_symbol 1 (Static_const_block 0 [tagged 8])]
    (Let_cont_non_recursive 2
       (Handler [3] (make_handler_metadata [Value])
          (Let_cont_non_recursive 3
             (Handler [] (make_handler_metadata [])
                (Let 4 Value (field 0 3) (Apply_cont (jump 1 [Var 4]))))
             (Let_cont_non_recursive 4
                (Handler [] (make_handler_metadata [])
                   (Let 5 naked_immediate (untag (Var 3))
                      (Switch (Var 5)
                         [(0%Z, jump 1 [tagged 1]);
                          (1%Z, jump 1 [tagged 2])])))
                (Let 6 naked_immediate (is_int (Var 3))
                   (Switch (Var 6) [(0%Z, jump 3 []); (1%Z, jump 4 [])])))))
       (Let 7 naked_immediate (untag (Var 1))
          (Switch (Var 7)
             [(0%Z, jump 2 [tagged 0]); (1%Z, jump 2 [Symbol 1])]))).

Definition shape_constant_after : expr :=
  Let_static [Bind_symbol 1 (Static_const_block 0 [tagged 8])]
    (Let_cont_non_recursive 2
       (Handler [6; 4] (make_handler_metadata [naked_immediate; Value])
          (Switch (Var 6)
             [(0%Z, jump 1 [Var 4]); (1%Z, jump 1 [tagged 1])]))
       (Let 7 naked_immediate (untag (Var 1))
          (Switch (Var 7)
             [(0%Z, jump 2 [naked 1; poison_value]);
              (1%Z, jump 2 [naked 0; tagged 8])]))).

Definition shape_constant_validated_statement : Prop :=
  validated_by_first_phase shape_constant_before shape_constant_after.

Definition shape_constant_refines_statement : Prop :=
  expr_refines shape_constant_before shape_constant_after.

(* ======================================================================== *)
(* A constant block in code and in a loop                                   *)
(* ======================================================================== *)

(* The body of the function of

     let[@inline never] f : bool -> int -> int =
      fun c x ->
       let v = if c then Some 8 else None in
       match v with None -> x | Some y -> x + y

   Closure conversion makes the constant block [Some 8] a symbol of the
   unit, bound before the code of the function, and the join is given that
   symbol or [None]. Simplify gives the join whether the value is an
   immediate and the field: 8 from the symbol and [poison] from [None].
   The body alone does not bind the symbol; the terms below bind it with
   the code, or around a loop. The join is the continuation 2, with the
   parameter 3; 3 is the continuation that loads the field. *)
Definition constant_join_before : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let_cont_non_recursive 3
          (Handler [] (make_handler_metadata [])
             (Let 4 Value (field 0 3)
                (Let 5 Value (add_tagged (Var 2) (Var 4))
                   (Apply_cont (jump 1 [Var 5])))))
          (Let 6 naked_immediate (is_int (Var 3))
             (Switch (Var 6) [(0%Z, jump 3 []); (1%Z, jump 1 [Var 2])]))))
    (Let 7 naked_immediate (untag (Var 1))
       (Switch (Var 7)
          [(0%Z, jump 2 [tagged 0]); (1%Z, jump 2 [Symbol 1])])).

Definition constant_join_after : expr :=
  Let_cont_non_recursive 2
    (Handler [6; 4] (make_handler_metadata [naked_immediate; Value])
       (Let_cont_non_recursive 3
          (Handler [] (make_handler_metadata [])
             (Let 5 Value (add_tagged (Var 2) (Var 4))
                (Apply_cont (jump 1 [Var 5]))))
          (Switch (Var 6) [(0%Z, jump 3 []); (1%Z, jump 1 [Var 2])])))
    (Let 7 naked_immediate (untag (Var 1))
       (Switch (Var 7)
          [(0%Z, jump 2 [naked 1; poison_value]);
           (1%Z, jump 2 [naked 0; tagged 8])])).

Definition constant_block : static_const := Static_const_block 0 [tagged 8].

(* The code id is 1. The parameters of the code are [c], 1, and [x], 2,
   its closure variable is 3, and its return and exception continuations
   are 1 and 2. *)
Definition constant_code (body : expr) : code :=
  Code [1; 2] 3 1 2
    (make_code_metadata [Singleton Value; Singleton Value] [Singleton Value])
    body.

(* The symbol, which is 1, and the code bound in one group. The code is
   not called: the term returns a constant to the continuation 1. *)
Definition constant_in_code_before : expr :=
  Let_static
    [Bind_symbol 1 constant_block;
     Bind_code 1 (constant_code constant_join_before)]
    (Apply_cont (jump 1 [tagged 0])).

Definition constant_in_code_after : expr :=
  Let_static
    [Bind_symbol 1 constant_block;
     Bind_code 1 (constant_code constant_join_after)]
    (Apply_cont (jump 1 [tagged 0])).

(* The code bound first and the symbol under it, so the symbol is not in
   scope where the code is bound. *)
Definition constant_below_code : expr :=
  Let_static [Bind_code 1 (constant_code constant_join_before)]
    (Let_static [Bind_symbol 1 constant_block]
       (Apply_cont (jump 1 [tagged 0]))).

(* The join in the handler of the recursive continuation 5, under the
   binding of the symbol. The parameters of the handler are 1 and 2, and
   the term applies it once, to the variables 1 and 2. *)
Definition constant_in_loop_before : expr :=
  Let_static [Bind_symbol 1 constant_block]
    (Let_cont_recursive
       [(5,
         Handler [1; 2] (make_handler_metadata [Value; Value])
           constant_join_before)]
       (Apply_cont (jump 5 [Var 1; Var 2]))).

Definition constant_in_loop_after : expr :=
  Let_static [Bind_symbol 1 constant_block]
    (Let_cont_recursive
       [(5,
         Handler [1; 2] (make_handler_metadata [Value; Value])
           constant_join_after)]
       (Apply_cont (jump 5 [Var 1; Var 2]))).

(* At most five rounds of [normalise_params_round] (FlambdaValidateSpec.v), the
   round of the first phase for a whole term without the step that
   follows it in [first_phase_round], take the term before to the term
   after, up to bound names. Its round for the body of code and for the
   handler of a loop is given what the static bindings in scope make known
   ([rewrite_code_in_scope], [rewrite_rec_handlers_in_scope]). *)
Definition validated_by_rounds (before after : expr) : Prop :=
  expr_eqb [] [] (iterate 5 normalise_params_round before) after = true.

Definition constant_in_code_validated_statement : Prop :=
  validated_by_rounds constant_in_code_before constant_in_code_after.

Definition constant_in_code_refines_statement : Prop :=
  expr_refines constant_in_code_before constant_in_code_after.

Definition constant_below_code_left_statement : Prop :=
  validated_by_rounds constant_below_code constant_below_code.

Definition constant_in_loop_validated_statement : Prop :=
  validated_by_rounds constant_in_loop_before constant_in_loop_after.

Definition constant_in_loop_refines_statement : Prop :=
  expr_refines constant_in_loop_before constant_in_loop_after.

(* ======================================================================== *)
(* Given by the box, not by the path                                        *)
(* ======================================================================== *)

(* The three bodies of this section are for what the pass gives where
   Simplify goes by the box and not by the path that the handler takes. In
   each, the join is the continuation 2, with the parameter 3. *)
Definition pair_of (first second : simple) : named :=
  Prim (Variadic (Make_block (Block_kind_values 0))) [first; second].

Definition poison_immediate : simple := Const (Poison naked_immediate).

(* The body of

     fun c x ->
      match if c then x, true else 0, false with
      | v, true -> v
      | _, false -> -7

   The handler of the join loads the first field only where the second is
   [true], and the arm of the constant pair gives [false]. Simplify gives
   that arm the first field of its pair, 0: a pair has one tag, and its
   fields are given wherever the pair is. The second field is not a test
   of the pair, so the pass does not take it to show that the arm does not
   come to the load. The continuation that loads the first field is 3; 4
   and 5 are those of the two arms. *)
Definition pair_constant_before : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let 4 Value (field 1 3)
          (Let 5 naked_immediate (untag (Var 4))
             (Let_cont_non_recursive 3
                (Handler [] (make_handler_metadata [])
                   (Let 6 Value (field 0 3) (Apply_cont (jump 1 [Var 6]))))
                (Switch (Var 5)
                   [(0%Z, jump 1 [tagged (-7)]); (1%Z, jump 3 [])])))))
    (Let_cont_non_recursive 4
       (Handler [] (make_handler_metadata [])
          (Let 9 Value (pair_of (Var 2) (tagged 1))
             (Apply_cont (jump 2 [Var 9]))))
       (Let_cont_non_recursive 5
          (Handler [] (make_handler_metadata [])
             (Let 10 Value (pair_of (tagged 0) (tagged 0))
                (Apply_cont (jump 2 [Var 10]))))
          (Let 11 naked_immediate (untag (Var 1))
             (Switch (Var 11) [(0%Z, jump 5 []); (1%Z, jump 4 [])])))).

Definition pair_constant_after : expr :=
  Let_cont_non_recursive 2
    (Handler [5; 6] (make_handler_metadata [naked_immediate; Value])
       (Switch (Var 5)
          [(0%Z, jump 1 [tagged (-7)]); (1%Z, jump 1 [Var 6])]))
    (Let 11 naked_immediate (untag (Var 1))
       (Switch (Var 11)
          [(0%Z, jump 2 [naked 0; tagged 0]);
           (1%Z, jump 2 [naked 1; Var 2])])).

Definition pair_constant_validated_statement : Prop :=
  validated_by_first_phase pair_constant_before pair_constant_after.

Definition pair_constant_refines_statement : Prop :=
  expr_refines pair_constant_before pair_constant_after.

(* The body of

     fun c x ->
      match if c then Some (x, true) else None with
      | Some (n, b) -> if b then n else 0
      | None -> -1

   The arm of [None] gives [poison] for the untagging of the boolean, as
   for the fields: the boolean is a number, not the constant constructor of
   a variant, and nothing tests it with [Is_int]. The continuation of the
   arm of [Some] in the handler is 3, and 4 the one that loads the first
   field of the pair; 5 makes the option. *)
Definition option_pair_before : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let 6 naked_immediate (is_int (Var 3))
          (Let_cont_non_recursive 3
             (Handler [] (make_handler_metadata [])
                (Let 4 Value (field 0 3)
                   (Let 7 Value (field 1 4)
                      (Let 8 naked_immediate (untag (Var 7))
                         (Let_cont_non_recursive 4
                            (Handler [] (make_handler_metadata [])
                               (Let 9 Value (field 0 4)
                                  (Apply_cont (jump 1 [Var 9]))))
                            (Switch (Var 8)
                               [(0%Z, jump 1 [tagged 0]);
                                (1%Z, jump 4 [])]))))))
             (Switch (Var 6)
                [(0%Z, jump 3 []); (1%Z, jump 1 [tagged (-1)])]))))
    (Let_cont_non_recursive 5
       (Handler [] (make_handler_metadata [])
          (Let 10 Value (pair_of (Var 2) (tagged 1))
             (Let 11 Value (block_of_one (Var 10))
                (Apply_cont (jump 2 [Var 11])))))
       (Let 12 naked_immediate (untag (Var 1))
          (Switch (Var 12) [(0%Z, jump 2 [tagged 0]); (1%Z, jump 5 [])]))).

Definition option_pair_after : expr :=
  Let_cont_non_recursive 2
    (Handler [6; 8; 9]
       (make_handler_metadata [naked_immediate; naked_immediate; Value])
       (Let_cont_non_recursive 3
          (Handler [] (make_handler_metadata [])
             (Switch (Var 8)
                [(0%Z, jump 1 [tagged 0]); (1%Z, jump 1 [Var 9])]))
          (Switch (Var 6)
             [(0%Z, jump 3 []); (1%Z, jump 1 [tagged (-1)])])))
    (Let 12 naked_immediate (untag (Var 1))
       (Switch (Var 12)
          [(0%Z, jump 2 [naked 1; poison_immediate; poison_value]);
           (1%Z, jump 2 [naked 0; naked 1; Var 2])])).

Definition option_pair_validated_statement : Prop :=
  validated_by_first_phase option_pair_before option_pair_after.

Definition option_pair_refines_statement : Prop :=
  expr_refines option_pair_before option_pair_after.

(* The body of

     fun c x ->
      match if c then Some (3, x) else None with
      | Some (low, high) -> high + low
      | None -> 0

   The handler loads the first field of the pair, then the second; the
   new parameters are the second, then the first, as Simplify has them.
   The continuation of the arm of [Some] in the handler is 3; 5 makes the
   option. *)
Definition option_fields_before : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let 6 naked_immediate (is_int (Var 3))
          (Let_cont_non_recursive 3
             (Handler [] (make_handler_metadata [])
                (Let 4 Value (field 0 3)
                   (Let 7 Value (field 0 4)
                      (Let 8 Value (field 1 4)
                         (Let 9 Value (add_tagged (Var 8) (Var 7))
                            (Apply_cont (jump 1 [Var 9])))))))
             (Switch (Var 6)
                [(0%Z, jump 3 []); (1%Z, jump 1 [tagged 0])]))))
    (Let_cont_non_recursive 5
       (Handler [] (make_handler_metadata [])
          (Let 10 Value (pair_of (tagged 3) (Var 2))
             (Let 11 Value (block_of_one (Var 10))
                (Apply_cont (jump 2 [Var 11])))))
       (Let 12 naked_immediate (untag (Var 1))
          (Switch (Var 12) [(0%Z, jump 2 [tagged 0]); (1%Z, jump 5 [])]))).

Definition option_fields_after : expr :=
  Let_cont_non_recursive 2
    (Handler [6; 8; 7] (make_handler_metadata [naked_immediate; Value; Value])
       (Let_cont_non_recursive 3
          (Handler [] (make_handler_metadata [])
             (Let 9 Value (add_tagged (Var 8) (Var 7))
                (Apply_cont (jump 1 [Var 9]))))
          (Switch (Var 6) [(0%Z, jump 3 []); (1%Z, jump 1 [tagged 0])])))
    (Let 12 naked_immediate (untag (Var 1))
       (Switch (Var 12)
          [(0%Z, jump 2 [naked 1; poison_value; poison_value]);
           (1%Z, jump 2 [naked 0; Var 2; tagged 3])])).

Definition option_fields_validated_statement : Prop :=
  validated_by_first_phase option_fields_before option_fields_after.

Definition option_fields_refines_statement : Prop :=
  expr_refines option_fields_before option_fields_after.

(* ======================================================================== *)
(* A load to which blocks of two tags come                                  *)
(* ======================================================================== *)

(* The body of

     type side = Left of int | Right of int | Neither

     fun c x ->
      match if c then Left x else Right x with
      | Left v | Right v -> v + 1
      | Neither -> 0

   Both arms make a block, the two of different tags, and the handler of the
   join tests whether its parameter is an immediate and then loads the field
   that the two constructors share, without going by the tag. Simplify finds
   that the value is an immediate on neither arm and removes the test; the
   two blocks, the parameter and the load stay. The pass makes the test a
   parameter, which both arms give 0 and the rounds then remove, and leaves
   the load: blocks of two tags come to it ([loads_of_two_tags]).

   The join is the continuation 2, with the parameter 3, and the
   continuations that make the blocks are 4 and 5. The front end allocates
   the two blocks in a region that it opens in the body and closes after
   the join; the model has no regions, and the bodies are written without
   it. *)
Definition block_tagged (tag : Z) (contents : simple) : named :=
  Prim (Variadic (Make_block (Block_kind_values tag))) [contents].

(* The two arms, which make the blocks and give them to the join. *)
Definition two_tags_arms : expr :=
  Let_cont_non_recursive 4
    (Handler [] (make_handler_metadata [])
       (Let 9 Value (block_tagged 0 (Var 2)) (Apply_cont (jump 2 [Var 9]))))
    (Let_cont_non_recursive 5
       (Handler [] (make_handler_metadata [])
          (Let 10 Value (block_tagged 1 (Var 2))
             (Apply_cont (jump 2 [Var 10]))))
       (Let 11 naked_immediate (untag (Var 1))
          (Switch (Var 11) [(0%Z, jump 5 []); (1%Z, jump 4 [])]))).

(* The continuation that loads the field is 3. *)
Definition two_tags_before : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let 6 naked_immediate (is_int (Var 3))
          (Let_cont_non_recursive 3
             (Handler [] (make_handler_metadata [])
                (Let 7 Value (field 0 3)
                   (Let 8 Value (add_tagged (Var 7) (tagged 1))
                      (Apply_cont (jump 1 [Var 8])))))
             (Switch (Var 6)
                [(0%Z, jump 3 []); (1%Z, jump 1 [tagged 0])]))))
    two_tags_arms.

Definition two_tags_after : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let 7 Value (field 0 3)
          (Let 8 Value (add_tagged (Var 7) (tagged 1))
             (Apply_cont (jump 1 [Var 8])))))
    two_tags_arms.

Definition two_tags_validated_statement : Prop :=
  validated_by_first_phase two_tags_before two_tags_after.

Definition two_tags_refines_statement : Prop :=
  expr_refines two_tags_before two_tags_after.

(* ======================================================================== *)
(* A box that the term has already read                                     *)
(* ======================================================================== *)

Definition less_int64 (a b : simple) : named :=
  Prim
    (Binary (Int_comp Standard_naked_int64 (Yielding_bool (Int_lt Signed))))
    [a; b].

(* The body of

     fun a b ->
      let m = if less a b then b else a in
      add m 1L

   on boxed 64-bit integers. The comparison unboxes [a] and [b]; each arm
   gives the join one of the two boxes, and the handler unboxes it.
   Simplify gives the join the number: on each arm the one that the
   comparison unboxed, which is in scope. The body makes neither box, so
   all that is known of what is in it is that a [Let] above has unboxed it
   ([reads_under_let], FlambdaUnboxParamsSpec.v), and the pass gives the
   variable of that [Let]. The parameters of the code are [a], 1, and [b],
   2; the join is the continuation 2, with the parameter 3; [1L] is
   written as the number, as in [int64_option_heap_before]. *)
Definition int64_max_before : expr :=
  Let 4 naked_int64 (unbox_int64 (Var 2))
    (Let 5 naked_int64 (unbox_int64 (Var 1))
       (Let 6 naked_immediate (less_int64 (Var 5) (Var 4))
          (Let_cont_non_recursive 2
             (Handler [3] (make_handler_metadata [Value])
                (Let 7 naked_int64 (unbox_int64 (Var 3))
                   (Let 9 naked_int64
                      (int64_arith Add (Var 7) (Const (Naked_int64 1)))
                      (Let 10 Value (box_int64 (Var 9))
                         (Apply_cont (jump 1 [Var 10]))))))
             (Switch (Var 6)
                [(0%Z, jump 2 [Var 1]); (1%Z, jump 2 [Var 2])])))).

Definition int64_max_after : expr :=
  Let 4 naked_int64 (unbox_int64 (Var 2))
    (Let 5 naked_int64 (unbox_int64 (Var 1))
       (Let 6 naked_immediate (less_int64 (Var 5) (Var 4))
          (Let_cont_non_recursive 2
             (Handler [7] (make_handler_metadata [naked_int64])
                (Let 9 naked_int64
                   (int64_arith Add (Var 7) (Const (Naked_int64 1)))
                   (Let 10 Value (box_int64 (Var 9))
                      (Apply_cont (jump 1 [Var 10])))))
             (Switch (Var 6)
                [(0%Z, jump 2 [Var 5]); (1%Z, jump 2 [Var 4])])))).

Definition int64_max_validated_statement : Prop :=
  validated_by_first_phase int64_max_before int64_max_after.

Definition int64_max_refines_statement : Prop :=
  expr_refines int64_max_before int64_max_after.

(* ======================================================================== *)
(* What a handler reads in two places                                       *)
(* ======================================================================== *)

Definition mul_tagged (a b : simple) : named :=
  Prim (Binary (Int_arith Standard_tagged_immediate Mul)) [a; b].

(* The body of

     fun c x ->
      let o = if c then Some (x + 1) else None in
      let a = match o with None -> 0 | Some y -> y in
      let b = match o with None -> 10 | Some y -> y * 2 in
      a + b

   The handler of the join tests its parameter twice and loads its field
   twice, the second test and the second load in the continuation that the
   first match goes to. Simplify gives the join two parameters, whether
   the option is an immediate and its contents, and uses them for every
   test and every load. The pass makes the first test a parameter and the
   second a [Let] of it, and the same for the loads ([share_reads],
   FlambdaUnboxVariantsSpec.v); the rounds follow those [Let]s.

   The parameters of the code are [c], 1, and [x], 2; the join is the
   continuation 2, with the parameter 3; the continuations of the two
   matches are 3 and 4, with the parameters 4 and 5. The region of the
   block is left out, as in [two_tags_before]. *)
Definition matched_twice_before : expr :=
  Let_cont_non_recursive 2
    (Handler [3] (make_handler_metadata [Value])
       (Let_cont_non_recursive 3
          (Handler [4] (make_handler_metadata [Value])
             (Let_cont_non_recursive 4
                (Handler [5] (make_handler_metadata [Value])
                   (Let 15 Value (add_tagged (Var 4) (Var 5))
                      (Apply_cont (jump 1 [Var 15]))))
                (Let_cont_non_recursive 5
                   (Handler [] (make_handler_metadata [])
                      (Let 13 Value (field 0 3)
                         (Let 14 Value (mul_tagged (Var 13) (tagged 2))
                            (Apply_cont (jump 4 [Var 14])))))
                   (Let_cont_non_recursive 6
                      (Handler [] (make_handler_metadata [])
                         (Apply_cont (jump 5 [])))
                      (Let 10 naked_immediate (is_int (Var 3))
                         (Let 11 Value (tag_immediate (Var 10))
                            (Let 12 naked_immediate (untag (Var 11))
                               (Switch (Var 12)
                                  [(0%Z, jump 6 []);
                                   (1%Z, jump 4 [tagged 10])]))))))))
          (Let_cont_non_recursive 7
             (Handler [] (make_handler_metadata [])
                (Let 9 Value (field 0 3) (Apply_cont (jump 3 [Var 9]))))
             (Let_cont_non_recursive 8
                (Handler [] (make_handler_metadata [])
                   (Apply_cont (jump 7 [])))
                (Let 6 naked_immediate (is_int (Var 3))
                   (Let 7 Value (tag_immediate (Var 6))
                      (Let 8 naked_immediate (untag (Var 7))
                         (Switch (Var 8)
                            [(0%Z, jump 8 []);
                             (1%Z, jump 3 [tagged 0])]))))))))
    (Let_cont_non_recursive 9
       (Handler [] (make_handler_metadata [])
          (Let 16 Value (add_tagged (Var 2) (tagged 1))
             (Let 17 Value (block_of_one (Var 16))
                (Apply_cont (jump 2 [Var 17])))))
       (Let_cont_non_recursive 10
          (Handler [] (make_handler_metadata []) (Apply_cont (jump 9 [])))
          (Let 18 naked_immediate (untag (Var 1))
             (Switch (Var 18)
                [(0%Z, jump 2 [tagged 0]); (1%Z, jump 10 [])])))).

Definition matched_twice_after : expr :=
  Let_cont_non_recursive 2
    (Handler [6; 9] (make_handler_metadata [naked_immediate; Value])
       (Let_cont_non_recursive 3
          (Handler [4] (make_handler_metadata [Value])
             (Let_cont_non_recursive 4
                (Handler [5] (make_handler_metadata [Value])
                   (Let 15 Value (add_tagged (Var 4) (Var 5))
                      (Apply_cont (jump 1 [Var 15]))))
                (Let_cont_non_recursive 5
                   (Handler [] (make_handler_metadata [])
                      (Let 14 Value (mul_tagged (Var 9) (tagged 2))
                         (Apply_cont (jump 4 [Var 14]))))
                   (Switch (Var 6)
                      [(0%Z, jump 5 []); (1%Z, jump 4 [tagged 10])]))))
          (Switch (Var 6) [(0%Z, jump 3 [Var 9]); (1%Z, jump 3 [tagged 0])])))
    (Let_cont_non_recursive 9
       (Handler [] (make_handler_metadata [])
          (Let 16 Value (add_tagged (Var 2) (tagged 1))
             (Apply_cont (jump 2 [naked 0; Var 16]))))
       (Let 18 naked_immediate (untag (Var 1))
          (Switch (Var 18)
             [(0%Z, jump 2 [naked 1; poison_value]); (1%Z, jump 9 [])]))).

Definition matched_twice_validated_statement : Prop :=
  validated_by_first_phase matched_twice_before matched_twice_after.

Definition matched_twice_refines_statement : Prop :=
  expr_refines matched_twice_before matched_twice_after.

(* ======================================================================== *)
(* A loop that is given a pair at every turn                                *)
(* ======================================================================== *)

(* The body of

     fun n ->
      let rec turn i p =
        let a, b = p in
        if i + 1 < n then turn (i + 1) (b, a + b) else b
      in
      turn 1 (0, 1)

   written by hand in the shape of what the front end makes of a reference
   that holds a pair and that a [for] loop sets at every turn: the pair is
   a parameter of the loop, which is entered with a pair that a [Let]
   makes and given, at each turn, a pair that a [Let] of the handler
   makes. Simplify gives the loop the two fields as parameters, the second
   first. The pass that the round applies after the unboxing of joins
   ([unbox_loops_knowing], FlambdaUnboxLoopsSpec.v) makes parameters of
   the two loads that the handler begins with, and the rewrites after it
   remove the pairs and the parameter that held them. The parameter of the
   code is [n], 1; the loop is the continuation 2, and its parameters are
   the counter, 3, and the pair, 4. *)
Definition pair_loop_before : expr :=
  Let 5 Value (pair_of (tagged 0) (tagged 1))
    (Let_cont_recursive
       [(2,
         Handler [3; 4] (make_handler_metadata [Value; Value])
           (Let 6 Value (field 1 4)
              (Let 7 Value (field 0 4)
                 (Let 8 Value (add_tagged (Var 7) (Var 6))
                    (Let 9 Value (pair_of (Var 6) (Var 8))
                       (Let 10 Value (add_tagged (Var 3) (tagged 1))
                          (Let 11 naked_immediate
                             (less_tagged (Var 10) (Var 1))
                             (Switch (Var 11)
                                [(0%Z, jump 1 [Var 6]);
                                 (1%Z, jump 2 [Var 10; Var 9])]))))))))]
       (Apply_cont (jump 2 [tagged 1; Var 5]))).

Definition pair_loop_after : expr :=
  Let_cont_recursive
    [(2,
      Handler [3; 6; 7] (make_handler_metadata [Value; Value; Value])
        (Let 8 Value (add_tagged (Var 7) (Var 6))
           (Let 10 Value (add_tagged (Var 3) (tagged 1))
              (Let 11 naked_immediate (less_tagged (Var 10) (Var 1))
                 (Switch (Var 11)
                    [(0%Z, jump 1 [Var 6]);
                     (1%Z, jump 2 [Var 10; Var 8; Var 6])])))))]
    (Apply_cont (jump 2 [tagged 1; tagged 1; tagged 0])).

Definition pair_loop_validated_statement : Prop :=
  validated_by_first_phase pair_loop_before pair_loop_after.

Definition pair_loop_refines_statement : Prop :=
  expr_refines pair_loop_before pair_loop_after.

(* ======================================================================== *)
(* A box that one join passes on to another                                 *)
(* ======================================================================== *)

(* The body of the code of

     fun a b x ->
      let t = if b then add x 1L else add x 2L in
      let y = if a then t else 3L in
      add y y

   on boxed 64-bit integers. Each arm of the first [if] makes a box and
   gives it to the join of that [if], which only gives it to the join of the
   second; the other arm of the second gives the symbol of the constant
   [3L], and the handler of the second unboxes what it is given. Simplify
   gives both joins the number: the first, what each arm computed; the
   second, the parameter of the first or the constant 3. The handler of the
   first join passes its parameter on without unboxing it, and an arm of the
   second gives a parameter of which the term shows nothing, so the unboxing
   of the parameters of joins leaves both. The pass that the round applies
   after the untagging ([unbox_together_knowing],
   FlambdaUnboxTogetherSpec.v) unboxes the two parameters at once: an
   argument is then a parameter unboxed with them, the number that a [Let]
   in scope boxed, or the number of the symbol.

   The joins are the continuations 3 and 4, with the parameters 5 and 6;
   [1L] and [2L] are written as the numbers, as in
   [int64_option_heap_before]. *)
Definition int64_passed_on_body_before : expr :=
  Let_cont_non_recursive 3
    (Handler [5] (make_handler_metadata [Value])
       (Let_cont_non_recursive 4
          (Handler [6] (make_handler_metadata [Value])
             (Let 7 naked_int64 (unbox_int64 (Var 6))
                (Let 8 naked_int64 (unbox_int64 (Var 6))
                   (Let 9 naked_int64 (int64_arith Add (Var 8) (Var 7))
                      (Let 10 Value (box_int64 (Var 9))
                         (Apply_cont (jump 1 [Var 10])))))))
          (Let 11 naked_immediate (untag (Var 1))
             (Switch (Var 11)
                [(0%Z, jump 4 [Symbol 1]); (1%Z, jump 4 [Var 5])]))))
    (Let_cont_non_recursive 5
       (Handler [] (make_handler_metadata [])
          (Let 12 naked_int64 (unbox_int64 (Var 3))
             (Let 13 naked_int64
                (int64_arith Add (Var 12) (Const (Naked_int64 1)))
                (Let 14 Value (box_int64 (Var 13))
                   (Apply_cont (jump 3 [Var 14]))))))
       (Let_cont_non_recursive 6
          (Handler [] (make_handler_metadata [])
             (Let 15 naked_int64 (unbox_int64 (Var 3))
                (Let 16 naked_int64
                   (int64_arith Add (Var 15) (Const (Naked_int64 2)))
                   (Let 17 Value (box_int64 (Var 16))
                      (Apply_cont (jump 3 [Var 17]))))))
          (Let_cont_non_recursive 7
             (Handler [] (make_handler_metadata []) (Apply_cont (jump 5 [])))
             (Let_cont_non_recursive 8
                (Handler [] (make_handler_metadata [])
                   (Apply_cont (jump 6 [])))
                (Let 18 naked_immediate (untag (Var 2))
                   (Switch (Var 18)
                      [(0%Z, jump 8 []); (1%Z, jump 7 [])])))))).

Definition int64_passed_on_body_after : expr :=
  Let_cont_non_recursive 3
    (Handler [5] (make_handler_metadata [naked_int64])
       (Let_cont_non_recursive 4
          (Handler [6] (make_handler_metadata [naked_int64])
             (Let 9 naked_int64 (int64_arith Add (Var 6) (Var 6))
                (Let 10 Value (box_int64 (Var 9))
                   (Apply_cont (jump 1 [Var 10])))))
          (Let 11 naked_immediate (untag (Var 1))
             (Switch (Var 11)
                [(0%Z, jump 4 [Const (Naked_int64 3)]);
                 (1%Z, jump 4 [Var 5])]))))
    (Let_cont_non_recursive 5
       (Handler [] (make_handler_metadata [])
          (Let 12 naked_int64 (unbox_int64 (Var 3))
             (Let 13 naked_int64
                (int64_arith Add (Var 12) (Const (Naked_int64 1)))
                (Apply_cont (jump 3 [Var 13])))))
       (Let_cont_non_recursive 6
          (Handler [] (make_handler_metadata [])
             (Let 15 naked_int64 (unbox_int64 (Var 3))
                (Let 16 naked_int64
                   (int64_arith Add (Var 15) (Const (Naked_int64 2)))
                   (Apply_cont (jump 3 [Var 16])))))
          (Let 18 naked_immediate (untag (Var 2))
             (Switch (Var 18) [(0%Z, jump 6 []); (1%Z, jump 5 [])])))).

Definition boxed_three : static_const :=
  Static_const_boxed_number (Const (Naked_int64 3)).

(* The code id is 1. The parameters of the code are [a], 1, [b], 2, and
   [x], 3, its closure variable is 4, and its return and exception
   continuations are 1 and 2. *)
Definition passed_on_code (body : expr) : code :=
  Code [1; 2; 3] 4 1 2
    (make_code_metadata [Singleton Value; Singleton Value; Singleton Value]
       [Singleton Value])
    body.

(* The symbol 1, bound to the boxed [3L], and the code bound in one
   group. The code is not called: the term returns a constant to the
   continuation 1. *)
Definition int64_passed_on_before : expr :=
  Let_static
    [Bind_symbol 1 boxed_three;
     Bind_code 1 (passed_on_code int64_passed_on_body_before)]
    (Apply_cont (jump 1 [tagged 0])).

Definition int64_passed_on_after : expr :=
  Let_static
    [Bind_symbol 1 boxed_three;
     Bind_code 1 (passed_on_code int64_passed_on_body_after)]
    (Apply_cont (jump 1 [tagged 0])).

Definition int64_passed_on_validated_statement : Prop :=
  validated_by_rounds int64_passed_on_before int64_passed_on_after.

Definition int64_passed_on_refines_statement : Prop :=
  expr_refines int64_passed_on_before int64_passed_on_after.
