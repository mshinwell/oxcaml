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

(* A CLOSED INSTANCE of the relation of the parameters dropped
   (FlambdaModelParamsDroppedSpec.v) and of its two theorems: two
   terms written out that the relation relates, with a parameter that
   goes and a [Let] of a set of closures that stays, so that the
   premise of the theorems can be had; and a run of each. Nothing
   here is about Simplify. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaNominalSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelParamsDroppedProofs.
Import ListNotations.

(* The handler of [pair_k] has two parameters and uses the first. The
   body makes a set of one closure and applies [pair_k] to 0 and 1.
   In the second term the handler has lost its second parameter, and
   the application its second argument. *)
Definition pair_k : continuation := 1%positive.
Definition pair_out : continuation := 2%positive.
Definition pair_x : variable := 1%positive.
Definition pair_y : variable := 2%positive.
Definition pair_f : variable := 3%positive.
Definition pair_kind : flambda_kind := Naked_number Kind_naked_immediate.

Definition pair_handler : expr :=
  Apply_cont (Apply_cont_expr pair_out [Var pair_x] None).
Definition pair_body (args : list simple) : expr :=
  Let_set_of_closures [pair_f] [(1%positive, 1%positive)] []
    (Apply_cont (Apply_cont_expr pair_k args None)).

Definition pair_source : expr :=
  Let_cont_non_recursive pair_k
    (Handler [pair_x; pair_y] (make_handler_metadata [pair_kind; pair_kind])
       pair_handler)
    (pair_body [Const (Naked_immediate 0); Const (Naked_immediate 1)]).
Definition pair_target : expr :=
  Let_cont_non_recursive pair_k
    (Handler [pair_x] (make_handler_metadata [pair_kind]) pair_handler)
    (pair_body [Const (Naked_immediate 0)]).

(* The relation, with no mask in scope: the premise of the two
   theorems. The rule of a [Let] of a set of closures is used on the
   body. *)
Lemma pair_dropped : params_dropped [] pair_source pair_target.
Proof.
  apply
    (Dropped_let_cont [] pair_k [pair_x; pair_y]
       (make_handler_metadata [pair_kind; pair_kind])
       (make_handler_metadata [pair_kind]) pair_handler pair_handler
       (Some [true; false])).
  - exact (Dropped_apply_cont [] (Apply_cont_expr pair_out [Var pair_x] None)).
  - split; [ reflexivity | ]. intros x Hx Hfree. cbv in Hx.
    destruct Hx as [Hx | []]. subst x. cbv in Hfree.
    inversion Hfree as [s l Hhead | s l Htail];
      [ discriminate Hhead | inversion Htail ].
  - split; reflexivity.
  - apply Dropped_let_set.
    exact
      (Dropped_apply_cont [(pair_k, Some [true; false])]
         (Apply_cont_expr pair_k
            [Const (Naked_immediate 0); Const (Naked_immediate 1)] None)).
Qed.

(* The two theorems, with their premise. *)
Lemma pair_refines : expr_refines pair_source pair_target.
Proof. exact (params_dropped_refines _ _ pair_dropped). Qed.

Lemma pair_refines_under (tenv : Typing_env.t) :
  expr_refines_under tenv pair_source pair_target.
Proof. exact (params_dropped_refines_under tenv _ _ pair_dropped). Qed.

(* A run of each from the empty start: both leave by [pair_out] with
   0. *)
Lemma pair_source_leaves :
  exits_world (State pair_source [] [] empty_static_env empty_heap [])
    (Exit_world pair_out [Value_const (Naked_immediate 0)] empty_static_env
       empty_heap []).
Proof.
  exists 3%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

Lemma pair_target_leaves :
  exits_world (State pair_target [] [] empty_static_env empty_heap [])
    (Exit_world pair_out [Value_const (Naked_immediate 0)] empty_static_env
       empty_heap []).
Proof.
  exists 3%nat. eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.
