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

(* This file declares the contracts of the join at a join point. The
   theorems about [join] and about the cases of [compute_handler_env] in
   which a join is made (Join_points.v) assume them, in addition to the
   groups that the theorems before them assume. The file adds one group,
   [join_calls], and one definition, [runs_as]; it changes no other group.
   README.md explains the terms contract and Rocq text of Simplify, and
   says, at the words "WHICH JOIN AND WHICH MEET", which join and which
   meet are meant here.

   The fields of [join_calls] are unproved claims about functions of the
   compiler. Each says what holds of a result of a function wherever the
   function returns; none says that a function returns. The join of the
   equations of common subexpressions takes three getters, which fetch the
   typing environment, the rewrite id and the equations of common
   subexpressions of a use of the continuation. The field
   [cse_join_getters] lets a statement speak of a call of that join without
   writing the getters that the compiler passes to it.

   Each field names the lines of the OCaml source that were read, as paths
   from the root of the tree, where simplify/ stands for
   middle_end/flambda2/simplify/. The file transcribes no file of the
   compiler. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Apply_cont_rewrite_id Bound_parameters
  Common_subexpression_elimination Flambda2_types List.
From SimplifyAgainstModel Require Export FlambdaPortIntArithInvalidSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Two functions that the join calls                                     *)
(* ======================================================================== *)

(* [runs_as m m'] holds when the computations [m] and [m'], run with any
   fuel from any state, have the same result: the same value or exception
   with the same final state, or both run out of fuel. This is not the
   [runs_as] of FlambdaModelPrimitiveRunsSpec.v, which relates terms of the
   model. *)
Definition runs_as {A : Type} (m m' : M A) : Prop :=
  forall (n : nat) (s : ocaml_state), run m n s = run m' n s.

Record join_calls : Prop := {
  (* If every call of [f] on an element [a] of [l] that returns gives
     [Some b] with [holds a b], then [holds] relates each element of [l] to
     the element at the same place of any result of [List.filter_map f l].
     Read: stdlib/list.ml, lines 283 to 288. *)
  filter_map_inv :
    forall (A B : Type) (f : A -> M (option B)) (l : list A)
      (holds : A -> B -> Prop),
      (forall a : A,
         In a l ->
         if_returns (f a) (fun r => exists b : B, r = Some b /\ holds a b)) ->
      if_returns (Simplify.decl.List.filter_map f l)
        (fun l' => Forall2 holds l l');
  (* [Common_subexpression_elimination.join] calls its three getters only on
     the uses that it is given. If three other getters run as the first three
     ([runs_as]) on each of those uses, a property of every result of the
     join with the first getters holds of every result with the other three.
     Read: simplify/common_subexpression_elimination.ml, lines 464 to 481,
     where the getters are called on the uses in one [List.map] only. *)
  cse_join_getters :
    forall (A : Type) (te : Simplify.decl.Flambda2_types.Typing_env.t)
      (cse : Simplify.decl.Common_subexpression_elimination.t)
      (uses : list A)
      (get_te get_te' : A -> M Simplify.decl.Flambda2_types.Typing_env.t)
      (get_id get_id' : A -> M Simplify.decl.Apply_cont_rewrite_id.t)
      (get_cse get_cse' :
         A -> M Simplify.decl.Common_subexpression_elimination.t)
      (params : Simplify.decl.Bound_parameters.t)
      (Q :
         option
           Simplify.decl.Common_subexpression_elimination.Join_result.t ->
         Prop),
      (forall u : A, In u uses -> runs_as (get_te u) (get_te' u)) ->
      (forall u : A, In u uses -> runs_as (get_id u) (get_id' u)) ->
      (forall u : A, In u uses -> runs_as (get_cse u) (get_cse' u)) ->
      if_returns
        (Simplify.decl.Common_subexpression_elimination.join te cse uses
           get_te get_id get_cse params)
        Q ->
      if_returns
        (Simplify.decl.Common_subexpression_elimination.join te cse uses
           get_te' get_id' get_cse' params)
        Q
}.
