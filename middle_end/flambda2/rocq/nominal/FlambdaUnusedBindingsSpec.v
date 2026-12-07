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

(* A binding that is not used may be removed.

   This file is to be reviewed: six statements, of a [Let], of a
   [Let_cont] and of a recursive [Let_cont]; none is of a
   [Let_set_of_closures]. A [Let] of a primitive of the heap is
   excepted: what it does is seen in the heap of an exit.
   - [unused_let_statement], [unused_let_cont_statement] and
     [unused_let_cont_recursive_statement] are written with the
     relations "is free in" (FlambdaFreeNamesRelationsSpec.v), which do
     not go into code. They ask nothing of the code of the term; the
     comment above the first says why they are written so;
   - the three with [_canonical] in their names are written with the
     functions of FlambdaBindersSpec.v, which go into code. They follow
     from the first three.
   The removal of a [Let] is a refinement, since its defining expression
   may be undefined; the two of a [Let_cont] are equivalences.

   With FlambdaContextSpec.v these apply to any subterm. The proofs are
   in FlambdaUnusedBindingsProofs.v, which needs no review. The README.md
   of middle_end/flambda2/rocq/ explains the terms undefined, exit and
   refinement. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaBindersSpec FlambdaHeapSpec FlambdaSemanticsSpec FlambdaHeapLawsSpec
  FlambdaFreeNamesRelationsSpec.
Import ListNotations.

(* These three are written with the older relations, on purpose. They
   ask nothing of the code, and the relations do not go into code: a
   name that occurs only in code that does not bind it is not free by
   them, and the binding may still be removed, since the machine runs
   code under its parameters and [my_closure] alone and code never
   reads such a name. The rewrites of the validator that remove
   bindings test freedom in the same way
   (FlambdaNormaliseSpec.var_free_b, FlambdaUnusedContsSpec.cont_free_b),
   are stated of every term, and are proved from these. With the free
   names of FlambdaBindersSpec.v the premise would ask more, and the
   statements would say less of a term whose code is not closed; those
   forms are the three statements with [_canonical] in their names,
   after these. *)

(* A [Let] whose variable is not free in its body may be removed, if
   its defining expression is not a primitive of the heap
   (FlambdaHeapLawsSpec.named_changes_heap). This is a refinement: the
   defining expression may be undefined. A primitive of the heap is
   not removed: it changes the heap, and an exit is compared with its
   heap. Simplify removes more, an unused [Let] of an allocation
   among them ([Named.at_most_generative_effects]); that is not a
   refinement in the sense of [expr_refines] for as long as two exits are
   compared with their heaps equal (decision D40). *)
Definition unused_let_statement : Prop :=
  ∀ (x : variable) (kind : flambda_kind) (defining_expr : named)
    (body : expr),
    named_changes_heap defining_expr = false ->
    ~ var_free_in_expr x body ->
    expr_refines (Let x kind defining_expr body) body.

Definition unused_let_cont_statement : Prop :=
  ∀ (k : continuation) (handler : continuation_handler) (body : expr),
    ~ cont_free_in_expr k body ->
    expr_equivalent (Let_cont_non_recursive k handler body) body.

Definition unused_let_cont_recursive_statement : Prop :=
  ∀ (handlers : list (continuation * continuation_handler)) (body : expr),
    handlers_bind_statics handlers = false ->
    (∀ k : continuation,
      cont_free_in_expr k body -> lookup k handlers = None) ->
    expr_equivalent (Let_cont_recursive handlers body) body.

(* A [Let] whose variable is not among the free variables of its body
   may be removed, if its defining expression is not a primitive of the
   heap. This and the two statements below are corollaries of
   [unused_let_statement] and the two after it, which
   ask less: nothing is asked of the code, and those do not count a
   name that occurs only in code. *)
Definition unused_let_canonical_statement : Prop :=
  ∀ (x : variable) (kind : flambda_kind) (defining_expr : named)
    (body : expr),
    named_changes_heap defining_expr = false ->
    among x (free_variables_of_expr body) = false ->
    expr_refines (Let x kind defining_expr body) body.

Definition unused_let_cont_canonical_statement : Prop :=
  ∀ (k : continuation) (handler : continuation_handler) (body : expr),
    among k (free_continuations_of_expr body) = false ->
    expr_equivalent (Let_cont_non_recursive k handler body) body.

Definition unused_let_cont_recursive_canonical_statement : Prop :=
  ∀ (handlers : list (continuation * continuation_handler)) (body : expr),
    handlers_bind_statics handlers = false ->
    (∀ k : continuation,
      among k (free_continuations_of_expr body) = true ->
      lookup k handlers = None) ->
    expr_equivalent (Let_cont_recursive handlers body) body.
