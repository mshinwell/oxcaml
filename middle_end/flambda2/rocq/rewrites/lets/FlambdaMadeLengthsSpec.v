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

(* Folding the length of a mutable array that a [Let] in scope has made.

   This file is to be reviewed: [fold_made_lengths] and
   [lengths_knowing], which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statements.

   Where the sharing of primitives of FlambdaCseSpec.v still knows of a
   mutable array made by a [Let], it can fold a later [Let] of its length,
   at any length kind, to the number of arguments of the allocation, if that
   number fits in a tagged immediate (FlambdaCseSpec.made_length_named). The
   elements of such an array may be written, but its length does not change
   (FlambdaHeapLawsSpec.array_length_known_statement).

   [fold_made_lengths] applies that rule alone. It follows the traversal of
   FlambdaCseSpec.share_primitives_knowing, which forgets under a binder
   what mentions the variable bound, but unlike that traversal it leaves the
   handlers of recursive continuations as they are. So it does not fold the
   length that a loop takes of an array made before the loop.

   The rounds of the term after Simplify apply this rule without sharing
   primitives (FlambdaValidateSpec.normalise_expr_after), so that where the
   validation inlines a call in both terms, both can fold the same length.

   The rule gives an equivalent term, commutes with renaming and keeps scope
   (FlambdaKeepsScopeSpec.fold_made_lengths_keeps_scope_statement). The
   README.md of middle_end/flambda2/rocq/ explains these terms and the term
   after. The proofs are in FlambdaMadeLengthsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNormaliseSpec FlambdaNominalSpec FlambdaCseSpec.
Import ListNotations.

(* When [fold_made_lengths] calls [lengths_knowing], [known] starts empty,
   and the traversal adds to it only allocations of mutable arrays
   (FlambdaCseSpec.array_made_under_let). *)
Fixpoint lengths_knowing (known : computed) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind
      match made_length_named known d with
      | Some d' => d'
      | None => d
      end
      (lengths_knowing
         (array_made_under_let x d ++ forget_computed x known) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (lengths_knowing (forget_computed_vars xs known) body)
  | Let_static bindings body =>
    Let_static bindings (lengths_knowing known body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (lengths_in_handler known h)
      (lengths_knowing known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (lengths_knowing known body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with lengths_in_handler (known : computed) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (lengths_knowing (forget_computed_vars params known) handler)
  end.

Definition fold_made_lengths (e : expr) : expr := lengths_knowing [] e.

(* The result behaves as the term does, under all environments. *)
Definition fold_made_lengths_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (fold_made_lengths e).

(* What is known is renamed with the term
   (FlambdaCseSpec.rename_computed). *)
Definition lengths_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : computed) (e : expr),
    lengths_knowing (rename_computed r known) (rename_expr r e)
    = rename_expr r (lengths_knowing known e).

(* The rule as the validation runs it, with nothing known. *)
Definition fold_made_lengths_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    fold_made_lengths (rename_expr r e) = rename_expr r (fold_made_lengths e).
