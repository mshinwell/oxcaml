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

(* Permutations of names.

   This file is to be reviewed, against
   middle_end/flambda2/nominal/permutation.ml: a permutation of names
   with finite support, as a list of swaps. A name is a [positive], as every
   name of the model is (FlambdaTermLanguage.v). In this order:
   - [permutation], a list of pairs of names; [swap], which exchanges two
     names; [permute], which applies the swaps of a list to a name, the
     last one first;
   - [compose_permutation], [inverse_permutation] and
     [identity_permutation]: the compiler's [Permutation.compose],
     [Permutation.inverse] and [Permutation.empty];
   - [same_permutation]: two lists of swaps that act alike on every name;
   - [fixes]: a permutation moves none of the names of a list.

   The file has no statement. A renaming, which is one permutation of
   variables and one of continuations, is FlambdaRenamingSpec.v; the
   choice of a name that a list does not hold is FlambdaFreshNameSpec.v;
   the general notions (a type whose values contain names, its support,
   name abstractions) are FlambdaNameAbstractionSpec.v. The README.md of
   middle_end/flambda2/rocq/ explains the term renaming. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaContainerTypesSpec.
Import ListNotations.

(* A permutation of names: the swaps of the list, the last one first. *)
Definition permutation : Type := list (positive * positive).

Definition swap (a b name : positive) : positive :=
  if Pos.eqb name a then b else if Pos.eqb name b then a else name.

Fixpoint permute (p : permutation) (name : positive) : positive :=
  match p with
  | [] => name
  | (a, b) :: p => swap a b (permute p name)
  end.

(* [Permutation.compose ~second ~first], [Permutation.inverse] and
   [Permutation.empty], on lists of swaps. *)
Definition compose_permutation (second first : permutation) : permutation :=
  second ++ first.

Definition inverse_permutation (p : permutation) : permutation := rev p.

Definition identity_permutation : permutation := [].

(* Two lists of swaps that are the same permutation. *)
Definition same_permutation (p p' : permutation) : Prop :=
  ∀ name : positive, permute p name = permute p' name.

(* The permutation moves none of the names. *)
Definition fixes (p : permutation) (names : list positive) : Prop :=
  ∀ name : positive, among name names = true -> permute p name = name.
