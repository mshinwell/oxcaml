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

(* Renamings: the compiler's [Renaming.t], for variables and
   continuations.

   This file is to be reviewed, against
   middle_end/flambda2/nominal/renaming.ml. In this order:
   - [renaming], one permutation of variables and one of continuations
     (FlambdaPermutationSpec.v); [identity_renaming];
   - [rename_variable] and [rename_continuation], the action on a name;
   - [compose_renaming] and [inverse_renaming]: the compiler's
     [Renaming.compose], and the renaming that undoes one;
   - [fixes_names]: a renaming moves none of some variables and none of
     some continuations;
   - [variables_renaming] and [continuations_renaming]: the renaming
     that is one permutation of one sort and moves no name of the other;
   - [swap_variable], [swap_continuation], [swap_variables] and
     [swap_continuations]: the renaming that exchanges a name with
     another, or each name of a list with the name at its place in a
     second list.

   The file has no statement. The model has no renaming of symbols, of
   code ids or of slots; the compiler's [Renaming.t] has. The action of
   a renaming on terms is FlambdaFiniteSupportExprSpec.v. The README.md of
   middle_end/flambda2/rocq/ explains the term renaming. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaPermutationSpec.
Import ListNotations.

(* [Renaming.t], for variables and continuations. *)
Record renaming : Type := Renaming {
  variable_permutation : permutation;
  continuation_permutation : permutation
}.

Definition identity_renaming : renaming := Renaming [] [].

Definition rename_variable (r : renaming) (x : variable) : variable :=
  permute (variable_permutation r) x.

Definition rename_continuation (r : renaming) (k : continuation)
    : continuation :=
  permute (continuation_permutation r) k.

Arguments rename_variable : simpl never.
Arguments rename_continuation : simpl never.

(* [Renaming.compose ~second ~first]. *)
Definition compose_renaming (second first : renaming) : renaming :=
  Renaming (variable_permutation second ++ variable_permutation first)
    (continuation_permutation second ++ continuation_permutation first).

Definition inverse_renaming (r : renaming) : renaming :=
  Renaming (rev (variable_permutation r)) (rev (continuation_permutation r)).

(* The renaming moves none of the variables [vs] and none of the
   continuations [ks]. *)
Definition fixes_names (r : renaming) (vs : list variable)
    (ks : list continuation) : Prop :=
  fixes (variable_permutation r) vs
  ∧ fixes (continuation_permutation r) ks.

Definition variables_renaming (p : permutation) : renaming := Renaming p [].

Definition continuations_renaming (p : permutation) : renaming :=
  Renaming [] p.

(* The renaming that exchanges a variable with another, or a
   continuation; and the one that exchanges each name of a list with the
   name at its position in another. *)
Definition swap_variable (x fresh : variable) : renaming :=
  Renaming [(x, fresh)] [].

Definition swap_continuation (k fresh : continuation) : renaming :=
  Renaming [] [(k, fresh)].

Definition swap_variables (xs fresh : list variable) : renaming :=
  Renaming (combine xs fresh) [].

Definition swap_continuations (ks fresh : list continuation) : renaming :=
  Renaming [] (combine ks fresh).
