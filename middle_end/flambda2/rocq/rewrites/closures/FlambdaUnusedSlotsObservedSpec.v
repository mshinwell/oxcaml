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


(* The removal of unused value slots from a unit followed by observers.

   This file is to be reviewed: the statement.

   [drop_unused_slots] (FlambdaUnusedSlotsSpec.v) removes value slots from
   the static sets of closures of a unit that projects none of them; that
   file states refinement for the unit run on its own and for the unit run
   from its imports. Here the unit and the unit without the slots are run
   from one continuation environment of observers that project none of the
   slots removed ([observers], FlambdaObserversSpec.v), from the static
   environment of the imports and the empty heap. A closure that the unit
   hands on may be a symbol bound to a static set, and what follows may
   project a slot of it that is kept.

   The conclusion is [refines] itself: what follows is the same term in the
   two runs and has no static set of closures, and no value changes, since
   a value does not hold what a symbol is bound to. With no continuation
   the statement is [drop_unused_slots_refines_imports_statement]. The
   proofs file derives [refines_under_observers] at the slots removed from
   [drop_unused_slots_refines_observed_statement].

   The README.md of middle_end/flambda2/rocq/ explains the terms observer,
   refines and run from its imports.

   The proofs are in FlambdaUnusedSlotsObservedProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaImportsSpec FlambdaUnusedSlotsSpec
  FlambdaObserversSpec.
Import ListNotations.

(* The unit without the slots [dropped] refines the unit, the two run from
   one continuation environment of observers that project none of
   [dropped], and from the static environment of the imports. *)
Definition drop_unused_slots_refines_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (dropped : list value_slot)
    (conts : cont_env) (e e' : expr),
    drop_unused_slots dropped e = Some e' ->
    observers dropped conts ->
    refines (State e [] conts (imports_statics imports) empty_heap no_reads)
      (State e' [] conts (imports_statics imports) empty_heap no_reads).
