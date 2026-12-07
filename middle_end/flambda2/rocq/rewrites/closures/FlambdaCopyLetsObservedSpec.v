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


(* The copy of code for the sets of closures of [Let]s, under observers.

   Where its tests pass, [copy_let_code] (FlambdaCopyLetsSpec.v) binds a
   copy of code under new code ids, and the chosen [Let]s make their
   closures of the copy. A closure holds its code ids, so [refines] need not
   hold where a handler follows the unit: the handler may read a changed
   closure through a symbol that it is given, and exit with it. The
   statements here use [refines_under_observers] (FlambdaObserversSpec.v)
   instead: for every continuation environment of observers of a list
   [slots] of value slots, [observed_refines] relates the run of the unit to
   the run of the copy. The README.md of middle_end/flambda2/rocq/ explains
   the terms observer and refinement. The proofs are in
   FlambdaCopyLetsObservedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaImportsSpec
  FlambdaObserversSpec FlambdaCopyCodeSpec FlambdaCopyLetsSpec.
Import ListNotations.

(* [refines_under_observers] relates [e] to [copy_let_code copy e] with the
   static environment of the imports, an empty heap and an empty read record.
   If a check of [copy_let_code] fails, it returns [e]. *)
Definition copy_let_code_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (slots : list value_slot)
    (copy : let_copy) (e : expr),
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads e (copy_let_code copy e).

(* This states the same of [with_let_copies], which applies the copies of a
   list in turn. *)
Definition with_let_copies_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (slots : list value_slot)
    (copies : list let_copy) (e : expr),
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads e (with_let_copies copies e).
