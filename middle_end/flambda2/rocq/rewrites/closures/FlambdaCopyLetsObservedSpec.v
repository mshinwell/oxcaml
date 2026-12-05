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


(* The copy of code for the sets of closures that a [Let] makes, in
   the form under observers.

   This file is to be reviewed: the statements.

   Where its tests pass, FlambdaCopyLetsSpec.copy_let_code binds a copy
   of the code that its guess names, under new code ids, and makes the
   closures of the chosen [Let]s of the copy. That file states it of
   the unit run on its own, as FlambdaSemanticsSpec.refines, which asks
   equal values and equal heaps at an exit. A closure holds its code
   ids. So the strict refinement need not hold where a handler follows
   the unit: the handler may read a closure of a [Let] that is changed,
   through a symbol that it is given, and exit with it.

   FlambdaObserversSpec.refines_under_observers asks less of an exit.
   It takes a list [slots] of value slots. For every continuation
   environment whose entries are observers of [slots], the two units
   are run with that one environment, and
   FlambdaObserversSpec.observed_refines relates the run of the first
   to the run of the second. An observer of [slots]
   (FlambdaObserversSpec.observer) is a way out, or a handler with no
   variable, no continuation and no recursive handler kept with it,
   whose body has no [Let_static], names no symbol and no code id, and
   projects none of [slots]. An exit of the first run is answered by
   an exit of the second by the same continuation, with as many
   values; where a value of either is a constant or a location, the
   two values at that place are equal; and the two heaps bind the same
   locations, in the same order. Two closures at one place are not
   compared, and neither are the cells of the two heaps. The second
   run ends only if the first exits or goes wrong; where the first
   goes wrong, nothing is asked. The statements here are of the unit
   and its copy in that relation, in that order.
   The proofs are in FlambdaCopyLetsObservedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaImportsSpec
  FlambdaObserversSpec FlambdaCopyCodeSpec FlambdaCopyLetsSpec.
Import ListNotations.

(* [refines_under_observers] holds of the unit [e] and
   [copy_let_code copy e], in that order, from the static environment
   of the imports, the empty heap and the empty read record, for every
   [copy], every list of imports and every [slots]. [copy_let_code]
   makes its own tests and gives [e] where one fails. *)
Definition copy_let_code_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (slots : list value_slot)
    (copy : let_copy) (e : expr),
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads e (copy_let_code copy e).

(* [refines_under_observers] holds of the unit [e] and the term that
   FlambdaCopyLetsSpec.with_let_copies makes of it with all the copies
   of a list, in that order, from the same start and for every
   [slots]. *)
Definition with_let_copies_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (slots : list value_slot)
    (copies : list let_copy) (e : expr),
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads e (with_let_copies copies e).
