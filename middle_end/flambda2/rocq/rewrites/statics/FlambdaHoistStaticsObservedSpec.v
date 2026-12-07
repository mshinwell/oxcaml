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


(* Hoisting closed static bindings keeps behaviour under observers.

   This file is to be reviewed: the statement.

   [hoist_statics] (FlambdaHoistStaticsSpec.v) binds first the closed
   static bindings of a unit: its code, and the symbols whose constants
   have a value in the empty environment ([is_hoisted]). That file states
   that, where [hoist_statics] answers, the unit and the unit with those
   bindings first behave alike run on their own, and run from their imports
   if the unit binds no name that the imports bind. Here the two units are
   run from their imports with one continuation environment of observers,
   and
   [hoist_statics_equivalent_observed_statement] says that they are then
   equivalent, under the same premise. With no continuation bound, it is
   [hoist_statics_equivalent_imports_statement].

   A unit may exit before it has executed all its static bindings, for
   example through its exception continuation. The unit with its bindings
   first may then have bound a symbol that the unit has not bound yet. An
   observer names no symbol, and the values that it is given hold only
   symbols that the unit had bound when it exited
   (FlambdaStaticsInScopeSpec.statics_bound_in_run_statement); the two
   static environments bind those symbols to the same thing.

   The README.md of middle_end/flambda2/rocq/ explains the terms observer,
   equivalent and run from its imports. The proofs are in
   FlambdaHoistStaticsObservedProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaWellFormedSpec FlambdaImportsSpec
  FlambdaHoistStaticsSpec FlambdaObserversSpec.
Import ListNotations.

(* If the unit binds no imported symbol and [conts] binds only observers,
   a successful [hoist_statics] gives an equivalent unit when both run
   from the imports with continuation environment [conts]. *)
Definition hoist_statics_equivalent_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (conts : cont_env)
    (u : unit_interface) (e e' : expr),
    hoist_statics u e = Some e' ->
    (* CR-someday mshinwell: [static_names_free_in] excludes a unit that
       binds a symbol that its imports bind, even where its run never
       reaches that binding. *)
    static_names_free_in (imports_statics imports) e = true ->
    (* CR-someday mshinwell: [observers] excludes every continuation that
       is not an observer. A handler that named a symbol could tell the
       two runs apart: a symbol that the unit has not bound yet may be
       bound in the second run only. *)
    observers [] conts ->
    equivalent (State e [] conts (imports_statics imports) empty_heap no_reads)
      (State e' [] conts (imports_statics imports) empty_heap no_reads).
