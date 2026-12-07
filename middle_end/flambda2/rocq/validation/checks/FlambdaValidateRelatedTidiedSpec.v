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

(* This file asks the second check of a unit of the two units once tidied.

   [validate_unit_related] (FlambdaValidateRelatedSpec.v) compares terms
   made from the two units. Bound names may differ, and the first term may
   state more of the subkinds of parameters and results than the second.
   Three differences that the machine does not see can prevent a match,
   and a unit and the unit that Simplify returns for it may differ in all
   three. First, one unit binds the closures of a set at once, with
   [Let_set_of_closures], where a lifting expects the [Let] of a closure.
   Second, one declares a code id deleted ([Bind_deleted_code]) and the
   other does not bind it. Third, the code of one states the code of which
   it is a newer version ([cm_newer_version_of]) and the code of the other
   states none, or another. [tidied_for_related] applies a rewrite for
   each, and gives a term equivalent to its term under all environments.

   [validate_unit_related_tidied] answers [Not_related] where the code of
   either unit is not closed, and otherwise asks [validate_unit_related]
   of the two units tidied. It is not extracted, and no tool runs it. The
   two statements are about the two units given, run from the static
   environment of the imports, and about the observers of the value slots
   [slots] that the check is given to remove. The README.md of
   middle_end/flambda2/rocq/ explains the terms refines, observer and run
   on its own. The laws of renaming of the check are in
   FlambdaValidateRelatedTidiedRenameSpec.v, and the proofs in
   FlambdaValidateRelatedTidiedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaBindersSpec
  FlambdaNormaliseSpec FlambdaExpandSetsSpec FlambdaForgetVersionsSpec
  FlambdaUnusedStaticsSpec FlambdaLoopifySpec FlambdaLiftSpec
  FlambdaImportsSpec FlambdaExitWorldSpec FlambdaObserversSpec
  FlambdaValidateRelatedSpec.
Import ListNotations.

(* ======================================================================== *)
(* A unit tidied                                                            *)
(* ======================================================================== *)

(* [expand_sets] writes a [Let_set_of_closures] as the [Let]s of its
   closures where its variables are distinct and [let_closures] gives such
   a term, except in code bound in the body of code. [drop_deleted_code]
   removes the declarations of deleted code outside code and outside the
   handlers of recursive continuations, and a [Let_static] left with no
   binding. [forget_versions] makes all code state no older version. *)
Definition tidied_for_related (e : expr) : expr :=
  forget_versions (drop_deleted_code (expand_sets e)).

(* A term and the term tidied are equivalent under all environments. *)
Definition tidied_for_related_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (tidied_for_related e).

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* The check passes [Ls] unchanged. The first lifting starts from the term
   that [validate_unit_related] prepares from the tidied unit before. *)
Definition validate_unit_related_tidied
    (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr)
    : related_validation :=
  (* CR-someday mshinwell: The check excludes pairs where the code of
     either original unit is not closed. *)
  if code_closed before && code_closed after
  then
    validate_unit_related imports rounds unused slots G Ls kept
      (tidied_for_related before) (tidied_for_related after)
  else Not_related.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* If the check answers [Related_once_lifted], [refines_under_observers]
   at [slots] holds from the unit before to the unit after: both run with
   the same continuation environment of observers, no variable bound, the
   static environment of the imports, the empty heap and the empty read
   record. *)
Definition validate_unit_related_tidied_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    validate_unit_related_tidied imports rounds unused slots G Ls kept before
      after
    = Related_once_lifted ->
    refines_under_observers slots (imports_statics imports) empty_heap no_reads
      before after.

(* If the check answers [Related_once_lifted], the unit after refines the
   unit before at [worlds_observed] of [slots] ([refines_world]), each run
   on its own from its imports. *)
Definition validate_unit_related_tidied_sound_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    validate_unit_related_tidied imports rounds unused slots G Ls kept before
      after
    = Related_once_lifted ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).
