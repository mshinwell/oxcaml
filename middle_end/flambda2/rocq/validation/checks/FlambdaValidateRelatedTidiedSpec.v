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

(* The second check of a unit, asked of the two units after three
   rewrites of each: FlambdaExpandSetsSpec.expand_sets,
   FlambdaNormaliseSpec.drop_deleted_code and
   FlambdaForgetVersionsSpec.forget_versions, in that order.

   This file is to be reviewed: [tidied_for_related],
   [validate_unit_related_tidied], and the statements.
   [validate_unit_related_tidied] is not extracted, and no tool runs
   it.

   FlambdaValidateRelatedSpec.validate_unit_related compares a term
   made from the unit before with a term made from the unit after. The
   comparison lets bound names differ, and lets the binders of the
   first term state more of their parameters, and its code more of its
   results, than those of the second. Three differences between the
   two units can prevent a match, though the machine sees none of the
   three:
   - one unit binds the closures of a set at once, with
     [Let_set_of_closures], where a lifting of the check expects a
     [Let] of a closure;
   - one term compared declares a code id deleted
     ([Bind_deleted_code]) and the other has no binding of it;
   - the code of one term compared states the code of which it is a
     newer version (FlambdaModel.cm_newer_version_of) and the code of
     the other states none, or another.
   A unit and the unit that Simplify returns for it may differ in all
   three: the unit given binds the closures of a set at once, and the
   unit returned has new code for a function, which states the old code
   as its older version, and declares the old code deleted.

   The tree has a rewrite for each, and each gives a term that is
   equivalent to its term under all environments: [expand_sets],
   [drop_deleted_code] and [forget_versions]. [tidied_for_related] is
   the three in that order; its comment says which bindings each
   rewrite leaves as they are. Where the code of one of the two units
   given is not closed (FlambdaBindersSpec.code_closed),
   [validate_unit_related_tidied] answers [Not_related]; otherwise it
   asks [validate_unit_related] of the two units tidied. The two
   statements about the check have the premise that it answers
   [Related_once_lifted], and no premise that code is closed.

   The two conclusions are of the two units given, and not of the two
   tidied. They are those that FlambdaValidateRelatedSpec.v states of
   [validate_unit_related], and go from the unit before to the unit
   after. The class is every observer of the value slots [slots] that
   the check is given to remove (FlambdaObserversSpec.observer): a way
   out, or a handler with no variable, no continuation and no recursive
   handler kept with it, whose body has no [Let_static], names no
   symbol and no code id, and projects none of [slots].
   - Where the check answers [Related_once_lifted]: for every
     continuation environment of observers of [slots],
     FlambdaObserversSpec.observed_refines relates the run of the unit
     before to the run of the unit after, both with that continuation
     environment, no variable bindings, the static environment of the
     imports, the empty heap and the empty read record.
   - Where the check answers [Related_once_lifted]: the unit after
     refines the unit before at FlambdaObserversSpec.worlds_observed of
     [slots], each unit run on its own from the static environment of
     the imports. The comment of the statement says what that asks.
   In both, where the run of the unit before goes wrong, nothing is
   asked of the unit after.

   The laws of renaming of the check are in
   FlambdaValidateRelatedTidiedRenameSpec.v. The proofs are in
   FlambdaValidateRelatedTidiedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaBindersSpec
  FlambdaNormaliseSpec FlambdaExpandSetsSpec FlambdaForgetVersionsSpec
  FlambdaUnusedStaticsSpec FlambdaLoopifySpec FlambdaLiftSpec
  FlambdaImportsSpec FlambdaExitWorldSpec FlambdaObserversSpec
  FlambdaValidateRelatedSpec.
Import ListNotations.

(* ======================================================================== *)
(* A unit tidied                                                            *)
(* ======================================================================== *)

(* The three rewrites, one after another. [expand_sets] writes a
   [Let_set_of_closures] as the [Let]s of its closures, where its
   variables are distinct and FlambdaClosureTermsSpec.let_closures gives
   such a term; it does not go into code that is bound in the body of
   code.
   [drop_deleted_code] removes the declarations of deleted code that
   are outside code and outside the handlers of recursive
   continuations, and a [Let_static] that then binds nothing.
   [forget_versions] makes every piece of code of the term state no
   older version. *)
Definition tidied_for_related (e : expr) : expr :=
  forget_versions (drop_deleted_code (expand_sets e)).

(* The term and the term tidied are equivalent under all environments.
   The statement has no premise. *)
Definition tidied_for_related_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (tidied_for_related e).

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* [validate_unit_related] of the two units tidied, with the same
   arguments, where the code of the two units given is closed, and
   [Not_related] where it is not. [Ls] is given to
   [validate_unit_related] as it is. Each lifting reads its paths in
   the term that it is applied to; the first is applied to the term
   that [validate_unit_related] makes of the unit before tidied, and
   not to the unit given. *)
Definition validate_unit_related_tidied
    (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr)
    : related_validation :=
  if code_closed before && code_closed after
  then
    validate_unit_related imports rounds unused slots G Ls kept
      (tidied_for_related before) (tidied_for_related after)
  else Not_related.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* Where the check answers [Related_once_lifted],
   FlambdaObserversSpec.refines_under_observers at [slots] holds from
   the unit before to the unit after, from the static environment of
   the imports, the empty heap and the empty read record: for every
   continuation environment whose entries are observers of [slots],
   the two units given run with that continuation environment and no
   variable bindings, and FlambdaObserversSpec.observed_refines relates
   the run of the unit before to the run of the unit after. *)
Definition validate_unit_related_tidied_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    validate_unit_related_tidied imports rounds unused slots G Ls kept before
      after
    = Related_once_lifted ->
    refines_under_observers slots (imports_statics imports) empty_heap no_reads
      before after.

(* Where the check answers [Related_once_lifted], the unit after
   refines the unit before with the worlds of two exits related by
   FlambdaObserversSpec.worlds_observed at [slots]
   (FlambdaExitWorldSpec.refines_world), each of the two units given
   run on its own from the static environment of the imports, the
   empty heap and the empty read record. Where, besides, the unit
   before exits on that run, the unit after has an exit by the same
   continuation such that, for every observer of [slots],
   [observed_refines] relates the result of the observer applied in
   the world of the first exit to its result applied in the world of
   the second. Where the check answers [Related_once_lifted] and the
   unit after exits or goes wrong on that run, the unit before exits
   or goes wrong. *)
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
