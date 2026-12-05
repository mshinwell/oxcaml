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


(* The second check of a unit, with a renaming of symbols and of code
   ids given: the check of FlambdaValidateRelatedTidiedSpec.v, asked of
   the unit before and of the unit after with its symbols and code ids
   renamed.

   This file is to be reviewed: [fixes_imports],
   [validate_unit_related_renamed], and the statements.
   [validate_unit_related_renamed] is not extracted, and no tool runs
   it.

   FlambdaValidateRelatedTidiedSpec.validate_unit_related_tidied
   compares a term made from the unit before with a term made from the
   unit after. The comparison lets the variables and the continuations
   that the two terms bind differ. It compares symbols and code ids by
   equality, those that the terms bind among them.

   The caller gives [validate_unit_related_renamed] a renaming [r] of
   symbols and of code ids (FlambdaStaticNamesSpec.static_renaming).
   Where [r] fixes each symbol of the imports, the check asks
   [validate_unit_related_tidied] of the unit before and of
   [relabel_expr r] of the unit after
   (FlambdaStaticNamesSpec.relabel_expr), with the other arguments as
   they are given. Where [r] moves a symbol of the imports, it answers
   [Not_related].

   The two statements of soundness have the premise that the check
   answers [Related_once_lifted], and no premise on the renaming.
   Their conclusions are of the two units given: the unit after is the
   unit as it is given, and not that unit renamed. They go from the
   unit before to the unit after. The class is every observer of the
   value slots [slots] that the check is given to remove
   (FlambdaObserversSpec.observer): a way out, or a handler with no
   variable, no continuation and no recursive handler kept with it,
   whose body has no [Let_static], names no symbol and no code id, and
   projects none of [slots].
   - Where the check answers [Related_once_lifted]: for every
     continuation environment of observers of [slots],
     FlambdaObserversSpec.observed_refines relates the run of the unit
     before to the run of the unit after, both with that continuation
     environment, no variable bindings, the static environment of the
     imports, the empty heap and the empty read record.
   - Where the check answers [Related_once_lifted], with each unit run
     on its own from the static environment of the imports, the empty
     heap and the empty read record: each exit of the unit before has
     an exit of the unit after by the same continuation such that, for
     every observer of [slots], [observed_refines] relates the result
     of the observer applied in the world of the first exit to its
     result applied in the world of the second; and the unit after
     exits or goes wrong only if the unit before exits or goes wrong.

   The laws of renaming of the check are in
   FlambdaValidateRelatedRenamedRenameSpec.v. The proofs are in
   FlambdaValidateRelatedRenamedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaUnusedStaticsSpec
  FlambdaLoopifySpec FlambdaLiftSpec FlambdaImportsSpec FlambdaExitWorldSpec
  FlambdaObserversSpec FlambdaStaticNamesSpec FlambdaValidateRelatedSpec
  FlambdaValidateRelatedTidiedSpec.
Import ListNotations.

(* ======================================================================== *)
(* The test of the renaming                                                 *)
(* ======================================================================== *)

(* The test is true exactly when [r] takes each symbol of the list of
   imports to itself ([fixes_imports_iff_statement]). The class of an
   import and the permutation of code ids are not read: [r] may move a
   symbol that the list does not have, and any code id. *)
Definition fixes_imports (r : static_renaming)
    (imports : list (symbol * import_class)) : bool :=
  forallb (fun s : symbol => Pos.eqb (relabel_symbol r s) s)
    (map fst imports).

Definition fixes_imports_iff_statement : Prop :=
  ∀ (r : static_renaming) (imports : list (symbol * import_class)),
    fixes_imports r imports = true
    <-> ∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* [validate_unit_related_tidied] of the unit before and of the unit
   after renamed by [r], with the same arguments, where [r] fixes each
   symbol of the imports, and [Not_related] where it does not. [G],
   [Ls] and [kept] are given to [validate_unit_related_tidied] as they
   are. FlambdaValidateRelatedSpec.validate_unit_related applies [G]
   and the liftings of [Ls] to the term that it makes from the unit
   before; each lifting reads its paths in the term made so far. It
   gives [kept] to the rewrites of both sides; on the side of the unit
   after, the code ids of [kept] are read in the unit after renamed. *)
Definition validate_unit_related_renamed (r : static_renaming)
    (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr)
    : related_validation :=
  if fixes_imports r imports
  then
    validate_unit_related_tidied imports rounds unused slots G Ls kept before
      (relabel_expr r after)
  else Not_related.

(* At the renaming that moves nothing, the check is
   [validate_unit_related_tidied]. *)
Definition validate_unit_related_renamed_identity_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    validate_unit_related_renamed identity_static_renaming imports rounds
      unused slots G Ls kept before after
    = validate_unit_related_tidied imports rounds unused slots G Ls kept
        before after.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* Where the check answers [Related_once_lifted], at any renaming [r],
   FlambdaObserversSpec.refines_under_observers at [slots] holds from
   the unit before to the unit after, from the static environment of
   the imports, the empty heap and the empty read record: for every
   continuation environment whose entries are observers of [slots],
   the two units given run with that continuation environment and no
   variable bindings, and FlambdaObserversSpec.observed_refines relates
   the run of the unit before to the run of the unit after. The unit
   after is the unit given, and not that unit renamed. *)
Definition validate_unit_related_renamed_under_observers_statement : Prop :=
  ∀ (r : static_renaming) (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr),
    validate_unit_related_renamed r imports rounds unused slots G Ls kept
      before after
    = Related_once_lifted ->
    refines_under_observers slots (imports_statics imports) empty_heap no_reads
      before after.

(* Where the check answers [Related_once_lifted], at any renaming [r],
   the unit after refines the unit before with the worlds of two exits
   related by FlambdaObserversSpec.worlds_observed at [slots]
   (FlambdaExitWorldSpec.refines_world), each of the two units given
   run on its own from the static environment of the imports, the
   empty heap and the empty read record. Where the check answers
   [Related_once_lifted] and the unit before exits on that run, the
   unit after has an exit by the same continuation such that, for
   every observer of [slots], [observed_refines] relates the result of
   the observer applied in the world of the first exit to its result
   applied in the world of the second. Where the check answers
   [Related_once_lifted] and the unit after exits or goes wrong on
   that run, the unit before exits or goes wrong. The unit after is
   the unit given, and not that unit renamed. *)
Definition validate_unit_related_renamed_sound_statement : Prop :=
  ∀ (r : static_renaming) (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr),
    validate_unit_related_renamed r imports rounds unused slots G Ls kept
      before after
    = Related_once_lifted ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).
