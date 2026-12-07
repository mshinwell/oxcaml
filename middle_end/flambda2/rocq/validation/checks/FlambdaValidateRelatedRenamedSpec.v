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


(* The second check of a unit, up to a renaming of symbols and code ids.

   [validate_unit_related_tidied] (FlambdaValidateRelatedTidiedSpec.v)
   compares two terms up to the variables and continuations that they
   bind, but compares symbols and code ids, the bound ones included, by
   equality. [validate_unit_related_renamed] is given a renaming [r] of
   symbols and code ids ([static_renaming], FlambdaStaticNamesSpec.v).
   Where [r] fixes each symbol of the imports, it asks
   [validate_unit_related_tidied] of the unit before and of
   [relabel_expr r] of the unit after; otherwise it answers
   [Not_related]. It is not extracted, and no tool runs it.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   observer, world of an exit and run on its own from its imports.
   Where the check answers [Related_once_lifted], at any [r], two
   statements relate the unit before to the unit after as given, not
   renamed, for the observers of the value slots [slots] that the check
   is given to remove:
   - [validate_unit_related_renamed_under_observers_statement], under
     every continuation environment of such observers;
   - [validate_unit_related_renamed_sound_statement], each unit run on
     its own from its imports, at [worlds_observed].

   The laws of renaming of the check are in
   FlambdaValidateRelatedRenamedRenameSpec.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaUnusedStaticsSpec
  FlambdaLoopifySpec FlambdaLiftSpec FlambdaImportsSpec FlambdaExitWorldSpec
  FlambdaObserversSpec FlambdaStaticNamesSpec FlambdaValidateRelatedSpec
  FlambdaValidateRelatedTidiedSpec.
Import ListNotations.

(* ======================================================================== *)
(* The test of the renaming                                                 *)
(* ======================================================================== *)

(* The test is true exactly when [r] takes each symbol of the imports to
   itself ([fixes_imports_iff_statement]). *)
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

(* Where [r] fixes the symbols of the imports, the check asks
   [validate_unit_related_tidied] of the unit before and of the unit after
   renamed by [r]. The other arguments, [kept] included, are as given. *)
Definition validate_unit_related_renamed (r : static_renaming)
    (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr)
    : related_validation :=
  (* CR-someday mshinwell: The guard [fixes_imports] makes the check answer
     [Not_related] at a renaming that moves a symbol of the imports, whether
     or not either unit names that symbol. *)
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

(* Where the check answers [Related_once_lifted], [observed_refines] relates
   the run of the unit before to that of the unit after under every
   continuation environment of observers of [slots]. *)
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

(* Where the check answers [Related_once_lifted], [refines_world] at
   [worlds_observed slots] relates the unit before to the unit after, each
   run on its own from its imports. *)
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
