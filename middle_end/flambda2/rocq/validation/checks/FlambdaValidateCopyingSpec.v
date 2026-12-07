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

(* The validation of the term before, with copies of code for some [Let]s.

   This file is to be reviewed: [lifted_steps], [copied_avoiding],
   [before_copied], [validate_unit_copying],
   [validate_unit_knowing_copying], [lifted_steps_free_in] and
   [before_copied_holds_from], which are extracted and run by the
   validation of middle_end/flambda2/tests/semantics/; and the
   statements. No function of another file of the model calls them:
   the test tool does.

   Where Simplify inlines a function that makes a set of closures by a [Let],
   it gives the set new code; most often the term before has that [Let] only
   in the code of the function. A lifting (FlambdaLiftSpec.v) turns some
   [Let]s into static bindings of symbols, and the rounds that follow it can
   inline the call and bring the [Let] out. So [before_copied] makes the
   loops of the term before as [validate_unit] does, then applies the
   liftings [Ls] with their rounds, the lifting [L] with no round, and the
   copies (FlambdaCopyLetsSpec.with_let_copies). [validate_unit_copying] and
   [validate_unit_knowing_copying] validate that term against the term after
   (FlambdaValidateSpec.v, FlambdaValidateKnowingSpec.v). The test tool
   guesses the liftings and the copies, which are not trusted.

   [before_copied] refines the term before run on its own, and so does a term
   after that either function accepts. Where the import tests of
   FlambdaValidateImportsSpec.v pass for the liftings
   ([before_copied_holds_from]) and for the verdict, both refinements hold of
   the terms run from the imports. Where the term before has closed code,
   renaming the terms, the loops and the liftings preserves each verdict,
   [before_copied_holds_from], and its conjunction with the test of the
   verdict. The proofs do not check which terms the tool passes or how it
   reports the verdicts (rocq/TRUST-LEDGER.md). The README.md of
   middle_end/flambda2/rocq/ explains the terms used here. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaBindersSpec
  FlambdaWellFormedSpec
  FlambdaUnusedStaticsSpec FlambdaLoopifySpec FlambdaStubCallsSpec
  FlambdaNeverReturnsSpec FlambdaLiftSpec FlambdaCopyLetsSpec
  FlambdaValidateSpec FlambdaValidatorEquivarianceSpec
  FlambdaValidateKnowingSpec FlambdaImportsSpec
  FlambdaValidateImportsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The term that is given the copies                                        *)
(* ======================================================================== *)

(* The liftings [Ls] in turn, each followed by its rounds:
   FlambdaValidateSpec.lifted_in_turn without what that function does
   after the last lifting. *)
Fixpoint lifted_steps (rounds : nat) (avoid : list continuation)
    (Ls : list lifting) (kept : list code_id) (e : expr) : expr :=
  match Ls with
  | [] => e
  | L :: Ls =>
    lifted_steps rounds avoid Ls kept
      (normalise_lifted_own (made_closures_called L) (own_closures_known L)
         rounds avoid kept (with_lifting L e))
  end.

(* The continuations that the rounds of [lifted_steps] avoid when they
   make names: those of the units of all the liftings and of the loops,
   which the validation uses later and the term need not mention. *)
Definition copied_avoiding (G : loopified) (Ls : list lifting) (L : lifting)
    (Ls' : list lifting) : list continuation :=
  unit_continuations (Ls ++ L :: Ls') ++ map snd G.

(* The term before with its loops made as [validate_unit] makes them,
   then the liftings [Ls] with their rounds, the lifting [L] with no
   round, and the copies, at paths of the term that [L] gives. *)
Definition before_copied (rounds : nat) (G : loopified) (Ls : list lifting)
    (L : lifting) (copies : list let_copy) (Ls' : list lifting)
    (kept : list code_id) (before : expr) : expr :=
  with_let_copies copies
    (with_lifting L
       (lifted_steps rounds (copied_avoiding G Ls L Ls') Ls kept
          (loopify_unit G (cut_returns [] (demote_full_stub_calls before))))).

(* ======================================================================== *)
(* The two validations                                                      *)
(* ======================================================================== *)

(* FlambdaValidateSpec.validate_unit of [before_copied] and the term
   after, with the liftings [Ls']. *)
Definition validate_unit_copying (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (L : lifting) (copies : list let_copy) (Ls' : list lifting)
    (kept : list code_id) (before after : expr) : validation :=
  validate_unit rounds unused slots G Ls' kept
    (before_copied rounds G Ls L copies Ls' kept before) after.

(* The same with FlambdaValidateKnowingSpec.validate_unit_knowing. *)
Definition validate_unit_knowing_copying (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (L : lifting) (copies : list let_copy) (Ls' : list lifting)
    (kept : list code_id) (before after : expr) : validation :=
  validate_unit_knowing rounds unused slots G Ls' kept
    (before_copied rounds G Ls L copies Ls' kept before) after.

(* ======================================================================== *)
(* The tests from the imports                                               *)
(* ======================================================================== *)

(* The tests of FlambdaValidateImportsSpec.lifted_free_in, for the
   liftings as [lifted_steps] applies them: for each, [lifting_free_in]
   of the term that it is applied to, and [normalise_lifted_own_free_in]
   of the term that the lifting gives. *)
Fixpoint lifted_steps_free_in (statics : static_env) (rounds : nat)
    (avoid : list continuation) (Ls : list lifting) (kept : list code_id)
    (e : expr) : bool :=
  match Ls with
  | [] => true
  | L :: Ls =>
    lifting_free_in statics L e
    && normalise_lifted_own_free_in statics (made_closures_called L)
         (own_closures_known L) rounds avoid kept (with_lifting L e)
    && lifted_steps_free_in statics rounds avoid Ls kept
         (normalise_lifted_own (made_closures_called L)
            (own_closures_known L) rounds avoid kept (with_lifting L e))
  end.

(* [lifted_steps_free_in] of [Ls], and [lifting_free_in] of [L] at the
   term that [before_copied] applies it to. As in
   FlambdaValidateImportsSpec.lifted_holds_from, nothing is asked for
   the loops, and nothing is asked for the copies. *)
(* CR-someday mshinwell: [before_copied_holds_from] is sufficient, not
   necessary: it rejects some units that may still refine the unit they
   came from, run from its imports. *)
Definition before_copied_holds_from (statics : static_env) (rounds : nat)
    (G : loopified) (Ls : list lifting) (L : lifting) (Ls' : list lifting)
    (kept : list code_id) (before : expr) : bool :=
  let avoid := copied_avoiding G Ls L Ls' in
  let looped :=
    loopify_unit G (cut_returns [] (demote_full_stub_calls before))
  in
  lifted_steps_free_in statics rounds avoid Ls kept looped
  && lifting_free_in statics L (lifted_steps rounds avoid Ls kept looped).

(* ======================================================================== *)
(* The statements: refinement                                               *)
(* ======================================================================== *)

(* [lifted_steps] refines the unit run on its own, whatever the liftings
   and the continuations to avoid: a lifting whose tests fail is not
   made. *)
Definition lifted_steps_program_refines_statement : Prop :=
  ∀ (rounds : nat) (avoid : list continuation) (Ls : list lifting)
    (kept : list code_id) (e : expr),
    program_refines e (lifted_steps rounds avoid Ls kept e).

(* [before_copied] refines the term before run on its own. *)
Definition before_copied_program_refines_statement : Prop :=
  ∀ (rounds : nat) (G : loopified) (Ls : list lifting) (L : lifting)
    (copies : list let_copy) (Ls' : list lifting) (kept : list code_id)
    (before : expr),
    program_refines before
      (before_copied rounds G Ls L copies Ls' kept before).

(* A term after that [validate_unit_copying] accepts refines the term
   before, run on its own. *)
Definition validate_unit_copying_sound_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (L : lifting)
    (copies : list let_copy) (Ls' : list lifting) (kept : list code_id)
    (before after : expr),
    validate_unit_copying rounds unused slots G Ls L copies Ls' kept before
      after
    <> Not_validated ->
    program_refines before after.

Definition validate_unit_knowing_copying_sound_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (L : lifting)
    (copies : list let_copy) (Ls' : list lifting) (kept : list code_id)
    (before after : expr),
    validate_unit_knowing_copying rounds unused slots G Ls L copies Ls' kept
      before after
    <> Not_validated ->
    program_refines before after.

(* Where [before_copied_holds_from] passes at the static environment of
   the imports, [before_copied] refines the term before, each run from
   those imports. *)
Definition before_copied_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat) (G : loopified)
    (Ls : list lifting) (L : lifting) (copies : list let_copy)
    (Ls' : list lifting) (kept : list code_id) (before : expr),
    before_copied_holds_from (imports_statics imports) rounds G Ls L Ls' kept
      before
    = true ->
    unit_refines imports before
      (before_copied rounds G Ls L copies Ls' kept before).

(* Where [before_copied_holds_from] passes, and the test of the verdict
   (FlambdaValidateImportsSpec.verdict_holds_from) accepts the verdict
   of [validate_unit_copying], both at the static environment of the
   imports, the term after refines the term before, each run from those
   imports. *)
Definition validate_unit_copying_verdict_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (L : lifting) (copies : list let_copy)
    (Ls' : list lifting) (kept : list code_id) (before after : expr),
    before_copied_holds_from (imports_statics imports) rounds G Ls L Ls' kept
      before
    = true ->
    verdict_holds_from (imports_statics imports) rounds unused slots G Ls'
      kept (before_copied rounds G Ls L copies Ls' kept before) after
      (validate_unit_copying rounds unused slots G Ls L copies Ls' kept
         before after)
    = true ->
    unit_refines imports before after.

(* The same for [validate_unit_knowing_copying]. *)
Definition validate_unit_knowing_copying_verdict_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (L : lifting) (copies : list let_copy)
    (Ls' : list lifting) (kept : list code_id) (before after : expr),
    before_copied_holds_from (imports_statics imports) rounds G Ls L Ls' kept
      before
    = true ->
    verdict_knowing_holds_from (imports_statics imports) rounds unused slots
      G Ls' kept (before_copied rounds G Ls L copies Ls' kept before) after
      (validate_unit_knowing_copying rounds unused slots G Ls L copies Ls'
         kept before after)
    = true ->
    unit_refines imports before after.

(* ======================================================================== *)
(* The statements: under renaming                                           *)
(* ======================================================================== *)

(* The copies keep scope: they make no name and bind only code. *)
Definition with_let_copies_keeps_scope_statement : Prop :=
  ∀ copies : list let_copy, keeps_scope (with_let_copies copies).

(* [lifted_steps] keeps scope. *)
Definition lifted_steps_keeps_scope_statement : Prop :=
  ∀ (rounds : nat) (avoid : list continuation) (kept : list code_id)
    (Ls : list lifting),
    keeps_scope (lifted_steps rounds avoid Ls kept).

(* [lifted_steps] commutes with renaming up to the names that the rounds
   make, where the continuations to avoid include the two of the unit of
   each lifting. This is the form of FlambdaValidatorEquivarianceSpec
   .lifted_in_turn_equivariant_up_to_statement: the term may be under a
   renaming [r1] that does to its free names and to the continuations to
   avoid what [r] does. *)
Definition lifted_steps_equivariant_up_to_statement : Prop :=
  ∀ (r : renaming) (rounds : nat) (avoid : list continuation)
    (kept : list code_id) (Ls : list lifting),
    (∀ L : lifting,
      In L Ls ->
      among (unit_return (lifting_unit L)) avoid = true
      ∧ among (unit_exn (lifting_unit L)) avoid = true) ->
    ∀ (r1 : renaming) (e : expr),
      (* CR-someday mshinwell: [code_closed e] here, and [code_closed before]
         in the six statements below, leave out a term whose code is open. *)
      code_closed e = true ->
      renames_alike r r1 e ->
      rename_conts_alike r r1 avoid ->
      ∃ r' : renaming,
        renames_alike r r' (lifted_steps rounds avoid Ls kept e)
        ∧ rename_conts_alike r r' avoid
        ∧ lifted_steps rounds (map (rename_continuation r) avoid)
            (map (rename_lifting r) Ls) kept (rename_expr r1 e)
          = rename_expr r' (lifted_steps rounds avoid Ls kept e).

Definition before_copied_keeps_scope_statement : Prop :=
  ∀ (rounds : nat) (G : loopified) (Ls : list lifting) (L : lifting)
    (copies : list let_copy) (Ls' : list lifting) (kept : list code_id),
    keeps_scope (before_copied rounds G Ls L copies Ls' kept).

(* If the term before has closed code, then on renaming the term, the
   loops and the liftings, [before_copied] gives its result under a
   second renaming, which does to the free names of that result, and to
   the continuations of [copied_avoiding], what the first does. *)
Definition before_copied_renamed_statement : Prop :=
  ∀ (r : renaming) (rounds : nat) (G : loopified) (Ls : list lifting)
    (L : lifting) (copies : list let_copy) (Ls' : list lifting)
    (kept : list code_id) (before : expr),
    code_closed before = true ->
    ∃ r' : renaming,
      renames_alike r r'
        (before_copied rounds G Ls L copies Ls' kept before)
      ∧ rename_conts_alike r r' (copied_avoiding G Ls L Ls')
      ∧ before_copied rounds (rename_loopified r G)
          (map (rename_lifting r) Ls) (rename_lifting r L) copies
          (map (rename_lifting r) Ls') kept (rename_expr r before)
        = rename_expr r'
            (before_copied rounds G Ls L copies Ls' kept before).

(* Each of the two functions answers the same on a pair of terms and on
   the pair renamed, with the loops and the liftings renamed too, where
   the code of the term before is closed. The copies are not renamed:
   they name only code ids, symbols and paths. *)
Definition validate_unit_copying_equivariant_statement : Prop :=
  ∀ (r : renaming) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (L : lifting) (copies : list let_copy) (Ls' : list lifting)
    (kept : list code_id) (before after : expr),
    code_closed before = true ->
    validate_unit_copying rounds unused slots (rename_loopified r G)
      (map (rename_lifting r) Ls) (rename_lifting r L) copies
      (map (rename_lifting r) Ls') kept (rename_expr r before)
      (rename_expr r after)
    = validate_unit_copying rounds unused slots G Ls L copies Ls' kept
        before after.

Definition validate_unit_knowing_copying_equivariant_statement : Prop :=
  ∀ (r : renaming) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (L : lifting) (copies : list let_copy) (Ls' : list lifting)
    (kept : list code_id) (before after : expr),
    code_closed before = true ->
    validate_unit_knowing_copying rounds unused slots (rename_loopified r G)
      (map (rename_lifting r) Ls) (rename_lifting r L) copies
      (map (rename_lifting r) Ls') kept (rename_expr r before)
      (rename_expr r after)
    = validate_unit_knowing_copying rounds unused slots G Ls L copies Ls'
        kept before after.

(* ======================================================================== *)
(* The statements: the tests from the imports, under renaming               *)
(* ======================================================================== *)

(* Where the term before has closed code, renaming it, the loops and the
   liftings preserves [before_copied_holds_from]. The static environment
   is not renamed: a renaming moves no symbol and no code id. *)
Definition before_copied_holds_from_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (rounds : nat) (G : loopified)
    (Ls : list lifting) (L : lifting) (Ls' : list lifting)
    (kept : list code_id) (before : expr),
    code_closed before = true ->
    before_copied_holds_from statics rounds (rename_loopified r G)
      (map (rename_lifting r) Ls) (rename_lifting r L)
      (map (rename_lifting r) Ls') kept (rename_expr r before)
    = before_copied_holds_from statics rounds G Ls L Ls' kept before.

(* When the term before has closed code, renaming both terms, the loops
   and the liftings preserves the conjunction of [before_copied_holds_from]
   and the test of the verdict of [validate_unit_copying]. *)
Definition validate_unit_copying_holds_from_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (L : lifting) (copies : list let_copy) (Ls' : list lifting)
    (kept : list code_id) (before after : expr),
    code_closed before = true ->
    before_copied_holds_from statics rounds (rename_loopified r G)
      (map (rename_lifting r) Ls) (rename_lifting r L)
      (map (rename_lifting r) Ls') kept (rename_expr r before)
    && verdict_holds_from statics rounds unused slots (rename_loopified r G)
         (map (rename_lifting r) Ls') kept
         (before_copied rounds (rename_loopified r G)
            (map (rename_lifting r) Ls) (rename_lifting r L) copies
            (map (rename_lifting r) Ls') kept (rename_expr r before))
         (rename_expr r after)
         (validate_unit_copying rounds unused slots (rename_loopified r G)
            (map (rename_lifting r) Ls) (rename_lifting r L) copies
            (map (rename_lifting r) Ls') kept (rename_expr r before)
            (rename_expr r after))
    = before_copied_holds_from statics rounds G Ls L Ls' kept before
      && verdict_holds_from statics rounds unused slots G Ls' kept
           (before_copied rounds G Ls L copies Ls' kept before) after
           (validate_unit_copying rounds unused slots G Ls L copies Ls' kept
              before after).

(* The same for [validate_unit_knowing_copying]. *)
Definition validate_unit_knowing_copying_holds_from_equivariant_statement : Prop
  :=
  ∀ (r : renaming) (statics : static_env) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (L : lifting) (copies : list let_copy) (Ls' : list lifting)
    (kept : list code_id) (before after : expr),
    code_closed before = true ->
    before_copied_holds_from statics rounds (rename_loopified r G)
      (map (rename_lifting r) Ls) (rename_lifting r L)
      (map (rename_lifting r) Ls') kept (rename_expr r before)
    && verdict_knowing_holds_from statics rounds unused slots
         (rename_loopified r G) (map (rename_lifting r) Ls') kept
         (before_copied rounds (rename_loopified r G)
            (map (rename_lifting r) Ls) (rename_lifting r L) copies
            (map (rename_lifting r) Ls') kept (rename_expr r before))
         (rename_expr r after)
         (validate_unit_knowing_copying rounds unused slots
            (rename_loopified r G) (map (rename_lifting r) Ls)
            (rename_lifting r L) copies (map (rename_lifting r) Ls') kept
            (rename_expr r before) (rename_expr r after))
    = before_copied_holds_from statics rounds G Ls L Ls' kept before
      && verdict_knowing_holds_from statics rounds unused slots G Ls' kept
           (before_copied rounds G Ls L copies Ls' kept before) after
           (validate_unit_knowing_copying rounds unused slots G Ls L copies
              Ls' kept before after).
