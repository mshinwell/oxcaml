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

(* The soundness of the check of regions, and its use for a run of Simplify.

   This file is to be reviewed: all of it. It adds nothing to the machine
   of regions, to the check or to [state_checked].
   FlambdaRegionsCheckSoundProofs.v proves its eleven statements.

   The check is [region_check] (FlambdaRegionsCheckSpec.v). The README.md
   of middle_end/flambda2/rocq/ explains the terms refinement, the
   validation, and the term before and the term after. The machine of
   regions (FlambdaRegionsSpec.v) is a step function beside [step] that
   also runs the primitives of regions; a run on it stops without a step
   when it comes to [Region_undefined]. Each statement assumes, of every
   term whose run on that machine it speaks of, that the term is one that
   [erase] is meant for ([erasable]), and that the symbols that the machine
   draws are none of the term or of the static environment, which holds no
   location ([region_names_fresh]).

   [region_check_sound_statement] says that the regions of a term that
   passes the check add no fault to it. Eight others are the two of
   FlambdaRegionsCheckSpec.v about a run of Simplify with the check of the
   term after in the place of their premise [regions_add_no_fault], and
   [refines_erased_related_statement] says that [refines] gives what two
   of them take in its place.

   It is not proved that the test tool reads the two terms of a unit,
   converts each once with its regions dropped and once with them kept,
   and calls on them the functions named by the first three premises of
   [validated_and_checked_safe_statement] (rocq/TRUST-LEDGER.md, entries
   "The check of regions" and "What the tool reports"). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaCompareSpec FlambdaUnusedStaticsSpec
  FlambdaLoopifySpec FlambdaLiftSpec FlambdaImportsSpec FlambdaValidateSpec
  FlambdaValidateImportsSpec FlambdaRegionsSpec FlambdaRegionsErasureSpec
  FlambdaRegionsCheckSpec FlambdaRegionsCheckedSpec.
Import ListNotations.

(* ======================================================================== *)
(* Statements                                                               *)
(* ======================================================================== *)

(* If every state of the run satisfies [reads_live] and [regions_given],
   and the run stops because [step] has no step, then the run of the term
   with its regions dropped goes wrong. A state that passes [state_checked]
   (FlambdaRegionsCheckedSpec.v) is proved to have both. *)
Definition no_plain_step_erased_statement : Prop :=
  ∀ (e : expr) (statics : static_env) (base : symbol) (fuel : nat),
    region_names_fresh base e statics = true ->
    erasable e statics = true ->
    (∀ (fuel' : nat) (rs : region_state),
       region_run fuel' (initial_region_state e statics base)
       = Region_step rs ->
       reads_live rs ∧ regions_given rs = true) ->
    region_run fuel (initial_region_state e statics base)
    = Region_undefined No_plain_step ->
    behaves (erased_initial_state e statics) Goes_wrong.

(* The check is sound: the regions of a term that passes it, with any
   certificate, add no fault to the term. *)
Definition region_check_sound_statement : Prop :=
  ∀ (cert : certificate) (statics : static_env) (base : symbol) (e : expr),
    region_check cert statics e = true ->
    region_names_fresh base e statics = true ->
    erasable e statics = true ->
    regions_add_no_fault e statics base.

(* This is [checked_after_safe_statement] with the check of the term
   after, with any certificate, in the place of its premise
   [regions_add_no_fault]: the term after, with its regions, never stops
   without a step. Its premise [refines] is not a verdict of the
   validation. *)
Definition refined_and_checked_safe_statement : Prop :=
  ∀ (cert : certificate) (statics : static_env) (base : symbol)
    (before after : expr),
    refines (erased_initial_state before statics)
      (erased_initial_state after statics) ->
    ~ behaves (erased_initial_state before statics) Goes_wrong ->
    region_check cert statics after = true ->
    region_names_fresh base after statics = true ->
    erasable after statics = true ->
    region_safe (initial_region_state after statics base).

(* [checked_exits_agree_statement] with the same change: an exit of the
   term before with its regions is an exit of the term after with its
   regions, through the same continuation, with values that
   [value_erased_if_usable] relates to the same values. *)
Definition refined_and_checked_exits_agree_statement : Prop :=
  ∀ (cert : certificate) (statics : static_env) (base : symbol)
    (before after : expr),
    region_names_fresh base before statics = true ->
    region_names_fresh base after statics = true ->
    erasable before statics = true ->
    erasable after statics = true ->
    refines (erased_initial_state before statics)
      (erased_initial_state after statics) ->
    ~ behaves (erased_initial_state before statics) Goes_wrong ->
    region_check cert statics after = true ->
    ∀ (fuel : nat) (k : continuation) (vs : list value) (rs : region_state),
      region_run fuel (initial_region_state before statics base)
      = Region_exit k vs rs ->
      ∃ (fuel' : nat) (ws : list value) (rs' : region_state)
        (us : list value),
        region_run fuel' (initial_region_state after statics base)
        = Region_exit k ws rs'
        ∧ Forall2 (value_erased_if_usable rs) vs us
        ∧ Forall2 (value_erased_if_usable rs') ws us.

(* Where the term after, with its regions dropped, goes wrong, the
   term before, with its regions dropped, does. *)
Definition erased_after_wrong_only_if_before (before after : expr)
    (statics : static_env) : Prop :=
  behaves (erased_initial_state after statics) Goes_wrong ->
  behaves (erased_initial_state before statics) Goes_wrong.

(* An exit of the term before, with its regions dropped, is matched by an
   exit of the term after, with its regions dropped, through the same
   continuation, and [R] holds of the values and heaps of the two exits. *)
Definition erased_exits_related
    (R : list value -> heap -> list value -> heap -> Prop)
    (before after : expr) (statics : static_env) : Prop :=
  ∀ (k : continuation) (vs : list value) (hp : heap),
    behaves (erased_initial_state before statics) (Exits k vs hp) ->
    ∃ (vs' : list value) (hp' : heap),
      behaves (erased_initial_state after statics) (Exits k vs' hp')
      ∧ R vs hp vs' hp'.

(* [refines] of the first states of the two terms with their regions
   dropped gives [erased_after_wrong_only_if_before] and
   [erased_exits_related], the second with equality of values and heaps
   for [R]. *)
Definition refines_erased_related_statement : Prop :=
  ∀ (statics : static_env) (before after : expr),
    refines (erased_initial_state before statics)
      (erased_initial_state after statics) ->
    erased_after_wrong_only_if_before before after statics
    ∧ erased_exits_related (fun vs hp vs' hp' => vs' = vs ∧ hp' = hp) before
        after statics.

(* This is [refined_and_checked_safe_statement] with
   [erased_after_wrong_only_if_before], the part of [refines] that it uses,
   in the place of [refines]. The first two premises together imply that
   the term after, with its regions dropped, does not go wrong. *)
Definition related_and_checked_safe_statement : Prop :=
  ∀ (cert : certificate) (statics : static_env) (base : symbol)
    (before after : expr),
    erased_after_wrong_only_if_before before after statics ->
    ~ behaves (erased_initial_state before statics) Goes_wrong ->
    region_check cert statics after = true ->
    region_names_fresh base after statics = true ->
    erasable after statics = true ->
    region_safe (initial_region_state after statics base).

(* This is [refined_and_checked_exits_agree_statement] with
   [erased_after_wrong_only_if_before] and [erased_exits_related] in the
   place of [refines], and with [R] relating two erased exits where that
   statement has one list of erased values. An exit of the term before
   with its regions is matched by one of the term after with its regions,
   through the same continuation; [value_erased_if_usable] relates the
   values of each to those of an exit of its term with its regions
   dropped, and [R] holds of these two erased exits. It is for a pass
   whose exits are compared by less than equality. *)
Definition related_and_checked_exits_statement : Prop :=
  ∀ (R : list value -> heap -> list value -> heap -> Prop)
    (cert : certificate) (statics : static_env) (base : symbol)
    (before after : expr),
    region_names_fresh base before statics = true ->
    region_names_fresh base after statics = true ->
    erasable before statics = true ->
    erasable after statics = true ->
    erased_exits_related R before after statics ->
    erased_after_wrong_only_if_before before after statics ->
    ~ behaves (erased_initial_state before statics) Goes_wrong ->
    region_check cert statics after = true ->
    ∀ (fuel : nat) (k : continuation) (vs : list value) (rs : region_state),
      region_run fuel (initial_region_state before statics base)
      = Region_exit k vs rs ->
      ∃ (fuel' : nat) (ws : list value) (rs' : region_state)
        (us us' : list value) (hp hp' : heap),
        region_run fuel' (initial_region_state after statics base)
        = Region_exit k ws rs'
        ∧ behaves (erased_initial_state before statics) (Exits k us hp)
        ∧ behaves (erased_initial_state after statics) (Exits k us' hp')
        ∧ Forall2 (value_erased_if_usable rs) vs us
        ∧ Forall2 (value_erased_if_usable rs') ws us'
        ∧ R us hp us' hp'.

(* This is [refined_and_checked_safe_statement] of a unit, at the static
   environment of its imports, with [unit_refines] of the two terms with
   their regions dropped ([erase]) in the place of [refines]. There the two
   are one proposition, as [erase_statics] leaves a static environment that
   has no code as it is. regions/REFINEMENT.md says how a statement about a
   pass is brought to this one and the next. *)
Definition unit_refined_and_checked_safe_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (cert : certificate)
    (base : symbol) (before after : expr),
    let statics := imports_statics imports in
    unit_refines imports (erase [] before) (erase [] after) ->
    ~ behaves (erased_initial_state before statics) Goes_wrong ->
    region_check cert statics after = true ->
    region_names_fresh base after statics = true ->
    erasable after statics = true ->
    region_safe (initial_region_state after statics base).

(* This is [refined_and_checked_exits_agree_statement] of a unit with its
   imports, in the same way. *)
Definition unit_refined_and_checked_exits_agree_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (cert : certificate)
    (base : symbol) (before after : expr),
    let statics := imports_statics imports in
    region_names_fresh base before statics = true ->
    region_names_fresh base after statics = true ->
    erasable before statics = true ->
    erasable after statics = true ->
    unit_refines imports (erase [] before) (erase [] after) ->
    ~ behaves (erased_initial_state before statics) Goes_wrong ->
    region_check cert statics after = true ->
    ∀ (fuel : nat) (k : continuation) (vs : list value) (rs : region_state),
      region_run fuel (initial_region_state before statics base)
      = Region_exit k vs rs ->
      ∃ (fuel' : nat) (ws : list value) (rs' : region_state)
        (us : list value),
        region_run fuel' (initial_region_state after statics base)
        = Region_exit k ws rs'
        ∧ Forall2 (value_erased_if_usable rs) vs us
        ∧ Forall2 (value_erased_if_usable rs') ws us.

(* This is [unit_refined_and_checked_safe_statement] with what the test
   tool computes in the place of [unit_refines]. [validated_before] and
   [validated_after] are the two terms that the validation is given. The
   statement assumes that the verdict that [validate_unit] gives of them
   passes [verdict_holds_from], from which
   [validate_unit_sound_verdict_imports_statement] gives [unit_refines] of
   them, and that [expr_eqb] accepts [erase] of each term with its regions
   against the term given to the validation in its place. No statement
   gives this premise of the two conversions of a unit that the test tool
   makes. *)
Definition validated_and_checked_safe_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (cert : certificate)
    (base : symbol) (before after validated_before validated_after : expr),
    let statics := imports_statics imports in
    (* CR-someday mshinwell: [verdict_holds_from] premise, here and in the
       next statement: this form is not stated for the verdicts of
       [validate_unit_knowing] or of the validators of
       FlambdaValidateReadingSpec.v, nor for a line of the test tool that
       begins "related once lifted", whose check proves a relation other
       than [refines] (FlambdaValidateRelatedSpec.v). For a unit that
       imports nothing the tool asks no test of the verdict, and nothing
       here derives this premise from an accepted verdict. *)
    (* CR-someday mshinwell: [validate_unit_copying] and
       [validate_unit_knowing_copying] (FlambdaValidateCopyingSpec.v): no
       form of this statement or of the next takes their verdicts. *)
    verdict_holds_from statics rounds unused slots G Ls kept
      validated_before validated_after
      (validate_unit rounds unused slots G Ls kept validated_before
         validated_after)
    = true ->
    expr_eqb [] [] (erase [] before) validated_before = true ->
    expr_eqb [] [] (erase [] after) validated_after = true ->
    ~ behaves (erased_initial_state before statics) Goes_wrong ->
    (* CR-someday mshinwell: [region_check] premise, here and in the next
       statement: the test tool does not run the check, and [region_check]
       is not extracted (FlambdaRegionsCheckSpec.v). *)
    region_check cert statics after = true ->
    region_names_fresh base after statics = true ->
    erasable after statics = true ->
    region_safe (initial_region_state after statics base).

(* This is [unit_refined_and_checked_exits_agree_statement] with the
   premises of the statement above in the place of [unit_refines]. *)
Definition validated_and_checked_exits_agree_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (cert : certificate)
    (base : symbol) (before after validated_before validated_after : expr),
    let statics := imports_statics imports in
    verdict_holds_from statics rounds unused slots G Ls kept
      validated_before validated_after
      (validate_unit rounds unused slots G Ls kept validated_before
         validated_after)
    = true ->
    expr_eqb [] [] (erase [] before) validated_before = true ->
    expr_eqb [] [] (erase [] after) validated_after = true ->
    ~ behaves (erased_initial_state before statics) Goes_wrong ->
    region_check cert statics after = true ->
    region_names_fresh base before statics = true ->
    region_names_fresh base after statics = true ->
    erasable before statics = true ->
    erasable after statics = true ->
    ∀ (fuel : nat) (k : continuation) (vs : list value) (rs : region_state),
      region_run fuel (initial_region_state before statics base)
      = Region_exit k vs rs ->
      ∃ (fuel' : nat) (ws : list value) (rs' : region_state)
        (us : list value),
        region_run fuel' (initial_region_state after statics base)
        = Region_exit k ws rs'
        ∧ Forall2 (value_erased_if_usable rs) vs us
        ∧ Forall2 (value_erased_if_usable rs') ws us.
