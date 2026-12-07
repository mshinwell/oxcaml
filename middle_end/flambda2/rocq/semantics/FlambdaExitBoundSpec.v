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


(* What a refinement of two units says of the symbols at an exit.

   This file is to be reviewed: [exit_statics_bound],
   [same_exit_bound] and the three statements.

   [FlambdaSemanticsSpec.refines] compares two exits by their
   continuation, values and heap, and a symbol is a value whether it is
   bound or not (FlambdaValueSpec.v). So a target may exit with a symbol
   that it never binds and still refine a source that binds it (decision
   D57). Two tests of a unit, [well_formed_unit] and [statics_in_scope],
   give that the symbols at the exits of a run of it from its imports
   are bound
   (FlambdaStaticsInScopeSpec.statics_bound_in_run_statement). The
   statements are:
   - [unit_refines_exits_bound_statement]: where the target of a
     refinement of two units run from the same imports passes the two
     tests, the exit of the target that answers an exit of the source is
     the same exit, and mentions only what is bound when it exits and
     code that the target declares deleted;
   - [validated_exits_bound_statement]: if [validate_unit] accepts the
     pair and the term after passes both tests with no imports, the
     same conclusion holds for the two terms run on their own;
   - [refined_exit_unbound_statement]: refinement alone does not give it.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   refinement, exit, world of an exit, run from its imports and the
   validation. The proofs are in FlambdaExitBoundProofs.v, which needs
   no review. *)

From Stdlib Require Import List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaHeapSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaWellFormedSpec FlambdaStaticsInScopeSpec
  FlambdaUnusedStaticsSpec FlambdaLoopifySpec FlambdaLiftSpec
  FlambdaValidateSpec FlambdaImportsSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
Import ListNotations.

(* The values of the exit, and the values in the cells of its heap,
   mention only what the static environment of the exit binds, and code
   among [deleted] ([value_statics_bound], FlambdaStaticsInScopeSpec.v). *)
Definition exit_statics_bound (deleted : list code_id) (w : exit_world)
    : Prop :=
  Forall (value_statics_bound deleted (exit_statics w)) (exit_values w)
  ∧ heap_values_all (value_statics_bound deleted (exit_statics w))
      (exit_heap w).

(* The two exits are the same ([same_exit], FlambdaExitWorldSpec.v),
   and the second is as [exit_statics_bound] asks. *)
Definition same_exit_bound (deleted : list code_id) (w w' : exit_world)
    : Prop :=
  same_exit w w' ∧ exit_statics_bound deleted w'.

(* The theorem assumes that the target passes the two tests, with the
   imported symbols in scope. The exits are related by [same_exit_bound],
   given the code ids that the target declares deleted. *)
Definition unit_refines_exits_bound_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (u : unit_interface)
    (source target : expr),
    well_formed_unit u target = true ->
    statics_in_scope (map fst imports) target = true ->
    unit_refines imports source target ->
    refines_world (same_exit_bound (deleted_code_ids target))
      (State source [] [] (imports_statics imports) empty_heap no_reads)
      (State target [] [] (imports_statics imports) empty_heap no_reads).

(* If [validate_unit] accepts the pair and the term after passes both
   tests with no imports, [same_exit_bound] relates each exit of the
   term before to an exit of the term after, both run on their own. No
   statement of the validation concludes [well_formed_unit] or
   [statics_in_scope] of the term after from a verdict. *)
Definition validated_exits_bound_statement : Prop :=
  ∀ (u : unit_interface) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    validate_unit rounds unused slots G Ls kept before after
    <> Not_validated ->
    well_formed_unit u after = true ->
    statics_in_scope [] after = true ->
    refines_world (same_exit_bound (deleted_code_ids after))
      (State before [] [] empty_static_env empty_heap no_reads)
      (State after [] [] empty_static_env empty_heap no_reads).

(* Two well-formed units exit with the same symbol and empty heap through
   the same continuation. Run on their own, the second refines the first
   but leaves the symbol unbound. Only the first passes [statics_in_scope]. *)
Definition refined_exit_unbound_statement : Prop :=
  ∃ (u : unit_interface) (source target : expr) (n : nat) (last : state)
    (k : continuation) (s : symbol),
    well_formed_unit u source = true
    ∧ statics_in_scope [] source = true
    ∧ behaves (State source [] [] empty_static_env empty_heap no_reads)
        (Exits k [Value_symbol s] empty_heap)
    ∧ program_refines source target
    ∧ run n (State target [] [] empty_static_env empty_heap no_reads)
      = Step last
    ∧ step last = Exit k [Value_symbol s] empty_heap no_reads
    ∧ symbol_bound (state_statics last) s = false
    ∧ well_formed_unit u target = true
    ∧ statics_in_scope [] target = false.
