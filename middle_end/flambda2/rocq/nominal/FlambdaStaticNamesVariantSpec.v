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

(* This file states when a static variant can replace a unit.

   [alpha_equivalent] renames only the variables and continuations that a
   term binds. [static_variant] also allows a renaming of symbols and code
   ids ([static_renaming]), which moves every occurrence of a name, bound
   in the term or not, but must fix each name of two lists given.

   Alpha-equivalent terms are static variants at any two lists. Removing
   names from either list keeps the relation. At fixed lists the relation
   is symmetric and transitive.

   Suppose that the list of symbols holds every imported symbol. Replacing
   either unit by a static variant keeps [refines_under_observers], under
   which the units share any continuation environment whose entries are
   observers of the given slots. When each unit runs on its own from the
   imports, replacing either unit keeps [refines_world] at
   [worlds_observed]. This assumes closed code in the second unit when it
   is replaced, or in the term that replaces the first unit.

   The README.md of middle_end/flambda2/rocq/ explains the terms observer,
   world of an exit, run on its own and closed code. The proofs are in
   FlambdaStaticNamesVariantProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaHeapSpec FlambdaSemanticsStateSpec FlambdaSemanticsSpec
  FlambdaBindersSpec
  FlambdaImportsSpec FlambdaExitWorldSpec FlambdaObserversSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The same up to static names and bound names                              *)
(* ======================================================================== *)

(* Some [static_renaming] fixes each symbol of [symbols] and each code id
   of [code_ids], whether it occurs in the terms or not, and takes [e] to a
   term alpha-equivalent to [e']. *)
Definition static_variant (symbols : list symbol) (code_ids : list code_id)
    (e e' : expr) : Prop :=
  ∃ r : static_renaming,
    (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s)
    ∧ (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id)
    ∧ alpha_equivalent (relabel_expr r e) e'.

(* Alpha-equivalent terms are static variants at every two lists, so a
   term is a static variant of itself. *)
Definition alpha_equivalent_static_variant_statement : Prop :=
  ∀ (symbols : list symbol) (code_ids : list code_id) (e e' : expr),
    alpha_equivalent e e' -> static_variant symbols code_ids e e'.

(* The relation at two lists gives it at two lists whose members are
   members of the first two: the same renaming serves. *)
Definition static_variant_fewer_statement : Prop :=
  ∀ (symbols symbols' : list symbol) (code_ids code_ids' : list code_id)
    (e e' : expr),
    (∀ s : symbol, s ∈ symbols' -> s ∈ symbols) ->
    (∀ id : code_id, id ∈ code_ids' -> id ∈ code_ids) ->
    static_variant symbols code_ids e e' ->
    static_variant symbols' code_ids' e e'.

(* At two lists, the relation is symmetric and transitive. *)
Definition static_variant_symmetric_statement : Prop :=
  ∀ (symbols : list symbol) (code_ids : list code_id) (e e' : expr),
    static_variant symbols code_ids e e' ->
    static_variant symbols code_ids e' e.

Definition static_variant_transitive_statement : Prop :=
  ∀ (symbols : list symbol) (code_ids : list code_id) (e1 e2 e3 : expr),
    static_variant symbols code_ids e1 e2 ->
    static_variant symbols code_ids e2 e3 ->
    static_variant symbols code_ids e1 e3.

(* ======================================================================== *)
(* Under observers                                                          *)
(* ======================================================================== *)

(* If [symbols] holds every imported symbol, replacing [after] by a static
   variant keeps [refines_under_observers] from [before], with the static
   environment of the imports, the empty heap and the empty read record. *)
Definition under_observers_static_variant_statement : Prop :=
  ∀ (slots : list value_slot) (imports : list (symbol * import_class))
    (symbols : list symbol) (code_ids : list code_id)
    (before after after' : expr),
    (∀ s : symbol, s ∈ map fst imports -> s ∈ symbols) ->
    static_variant symbols code_ids after after' ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before after ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before after'.

(* If [symbols] holds every imported symbol, replacing [before] by a
   static variant [before'] keeps [refines_under_observers] to [after]. *)
Definition under_observers_from_static_variant_statement : Prop :=
  ∀ (slots : list value_slot) (imports : list (symbol * import_class))
    (symbols : list symbol) (code_ids : list code_id)
    (before' before after : expr),
    (∀ s : symbol, s ∈ map fst imports -> s ∈ symbols) ->
    static_variant symbols code_ids before' before ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before after ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads before' after.

(* ======================================================================== *)
(* At the worlds                                                            *)
(* ======================================================================== *)

(* If [symbols] holds every imported symbol and the code of [after] is
   closed, replacing [after] by a static variant keeps [refines_world] at
   [worlds_observed slots], each unit run on its own from the imports. *)
Definition observed_static_variant_statement : Prop :=
  ∀ (slots : list value_slot) (imports : list (symbol * import_class))
    (symbols : list symbol) (code_ids : list code_id)
    (before after after' : expr),
    (∀ s : symbol, s ∈ map fst imports -> s ∈ symbols) ->
    code_closed after = true ->
    static_variant symbols code_ids after after' ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads) ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after' [] [] (imports_statics imports) empty_heap no_reads).

(* If [symbols] holds every imported symbol and the code of [before'] is
   closed, replacing [before] by a static variant [before'] keeps
   [refines_world] at [worlds_observed slots] to [after]. *)
Definition observed_from_static_variant_statement : Prop :=
  ∀ (slots : list value_slot) (imports : list (symbol * import_class))
    (symbols : list symbol) (code_ids : list code_id)
    (before' before after : expr),
    (∀ s : symbol, s ∈ map fst imports -> s ∈ symbols) ->
    code_closed before' = true ->
    static_variant symbols code_ids before' before ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads) ->
    refines_world (worlds_observed slots)
      (State before' [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).
