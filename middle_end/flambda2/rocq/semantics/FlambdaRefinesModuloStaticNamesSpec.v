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


(* This file compares exits up to a renaming of symbols and code ids.
   A renaming of symbols and code ids ([static_renaming]) is a permutation
   of each, acting on values, the static environment and the heap. The
   renamings in [worlds_up_to_static_names] and [exits_up_to_static_names]
   fix each member of two given lists. A comparison [E] relates the values
   and heaps of two exits. The statements say that:
   - [worlds_up_to_static_names] is reflexive, symmetric and transitive, and
     gives [worlds_observed] at every list of value slots;
   - four comparisons, [exits_equal] among them, are kept when one renaming
     is applied to both exits ([comparison_kept_by_relabel]);
     [exits_up_to_static_names] at [E] is reflexive where [E] is, and
     symmetric or transitive where [E] is and is kept so;
   - a state and the state renamed are equivalent, with their worlds related
     by [worlds_up_to_static_names]; renaming the source, or the target
     where [E] is kept so, does not change refinement at
     [exits_up_to_static_names];
   - for units run from their imports, where the list of symbols holds each
     imported symbol, refinement at that comparison is kept when the source,
     or the target where [E] is kept so, is replaced by a static variant
     ([static_variant]: a renaming that fixes the two lists takes the one to
     the other up to bound names), and two static variants are equivalent
     at it where [E] is reflexive.
   The README.md of middle_end/flambda2/rocq/ explains the terms world of an
   exit, observer, refinement and run from its imports. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaHeapSpec FlambdaSemanticsStateSpec FlambdaSemanticsSpec
  FlambdaImportsSpec
  FlambdaExitWorldSpec FlambdaUpToLocationsSpec
  FlambdaRefinesModuloRenamingSpec FlambdaRefinesModuloSpec
  FlambdaRefinesModuloRenamingFixingSpec FlambdaObserversSpec
  FlambdaNominalSpec FlambdaStaticNamesSpec FlambdaStaticNamesVariantSpec.
Import ListNotations.

(* ======================================================================== *)
(* Two worlds                                                               *)
(* ======================================================================== *)

(* Some renaming of symbols and code ids that fixes each member of
   [symbols] and of [code_ids] takes the first world to the second: the
   same continuation and read record, and the values, the static
   environment and the heap renamed. *)
Definition worlds_up_to_static_names (symbols : list symbol)
    (code_ids : list code_id) (w w' : exit_world) : Prop :=
  ∃ r : static_renaming,
    (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s)
    ∧ (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id)
    ∧ w' = relabel_exit_world r w.

(* At every two lists, the relation is reflexive, symmetric and
   transitive. *)
Definition worlds_up_to_static_names_equivalence_statement : Prop :=
  ∀ (symbols : list symbol) (code_ids : list code_id),
    worlds_reflexive (worlds_up_to_static_names symbols code_ids)
    ∧ worlds_symmetric (worlds_up_to_static_names symbols code_ids)
    ∧ worlds_transitive (worlds_up_to_static_names symbols code_ids).

(* The relation still holds at two new lists whose members all belong to
   the two lists: the same renaming serves. *)
Definition worlds_up_to_static_names_fewer_statement : Prop :=
  ∀ (symbols symbols' : list symbol) (code_ids code_ids' : list code_id)
    (w w' : exit_world),
    (∀ s : symbol, s ∈ symbols' -> s ∈ symbols) ->
    (∀ id : code_id, id ∈ code_ids' -> id ∈ code_ids) ->
    worlds_up_to_static_names symbols code_ids w w' ->
    worlds_up_to_static_names symbols' code_ids' w w'.

(* Two worlds so related are related by [worlds_observed] at every list
   [slots] of value slots. As [worlds_up_to_static_names] is symmetric,
   [worlds_observed] relates them in the other order too. *)
Definition worlds_up_to_static_names_observed_statement : Prop :=
  ∀ (slots : list value_slot) (symbols : list symbol)
    (code_ids : list code_id) (w w' : exit_world),
    worlds_up_to_static_names symbols code_ids w w' ->
    worlds_observed slots w w'.

(* ======================================================================== *)
(* A comparison of exits                                                    *)
(* ======================================================================== *)

(* [E] still relates the values and the heaps of two exits after any one
   renaming of symbols and code ids is applied to both. *)
Definition comparison_kept_by_relabel (E : exit_comparison) : Prop :=
  ∀ (r : static_renaming) (vs : list value) (hp : heap) (vs' : list value)
    (hp' : heap),
    E vs hp vs' hp' ->
    E (map (relabel_value r) vs) (relabel_heap r hp)
      (map (relabel_value r) vs') (relabel_heap r hp').

(* Four comparisons are kept so: [exits_equal], [exits_modulo_renaming],
   [exits_modulo_renaming_fixing] at every list of locations, and
   [exits_up_to_locations]. A renaming of symbols and code ids moves no
   location. *)
Definition comparisons_kept_by_relabel_statement : Prop :=
  comparison_kept_by_relabel exits_equal
  ∧ comparison_kept_by_relabel exits_modulo_renaming
  ∧ (∀ ls : list location,
      comparison_kept_by_relabel (exits_modulo_renaming_fixing ls))
  ∧ comparison_kept_by_relabel exits_up_to_locations.

(* Some renaming of symbols and code ids that fixes each member of
   [symbols] and of [code_ids] is applied to the values and the heap of the
   first exit, and [E] relates them to those of the second. *)
Definition exits_up_to_static_names (symbols : list symbol)
    (code_ids : list code_id) (E : exit_comparison) : exit_comparison :=
  fun (vs : list value) (hp : heap) (vs' : list value) (hp' : heap) =>
    ∃ r : static_renaming,
      (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s)
      ∧ (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id)
      ∧ E (map (relabel_value r) vs) (relabel_heap r hp) vs' hp'.

(* Two exits that [E] relates are related at every two lists: the
   identity renaming serves. *)
Definition exits_up_to_static_names_of_comparison_statement : Prop :=
  ∀ (symbols : list symbol) (code_ids : list code_id) (E : exit_comparison)
    (vs : list value) (hp : heap) (vs' : list value) (hp' : heap),
    E vs hp vs' hp' ->
    exits_up_to_static_names symbols code_ids E vs hp vs' hp'.

(* At [exits_equal], the comparison holds exactly when some renaming that
   fixes each member of the two lists takes the values and the heap of the
   first exit to those of the second. *)
Definition exits_up_to_static_names_equal_statement : Prop :=
  ∀ (symbols : list symbol) (code_ids : list code_id) (vs : list value)
    (hp : heap) (vs' : list value) (hp' : heap),
    exits_up_to_static_names symbols code_ids exits_equal vs hp vs' hp'
    <-> ∃ r : static_renaming,
          (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s)
          ∧ (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id)
          ∧ vs' = map (relabel_value r) vs
          ∧ hp' = relabel_heap r hp.

(* The comparison still holds at two new lists whose members all belong
   to the two lists. *)
Definition exits_up_to_static_names_fewer_statement : Prop :=
  ∀ (symbols symbols' : list symbol) (code_ids code_ids' : list code_id)
    (E : exit_comparison) (vs : list value) (hp : heap) (vs' : list value)
    (hp' : heap),
    (∀ s : symbol, s ∈ symbols' -> s ∈ symbols) ->
    (∀ id : code_id, id ∈ code_ids' -> id ∈ code_ids) ->
    exits_up_to_static_names symbols code_ids E vs hp vs' hp' ->
    exits_up_to_static_names symbols' code_ids' E vs hp vs' hp'.

(* The comparison is reflexive where [E] is. Where [E] is kept when one
   renaming is applied to both exits, it is symmetric where [E] is, and
   transitive where [E] is. *)
Definition exits_up_to_static_names_properties_statement : Prop :=
  ∀ (symbols : list symbol) (code_ids : list code_id) (E : exit_comparison),
    (comparison_reflexive E ->
     comparison_reflexive (exits_up_to_static_names symbols code_ids E))
    ∧ (comparison_kept_by_relabel E ->
       comparison_symmetric E ->
       comparison_symmetric (exits_up_to_static_names symbols code_ids E))
    ∧ (comparison_kept_by_relabel E ->
       comparison_transitive E ->
       comparison_transitive (exits_up_to_static_names symbols code_ids E)).

(* Where [E] is reflexive, two worlds related by
   [worlds_up_to_static_names] are related by [worlds_modulo] at the
   comparison [exits_up_to_static_names] at [E]. *)
Definition worlds_up_to_static_names_modulo_statement : Prop :=
  ∀ (symbols : list symbol) (code_ids : list code_id) (E : exit_comparison)
    (w w' : exit_world),
    comparison_reflexive E ->
    worlds_up_to_static_names symbols code_ids w w' ->
    worlds_modulo (exits_up_to_static_names symbols code_ids E) w w'.

(* ======================================================================== *)
(* Two states                                                               *)
(* ======================================================================== *)

(* Where [r] fixes each member of the two lists, a state and the state
   renamed by [r] are equivalent with the worlds of their exits related by
   [worlds_up_to_static_names]; the world of an exit of [s] is the first
   argument of the relation. *)
Definition relabelled_state_equivalent_world_statement : Prop :=
  ∀ (r : static_renaming) (symbols : list symbol) (code_ids : list code_id)
    (s : state),
    (∀ sym : symbol, sym ∈ symbols -> relabel_symbol r sym = sym) ->
    (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id) ->
    equivalent_world (worlds_up_to_static_names symbols code_ids) s
      (relabel_state r s).

(* Where [r] fixes each member of the two lists and [E] is kept when one
   renaming is applied to both exits, the target renamed by [r] refines the
   source at [exits_up_to_static_names] exactly when the target does. *)
Definition refines_modulo_relabel_target_statement : Prop :=
  ∀ (r : static_renaming) (symbols : list symbol) (code_ids : list code_id)
    (E : exit_comparison) (source target : state),
    comparison_kept_by_relabel E ->
    (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s) ->
    (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id) ->
    (refines_modulo (exits_up_to_static_names symbols code_ids E) source
       (relabel_state r target)
     <-> refines_modulo (exits_up_to_static_names symbols code_ids E) source
           target).

(* For every [E], where [r] fixes each member of the two lists, the target
   refines the source renamed by [r] at [exits_up_to_static_names] exactly
   when it refines the source. The comparison renames the exit of the
   source. *)
Definition refines_modulo_relabel_source_statement : Prop :=
  ∀ (r : static_renaming) (symbols : list symbol) (code_ids : list code_id)
    (E : exit_comparison) (source target : state),
    (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s) ->
    (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id) ->
    (refines_modulo (exits_up_to_static_names symbols code_ids E)
       (relabel_state r source) target
     <-> refines_modulo (exits_up_to_static_names symbols code_ids E) source
           target).

(* ======================================================================== *)
(* Two units run from their imports                                         *)
(* ======================================================================== *)

(* For every [E], where [source] and [variant] are static variants and
   [symbols] holds each imported symbol, a [target] that refines [variant]
   at [exits_up_to_static_names] at [E] refines [source] there. Each unit
   is run from its imports. *)
Definition unit_refines_modulo_from_static_variant_statement : Prop :=
  ∀ (E : exit_comparison) (imports : list (symbol * import_class))
    (symbols : list symbol) (code_ids : list code_id)
    (source variant target : expr),
    (∀ s : symbol, s ∈ map fst imports -> s ∈ symbols) ->
    static_variant symbols code_ids source variant ->
    unit_refines_modulo (exits_up_to_static_names symbols code_ids E) imports
      variant target ->
    unit_refines_modulo (exits_up_to_static_names symbols code_ids E) imports
      source target.

(* Where [E] is kept when one renaming is applied to both exits, [target]
   and [variant] are static variants and [symbols] holds each imported
   symbol, [target] refines [source] at [exits_up_to_static_names] at [E]
   where [variant] does. Each unit is run from its imports. *)
Definition unit_refines_modulo_from_target_static_variant_statement : Prop :=
  ∀ (E : exit_comparison) (imports : list (symbol * import_class))
    (symbols : list symbol) (code_ids : list code_id)
    (source target variant : expr),
    comparison_kept_by_relabel E ->
    (∀ s : symbol, s ∈ map fst imports -> s ∈ symbols) ->
    static_variant symbols code_ids target variant ->
    unit_refines_modulo (exits_up_to_static_names symbols code_ids E) imports
      source variant ->
    unit_refines_modulo (exits_up_to_static_names symbols code_ids E) imports
      source target.

(* Where [symbols] holds each imported symbol and [E] is reflexive, two
   static variants, each run from its imports, are equivalent at
   [exits_up_to_static_names] at [E]; the exit of [e] is the first that
   the comparison takes. *)
Definition static_variant_equivalent_modulo_statement : Prop :=
  ∀ (E : exit_comparison) (imports : list (symbol * import_class))
    (symbols : list symbol) (code_ids : list code_id) (e e' : expr),
    comparison_reflexive E ->
    (∀ s : symbol, s ∈ map fst imports -> s ∈ symbols) ->
    static_variant symbols code_ids e e' ->
    equivalent_modulo (exits_up_to_static_names symbols code_ids E)
      (State e [] [] (imports_statics imports) empty_heap no_reads)
      (State e' [] [] (imports_statics imports) empty_heap no_reads).
