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


(* Two exits compared up to a renaming of the symbols and the code ids
   that they name; and the refinement of two states, and of two units,
   with their exits compared so.

   This file is to be reviewed: [worlds_up_to_static_names],
   [comparison_kept_by_relabel], [exits_up_to_static_names], and the
   statements.

   A renaming of symbols and of code ids
   (FlambdaStaticNamesSpec.static_renaming) is a permutation of symbols
   and a permutation of code ids. It acts on the symbols and the code
   ids of a value, of the static environment and of the heap.
   [worlds_up_to_static_names] and [exits_up_to_static_names] each
   take two lists, of symbols and of code ids, and ask of their
   renaming that it fixes each member of the two.

   FlambdaRefinesModuloSpec.exit_comparison is the type of a comparison
   of the values and the heap of a first exit with those of a second.
   At a comparison [E], the target refines the source
   (FlambdaRefinesModuloSpec.refines_modulo) where each exit of the
   source has an exit of the target by the same continuation such that
   [E] relates the values and the heap of the exit of the source to
   those of the exit of the target, and the target exits or goes wrong
   only if the source exits or goes wrong.
   [exits_up_to_static_names symbols code_ids E] is the comparison that
   applies some renaming to the values and the heap of the first exit
   and then asks [E] of them and of the values and the heap of the
   second. At [exits_equal] the values and the heap of the second exit
   are those of the first renamed. At
   FlambdaRefinesModuloRenamingSpec.exits_modulo_renaming a permutation
   of locations then takes the values of the first, renamed, to those
   of the second, and matches the lookups in the two heaps.

   [worlds_up_to_static_names symbols code_ids] is a relation between
   the worlds of two exits (FlambdaExitWorldSpec.exit_world): the
   second world is the first renamed in its values, its static
   environment and its heap, with the same continuation and the same
   read record. A comparison of exits compares values and heaps only.

   What is stated, in this order:
   - [worlds_up_to_static_names symbols code_ids] is reflexive,
     symmetric and transitive. Where it relates a first world to a
     second, the two exits are by the same continuation and, for every
     observer of any list [slots] of value slots,
     FlambdaObserversSpec.observed_refines relates the result of the
     observer applied in the first world to its result applied in the
     second (FlambdaObserversSpec.worlds_observed, from the first world
     to the second). An observer of [slots]
     (FlambdaObserversSpec.observer) is a way out, or a handler with no
     variable, no continuation and no recursive handler kept with it,
     whose body has no [Let_static], names no symbol and no code id,
     and projects none of [slots].
   - Four comparisons are kept when any one renaming is applied to the
     values and the heaps of both exits ([comparison_kept_by_relabel]).
     For a comparison [E] that is kept so,
     [exits_up_to_static_names symbols code_ids E] is symmetric where
     [E] is, and transitive where [E] is. It is reflexive where [E]
     is.
   - Where a renaming fixes each member of the two lists, a state and
     the state renamed are equivalent with their worlds related by
     [worlds_up_to_static_names].
   - Where a renaming fixes each member of the two lists, the target
     refines the source renamed at
     [exits_up_to_static_names symbols code_ids E] exactly when the
     target refines the source at it, for every [E]. Where, besides,
     [E] is kept when one renaming is applied to both exits, the
     target renamed refines the source at it exactly when the target
     refines the source at it.
   - Two terms are static variants at the two lists
     (FlambdaStaticNamesVariantSpec.static_variant) where a renaming
     that fixes each member of the two takes the first to a term that
     is the same as the second up to the variables and the
     continuations that they bind. For two units run from the imports
     given, where the list of symbols has each imported symbol:
     refinement at [exits_up_to_static_names symbols code_ids E] is
     kept when the source unit is replaced by a term of which it is a
     static variant, for every [E]; it is kept when the target unit is
     replaced so, where [E] is kept when one renaming is applied to
     both exits; and two static variants are equivalent at it, where
     [E] is reflexive.
   The proofs are in FlambdaRefinesModuloStaticNamesProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaHeapSpec FlambdaStateSpec FlambdaSemanticsSpec FlambdaImportsSpec
  FlambdaExitWorldSpec FlambdaUpToLocationsSpec
  FlambdaRefinesModuloRenamingSpec FlambdaRefinesModuloSpec
  FlambdaRefinesModuloRenamingFixingSpec FlambdaObserversSpec
  FlambdaNominalSpec FlambdaStaticNamesSpec FlambdaStaticNamesVariantSpec.
Import ListNotations.

(* ======================================================================== *)
(* Two worlds                                                               *)
(* ======================================================================== *)

(* Some renaming of symbols and code ids fixes each symbol of [symbols]
   and each code id of [code_ids], and the second world is the first
   renamed: the same continuation and the same read record, and the
   values, the static environment and the heap renamed. *)
Definition worlds_up_to_static_names (symbols : list symbol)
    (code_ids : list code_id) (w w' : exit_world) : Prop :=
  ∃ r : static_renaming,
    (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s)
    ∧ (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id)
    ∧ w' = relabel_exit_world r w.

(* At two lists, the relation is reflexive, symmetric and transitive. *)
Definition worlds_up_to_static_names_equivalence_statement : Prop :=
  ∀ (symbols : list symbol) (code_ids : list code_id),
    worlds_reflexive (worlds_up_to_static_names symbols code_ids)
    ∧ worlds_symmetric (worlds_up_to_static_names symbols code_ids)
    ∧ worlds_transitive (worlds_up_to_static_names symbols code_ids).

(* Where each member of [symbols'] is a member of [symbols] and each
   member of [code_ids'] is a member of [code_ids], the relation at
   [symbols] and [code_ids] gives the relation at [symbols'] and
   [code_ids']: the same renaming serves. *)
Definition worlds_up_to_static_names_fewer_statement : Prop :=
  ∀ (symbols symbols' : list symbol) (code_ids code_ids' : list code_id)
    (w w' : exit_world),
    (∀ s : symbol, s ∈ symbols' -> s ∈ symbols) ->
    (∀ id : code_id, id ∈ code_ids' -> id ∈ code_ids) ->
    worlds_up_to_static_names symbols code_ids w w' ->
    worlds_up_to_static_names symbols' code_ids' w w'.

(* Where a renaming that fixes each member of the two lists takes [w]
   to [w'], [worlds_observed slots] relates [w] to [w'], for every list
   [slots] of value slots: the two exits are by the same continuation
   and, for every observer of [slots] (FlambdaObserversSpec.observer),
   FlambdaObserversSpec.observed_refines relates the result of the
   observer applied in [w] to its result applied in [w']. For the same
   two worlds, the inverse renaming takes [w'] to [w], so
   [worlds_observed slots] relates [w'] to [w] too. *)
Definition worlds_up_to_static_names_observed_statement : Prop :=
  ∀ (slots : list value_slot) (symbols : list symbol)
    (code_ids : list code_id) (w w' : exit_world),
    worlds_up_to_static_names symbols code_ids w w' ->
    worlds_observed slots w w'.

(* ======================================================================== *)
(* A comparison of exits                                                    *)
(* ======================================================================== *)

(* Where [E] relates the values and the heap of a first exit to those
   of a second, it relates them still after any one renaming of
   symbols and code ids is applied to the values and the heap of both
   exits. *)
Definition comparison_kept_by_relabel (E : exit_comparison) : Prop :=
  ∀ (r : static_renaming) (vs : list value) (hp : heap) (vs' : list value)
    (hp' : heap),
    E vs hp vs' hp' ->
    E (map (relabel_value r) vs) (relabel_heap r hp)
      (map (relabel_value r) vs') (relabel_heap r hp').

(* Four comparisons are kept so: equal values and heaps; values and
   heap lookups matched by a permutation of locations; the same by a
   permutation that fixes each location of a list [ls], at every
   [ls]; and values and heap lookups matched by a permutation at the
   locations that the values reach. A renaming of symbols and code ids
   moves no location. *)
Definition comparisons_kept_by_relabel_statement : Prop :=
  comparison_kept_by_relabel exits_equal
  ∧ comparison_kept_by_relabel exits_modulo_renaming
  ∧ (∀ ls : list location,
      comparison_kept_by_relabel (exits_modulo_renaming_fixing ls))
  ∧ comparison_kept_by_relabel exits_up_to_locations.

(* Some renaming of symbols and code ids fixes each symbol of [symbols]
   and each code id of [code_ids], and [E] relates the values and the
   heap of the first exit, renamed, to those of the second. The
   renaming is applied to the first exit only. *)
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

(* At [exits_equal], the comparison holds exactly when some renaming
   that fixes each symbol of [symbols] and each code id of [code_ids]
   takes the values and the heap of the first exit to those of the
   second. *)
Definition exits_up_to_static_names_equal_statement : Prop :=
  ∀ (symbols : list symbol) (code_ids : list code_id) (vs : list value)
    (hp : heap) (vs' : list value) (hp' : heap),
    exits_up_to_static_names symbols code_ids exits_equal vs hp vs' hp'
    <-> ∃ r : static_renaming,
          (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s)
          ∧ (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id)
          ∧ vs' = map (relabel_value r) vs
          ∧ hp' = relabel_heap r hp.

(* Where each member of [symbols'] is a member of [symbols] and each
   member of [code_ids'] is a member of [code_ids], the comparison at
   [symbols] and [code_ids] gives the comparison at [symbols'] and
   [code_ids']. *)
Definition exits_up_to_static_names_fewer_statement : Prop :=
  ∀ (symbols symbols' : list symbol) (code_ids code_ids' : list code_id)
    (E : exit_comparison) (vs : list value) (hp : heap) (vs' : list value)
    (hp' : heap),
    (∀ s : symbol, s ∈ symbols' -> s ∈ symbols) ->
    (∀ id : code_id, id ∈ code_ids' -> id ∈ code_ids) ->
    exits_up_to_static_names symbols code_ids E vs hp vs' hp' ->
    exits_up_to_static_names symbols' code_ids' E vs hp vs' hp'.

(* At two lists, the comparison is reflexive where [E] is. Where [E] is
   kept when one renaming is applied to both exits, the comparison is
   symmetric where [E] is, and transitive where [E] is. *)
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

(* Where [E] is reflexive and a renaming that fixes each member of the
   two lists takes the first world to the second, the two exits are by
   the same continuation, and [E] relates the values and the heap of
   the first exit, renamed, to those of the second. *)
Definition worlds_up_to_static_names_modulo_statement : Prop :=
  ∀ (symbols : list symbol) (code_ids : list code_id) (E : exit_comparison)
    (w w' : exit_world),
    comparison_reflexive E ->
    worlds_up_to_static_names symbols code_ids w w' ->
    worlds_modulo (exits_up_to_static_names symbols code_ids E) w w'.

(* ======================================================================== *)
(* Two states                                                               *)
(* ======================================================================== *)

(* Where the renaming [r] fixes each symbol of [symbols] and each code
   id of [code_ids], a state [s] and the state renamed by [r] are
   equivalent with the worlds of their exits related by
   [worlds_up_to_static_names symbols code_ids]: one goes wrong exactly
   when the other does, one diverges exactly when the other does, and
   each exit of either has an exit of the other such that the relation
   holds from the world of the exit of [s] to the world of the exit of
   [s] renamed. The state is any state. *)
Definition relabelled_state_equivalent_world_statement : Prop :=
  ∀ (r : static_renaming) (symbols : list symbol) (code_ids : list code_id)
    (s : state),
    (∀ sym : symbol, sym ∈ symbols -> relabel_symbol r sym = sym) ->
    (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id) ->
    equivalent_world (worlds_up_to_static_names symbols code_ids) s
      (relabel_state r s).

(* Where the renaming [r] fixes each symbol of [symbols] and each code
   id of [code_ids], and [E] is kept when one renaming is applied to
   both exits, the target renamed by [r] refines the source at
   [exits_up_to_static_names symbols code_ids E] exactly when the
   target refines the source at it. The two states are any states. *)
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

(* For every [E], where the renaming [r] fixes each symbol of
   [symbols] and each code id of [code_ids], the target refines the
   source renamed by [r] at
   [exits_up_to_static_names symbols code_ids E] exactly when the
   target refines the source at it. The comparison renames the first
   exit, which is that of the source. *)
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

(* Each unit is run from the static environment of the imports, the
   empty heap and the empty read record. For every [E], where
   [symbols] has each symbol of [imports], [source] and [variant] are
   static variants at [symbols] and [code_ids], and [target] refines
   [variant] at [exits_up_to_static_names symbols code_ids E],
   [target] refines [source] at that comparison. *)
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

(* Each unit is run from the static environment of the imports, the
   empty heap and the empty read record. Where [symbols] has each
   symbol of [imports], [target] and [variant] are static variants at
   [symbols] and [code_ids], [E] is kept when one renaming is applied
   to both exits, and [variant] refines [source] at
   [exits_up_to_static_names symbols code_ids E], [target] refines
   [source] at that comparison. *)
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

(* Where [symbols] has each symbol of [imports], [e] and [e'] are
   static variants at [symbols] and [code_ids], and [E] is reflexive,
   the two units, each run from the static environment of the imports,
   the empty heap and the empty read record, are equivalent at
   [exits_up_to_static_names symbols code_ids E]: one goes wrong
   exactly when the other does, one diverges exactly when the other
   does, and each exit of either has an exit of the other by the same
   continuation such that the comparison relates the values and the
   heap of the exit of [e] to those of the exit of [e']. *)
Definition static_variant_equivalent_modulo_statement : Prop :=
  ∀ (E : exit_comparison) (imports : list (symbol * import_class))
    (symbols : list symbol) (code_ids : list code_id) (e e' : expr),
    comparison_reflexive E ->
    (∀ s : symbol, s ∈ map fst imports -> s ∈ symbols) ->
    static_variant symbols code_ids e e' ->
    equivalent_modulo (exits_up_to_static_names symbols code_ids E)
      (State e [] [] (imports_statics imports) empty_heap no_reads)
      (State e' [] [] (imports_statics imports) empty_heap no_reads).
