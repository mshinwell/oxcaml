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

(* Two terms of which a renaming of symbols and code ids takes the
   first to the second up to bound names; and that the relation of the
   observers is kept where a unit is replaced by such a term.

   This file is to be reviewed: [static_variant], and the statements.

   FlambdaAlphaSpec.alpha_equivalent relates two terms that differ in
   the variables and the continuations that they bind. It moves no
   symbol and no code id. Two terms are static variants where one
   renaming of symbols and code ids
   (FlambdaStaticNamesSpec.static_renaming) fixes each symbol of a list
   and each code id of a second list, and takes the first term to a
   term that is the same as the second up to bound names. The renaming
   moves every occurrence of a name, bound in the term or not. The two
   lists are the names that the renaming must fix, whether they occur
   in the terms or not; the relation at two lists gives the relation
   at every two lists whose members are members of the first two. In
   the four statements about a unit replaced, the list of symbols has
   each symbol of the imports given.

   The relation of the observers goes from a first unit to a second. An
   observer of a list [slots] of value slots
   (FlambdaObserversSpec.observer) is a way out, or a handler with no
   variable, no continuation and no recursive handler kept with it,
   whose body has no [Let_static], names no symbol and no code id, and
   projects none of [slots]. Under observers
   (FlambdaObserversSpec.refines_under_observers), the two units run
   with one continuation environment, for every continuation
   environment whose entries are observers of [slots], and
   FlambdaObserversSpec.observed_refines relates the run of the first
   to the run of the second. At the worlds
   (FlambdaExitWorldSpec.refines_world at
   FlambdaObserversSpec.worlds_observed of [slots]), each unit runs on
   its own: every exit of the first unit has an exit of the second by
   the same continuation such that, for every observer of [slots],
   [observed_refines] relates the result of the observer applied in
   the first world to its result applied in the second; and the second
   unit ends only if the first exits or goes wrong.

   Where the relation holds from a first unit to a second, each run
   from the imports, it holds from the first unit to every static
   variant of the second, and from every unit of which the first is a
   static variant to the second. Under observers that has no premise
   on code. At the worlds it asks that code is closed in one of the two
   static variants: in the second unit, which is replaced, or in the
   term that takes the place of the first unit. It asks nothing of the
   code of the unit that stays.
   The proofs are in FlambdaStaticNamesVariantProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaHeapSpec FlambdaStateSpec FlambdaSemanticsSpec FlambdaBindersSpec
  FlambdaImportsSpec FlambdaExitWorldSpec FlambdaObserversSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The same up to static names and bound names                              *)
(* ======================================================================== *)

(* Some renaming of symbols and code ids fixes each symbol of [symbols]
   and each code id of [code_ids], and takes the first term, [e], to a
   term that is the same as [e'] up to bound names. The renaming is
   applied to the first term only; the relation is symmetric
   ([static_variant_symmetric_statement]), so no second definition
   renames the second term. The two lists are names that the renaming
   must fix, whether they occur in the two terms or not. A statement
   that concludes this relation is stronger where its lists have more
   members. *)
Definition static_variant (symbols : list symbol) (code_ids : list code_id)
    (e e' : expr) : Prop :=
  ∃ r : static_renaming,
    (∀ s : symbol, s ∈ symbols -> relabel_symbol r s = s)
    ∧ (∀ id : code_id, id ∈ code_ids -> relabel_code_id r id = id)
    ∧ alpha_equivalent (relabel_expr r e) e'.

(* Two terms that are the same up to bound names are so related, at
   every two lists. So a term is so related to itself. *)
Definition alpha_equivalent_static_variant_statement : Prop :=
  ∀ (symbols : list symbol) (code_ids : list code_id) (e e' : expr),
    alpha_equivalent e e' -> static_variant symbols code_ids e e'.

(* Where each member of [symbols'] is a member of [symbols] and each
   member of [code_ids'] is a member of [code_ids], the relation at
   [symbols] and [code_ids] gives the relation at [symbols'] and
   [code_ids']: the same renaming serves. *)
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

(* [symbols] has each symbol of [imports], and [after'] is a
   [static_variant] of [after] at [symbols] and [code_ids]. Where
   [refines_under_observers] at [slots] holds from [before] to [after],
   from the static environment of the imports, the empty heap and the
   empty read record, it holds from [before] to [after']. Nothing is
   asked of code. *)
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

(* The same of the first unit: [symbols] has each symbol of [imports],
   and [before] is a [static_variant] of [before'].
   Where the relation holds from [before] to [after], it holds from
   [before'] to [after]. *)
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

(* [symbols] has each symbol of [imports], [after'] is a
   [static_variant] of [after], and the code of [after] is closed.
   Each unit is run on its own from the static environment of the
   imports, the empty heap and the empty read record. Where [after]
   refines [before] with the worlds of two exits related by
   [worlds_observed slots], [after'] refines [before] with the worlds
   related by [worlds_observed slots]. Nothing is asked of the code of
   [before]. *)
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

(* The same of the first unit. [symbols] has each symbol of [imports],
   [before] is a [static_variant] of [before'], and the code of
   [before'] is closed. Where [after] refines [before] with the worlds
   of two exits related by [worlds_observed slots], [after] refines
   [before'] with the worlds related by [worlds_observed slots].
   Nothing is asked of the code of [after]. *)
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
