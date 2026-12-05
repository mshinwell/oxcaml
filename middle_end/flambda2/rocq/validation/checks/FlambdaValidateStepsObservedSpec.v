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


(* The steps of the validation, in the form under observers.

   This file is to be reviewed: the statements.

   FlambdaObserversSpec.refines_under_observers takes a list [slots] of
   value slots, a static environment, a heap and a read record. For
   every continuation environment whose entries are observers of
   [slots], the two units run with that continuation environment, no
   variable bindings, and the given static environment, heap and read
   record, and FlambdaObserversSpec.observed_refines relates the run of
   the first to the run of the second. An exit of the first is answered by an
   exit of the second; the second ends only if the first exits or goes
   wrong; where the first goes wrong, nothing is asked. An observer of
   [slots] (FlambdaObserversSpec.observer) is a way out, or a handler
   with no variable, no continuation and no recursive handler kept with
   it, whose body has no [Let_static], names no symbol and no code id,
   and projects none of [slots]. The relation composes at the same
   arguments (refines_under_observers_trans_statement) and has no
   premise that code is closed. This file states each step of the
   validation in that one form, from the statement that its comment
   names:
   - the rewrites stated as [refines] or [equivalent] of two states
     from every continuation environment of observers;
   - the three that remove or add static bindings. Their statements
     ask that the continuation environment is free of some static
     names, and every observer is free of those names
     ([observers_free_of_statement]);
   - the combinator FlambdaGuardScopeSpec.guard_scope, which gives the
     term or what a rewrite makes of it.
   [program_refines_unit_refines_statement] says that
   FlambdaUnusedStaticsSpec.program_refines is
   FlambdaImportsSpec.unit_refines with nothing imported.
   The proofs are in FlambdaValidateStepsObservedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaHeapSpec FlambdaImportsSpec
  FlambdaObserversSpec FlambdaWellFormedSpec FlambdaUnusedStaticsSpec
  FlambdaUnusedHeadStaticsSpec FlambdaGuardScopeSpec FlambdaSharedReadsSpec
  FlambdaKnownSymbolsSpec FlambdaKnownSlotsSpec FlambdaSlotsThroughSpec
  FlambdaClosureOfCodeSpec FlambdaUnusedSlotsSpec
  FlambdaUnusedSlotsObservedSpec FlambdaCopyCodeSpec FlambdaHoistCodeSpec
  FlambdaHoistStaticsSpec FlambdaHoistStaticsObservedSpec.
Import ListNotations.

(* ======================================================================== *)
(* A unit run on its own                                                    *)
(* ======================================================================== *)

(* [program_refines] is [unit_refines] of the empty list of imports:
   the static environment of no import is the empty static
   environment. *)
Definition program_refines_unit_refines_statement : Prop :=
  ∀ source target : expr,
    program_refines source target <-> unit_refines [] source target.

(* ======================================================================== *)
(* An observer has no static name                                           *)
(* ======================================================================== *)

(* An observer of some value slots (FlambdaObserversSpec.observer) is
   free of every set [D] of static names
   (FlambdaUnusedStaticsSpec.cont_free_of). A way out holds no static
   name. A handler that is an observer keeps no variable, no
   continuation and no recursive handler, and its body has no static
   binding and names no symbol and no code id. *)
Definition observer_free_of_statement : Prop :=
  ∀ (D : dropped) (slots : list value_slot) (c : cont_value),
    observer slots c -> cont_free_of D c = true.

(* So is every entry of a continuation environment of observers. *)
Definition observers_free_of_statement : Prop :=
  ∀ (D : dropped) (slots : list value_slot) (conts : cont_env),
    observers slots conts ->
    forallb (fun '(_, c) => cont_free_of D c) conts = true.

(* ======================================================================== *)
(* Static bindings removed or added                                         *)
(* ======================================================================== *)

(* From FlambdaUnusedStaticsSpec.drop_statics_refines_statement, at no
   variable. Take [drop_statics D e = Some e'], and
   [statics_free_of D statics] and [heap_free_of D hp] true. Then
   [refines_under_observers] holds of [e] and [e'], in that order, at
   every [slots]. *)
Definition drop_statics_refines_under_observers_statement : Prop :=
  ∀ (slots : list value_slot) (D : dropped) (e e' : expr)
    (statics : static_env) (hp : heap) (rd : read_record),
    drop_statics D e = Some e' ->
    statics_free_of D statics = true ->
    heap_free_of D hp = true ->
    refines_under_observers slots statics hp rd e e'.

(* From
   FlambdaUnusedHeadStaticsSpec.drop_head_statics_refines_under_statement.
   Take [drop_head_statics D e = Some e'], the same two conditions on
   [statics] and [hp], and [head_free_in statics e = true]. Then
   [refines_under_observers] holds of [e'] and [e], in that order, at
   every [slots]: the term given is the second. *)
Definition drop_head_statics_refines_under_observers_statement : Prop :=
  ∀ (slots : list value_slot) (D : dropped) (e e' : expr)
    (statics : static_env) (hp : heap) (rd : read_record),
    drop_head_statics D e = Some e' ->
    statics_free_of D statics = true ->
    heap_free_of D hp = true ->
    head_free_in statics e = true ->
    refines_under_observers slots statics hp rd e' e.

(* From
   FlambdaUnusedHeadStaticsSpec.add_head_tables_refines_under_statement.
   Take the two conditions on [statics] and [hp] at the names
   [tables_dropped tables], and
   [head_free_in statics (add_head_tables tables e) = true]. Then
   [refines_under_observers] holds of [e] and [add_head_tables tables e],
   in that order, at every [slots]. *)
Definition add_head_tables_refines_under_observers_statement : Prop :=
  ∀ (slots : list value_slot) (tables : list (symbol * list simple))
    (e : expr) (statics : static_env) (hp : heap) (rd : read_record),
    statics_free_of (tables_dropped tables) statics = true ->
    heap_free_of (tables_dropped tables) hp = true ->
    head_free_in statics (add_head_tables tables e) = true ->
    refines_under_observers slots statics hp rd e (add_head_tables tables e).

(* ======================================================================== *)
(* The guard of scope                                                       *)
(* ======================================================================== *)

(* [guard_scope f e] is [f e] or [e]. Where [refines_under_observers]
   holds of [e] and [f e], it holds of [e] and [guard_scope f e], at
   the same value slots, static environment, heap and read record. *)
Definition guard_scope_refines_under_observers_statement : Prop :=
  ∀ (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record) (f : expr -> expr) (e : expr),
    refines_under_observers slots statics hp rd e (f e) ->
    refines_under_observers slots statics hp rd e (guard_scope f e).

(* ======================================================================== *)
(* The rewrites stated from every environment of observers                  *)
(* ======================================================================== *)

(* Each statement of this part has the premises of the statement that
   its comment names, but the premise that the continuation
   environment is one of observers, which is in the relation. Each
   concludes [refines_under_observers] at the value slots, the static
   environment, the empty heap and the empty read record of that
   statement. *)

(* FlambdaSharedReadsSpec.share_reads_refines_observed_statement. *)
Definition share_reads_refines_under_observers_statement : Prop :=
  ∀ (held : held_places) (e : expr) (statics : static_env),
    groups_hold held e = true ->
    Forall (fun binding => code_groups_hold held (snd binding) = true)
      (static_code statics) ->
    classes_agree held statics ->
    refines_under_observers [] statics empty_heap no_reads e
      (share_reads held [] e).

(* FlambdaSharedReadsSpec.share_static_reads_refines_observed_statement. *)
Definition share_static_reads_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (e : expr),
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      (share_static_reads e).

(* FlambdaKnownSymbolsSpec.fold_known_unit_refines_observed_statement. *)
Definition fold_known_unit_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (e e' : expr),
    fold_known_unit e = Some e' ->
    static_names_free_in (imports_statics imports) e = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      e'.

(* FlambdaKnownSlotsSpec.read_slots_refines_observed_statement. *)
Definition read_slots_refines_under_observers_statement : Prop :=
  ∀ (known : known_slots) (syms : list symbol) (e : expr)
    (statics : static_env),
    closed_slots known = true ->
    slots_as known e = true ->
    Forall (fun binding => code_slots_as known (snd binding) = true)
      (static_code statics) ->
    Forall
      (fun binding => allocated_slots_known known (snd binding) = true)
      (static_values statics) ->
    refines_under_observers [] statics empty_heap no_reads e
      (read_slots known syms e).

(* FlambdaKnownSlotsSpec.read_known_slots_refines_observed_statement. *)
Definition read_known_slots_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (e : expr),
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      (read_known_slots e).

(* [read_known_slots_anywhere_refines_observed_statement] of
   FlambdaKnownSlotsSpec.v. *)
Definition read_known_slots_anywhere_refines_under_observers_statement : Prop
  :=
  ∀ (imports : list (symbol * import_class)) (e : expr),
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      (read_known_slots_anywhere e).

(* FlambdaSlotsThroughSpec.read_slots_through_refines_observed_statement. *)
Definition read_slots_through_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (slots : list value_slot)
    (e : expr),
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads e (read_slots_through e).

(* [know_own_closures_through_refines_observed_statement] of
   FlambdaSlotsThroughSpec.v. *)
Definition know_own_closures_through_refines_under_observers_statement : Prop
  :=
  ∀ (imports : list (symbol * import_class)) (slots : list value_slot)
    (e : expr),
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads e (know_own_closures_through e).

(* FlambdaClosureOfCodeSpec.know_own_closures_refines_observed_statement. *)
Definition know_own_closures_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (slots : list value_slot)
    (e : expr),
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads e (know_own_closures e).

(* [drop_unused_slots_refines_observed_statement] of
   FlambdaUnusedSlotsObservedSpec.v. The observers project none of the
   value slots removed. *)
Definition drop_unused_slots_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (dropped : list value_slot)
    (e e' : expr),
    drop_unused_slots dropped e = Some e' ->
    refines_under_observers dropped (imports_statics imports) empty_heap
      no_reads e e'.

(* FlambdaCopyCodeSpec.copy_static_code_refines_observed_statement. *)
Definition copy_static_code_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (slots : list value_slot)
    (ids : list (code_id * code_id)) (symbols : list symbol) (e e' : expr),
    copy_static_code ids symbols e = Some e' ->
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads e e'.

(* FlambdaCopyCodeSpec.with_copies_refines_observed_statement. *)
Definition with_copies_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (slots : list value_slot)
    (copies : list (list (code_id * code_id) * list symbol)) (e : expr),
    refines_under_observers slots (imports_statics imports) empty_heap
      no_reads e (with_copies copies e).

(* FlambdaHoistCodeSpec.hoist_code_equivalent_observed_statement, which
   is an equivalence. Where [hoist_code e = Some e'],
   [refines_under_observers] holds of [e] and [e'] in each order. *)
Definition hoist_code_equivalent_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (e e' : expr),
    hoist_code e = Some e' ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      e'
    ∧ refines_under_observers [] (imports_statics imports) empty_heap
        no_reads e' e.

(* [hoist_statics_equivalent_observed_statement] of
   FlambdaHoistStaticsObservedSpec.v, which is an equivalence. Where
   [hoist_statics u e = Some e'] and [e] binds no static name that the
   imports bind, [refines_under_observers] holds of [e] and [e'] in
   each order. *)
Definition hoist_statics_equivalent_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (u : unit_interface)
    (e e' : expr),
    hoist_statics u e = Some e' ->
    static_names_free_in (imports_statics imports) e = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      e'
    ∧ refines_under_observers [] (imports_statics imports) empty_heap
        no_reads e' e.
