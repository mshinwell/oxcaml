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


(* The four liftings with their tests, in the form under observers.

   This file is to be reviewed: the statements.

   Each of the four liftings of the validation makes two tests of the
   text of the unit before it lifts (FlambdaLiftSpec.exits_plain_fine,
   FlambdaHeapFreeSpec.free_of_heap_fine). FlambdaLiftObservedSpec.v has
   each lifting without the two tests, and states it in the relation
   FlambdaObserversSpec.refines_under_observers, from the unit to the
   term lifted, at the empty list of value slots: for every
   continuation environment of observers that may project any value
   slot. Here:
   - where a lifting with its tests gives a term, the lifting without
     the tests gives the same term;
   - so each lifting with its tests has the statement of its
     counterpart, with the same premise: the term that it gives binds
     no static name that the imports bind;
   - FlambdaValidateSpec.with_lifting, which makes the four in turn and
     leaves the term as it is where a lifting gives none, has the
     statement in that relation where the test of the imports
     FlambdaValidateImportsSpec.lifting_free_in passes.
   [with_lifting] and FlambdaLiftObservedSpec.with_lifting_observed need
   not give the same term: where a test of the text fails, the lifting
   with its tests gives none, and its counterpart may still give one.
   The proofs are in FlambdaLiftTestedObservedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaWellFormedSpec
  FlambdaImportsSpec FlambdaObserversSpec FlambdaUnusedStaticsSpec
  FlambdaLiftSpec FlambdaLiftFromCodeSpec FlambdaLiftFromArmsSpec
  FlambdaLiftAroundSpec FlambdaLiftObservedSpec FlambdaValidateSpec
  FlambdaValidateImportsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A lifting with its tests gives what its counterpart gives                *)
(* ======================================================================== *)

(* Where FlambdaLiftFromArmsSpec.lift_to_head_unit gives a term, the
   lifting without the two tests gives the same term. *)
Definition lift_to_head_unit_gives_observed_statement : Prop :=
  ∀ (u : unit_interface) (lets : list (path * lift_to)) (e e' : expr),
    lift_to_head_unit u lets e = Some e' ->
    lift_to_head_unit_observed u lets e = Some e'.

(* The same of FlambdaLiftFromCodeSpec.lift_from_code_unit. *)
Definition lift_from_code_unit_gives_observed_statement : Prop :=
  ∀ (u : unit_interface) (K : lets_in_code) (e e' : expr),
    lift_from_code_unit u K e = Some e' ->
    lift_from_code_unit_observed u K e = Some e'.

(* The same of FlambdaLiftSpec.lift_unit. *)
Definition lift_unit_gives_observed_statement : Prop :=
  ∀ (L : lifting) (e e' : expr),
    lift_unit L e = Some e' -> lift_unit_observed L e = Some e'.

(* The same of FlambdaLiftAroundSpec.lift_around_unit. *)
Definition lift_around_unit_gives_observed_statement : Prop :=
  ∀ (u : unit_interface) (lets : list (path * lift_to))
    (places : list (path * list path)) (e e' : expr),
    lift_around_unit u lets places e = Some e' ->
    lift_around_unit_observed u lets places e = Some e'.

(* ======================================================================== *)
(* Each lifting with its tests, under observers                             *)
(* ======================================================================== *)

(* Where [lift_to_head_unit] gives a term [e'] that binds no static
   name that the imports bind, [refines_under_observers] holds of [e]
   and [e'], in that order, at the empty list of value slots, from the
   static environment of the imports, the empty heap and the empty
   read record. *)
Definition lift_to_head_unit_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (u : unit_interface)
    (lets : list (path * lift_to)) (e e' : expr),
    lift_to_head_unit u lets e = Some e' ->
    static_names_free_in (imports_statics imports) e' = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      e'.

(* The same of [lift_from_code_unit]. *)
Definition lift_from_code_unit_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (u : unit_interface)
    (K : lets_in_code) (e e' : expr),
    lift_from_code_unit u K e = Some e' ->
    static_names_free_in (imports_statics imports) e' = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      e'.

(* The same of [lift_unit]. *)
Definition lift_unit_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (L : lifting) (e e' : expr),
    lift_unit L e = Some e' ->
    static_names_free_in (imports_statics imports) e' = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      e'.

(* The same of [lift_around_unit]. *)
Definition lift_around_unit_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (u : unit_interface)
    (lets : list (path * lift_to)) (places : list (path * list path))
    (e e' : expr),
    lift_around_unit u lets places e = Some e' ->
    static_names_free_in (imports_statics imports) e' = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      e'.

(* ======================================================================== *)
(* The four in turn, with the tables and the copies                         *)
(* ======================================================================== *)

(* [with_lifting L e] makes the four liftings in turn, each of the
   term before it; a lifting that gives none leaves that term. Then
   FlambdaUnusedHeadStaticsSpec.add_head_tables tries the tables of the
   guess, and FlambdaCopyCodeSpec.with_copies its copies of code.
   [lifting_free_in] tests, against the imports, the term that each
   lifting gives and, where the guess has tables, the names bound at
   the head of what [add_head_tables] gives; it makes no test of the
   copies. Where it passes, [refines_under_observers] holds of [e] and
   [with_lifting L e], in that order, at the empty list of value
   slots, from the static environment of the imports, the empty heap
   and the empty read record. *)
Definition with_lifting_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (L : lifting) (e : expr),
    lifting_free_in (imports_statics imports) L e = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      (with_lifting L e).
