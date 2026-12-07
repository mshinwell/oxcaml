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

   Each of the four liftings of the validation tests the unit before it
   lifts, with [exits_plain_fine] (FlambdaLiftSpec.v) and
   [free_of_heap_fine] (FlambdaHeapFreeSpec.v). FlambdaLiftObservedSpec.v
   states each lifting without the two tests in [refines_under_observers],
   at the empty list of value slots: for observers that may project any
   value slot. This file states that where a lifting with its tests gives
   a term, the lifting without them gives the same term. So each lifting
   with its tests has the refinement of its counterpart, if the result
   binds no static name that the imports bind; and [with_lifting]
   (FlambdaValidateSpec.v), which makes the four in turn, has the
   refinement where [lifting_free_in] passes. The README.md of
   middle_end/flambda2/rocq/ explains the term observer. The proofs are in
   FlambdaLiftTestedObservedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaWellFormedSpec
  FlambdaImportsSpec FlambdaObserversSpec FlambdaUnusedStaticsSpec
  FlambdaLiftSpec FlambdaLiftFromCodeSpec FlambdaLiftFromArmsSpec
  FlambdaLiftAroundSpec FlambdaLiftObservedSpec FlambdaValidateSpec
  FlambdaValidateImportsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A lifting with its tests gives what its counterpart gives                *)
(* ======================================================================== *)

(* Where [lift_to_head_unit] (FlambdaLiftFromArmsSpec.v) gives a term,
   [lift_to_head_unit_observed] gives the same term. *)
Definition lift_to_head_unit_gives_observed_statement : Prop :=
  ∀ (u : unit_interface) (lets : list (path * lift_to)) (e e' : expr),
    lift_to_head_unit u lets e = Some e' ->
    lift_to_head_unit_observed u lets e = Some e'.

(* The same for [lift_from_code_unit] (FlambdaLiftFromCodeSpec.v). *)
Definition lift_from_code_unit_gives_observed_statement : Prop :=
  ∀ (u : unit_interface) (K : lets_in_code) (e e' : expr),
    lift_from_code_unit u K e = Some e' ->
    lift_from_code_unit_observed u K e = Some e'.

(* The same for [lift_unit] (FlambdaLiftSpec.v). *)
Definition lift_unit_gives_observed_statement : Prop :=
  ∀ (L : lifting) (e e' : expr),
    lift_unit L e = Some e' -> lift_unit_observed L e = Some e'.

(* The same for [lift_around_unit] (FlambdaLiftAroundSpec.v). *)
Definition lift_around_unit_gives_observed_statement : Prop :=
  ∀ (u : unit_interface) (lets : list (path * lift_to))
    (places : list (path * list path)) (e e' : expr),
    lift_around_unit u lets places e = Some e' ->
    lift_around_unit_observed u lets places e = Some e'.

(* ======================================================================== *)
(* Each lifting with its tests, under observers                             *)
(* ======================================================================== *)

(* If [lift_to_head_unit] gives a term [e'] that binds no static name that
   the imports bind, [refines_under_observers] holds from [e] to [e'], at
   the empty list of value slots, from the static environment of the
   imports, the empty heap and the empty read record. *)
Definition lift_to_head_unit_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (u : unit_interface)
    (lets : list (path * lift_to)) (e e' : expr),
    lift_to_head_unit u lets e = Some e' ->
    static_names_free_in (imports_statics imports) e' = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      e'.

(* The same for [lift_from_code_unit]. *)
Definition lift_from_code_unit_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (u : unit_interface)
    (K : lets_in_code) (e e' : expr),
    lift_from_code_unit u K e = Some e' ->
    static_names_free_in (imports_statics imports) e' = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      e'.

(* The same for [lift_unit]. *)
Definition lift_unit_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (L : lifting) (e e' : expr),
    lift_unit L e = Some e' ->
    static_names_free_in (imports_statics imports) e' = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      e'.

(* The same for [lift_around_unit]. *)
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

(* Where [lifting_free_in] passes, [refines_under_observers] holds from [e]
   to [with_lifting L e], at the empty list of value slots, from the static
   environment of the imports, the empty heap and the empty read record.
   [lifting_free_in] tests against the imports the term that each lifting
   gives and, where [L] has tables, the names bound at the head of what
   [add_head_tables] gives; it makes no import check on the copies. *)
Definition with_lifting_refines_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (L : lifting) (e : expr),
    lifting_free_in (imports_statics imports) L e = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      (with_lifting L e).
