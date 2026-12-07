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


(* The liftings to symbols without the test of the exits or of the heap.

   This file is to be reviewed: the four functions, each against the
   function that it stands beside; [liftings_observed] and
   [with_lifting_observed], against FlambdaValidateSpec.with_lifting;
   and the six statements.

   Four functions apply a lifting to a unit if its conditions hold:
   FlambdaLiftFromArmsSpec.lift_to_head_unit,
   FlambdaLiftFromCodeSpec.lift_from_code_unit, FlambdaLiftSpec.lift_unit
   and FlambdaLiftAroundSpec.lift_around_unit. Two of the conditions are
   the test of the exits, FlambdaLiftSpec.exits_plain_fine, and the test
   of the heap, FlambdaHeapFreeSpec.free_of_heap_fine. Without them, the
   unit lifted may exit with a symbol, or leave one in a cell, where the
   unit has what the symbol is bound to (FlambdaLiftSpec.value_lifted).

   The functions here are those four with the two tests left out. Each
   statement says that [refines_under_observers] holds of the unit, as
   source, and of the unit lifted, as target, run from the static
   environment of the imports (FlambdaImportsSpec.imports_statics) and the
   empty heap. The README.md of middle_end/flambda2/rocq/ explains the
   terms observer and refinement.

   FlambdaValidateSpec.validate_unit calls none of these functions. The
   second check of a unit, FlambdaValidateRelatedSpec.validate_unit_related,
   does, and its answer is not a verdict of the validation.

   The proofs are in FlambdaLiftObservedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaWellFormedSpec FlambdaImportsSpec
  FlambdaObserversSpec FlambdaMyClosureSpec FlambdaLiftSpec
  FlambdaLiftFromCodeSpec FlambdaLiftFromArmsSpec FlambdaLiftAroundSpec
  FlambdaUnusedHeadStaticsSpec FlambdaCopyCodeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The four liftings without the two tests of the unit                      *)
(* ======================================================================== *)

(* FlambdaLiftFromArmsSpec.lift_to_head_unit without the two tests: it
   asks only that the result is a well-formed unit. *)
Definition lift_to_head_unit_observed (u : unit_interface)
    (lets : list (path * lift_to)) (e : expr) : option expr :=
  let lifted := lift_to_head lets e in
  if well_formed_unit u lifted then Some lifted else None.

(* FlambdaLiftFromCodeSpec.lift_from_code_unit without the two tests: it
   asks only that the result is a well-formed unit. *)
Definition lift_from_code_unit_observed (u : unit_interface)
    (K : lets_in_code) (e : expr) : option expr :=
  let lifted := lift_from_code K [] root e in
  if well_formed_unit u lifted then Some lifted else None.

(* FlambdaLiftSpec.lift_unit without the two tests: it asks that the
   result is a well-formed unit, and that it makes a closure of code to
   which [L] gives a symbol only as that symbol ([only_closures_of]). *)
Definition lift_unit_observed (L : lifting) (e : expr) : option expr :=
  let lifted :=
    bind_my_closures (lifted_my_closures L)
      (lift_expr (lifted_lets L) root e)
  in
  if
    well_formed_unit (lifting_unit L) lifted
    && only_closures_of (lifted_my_closures L) lifted
  then Some lifted
  else None.

(* FlambdaLiftAroundSpec.lift_around_unit without the two tests: it asks
   that the guess passes [around_ok] and that the result is a well-formed
   unit. *)
Definition lift_around_unit_observed (u : unit_interface)
    (lets : list (path * lift_to)) (places : list (path * list path))
    (e : expr) : option expr :=
  let groups := groups_of lets places e in
  let lifted := lift_around lets groups root e in
  if around_ok lets groups [] root e && well_formed_unit u lifted
  then Some lifted
  else None.

(* ======================================================================== *)
(* The four in turn                                                         *)
(* ======================================================================== *)

(* Each of these applies one of the four to the term where its conditions
   hold, and gives the term unchanged where they do not. The lifting [L]
   is the one that FlambdaValidateSpec.with_lifting is given. *)
Definition to_head_observed (L : lifting) (e : expr) : expr :=
  match lift_to_head_unit_observed (lifting_unit L) (lifted_to_head L) e with
  | Some e' => e'
  | None => e
  end.

Definition out_of_code_observed (L : lifting) (e : expr) : expr :=
  match
    lift_from_code_unit_observed (lifting_unit L) (lifted_out_of_code L) e
  with
  | Some e' => e'
  | None => e
  end.

Definition lets_observed (L : lifting) (e : expr) : expr :=
  match lift_unit_observed L e with
  | Some e' => e'
  | None => e
  end.

Definition around_observed (L : lifting) (e : expr) : expr :=
  match
    lift_around_unit_observed (lifting_unit L) (lifted_around L)
      (groups_put L) e
  with
  | Some e' => e'
  | None => e
  end.

(* The four in the order of FlambdaValidateSpec.with_lifting: to the
   head of the unit, out of code, where the [Let]s stand, and to a group
   around. The paths of each are paths in the term that it is given. *)
Definition liftings_observed (L : lifting) (e : expr) : expr :=
  around_observed L
    (lets_observed L (out_of_code_observed L (to_head_observed L e))).

(* FlambdaValidateSpec.with_lifting without the two tests: after the four
   liftings, FlambdaUnusedHeadStaticsSpec.add_head_tables tries to add the
   tables of [L] at the head, then FlambdaCopyCodeSpec.with_copies tries
   its copies of code. *)
Definition with_lifting_observed (L : lifting) (e : expr) : expr :=
  with_copies (code_copied L)
    (add_head_tables (tables_put L) (liftings_observed L e)).

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* This statement and the three after it say that
   [refines_under_observers] holds of the unit, as source, and of what the
   function gives, as target, if what the function gives binds no name
   that the imports bind (FlambdaImportsSpec.static_names_free_in). *)
Definition lift_to_head_unit_observed_refines_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (u : unit_interface)
    (lets : list (path * lift_to)) (e e' : expr),
    lift_to_head_unit_observed u lets e = Some e' ->
    (* CR-someday mshinwell: [static_names_free_in], a premise of the six
       statements, leaves out a unit lifted that binds a name of the
       imports, even in a binding that no run reaches. *)
    static_names_free_in (imports_statics imports) e' = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      e'.

Definition lift_from_code_unit_observed_refines_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (u : unit_interface)
    (K : lets_in_code) (e e' : expr),
    lift_from_code_unit_observed u K e = Some e' ->
    static_names_free_in (imports_statics imports) e' = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      e'.

Definition lift_unit_observed_refines_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (L : lifting) (e e' : expr),
    lift_unit_observed L e = Some e' ->
    static_names_free_in (imports_statics imports) e' = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      e'.

Definition lift_around_unit_observed_refines_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (u : unit_interface)
    (lets : list (path * lift_to)) (places : list (path * list path))
    (e e' : expr),
    lift_around_unit_observed u lets places e = Some e' ->
    static_names_free_in (imports_statics imports) e' = true ->
    refines_under_observers [] (imports_statics imports) empty_heap no_reads e
      e'.

(* [refines_under_observers] holds likewise of the unit and of the four in
   turn, if what each of the four gives binds no name that the imports
   bind. *)
Definition liftings_observed_refines_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (L : lifting) (e : expr),
    let statics := imports_statics imports in
    let at_head := to_head_observed L e in
    let out_of_code := out_of_code_observed L at_head in
    let lifted := lets_observed L out_of_code in
    static_names_free_in statics at_head = true ->
    static_names_free_in statics out_of_code = true ->
    static_names_free_in statics lifted = true ->
    static_names_free_in statics (liftings_observed L e) = true ->
    refines_under_observers [] statics empty_heap no_reads e
      (liftings_observed L e).

(* The same of [with_lifting_observed]. The first three premises are of
   the same intermediate terms; the last is of the whole result, after the
   tables and the copies of code. *)
Definition with_lifting_observed_refines_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (L : lifting) (e : expr),
    let statics := imports_statics imports in
    let at_head := to_head_observed L e in
    let out_of_code := out_of_code_observed L at_head in
    let lifted := lets_observed L out_of_code in
    static_names_free_in statics at_head = true ->
    static_names_free_in statics out_of_code = true ->
    static_names_free_in statics lifted = true ->
    static_names_free_in statics (with_lifting_observed L e) = true ->
    refines_under_observers [] statics empty_heap no_reads e
      (with_lifting_observed L e).
