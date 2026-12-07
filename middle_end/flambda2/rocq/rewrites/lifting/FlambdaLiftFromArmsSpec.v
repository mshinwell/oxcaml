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

(* Lifting out of the arms of a test to the head of a unit.

   This file is to be reviewed: [lift_to_head], against what Simplify
   does (below); [lift_to_head_unit], which is extracted and run by the
   validation of middle_end/flambda2/tests/semantics/; and the
   statements.

   Simplify lifts a closure that captures no variable out of an arm of a
   test that is not resolved, as it lifts out of code
   (FlambdaLiftFromCodeSpec.v), and binds its symbol at the nearest place
   at toplevel that it comes back through: under the last [Let] at
   toplevel before the test. The arms are handlers that are not at
   toplevel (FlambdaWellFormedSpec.handler_at_unit_toplevel), so
   FlambdaLiftSpec.lift_expr, which makes a [Let] a static binding where
   it stands, cannot be used there.

   [lift_to_head] binds the symbols instead in one group around the whole
   unit (FlambdaLiftFromCodeSpec.lift_from_code, with no code named). It
   lifts a [Let] of a closure, an immutable block, a boxed number or an
   immutable array whose parts are symbols and constants ([closed_named])
   at a path that the guess names, outside the bodies of code; the
   handlers of recursive continuations are entered. The guess is not
   trusted. One comparison of the validation first moves to the head of
   each term, where it can, the static bindings that mention no variable
   (FlambdaValidateSpec.with_statics_first).

   The README.md of middle_end/flambda2/rocq/ explains the terms
   refinement, run on its own and commutes with renaming. The proofs are
   in FlambdaLiftFromArmsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaWellFormedSpec
  FlambdaUnusedStaticsSpec FlambdaImportsSpec FlambdaHeapFreeSpec
  FlambdaLiftSpec FlambdaLiftFromCodeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* The unit with each [Let] at a path of [lets] that [lifted_out] lifts
   made an alias of its symbol, and the bindings that stand for them, less
   those that repeat an earlier one, in one group around it; the unit
   itself if nothing is lifted. *)
Definition lift_to_head (lets : list (path * lift_to)) (e : expr) : expr :=
  let bindings := once_each [] (lifted_out_bindings lets root e) in
  match bindings with
  | [] => e
  | _ :: _ => Let_static bindings (lift_from_code [] lets root e)
  end.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* The check returns the lifted unit if it is well formed and the input
   passes the checks for exits with only symbols and constants and for heap
   use (see the CR before FlambdaLiftSpec.lift_unit). *)
Definition lift_to_head_unit (u : unit_interface)
    (lets : list (path * lift_to)) (e : expr) : option expr :=
  let lifted := lift_to_head lets e in
  if
    exits_plain_fine e
    && free_of_heap_fine e
    && well_formed_unit u lifted
  then Some lifted
  else None.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* What [lift_to_head_unit] gives refines the unit, run on its own. *)
Definition lift_to_head_unit_program_refines_statement : Prop :=
  ∀ (u : unit_interface) (lets : list (path * lift_to)) (e e' : expr),
    lift_to_head_unit u lets e = Some e' -> program_refines e e'.

(* What [lift_to_head_unit] gives refines the unit run from its imports,
   if the result binds no name that the imports bind. The group at the
   head is executed even where the arm of its [Let] is not, so a symbol
   of it that is an import would be bound twice. *)
Definition lift_to_head_unit_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (u : unit_interface)
    (lets : list (path * lift_to)) (e e' : expr),
    lift_to_head_unit u lets e = Some e' ->
    static_names_free_in (imports_statics imports) e' = true ->
    unit_refines imports e e'.

(* The rewrite commutes with renaming: a [Let] is named by its path, and
   what stands for a [Let] lifted mentions no variable and no
   continuation. *)
Definition lift_to_head_equivariant_statement : Prop :=
  ∀ (r : renaming) (lets : list (path * lift_to)) (e : expr),
    rename_expr r (lift_to_head lets e) = lift_to_head lets (rename_expr r e).
