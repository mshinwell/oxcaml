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

(* This pass folds [Phys_equal] on identical simples or distinct symbols.
   It is a normalisation that refines.

   This file is to be reviewed: [fold_same_comparisons] and what it is
   made of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/
   (FlambdaValidateSpec.normalise_expr_before), against what Simplify
   does; and the statements.

   A [with Not_found -> ...] handler compares its parameter with the
   symbol of the exception. [Simplify_binary_primitive.simplify_phys_equal]
   (middle_end/flambda2/simplify/simplify_binary_primitive.ml) asks
   [Provers.prove_physical_equality] (middle_end/flambda2/types/provers.ml)
   about the types of the arguments, and its last match compares their
   aliases. This pass compares the simples in the term. It leaves a symbol
   compared with a constant unchanged, and
   FlambdaNormaliseSpec.fold_constants folds two different constants where
   their comparison has a value.

   Like FlambdaNormaliseSpec.fold_constants, the pass goes into the
   handlers of non-recursive continuations, but not into those of
   recursive ones or into code. Where the comparison has an answer, it is
   the constant of the fold (FlambdaPrimitiveLawsSpec.phys_equal_same_statement
   and phys_equal_symbols_statement). It has none on some values (the CRs
   before FlambdaPrimitiveSpec.eval_binary_primitive), so the pass only
   refines, and the validation applies it to the term before only.

   The proofs are in FlambdaSameComparisonProofs.v; that the pass keeps
   scope is stated in FlambdaSameComparisonScopeSpec.v. The README.md of
   middle_end/flambda2/rocq/ explains the terms refinement, normalisation
   and the term before. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaPrimitive
  FlambdaPrimitiveSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaHeapSpec.
Import ListNotations.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* The answer of [Phys_equal op] on two values that are the same, as a
   constant: FlambdaPrimitiveSpec.naked_bool of [true] for [Phys_eq] and
   of [false] for [Phys_neq]. *)
Definition same_answer (op : equality_comparison) : const :=
  Naked_immediate
    match op with
    | Phys_eq => 1
    | Phys_neq => 0
    end.

(* The answer of [Phys_equal op] where the two values differ:
   [naked_bool] of [false] for [Phys_eq] and of [true] for [Phys_neq]. *)
Definition different_answer (op : equality_comparison) : const :=
  Naked_immediate
    match op with
    | Phys_eq => 0
    | Phys_neq => 1
    end.

(* A [Phys_equal] of a simple against itself becomes [same_answer], and
   one of two different symbols becomes [different_answer]. *)
Definition fold_same_comparison (d : named) : named :=
  match d with
  | Prim (Binary (Phys_equal op)) [a; b] =>
    if simple_eq_dec a b
    then Simple (Const (same_answer op))
    else
      match a, b with
      | Symbol _, Symbol _ => Simple (Const (different_answer op))
      | Symbol _, (Var _ | Const _) | (Var _ | Const _), _ => d
      end
  | Prim _ _ | Simple _ | Set_of_closures _ _ | Closure_of_set _ _ _
  | Project_value_slot _ _ | Project_value_slot_from _ _ _
  | Project_function_slot _ _ _ =>
    d
  end.

Fixpoint fold_same_comparisons (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind (fold_same_comparison d) (fold_same_comparisons body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (fold_same_comparisons body)
  | Let_static bindings body =>
    Let_static bindings (fold_same_comparisons body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    Let_cont_non_recursive k
      (Handler params metadata (fold_same_comparisons handler))
      (fold_same_comparisons body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (fold_same_comparisons body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* Where the defining expression has a value, what the pass makes of it
   has that value. *)
Definition fold_same_comparison_sound_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (d : named) (v : value),
    eval_named statics vars d = Some v ->
    eval_named statics vars (fold_same_comparison d) = Some v.

Definition fold_same_comparisons_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (fold_same_comparisons e).

(* Where [exec_prim] compares a value with itself and has an answer, the
   answer is [same_answer op] and the heap is unchanged. The value may be
   a location. *)
Definition phys_equal_same_heap_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (op : equality_comparison)
    (v result : value),
    exec_prim statics h (Binary (Phys_equal op)) [v; v] = Some (result, h') ->
    result = Value_const (same_answer op) ∧ h' = h.

(* Where [exec_prim] compares two different symbols and has an answer,
   the answer is [different_answer op] and the heap is unchanged. *)
Definition phys_equal_symbols_heap_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (op : equality_comparison)
    (s1 s2 : symbol) (result : value),
    s1 <> s2 ->
    exec_prim statics h (Binary (Phys_equal op))
      [Value_symbol s1; Value_symbol s2]
    = Some (result, h') ->
    result = Value_const (different_answer op) ∧ h' = h.

Definition fold_same_comparisons_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    fold_same_comparisons (rename_expr r e)
    = rename_expr r (fold_same_comparisons e).
