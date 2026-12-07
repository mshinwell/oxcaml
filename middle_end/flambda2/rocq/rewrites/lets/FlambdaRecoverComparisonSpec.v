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

(* A pass that recovers integer comparisons from tests against zero.
   A test against zero of the tagged result of a three-way comparison
   becomes the comparison of its operands: a normalisation that refines.

   This file is to be reviewed: [recover_known_comparisons] and what it
   is made of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/
   (FlambdaValidateSpec.normalise_expr_before); the table
   [against_zero], against the compiler's; and the statements.

   In the source, [compare a b < 0] or [compare a b = 0] reaches Simplify
   as a three-way [Int_comp kind (Yielding_int_like_compare_functions s)]
   of the operands, whose naked result -1, 0 or 1 is tagged by
   [Tag_immediate] and then tested against the tagged immediate 0 by
   [Int_comp] or, for equality, by [Phys_equal]. Simplify makes the test a
   comparison of the operands, from what its environment records for
   common subexpression elimination
   ([Simplify_binary_primitive.recover_comparison_primitive],
   [Downwards_env.find_comparison_result], [Comparison_result.create]; in
   middle_end/flambda2/simplify/, files simplify_binary_primitive.ml and
   comparison_result.ml).

   At a [Let] binding a shareable primitive, [computed_under_let] records
   the variable, primitive and arguments in [computed] unless the variable
   occurs among the arguments (FlambdaCseSpec.v). The pass rewrites
   only the [Let] of the test; the [Let]s of the three-way comparison and
   its tagging stay, for other rewrites to remove if unused. As in
   FlambdaCseSpec.v, it forgets under a binder what mentions the bound
   variable, and goes into the handlers of non-recursive continuations
   but not into those of recursive ones or into code.

   The statements say that the result refines the term and that the pass
   commutes with renaming; FlambdaRecoverComparisonScopeSpec.v states that
   it keeps scope. The README.md of middle_end/flambda2/rocq/ explains them. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaPrimitive FlambdaPrimitiveSpec
  FlambdaSemanticsSpec FlambdaNormaliseSpec FlambdaNominalSpec
  FlambdaCseSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is known of a variable                                              *)
(* ======================================================================== *)

(* The first answer that [f] gives on the entries of [known]. A variable
   may have several entries; every entry that this file reads holds where
   the pass runs (FlambdaRecoverComparisonProofs.comparisons_hold). *)
Fixpoint first_known {A : Type}
    (f : variable * (prim * list simple) -> option A) (known : computed)
    : option A :=
  match known with
  | [] => None
  | entry :: known =>
    match f entry with
    | Some a => Some a
    | None => first_known f known
    end
  end.

(* What a three-way comparison is: the kind of the integers compared,
   how they are read, and the arguments of the comparison. *)
Definition comparison : Type := standard_int * signedness * list simple.

(* The three-way comparison that [entry] says [u] holds the result of, if
   any. *)
Definition comparison_held (u : variable)
    (entry : variable * (prim * list simple)) : option comparison :=
  match entry with
  | (y,
     (Binary (Int_comp kind (Yielding_int_like_compare_functions s)),
      operands)) =>
    if Pos.eqb u y then Some (kind, s, operands) else None
  | _ => None
  end.

(* If [entry] says that [t] holds [Tag_immediate] of a variable [u], the
   three-way comparison that [known] says [u] holds the result of, if
   any. *)
Definition tagged_comparison_held (known : computed) (t : variable)
    (entry : variable * (prim * list simple)) : option comparison :=
  match entry with
  | (y, (Unary Tag_immediate, [Var u])) =>
    if Pos.eqb t y then first_known (comparison_held u) known else None
  | _ => None
  end.

(* If [tagged] is a variable, the three-way comparison that [known] says
   it holds the tagged result of, if any. *)
Definition compared (known : computed) (tagged : simple)
    : option comparison :=
  match tagged with
  | Var t => first_known (tagged_comparison_held known t) known
  | _ => None
  end.

(* ======================================================================== *)
(* The test, and the comparison it becomes                                  *)
(* ======================================================================== *)

(* Whether [s] is the constant tagged immediate 0. *)
Definition is_tagged_zero (s : simple) : bool :=
  match s with
  | Const (Tagged_immediate i) => Z.eqb i 0
  | _ => false
  end.

(* The comparison that [p] makes of two tagged immediates to yield a
   boolean, if it makes one: [Phys_equal], which on tagged immediates
   compares the integers, or [Int_comp] at the tagged immediates. *)
Definition tested (p : prim) : option int_comparison :=
  match p with
  | Binary (Phys_equal Phys_eq) => Some Int_eq
  | Binary (Phys_equal Phys_neq) => Some Int_neq
  | Binary (Int_comp Standard_tagged_immediate (Yielding_bool c)) => Some c
  | _ => None
  end.

(* The comparison with its arguments the other way round. *)
Definition swap_comparison (c : int_comparison) : int_comparison :=
  match c with
  | Int_eq => Int_eq
  | Int_neq => Int_neq
  | Int_lt s => Int_gt s
  | Int_gt s => Int_lt s
  | Int_le s => Int_ge s
  | Int_ge s => Int_le s
  end.

(* The comparison of the two operands, if any, that amounts to the test
   [c] against 0 of their three-way comparison of signedness [s]
   ([Comparison_result.convert_result_compared_to_tagged_zero]). *)
Definition against_zero (s : signedness) (c : int_comparison)
    : option int_comparison :=
  match c with
  | Int_eq => Some Int_eq
  | Int_neq => Some Int_neq
  | Int_lt Signed => Some (Int_lt s)
  | Int_gt Signed => Some (Int_gt s)
  | Int_le Signed => Some (Int_le s)
  | Int_ge Signed => Some (Int_ge s)
  | Int_lt Unsigned => None
  | Int_gt Unsigned => Some Int_neq
  | Int_le Unsigned => Some Int_eq
  | Int_ge Unsigned => None
  end.

(* The comparison of the operands, if any, that amounts to the test [c]
   of [tagged] against [zero], where [zero] is the constant 0 and [known]
   says that [tagged] holds the tagged result of a three-way comparison. *)
Definition recover_one_way (known : computed) (tagged zero : simple)
    (c : int_comparison) : option named :=
  if is_tagged_zero zero
  then
    match compared known tagged with
    | Some (kind, s, operands) =>
      match against_zero s c with
      | Some c' =>
        Some (Prim (Binary (Int_comp kind (Yielding_bool c'))) operands)
      | None => None
      end
    | None => None
    end
  else None.

(* For a test that [tested] recognises, [recover_one_way] with the zero
   on the right, and else with the arguments and the test swapped; [d]
   itself if neither answers or if [d] is not such a test. *)
Definition recover_comparison (known : computed) (d : named) : named :=
  match d with
  | Prim p [arg1; arg2] =>
    match tested p with
    | Some c =>
      match recover_one_way known arg1 arg2 c with
      | Some d' => d'
      | None =>
        match recover_one_way known arg2 arg1 (swap_comparison c) with
        | Some d' => d'
        | None => d
        end
      end
    | None => d
    end
  | _ => d
  end.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

Fixpoint recover_comparisons_knowing (known : computed) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind (recover_comparison known d)
      (recover_comparisons_knowing (computed_under_let known x d) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (recover_comparisons_knowing (forget_computed_vars xs known) body)
  | Let_static bindings body =>
    Let_static bindings (recover_comparisons_knowing known body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (recover_comparisons_in_handler known h)
      (recover_comparisons_knowing known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (recover_comparisons_knowing known body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with recover_comparisons_in_handler (known : computed)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (recover_comparisons_knowing (forget_computed_vars params known)
         handler)
  end.

Definition recover_known_comparisons (e : expr) : expr :=
  recover_comparisons_knowing [] e.

Definition recover_known_comparisons_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (recover_known_comparisons e).

(* ======================================================================== *)
(* The pass commutes with renaming                                          *)
(* ======================================================================== *)

(* [known] is renamed with the term (FlambdaCseSpec.rename_computed). *)
Definition recover_comparisons_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : computed) (e : expr),
    recover_comparisons_knowing (rename_computed r known) (rename_expr r e)
    = rename_expr r (recover_comparisons_knowing known e).

(* The pass as the validation runs it, with nothing known. *)
Definition recover_known_comparisons_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    recover_known_comparisons (rename_expr r e)
    = rename_expr r (recover_known_comparisons e).
