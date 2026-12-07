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

(* Merging a [Let] with the inner [Let] that aliases its variable. The pass
   is a normalisation of the term after Simplify and an equivalence. The
   README.md of middle_end/flambda2/rocq/ explains the terms normalisation,
   the term after, equivalent and commutes with renaming.

   This file is to be reviewed: [merge_alias_lets], which is extracted
   and run by the validation of middle_end/flambda2/tests/semantics/ on
   the term after Simplify (FlambdaValidateSpec.normalise_expr_after
   and [normalise_after_round]), and the statement.

   [merge_alias_lets] turns let x = d in let y = x in rest into
   let y = d in rest, where the two [Let]s are at the same kind and x is
   not free in rest (FlambdaNormaliseSpec.var_free_b). Such a pair can
   arise when the validation inlines a call and then inlines its return
   continuation. The pass is applied before
   FlambdaAliasesSpec.follow_aliases, which cannot put x for y where rest
   binds x again, for example where the same code is inlined at a second
   call in rest. The pass goes into the handlers of non-recursive
   continuations, not into those of recursive ones or into the bodies of
   code.

   [merge_alias_lets_equivalent_statement] says that the result is
   equivalent to the term under all environments, and
   [merge_alias_lets_renamed_statement] that the pass commutes with
   renaming. The proofs are in FlambdaAliasLetsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaSemanticsSpec FlambdaNormaliseSpec FlambdaNominalSpec.
Import ListNotations.

Fixpoint merge_alias_lets (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    match merge_alias_lets body with
    | Let y kind' (Simple (Var x')) body' =>
      if Pos.eqb x' x && kind_eqb kind' kind && negb (var_free_b x body')
      then Let y kind d body'
      else Let x kind d (Let y kind' (Simple (Var x')) body')
    | body' => Let x kind d body'
    end
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (merge_alias_lets body)
  | Let_static bindings body => Let_static bindings (merge_alias_lets body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    Let_cont_non_recursive k
      (Handler params metadata (merge_alias_lets handler))
      (merge_alias_lets body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (merge_alias_lets body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

Definition merge_alias_lets_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (merge_alias_lets e).

(* The pass commutes with renaming. *)
Definition merge_alias_lets_renamed_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    merge_alias_lets (rename_expr r e) = rename_expr r (merge_alias_lets e).
