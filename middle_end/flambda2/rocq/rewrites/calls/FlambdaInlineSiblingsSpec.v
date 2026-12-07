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

(* A rewrite that inlines direct calls between code bindings of one group.
   It is a normalisation that refines.

   This file is to be reviewed: [inline_sibling_calls] and
   [inline_in_group], which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/ (FlambdaValidateSpec.v), and
   the statements.

   In the body of code, FlambdaNormaliseSpec.inline_calls knows the code
   of the groups of static bindings around the group that binds it, but
   not the code of that group. A round of the validation merges the
   groups that follow one another (FlambdaNormaliseSpec.merge_statics),
   as Simplify does. If a call becomes direct and its callee is in the
   caller's group, [inline_calls] cannot use that binding. This rewrite
   makes the other code bindings of the group available to
   [inline_calls].

   Both statements hold for any list [kept] of code ids whose calls must
   not be inlined. The validation gives the code that calls itself
   through other code, so that a round does not unroll a recursion.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   normalisation, refinement and commuting with renaming. The proofs are
   in FlambdaInlineSiblingsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaNormaliseSpec.
Import ListNotations.

(* For each binding of [todo] in turn, [inline_in_group] rewrites it by
   [inline_calls], knowing the code of [done] and of the rest of [todo],
   then appends the result to [done]. *)
Fixpoint inline_in_group (kept : list code_id)
    (done todo : list static_binding) : list static_binding :=
  match todo with
  | [] => done
  | binding :: todo =>
    let others := codes_of (done ++ todo) [] in
    inline_in_group kept
      (done ++ [inline_calls_in_binding kept others binding]) todo
  end.

(* [inline_in_group] at every group of static bindings of an expression,
   except those in the body of code or in the handler of a recursive
   continuation. *)
Fixpoint inline_sibling_calls (kept : list code_id) (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (inline_sibling_calls kept body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (inline_sibling_calls kept body)
  | Let_static bindings body =>
    Let_static (inline_in_group kept [] bindings)
      (inline_sibling_calls kept body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    Let_cont_non_recursive k
      (Handler params metadata (inline_sibling_calls kept handler))
      (inline_sibling_calls kept body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (inline_sibling_calls kept body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

(* The result refines the term, under all environments. *)
Definition inline_sibling_calls_refines_statement : Prop :=
  ∀ (kept : list code_id) (e : expr),
    expr_refines e (inline_sibling_calls kept e).

(* The rewrite commutes with renaming. A renaming does not rename code
   ids. *)
Definition inline_sibling_calls_equivariant_statement : Prop :=
  ∀ (kept : list code_id) (r : renaming) (e : expr),
    inline_sibling_calls kept (rename_expr r e)
    = rename_expr r (inline_sibling_calls kept e).
