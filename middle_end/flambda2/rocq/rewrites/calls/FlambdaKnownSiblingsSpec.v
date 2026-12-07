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

(* Inlining of calls between pieces of code of one group of static bindings.

   This file is to be reviewed: [inline_known_sibling_calls] and
   [inline_known_in_group], which are extracted and run by the
   validation of middle_end/flambda2/tests/semantics/ on the term after
   Simplify (FlambdaValidateSpec.normalise_after_round), and the
   statements.

   Simplify can leave a call between functions of one group. The
   validation can inline such calls on the term before with
   FlambdaInlineSiblingsSpec.inline_sibling_calls, and on the term after
   with this pass, a normalisation.

   For each code binding in turn, [inline_known_in_group] calls
   [inline_known_calls_in_binding] with the code and the symbols of the
   other bindings; those before it have already been rewritten. A call
   is inlined where its callee is a symbol that the group binds
   to a closure of the code called, that code is the code of another
   binding and is not in [kept], and the call passes the tests of
   FlambdaNormaliseSpec.inline_known_apply. These tests check that the
   arities agree, that the arguments are of what the code states of its
   parameters (decision D25), and that the values that the code returns
   have the kinds of its result arity (decision D81). At the start of the
   body of each piece of code, the check of the arguments knows only that
   a symbol is neither null nor poison.
   [inline_known_sibling_calls] does this at every group that is not in
   the body of code or in the handler of a recursive continuation.

   The result is equivalent to the term for every choice of [kept]. The
   README.md of middle_end/flambda2/rocq/ explains the terms term after,
   normalisation, equivalent and commutes with renaming. The proofs are in
   FlambdaKnownSiblingsProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaNormaliseSpec.
Import ListNotations.

(* The bindings of [done] as they are, then each binding of [todo] with
   its code rewritten by [inline_known_calls_in_binding], which is given
   the code and symbols of [done] and of the bindings after it. *)
Fixpoint inline_known_in_group (kept : list code_id)
    (done todo : list static_binding) : list static_binding :=
  match todo with
  | [] => done
  | binding :: todo =>
    let others := done ++ todo in
    inline_known_in_group kept
      (done
       ++ [inline_known_calls_in_binding kept (codes_of others [])
             (symbols_of others []) binding])
      todo
  end.

(* This applies [inline_known_in_group] at every group of an expression,
   except those in the body of code and in the handlers of recursive
   continuations. *)
Fixpoint inline_known_sibling_calls (kept : list code_id) (e : expr)
    : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d (inline_known_sibling_calls kept body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (inline_known_sibling_calls kept body)
  | Let_static bindings body =>
    Let_static (inline_known_in_group kept [] bindings)
      (inline_known_sibling_calls kept body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    Let_cont_non_recursive k
      (Handler params metadata (inline_known_sibling_calls kept handler))
      (inline_known_sibling_calls kept body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (inline_known_sibling_calls kept body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

(* The result is equivalent to the term, under all environments. *)
Definition inline_known_sibling_calls_equivalent_statement : Prop :=
  ∀ (kept : list code_id) (e : expr),
    expr_equivalent e (inline_known_sibling_calls kept e).

(* The rewrite commutes with renaming. Code ids are not renamed. *)
Definition inline_known_sibling_calls_renamed_statement : Prop :=
  ∀ (kept : list code_id) (r : renaming) (e : expr),
    inline_known_sibling_calls kept (rename_expr r e)
    = rename_expr r (inline_known_sibling_calls kept e).
