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
(* This rewrite expands sets of closures bound at once into successive [Let]s.

   This file is to be reviewed: [expand_set], [expand_sets_outside_code]
   and [expand_sets], which are extracted and run by the tools of
   middle_end/flambda2/tests/semantics/, and the two statements.

   A [Let_set_of_closures] binds the closures of a set in one step. The
   term that FlambdaClosureTermsSpec.let_closures gives for the same
   variables, set and body makes the first closure and projects the others
   from it, one [Let] each. The rewrites and the validators are made for
   that second form: under a [Let_set_of_closures], a rewrite takes the
   variables to be bound to values of which nothing is known.

   At each [Let_set_of_closures] that it reaches, [expand_sets] puts the
   term of [let_closures] if there is at least one variable, one variable
   per function, and the variables are distinct
   (FlambdaClosuresSpec.let_set_of_closures_expands_statement); otherwise
   it keeps the binding around the rewritten body. It reaches every binding
   outside code and in the body of code bound outside code, but not in code
   bound in the body of code; a well-formed unit binds no code there
   (FlambdaWellFormedSpec.statics_outside_loops_and_code).

   The result is equivalent to the term under all environments
   ([expand_sets_equivalent_statement]). No validator applies [expand_sets]:
   a tool given terms with [Let_set_of_closures] in them applies it to both
   terms first. By this equivalence, a refinement that a validator gives of
   the two results holds of the two terms given. The README.md of
   middle_end/flambda2/rocq/ explains the terms used here. The proofs are in
   FlambdaExpandSetsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec FlambdaNormaliseSpec
  FlambdaRecHandlersSpec FlambdaSpineWalkSpec.
From OxCamlFlambda2 Require Import FlambdaClosureTermsSpec.
Import ListNotations.

(* One node: a [Let_set_of_closures] whose variables are distinct
   becomes the term of [let_closures], if there is one. *)
Definition expand_set (e : expr) : expr :=
  match e with
  | Let_set_of_closures bound_vars function_decls value_slots body =>
    if distinct bound_vars
    then
      match let_closures bound_vars function_decls value_slots body with
      | Some expanded => expanded
      | None => e
      end
    else e
  | Let _ _ _ _ | Let_static _ _ | Let_cont_non_recursive _ _ _
  | Let_cont_recursive _ _ | Apply _ | Apply_cont _ | Switch _ _
  | Invalid =>
    e
  end.

(* Rewrites every node not in the body of code: first those outside the
   handlers of recursive continuations, by [walk_spine], then those in
   these handlers, by [rewrite_rec_handlers]. *)
Definition expand_sets_outside_code (e : expr) : expr :=
  rewrite_rec_handlers (walk_spine expand_set) (walk_spine expand_set e).

(* Applies [expand_sets_outside_code] to the term, then, by [rewrite_code],
   to the body of each piece of code bound outside code. The [Let]s of
   [let_closures] bind nothing static, so every rewritten body is kept. *)
Definition expand_sets (e : expr) : expr :=
  rewrite_code expand_sets_outside_code (expand_sets_outside_code e).

Definition expand_sets_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (expand_sets e).

(* ======================================================================== *)
(* The rewrite computed on a small unit                                     *)
(* ======================================================================== *)

Section Parity.

Let even : variable := 1%positive.
Let odd : variable := 2%positive.
Let done : continuation := 1%positive.
Let error : continuation := 2%positive.

(* The unit of FlambdaClosuresSpec.parity_let, with the two closures of
   its set bound at once. *)
Definition parity_let_set (i : Z) : expr :=
  Let_static parity_code_bindings
    (Let_set_of_closures [even; odd] parity_decls parity_value_slots
       (Apply
          (Apply_expr (Some (Var odd)) Indirect_unknown_arity
             [Const (Naked_immediate i)] done error [] parity_arity
             parity_arity))).

(* Expanded, it is that unit. *)
Definition expand_sets_parity_statement : Prop :=
  ∀ i : Z, parity_let i = Some (expand_sets (parity_let_set i)).

End Parity.
