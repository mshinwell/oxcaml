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

(* A test that makes a rewrite keep scope.

   This file is to be reviewed: [scope_kept] and [guard_scope], which
   are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statements.

   The validation needs every rewrite that follows one which makes names
   to keep scope (FlambdaValidatorEquivarianceSpec.keeps_scope). For a
   rewrite [f] of which that is not proved, it runs [guard_scope f]: of a
   term whose code is closed, this gives what [f] gives if that passes the
   test [scope_kept], and the term otherwise. Of a term whose code is not
   closed it gives what [f] gives.

   The statements here say that [guard_scope f] refines the term, or is
   equivalent to it, where what [f] gives does. FlambdaValidateScopeSpec.v
   states that it keeps scope whatever [f] is, that it is [f] where [f]
   keeps scope, and that it commutes with renaming where [f] does.

   The README.md of middle_end/flambda2/rocq/ explains the terms keeps
   scope, refines and equivalent. Nothing is trusted here. The proofs are
   in FlambdaGuardScopeProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaBindersSpec FlambdaUnusedStaticsSpec.
Import ListNotations.

(* The code of the second term is closed, and its free variables and
   continuations are among those of the first. *)
Definition scope_kept (e e' : expr) : bool :=
  code_closed e'
  && all_among (free_variables_of_expr e') (free_variables_of_expr e)
  && all_among (free_continuations_of_expr e')
       (free_continuations_of_expr e).

(* CR mshinwell: of a term whose code is not closed the test is not
   made, and what the rewrite gives goes through. [keeps_scope] says
   nothing of such a term, and this way the validation answers of it as
   it did before the test was there. The other choice is to leave such
   a term as it was. *)

(* What the rewrite gives, if the code of the term is not closed or the
   result passes the test; the term otherwise. *)
Definition guard_scope (f : expr -> expr) (e : expr) : expr :=
  let e' := f e in
  if negb (code_closed e) || scope_kept e e' then e' else e.

(* The result of [guard_scope f] refines the term, under all environments
   and for a term run on its own, if what [f] gives does; and it is
   equivalent to the term if what [f] gives is. *)
Definition guard_scope_refines_statement : Prop :=
  ∀ (f : expr -> expr) (e : expr),
    expr_refines e (f e) -> expr_refines e (guard_scope f e).

Definition guard_scope_equivalent_statement : Prop :=
  ∀ (f : expr -> expr) (e : expr),
    expr_equivalent e (f e) -> expr_equivalent e (guard_scope f e).

Definition guard_scope_program_refines_statement : Prop :=
  ∀ (f : expr -> expr) (e : expr),
    program_refines e (f e) -> program_refines e (guard_scope f e).
