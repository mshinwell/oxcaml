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

(* A set of closures bound at once, as the [Let]s that bind its closures
   one after another.

   This file is to be reviewed: [expand_set], [expand_sets_outside_code]
   and [expand_sets], which are extracted and run by the tools of
   middle_end/flambda2/tests/semantics/, and the two statements.

   The model has two terms for the closures of a set of several
   functions that a [Let] makes. [Let_set_of_closures] binds them all in
   one step. The term that FlambdaClosureTermsSpec.let_closures gives makes the
   first closure and projects the others from it, one [Let] each. The
   rewrites and the validators were written for the second. Of the first
   they know little: a rewrite goes under a [Let_set_of_closures] and
   takes its variables to be bound to values of which nothing is known.

   [expand_sets] puts, for a [Let_set_of_closures] that it comes to, the
   term of [let_closures] for the same variables, set and body. It does
   so where there is such a term and the variables are distinct. A
   binding with no variable, or with not as many variables as functions,
   has no such term; and with a variable given twice the two terms need
   not be equivalent
   (FlambdaClosuresSpec.let_set_of_closures_expands_statement). Such a
   binding is left as it is.

   The rewrite comes to the bindings that are outside code, those in
   the handlers of continuations, recursive or not, among them; and to
   the bindings in the body of code that is bound outside code, the
   handlers of that body among them. It does not go into code that is
   bound in the body of code: a binding there is left as it is. A
   well-formed unit binds no code in the body of code
   (FlambdaWellFormedSpec.statics_outside_loops_and_code).

   It is made of three rewrites that exist, each of which takes a
   rewrite as an argument and has its laws from it:
   FlambdaSpineWalkSpec.walk_spine for the nodes outside recursive
   handlers and code, FlambdaRecHandlersSpec.rewrite_rec_handlers for
   the handlers of recursive continuations, and
   FlambdaNormaliseSpec.rewrite_code for the bodies of code. The last
   two leave a handler or a body as it is where the rewrite would change
   whether it binds something static
   (FlambdaNormaliseSpec.rewrite_code_body). The term of [let_closures]
   is [Let]s around the body of the binding, and a [Let] binds nothing
   static.

   The result is equivalent to the term under all environments
   ([expand_sets_equivalent_statement]). The statement does not say
   that no binding is left in the result: a tool that needs that looks
   for one. No validator is changed: a tool that is given terms with
   [Let_set_of_closures] in them applies [expand_sets] to the two terms
   before it asks a validator. Where the validator accepts, what its
   statement says of the two results, that one refines the other, holds
   of the two terms that the tool was given too, by this equivalence.

   The proofs are in FlambdaExpandSetsProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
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

(* Every node that is not in the body of code: those outside the
   handlers of recursive continuations first, then those handlers. *)
Definition expand_sets_outside_code (e : expr) : expr :=
  rewrite_rec_handlers (walk_spine expand_set) (walk_spine expand_set e).

(* The nodes that are not in the body of code, and then those of the
   body of each code that is bound outside code. Code that is bound in
   the body of code is not gone into. *)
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
