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


(* [groups_up] moves a leading [Let_static] out of a [Let_cont] body.

   This file is to be reviewed: [groups_up], which is extracted and run
   by the validation of middle_end/flambda2/tests/semantics/, and the
   statements.

   Simplify binds a block that it lifts out of the arm of a test below the
   [Let_cont]s of the arms, so the two terms of a unit may bind a symbol at
   different places among those [Let_cont]s. A handler is kept with the
   variables and continuations bound where it stands, but not with the
   static environment: it sees the static bindings in force when it runs.
   So a group of static bindings at the head of the body of a [Let_cont],
   recursive or not, may be bound before the [Let_cont] instead.

   [groups_up] does this everywhere except in the bodies of code and the
   handlers of recursive continuations. It merges groups that then follow
   one another into one, with the code first, as [merge_statics]
   (FlambdaNormaliseSpec.v) does. A group does not move out of a handler,
   nor above a [Let] or a [Let_set_of_closures], which may bind a variable
   that it mentions.

   [groups_up] is an equivalence under all environments, so the validation
   may apply it to both terms. The README.md of middle_end/flambda2/rocq/
   explains the terms equivalent and normalisation. The proofs are in
   FlambdaGroupsUpProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaNormaliseSpec.
Import ListNotations.

(* [inner] under the binder [wrap], with the group of static bindings at the
   head of [inner], if there is one, bound before the binder. *)
Definition group_over (wrap : expr -> expr) (inner : expr) : expr :=
  match inner with
  | Let_static bindings body => Let_static bindings (wrap body)
  | _ => wrap inner
  end.

Fixpoint groups_up (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (groups_up body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (groups_up body)
  | Let_static bindings body =>
    match groups_up body with
    | Let_static bindings' body' =>
      Let_static (code_first (bindings ++ bindings')) body'
    | body' => Let_static (code_first bindings) body'
    end
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    group_over
      (Let_cont_non_recursive k
         (Handler params metadata (groups_up handler)))
      (groups_up body)
  | Let_cont_recursive handlers body =>
    group_over (Let_cont_recursive handlers) (groups_up body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

Definition groups_up_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (groups_up e).

(* [groups_up] commutes with renaming. *)
Definition groups_up_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    rename_expr r (groups_up e) = groups_up (rename_expr r e).
