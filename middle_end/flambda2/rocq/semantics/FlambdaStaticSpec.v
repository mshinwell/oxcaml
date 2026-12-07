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

(* Three statements about static bindings ([Let_static]). The proofs are
   in FlambdaStaticProofs.v, which needs no review.

   This file is to be reviewed: the statements, against the meaning given
   to [Let_static] in FlambdaSemanticsLetSpec.v ([eval_static_bindings]). The
   README.md of middle_end/flambda2/rocq/ explains the terms equivalent
   and refines.

   - [let_static_split_statement]: a group of bindings may be split in
     two, or two groups merged. A symbol is a pointer even before it is
     bound, so a recursive group need not be bound at once.
   - [project_static_closure_statement]: a [Let_static] binds a symbol to
     a closure with one value slot. In the next [Let], using the slot's
     contents is equivalent to projecting the slot from the symbol.
   - [let_static_code_refines_statement]: the body of code bound by a
     [Let_static] may be replaced by one that refines it under all
     environments, if the two agree on whether they bind something static
     ([binds_statics]). This is the case of FlambdaContextSpec.v where the
     hole is in the body of bound code, stated on its own. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaSemanticsSpec.
Import ListNotations.

Definition let_static_split_statement : Prop :=
  ∀ (bindings bindings' : list static_binding) (body : expr),
    expr_equivalent (Let_static (bindings ++ bindings') body)
      (Let_static bindings (Let_static bindings' body)).

Definition project_static_closure_statement : Prop :=
  ∀ (s : symbol) (code : code_id) (slot : value_slot) (contents : simple)
    (x : variable) (kind : flambda_kind) (body : expr),
    expr_equivalent
      (Let_static
         [Bind_symbol s (Static_const_set_of_closures code [(slot, contents)])]
         (Let x kind (Project_value_slot slot (Symbol s)) body))
      (Let_static
         [Bind_symbol s (Static_const_set_of_closures code [(slot, contents)])]
         (Let x kind (Simple contents) body)).

Definition let_static_code_refines_statement : Prop :=
  ∀ (before : list static_binding) (id : code_id) (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata : code_metadata) (code_body code_body' : expr)
    (after : list static_binding) (body : expr),
    binds_statics code_body = binds_statics code_body' ->
    expr_refines code_body code_body' ->
    expr_refines
      (Let_static
         (before
          ++ Bind_code id
               (Code params my_closure ret exn metadata code_body)
          :: after)
         body)
      (Let_static
         (before
          ++ Bind_code id
               (Code params my_closure ret exn metadata code_body')
          :: after)
         body).
