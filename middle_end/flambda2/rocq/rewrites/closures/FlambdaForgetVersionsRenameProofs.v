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


(* Proofs of the statements of FlambdaForgetVersionsRenameSpec.v.
   Nothing here needs review.

   Each law goes by the mutual recursion on terms, handlers, static
   bindings and code that [forget_versions] is defined by, with an
   induction on each list of bindings and of handlers. The rewrite
   commutes with renaming by an equation. It leaves the free variables,
   the free continuations and the closedness of code of a term as they
   are, since the metadata of code keeps every field but the older
   version, and so it keeps scope. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaBindersSpec
  FlambdaNominalSpec FlambdaValidatorEquivarianceSpec
  FlambdaForgetVersionsSpec FlambdaForgetVersionsProofs
  FlambdaForgetVersionsRenameSpec.
Import ListNotations.

(* ======================================================================== *)
(* Renaming                                                                 *)
(* ======================================================================== *)

(* The rewrite of a renamed term is the rewrite of the term, renamed;
   and the same of a handler, a static binding and code. *)
Fixpoint forget_versions_renamed (r : renaming) (e : expr) :
  forget_versions (rename_expr r e) = rename_expr r (forget_versions e)
with forget_versions_handler_renamed (r : renaming)
    (h : continuation_handler) :
  forget_versions_handler (rename_handler r h)
  = rename_handler r (forget_versions_handler h)
with forget_versions_binding_renamed (r : renaming)
    (binding : static_binding) :
  forget_versions_binding (rename_static_binding r binding)
  = rename_static_binding r (forget_versions_binding binding)
with forget_versions_code_renamed (r : renaming) (c : code) :
  forget_versions_code (rename_code r c)
  = rename_code r (forget_versions_code c).
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl; try reflexivity.
    + rewrite forget_versions_renamed. reflexivity.
    + rewrite forget_versions_renamed. reflexivity.
    + rewrite forget_versions_renamed. f_equal.
      induction bindings as [ | binding bindings IH]; simpl;
        [ reflexivity | ].
      rewrite forget_versions_binding_renamed, IH. reflexivity.
    + rewrite forget_versions_handler_renamed, forget_versions_renamed.
      reflexivity.
    + rewrite forget_versions_renamed. f_equal.
      induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite forget_versions_handler_renamed, IH. reflexivity.
  - destruct h as [params metadata handler]. simpl.
    rewrite forget_versions_renamed. reflexivity.
  - destruct binding as [id c | id | sym const]; simpl; try reflexivity.
    rewrite forget_versions_code_renamed. reflexivity.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    rewrite forget_versions_renamed. reflexivity.
Qed.

Theorem forget_versions_equivariant : forget_versions_equivariant_statement.
Proof. exact forget_versions_renamed. Qed.

(* ======================================================================== *)
(* Scope                                                                    *)
(* ======================================================================== *)

(* The rewrite leaves the free variables of a term as they are. *)
Fixpoint forget_versions_free_variables (e : expr) :
  free_variables_of_expr (forget_versions e) = free_variables_of_expr e
with forget_versions_handler_free_variables (h : continuation_handler) :
  free_variables_of_handler (forget_versions_handler h)
  = free_variables_of_handler h
with forget_versions_binding_free_variables (binding : static_binding) :
  free_variables_of_binding (forget_versions_binding binding)
  = free_variables_of_binding binding
with forget_versions_code_free_variables (c : code) :
  free_variables_of_code (forget_versions_code c) = free_variables_of_code c.
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl; try reflexivity.
    + rewrite forget_versions_free_variables. reflexivity.
    + rewrite forget_versions_free_variables. reflexivity.
    + rewrite forget_versions_free_variables. f_equal.
      induction bindings as [ | binding bindings IH]; simpl;
        [ reflexivity | ].
      rewrite forget_versions_binding_free_variables, IH. reflexivity.
    + rewrite forget_versions_handler_free_variables,
        forget_versions_free_variables.
      reflexivity.
    + rewrite forget_versions_free_variables. f_equal.
      induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite forget_versions_handler_free_variables, IH. reflexivity.
  - destruct h as [params metadata handler]. simpl.
    rewrite forget_versions_free_variables. reflexivity.
  - destruct binding as [id c | id | sym const]; simpl; try reflexivity.
    apply forget_versions_code_free_variables.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    rewrite forget_versions_free_variables. reflexivity.
Qed.

(* The rewrite leaves the free continuations of a term as they are. *)
Fixpoint forget_versions_free_continuations (e : expr) :
  free_continuations_of_expr (forget_versions e)
  = free_continuations_of_expr e
with forget_versions_handler_free_continuations (h : continuation_handler) :
  free_continuations_of_handler (forget_versions_handler h)
  = free_continuations_of_handler h
with forget_versions_binding_free_continuations (binding : static_binding) :
  free_continuations_of_binding (forget_versions_binding binding)
  = free_continuations_of_binding binding
with forget_versions_code_free_continuations (c : code) :
  free_continuations_of_code (forget_versions_code c)
  = free_continuations_of_code c.
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl; try reflexivity.
    + apply forget_versions_free_continuations.
    + apply forget_versions_free_continuations.
    + rewrite forget_versions_free_continuations. f_equal.
      induction bindings as [ | binding bindings IH]; simpl;
        [ reflexivity | ].
      rewrite forget_versions_binding_free_continuations, IH. reflexivity.
    + rewrite forget_versions_handler_free_continuations,
        forget_versions_free_continuations.
      reflexivity.
    + rewrite map_fst_forget, forget_versions_free_continuations.
      do 2 f_equal.
      induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite forget_versions_handler_free_continuations, IH. reflexivity.
  - destruct h as [params metadata handler]. simpl.
    apply forget_versions_free_continuations.
  - destruct binding as [id c | id | sym const]; simpl; try reflexivity.
    apply forget_versions_code_free_continuations.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    rewrite forget_versions_free_continuations. reflexivity.
Qed.

(* The code of the rewritten term is closed exactly where that of the
   term is: the variables that code binds are read from the use of
   [my_closure] that its metadata states, which the rewrite keeps. *)
Fixpoint forget_versions_code_closed (e : expr) :
  code_closed (forget_versions e) = code_closed e
with forget_versions_handler_code_closed (h : continuation_handler) :
  handler_code_closed (forget_versions_handler h) = handler_code_closed h
with forget_versions_binding_code_closed (binding : static_binding) :
  binding_code_closed (forget_versions_binding binding)
  = binding_code_closed binding
with forget_versions_code_is_closed (c : code) :
  code_is_closed (forget_versions_code c) = code_is_closed c.
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl; try reflexivity.
    + apply forget_versions_code_closed.
    + apply forget_versions_code_closed.
    + rewrite forget_versions_code_closed. f_equal.
      induction bindings as [ | binding bindings IH]; simpl;
        [ reflexivity | ].
      rewrite forget_versions_binding_code_closed, IH. reflexivity.
    + rewrite forget_versions_handler_code_closed,
        forget_versions_code_closed.
      reflexivity.
    + rewrite forget_versions_code_closed. f_equal.
      induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite forget_versions_handler_code_closed, IH. reflexivity.
  - destruct h as [params metadata handler]. simpl.
    apply forget_versions_code_closed.
  - destruct binding as [id c | id | sym const]; simpl; try reflexivity.
    apply forget_versions_code_is_closed.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    rewrite forget_versions_free_variables,
      forget_versions_free_continuations, forget_versions_code_closed.
    reflexivity.
Qed.

Theorem forget_versions_keeps_scope : forget_versions_keeps_scope_statement.
Proof.
  intros e Hclosed.
  rewrite forget_versions_code_closed, forget_versions_free_variables,
    forget_versions_free_continuations.
  auto.
Qed.
