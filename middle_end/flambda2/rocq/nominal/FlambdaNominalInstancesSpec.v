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

(* The binders of Flambda 2 as name abstractions: instances of the
   interface of FlambdaNameAbstractionSpec.v.

   This file is to be reviewed: the instances (which action, which free
   names and which equality each has), and the statements. An instance
   is for one sort of name, the variables or the continuations:
   - an environment of variables, whose names are the variables that it
     binds, with [=] for its equality;
   - the expressions whose code is closed
     (FlambdaFiniteSupportExprSpec.closed_expr), with alpha-equivalence
     for their equality and the free names of FlambdaBindersSpec.v. The
     laws hold of these and not of the others: a renaming that fixes
     the free names of a term whose code is not closed can change it;
   - each binder is a name abstraction over closed expressions: two
     abstractions that are equal in the sense of the interface give
     alpha-equivalent terms. This is stated of the variable of a
     [Let], of the continuation of a [Let_cont] that is not recursive,
     of the parameters of a handler, and of the variables and the
     continuations that code binds. It is not stated of a recursive
     [Let_cont] nor of a [Let_set_of_closures].
   Simples, named expressions and static constants as instances are in
   FlambdaFiniteSupportExprSpec.v, which this file exports with
   FlambdaRenamingSpec.v. A state is not made an instance. The proofs
   are in FlambdaNominalInstancesProofs.v, which needs no review. The
   README.md of middle_end/flambda2/rocq/ explains the terms state, closed
   code, renaming and alpha-equivalent. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaBindersSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaAlphaSpec FlambdaNameAbstractionSpec.
Import ListNotations.
Import Nominal.
From OxCamlFlambda2 Require Export FlambdaFiniteSupportExprSpec
  FlambdaRenamingSpec.

(* ======================================================================== *)
(* What has no binder                                                       *)
(* ======================================================================== *)

(* An environment: the names it binds, shadowed ones included. *)
Definition env_names : contains_names env :=
  Contains_names (fun p vars => rename_env (variables_renaming p) vars)
    (fun vars => map fst vars) eq.

Definition env_nominal_statement : Prop := nominal env_names.

(* ======================================================================== *)
(* Expressions whose code is closed                                         *)
(* ======================================================================== *)

Definition alpha_equivalent_closed (e e' : closed_expr) : Prop :=
  alpha_equivalent (proj1_sig e) (proj1_sig e').

Definition closed_expr_variables : contains_names closed_expr :=
  Contains_names (fun p e => rename_closed_expr (variables_renaming p) e)
    (fun e => free_variables_of_expr (proj1_sig e)) alpha_equivalent_closed.

Definition closed_expr_continuations : contains_names closed_expr :=
  Contains_names (fun p e => rename_closed_expr (continuations_renaming p) e)
    (fun e => free_continuations_of_expr (proj1_sig e))
    alpha_equivalent_closed.

Definition closed_expr_variables_nominal_statement : Prop :=
  nominal closed_expr_variables.

Definition closed_expr_continuations_nominal_statement : Prop :=
  nominal closed_expr_continuations.

(* ======================================================================== *)
(* The binders are name abstractions                                        *)
(* ======================================================================== *)

(* The variable of a [Let] and its body. The kind and the defining
   expression are the same on both sides. *)
Definition let_abstraction_statement : Prop :=
  ∀ (kind : flambda_kind) (defining_expr : named)
    (a a' : name_abstraction variable closed_expr),
    equal_abstraction single_name closed_expr_variables a a' ->
    alpha_equivalent
      (Let (bound a) kind defining_expr (proj1_sig (scope a)))
      (Let (bound a') kind defining_expr (proj1_sig (scope a'))).

(* The continuation of a non-recursive [Let_cont] and its body. *)
Definition let_cont_abstraction_statement : Prop :=
  ∀ (handler : continuation_handler)
    (a a' : name_abstraction continuation closed_expr),
    equal_abstraction single_name closed_expr_continuations a a' ->
    alpha_equivalent
      (Let_cont_non_recursive (bound a) handler (proj1_sig (scope a)))
      (Let_cont_non_recursive (bound a') handler (proj1_sig (scope a'))).

(* The parameters of a handler and the handler. The metadata, which has
   no names in it, is the same on both sides. *)
Definition handler_abstraction_statement : Prop :=
  ∀ (k : continuation) (metadata : handler_metadata) (body : expr)
    (a a' : name_abstraction (list variable) closed_expr),
    equal_abstraction list_of_names closed_expr_variables a a' ->
    alpha_equivalent
      (Let_cont_non_recursive k
         (Handler (bound a) metadata (proj1_sig (scope a))) body)
      (Let_cont_non_recursive k
         (Handler (bound a') metadata (proj1_sig (scope a'))) body).

(* Code, as an abstraction of [my_closure] and the parameters over the
   body, the two continuations and the metadata being the same on both
   sides. The codes are closed. *)
Definition code_of_variables (return_continuation exn_continuation
    : continuation) (metadata : code_metadata)
    (a : name_abstraction (list variable) closed_expr) : option code :=
  match bound a with
  | my_closure :: params =>
    Some
      (Code params my_closure return_continuation exn_continuation metadata
         (proj1_sig (scope a)))
  | [] => None
  end.

Definition code_variables_abstraction_statement : Prop :=
  ∀ (before : list static_binding) (id : code_id)
    (return_continuation exn_continuation : continuation)
    (metadata : code_metadata)
    (a a' : name_abstraction (list variable) closed_expr) (c c' : code)
    (after : list static_binding) (body : expr),
    code_of_variables return_continuation exn_continuation metadata a
    = Some c ->
    code_of_variables return_continuation exn_continuation metadata a'
    = Some c' ->
    code_is_closed c = true ->
    code_is_closed c' = true ->
    equal_abstraction list_of_names closed_expr_variables a a' ->
    alpha_equivalent (Let_static (before ++ Bind_code id c :: after) body)
      (Let_static (before ++ Bind_code id c' :: after) body).

(* Code, as an abstraction of its return and exception continuations
   over the body, the variables and the metadata being the same on both
   sides. *)
Definition code_of_continuations (params : list variable)
    (my_closure : variable) (metadata : code_metadata)
    (a : name_abstraction (list continuation) closed_expr) : option code :=
  match bound a with
  | [return_continuation; exn_continuation] =>
    Some
      (Code params my_closure return_continuation exn_continuation metadata
         (proj1_sig (scope a)))
  | _ => None
  end.

Definition code_continuations_abstraction_statement : Prop :=
  ∀ (before : list static_binding) (id : code_id) (params : list variable)
    (my_closure : variable) (metadata : code_metadata)
    (a a' : name_abstraction (list continuation) closed_expr) (c c' : code)
    (after : list static_binding) (body : expr),
    code_of_continuations params my_closure metadata a = Some c ->
    code_of_continuations params my_closure metadata a' = Some c' ->
    code_is_closed c = true ->
    code_is_closed c' = true ->
    equal_abstraction list_of_names closed_expr_continuations a a' ->
    alpha_equivalent (Let_static (before ++ Bind_code id c :: after) body)
      (Let_static (before ++ Bind_code id c' :: after) body).
