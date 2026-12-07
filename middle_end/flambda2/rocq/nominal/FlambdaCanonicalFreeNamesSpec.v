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

(* The names that a binder binds may be renamed.

   This file is to be reviewed: the statements. Each is written with the
   free names that go into code
   (FlambdaBindersSpec.free_variables_of_expr and
   free_continuations_of_expr):
   - a renaming that fixes the free names of the scope of a binder,
     other than the names bound (FlambdaRenamingSpec.fixes_names), may
     be applied to the bound names and the scope: the two terms are
     equivalent ([rename_let_canonical_statement] and the six after it,
     for each binder of the model but that of code). Each asks that
     the code of the term is closed;
   - a renaming of the variables of a term and of its environment that
     fixes its free continuations does not change its behaviour
     ([rename_variables_equivalent_canonical_statement]);
   - the binders of code: its parameters, [my_closure] and its two
     continuations. Closed code has no other name, so any renaming may
     be applied to it ([rename_code_binders_statement]).
   The rules of FlambdaAlphaSpec.alpha_equivalent are the first of
   these, with [alpha_equivalent] for [expr_equivalent]. The statements
   about a binding that is not used are in FlambdaUnusedBindingsSpec.v,
   which this file exports. The proofs are in
   FlambdaCanonicalFreeNamesProofs.v, which needs no review. The README.md
   of middle_end/flambda2/rocq/ explains the terms behaviour, equivalent,
   closed code and renaming. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaBindersSpec FlambdaHeapSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaAlphaSpec FlambdaNameAbstractionSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
Import ListNotations.
From OxCamlFlambda2 Require Export FlambdaUnusedBindingsSpec.

(* ======================================================================== *)
(* The names that a binder binds may be renamed                             *)
(* ======================================================================== *)

(* The variable of a [Let]: a renaming that fixes the free names of the
   body other than the bound variable may be applied to the bound
   variable and the body. The code that the body binds is closed, here
   and in the statements below. *)
Definition rename_let_canonical_statement : Prop :=
  ∀ (r : renaming) (x : variable) (kind : flambda_kind)
    (defining_expr : named) (body : expr),
    code_closed body = true ->
    fixes_names r (without [x] (free_variables_of_expr body))
      (free_continuations_of_expr body) ->
    expr_equivalent (Let x kind defining_expr body)
      (Let (rename_variable r x) kind defining_expr (rename_expr r body)).

(* [Name_abstraction.pattern_match] on a [Let]: the bound variable
   becomes one that is not free in the body. *)
Definition freshen_let_canonical_statement : Prop :=
  ∀ (x fresh : variable) (kind : flambda_kind) (defining_expr : named)
    (body : expr),
    code_closed body = true ->
    among fresh (free_variables_of_expr body) = false ->
    expr_equivalent (Let x kind defining_expr body)
      (Let fresh kind defining_expr
         (rename_expr (Renaming [(x, fresh)] []) body)).

(* The variables of a [Let_set_of_closures]: a renaming that fixes the
   free names of the body other than the bound variables may be applied
   to the bound variables and the body. The value slots are outside the
   scope and are left as they are, as the defining expression of a
   [Let] is. *)
Definition rename_let_set_canonical_statement : Prop :=
  ∀ (r : renaming) (bound_vars : list variable)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (body : expr),
    code_closed body = true ->
    fixes_names r (without bound_vars (free_variables_of_expr body))
      (free_continuations_of_expr body) ->
    expr_equivalent
      (Let_set_of_closures bound_vars function_decls value_slots body)
      (Let_set_of_closures (map (rename_variable r) bound_vars)
         function_decls value_slots (rename_expr r body)).

(* The continuation of a non-recursive [Let_cont]. *)
Definition rename_let_cont_canonical_statement : Prop :=
  ∀ (r : renaming) (k : continuation) (handler : continuation_handler)
    (body : expr),
    code_closed body = true ->
    fixes_names r (free_variables_of_expr body)
      (without [k] (free_continuations_of_expr body)) ->
    expr_equivalent (Let_cont_non_recursive k handler body)
      (Let_cont_non_recursive (rename_continuation r k) handler
         (rename_expr r body)).

(* The parameters of a continuation handler. The free variables of a
   handler are those of its body that are not its parameters. *)
Definition rename_handler_params_canonical_statement : Prop :=
  ∀ (r : renaming) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler body : expr),
    code_closed handler = true ->
    fixes_names r
      (free_variables_of_handler (Handler params metadata handler))
      (free_continuations_of_expr handler) ->
    expr_equivalent
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k
         (rename_handler r (Handler params metadata handler)) body).

(* The parameters of one handler of a recursive [Let_cont]. *)
Definition rename_recursive_handler_params_canonical_statement : Prop :=
  ∀ (r : renaming) (before : list (continuation * continuation_handler))
    (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler : expr)
    (after : list (continuation * continuation_handler)) (body : expr),
    code_closed handler = true ->
    fixes_names r
      (free_variables_of_handler (Handler params metadata handler))
      (free_continuations_of_expr handler) ->
    expr_equivalent
      (Let_cont_recursive
         (before ++ (k, Handler params metadata handler) :: after) body)
      (Let_cont_recursive
         (before
          ++ (k, rename_handler r (Handler params metadata handler)) :: after)
         body).

(* The continuations of a recursive [Let_cont], and the parameters of
   its handlers: a renaming that fixes the free names of the whole may
   be applied throughout. *)
Definition rename_let_cont_recursive_canonical_statement : Prop :=
  ∀ (r : renaming) (handlers : list (continuation * continuation_handler))
    (body : expr),
    code_closed (Let_cont_recursive handlers body) = true ->
    fixes_names r
      (free_variables_of_expr (Let_cont_recursive handlers body))
      (free_continuations_of_expr (Let_cont_recursive handlers body)) ->
    expr_equivalent (Let_cont_recursive handlers body)
      (rename_expr r (Let_cont_recursive handlers body)).

(* ======================================================================== *)
(* Execution is equivariant in the variables                                *)
(* ======================================================================== *)

(* Renaming an expression and the environment of its variables together
   does not change its behaviour, for a renaming that fixes the free
   continuations, which are observed. The code of the expression is
   closed. *)
Definition rename_variables_equivalent_canonical_statement : Prop :=
  ∀ (r : renaming) (e : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    code_closed e = true ->
    fixes (continuation_permutation r) (free_continuations_of_expr e) ->
    equivalent (State e vars conts statics hp rd)
      (State (rename_expr r e) (rename_env r vars) conts statics hp rd).

(* The binders of code: its parameters, [my_closure] and its return and
   exception continuations. Closed code has no other name, so any
   renaming at all may be applied to it. *)
Definition rename_code_binders_statement : Prop :=
  ∀ (r : renaming) (before : list static_binding) (id : code_id) (c : code)
    (after : list static_binding) (body : expr),
    code_is_closed c = true ->
    expr_equivalent (Let_static (before ++ Bind_code id c :: after) body)
      (Let_static (before ++ Bind_code id (rename_code r c) :: after) body).
