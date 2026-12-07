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

(* Alpha-equivalence: an expression stands for its class up to bound
   names.

   This file is to be reviewed: the rules of [alpha_equivalent], and the
   statements. In this order:
   - [alpha_equivalent]: the least equivalence, kept by every context,
     that relates a binder with its scope to its image under a renaming
     which fixes the free names of the two
     (FlambdaRenamingSpec.fixes_names). The free names are the functions
     of FlambdaBindersSpec.v, which go into code. Each rule for a binder
     asks that the code in what is renamed is closed; the rule for the
     binders of code ([Alpha_code]) asks nothing more;
   - a renaming that fixes the free names of a recursive [Let_cont] may
     be applied to its handlers and its body;
   - a renaming keeps alpha-equivalence; alpha-equivalent expressions
     have the same free names, by the functions and by the relations of
     FlambdaFreeNamesRelationsSpec.v, and meet the same conditions on
     binders;
   - they behave alike under every pair of environments
     ([alpha_equivalent_sound_statement]): in this sense an expression
     stands for its class, there being no type of classes;
   - [rename_env], the action of a renaming on an environment.
   This file exports FlambdaRenamingSpec.v, FlambdaFiniteSupportExprSpec.v
   and FlambdaFreeNamesRelationsSpec.v. The proofs are in
   FlambdaAlphaProofs.v, which needs no review. The README.md of
   middle_end/flambda2/rocq/ explains the terms under all environments,
   renaming, up to bound names and alpha-equivalent. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaBindersSpec FlambdaSemanticsSpec FlambdaContextSpec
  FlambdaNominalSpec FlambdaNameAbstractionSpec.
Import ListNotations.
From OxCamlFlambda2 Require Export FlambdaFiniteSupportExprSpec
  FlambdaFreeNamesRelationsSpec FlambdaRenamingSpec.

(* ======================================================================== *)
(* Alpha-equivalence                                                        *)
(* ======================================================================== *)

Inductive alpha_equivalent : expr -> expr -> Prop :=
  | Alpha_refl (e : expr) : alpha_equivalent e e
  | Alpha_sym (e e' : expr) : alpha_equivalent e e' -> alpha_equivalent e' e
  | Alpha_trans (e e' e'' : expr) :
    alpha_equivalent e e' -> alpha_equivalent e' e'' ->
    alpha_equivalent e e''
  | Alpha_context (c : context) (e e' : expr) :
    alpha_equivalent e e' -> alpha_equivalent (plug c e) (plug c e')
  (* A renaming that fixes the free names of an expression moves only its
     bound names. The code of the expression is closed, here and in the
     rules below. *)
  | Alpha_rename (r : renaming) (e : expr) :
    code_closed e = true ->
    fixes_names r (free_variables_of_expr e)
      (free_continuations_of_expr e) ->
    alpha_equivalent e (rename_expr r e)
  (* The variable of a [Let], whose scope is the body. *)
  | Alpha_let (r : renaming) (x : variable) (kind : flambda_kind)
      (defining_expr : named) (body : expr) :
    code_closed body = true ->
    fixes_names r (without [x] (free_variables_of_expr body))
      (free_continuations_of_expr body) ->
    alpha_equivalent (Let x kind defining_expr body)
      (Let (rename_variable r x) kind defining_expr (rename_expr r body))
  (* The variables of a [Let_set_of_closures], whose scope is the body:
     the value slots are outside it, as the defining expression of a
     [Let] is. *)
  | Alpha_let_set (r : renaming) (bound_vars : list variable)
      (function_decls : list (function_slot * code_id))
      (value_slots : list (value_slot * simple)) (body : expr) :
    code_closed body = true ->
    fixes_names r (without bound_vars (free_variables_of_expr body))
      (free_continuations_of_expr body) ->
    alpha_equivalent
      (Let_set_of_closures bound_vars function_decls value_slots body)
      (Let_set_of_closures (map (rename_variable r) bound_vars)
         function_decls value_slots (rename_expr r body))
  (* The continuation of a non-recursive [Let_cont], whose scope is the
     body. *)
  | Alpha_let_cont (r : renaming) (k : continuation)
      (handler : continuation_handler) (body : expr) :
    code_closed body = true ->
    fixes_names r (free_variables_of_expr body)
      (without [k] (free_continuations_of_expr body)) ->
    alpha_equivalent (Let_cont_non_recursive k handler body)
      (Let_cont_non_recursive (rename_continuation r k) handler
         (rename_expr r body))
  (* The parameters of a handler, whose scope is the handler. The free
     variables of a handler are those of its body that are not its
     parameters. *)
  | Alpha_handler (r : renaming) (k : continuation) (params : list variable)
      (metadata : handler_metadata) (handler body : expr) :
    code_closed handler = true ->
    fixes_names r
      (free_variables_of_handler (Handler params metadata handler))
      (free_continuations_of_expr handler) ->
    alpha_equivalent
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k
         (rename_handler r (Handler params metadata handler)) body)
  (* The same for a handler of a recursive [Let_cont]. *)
  | Alpha_recursive_handler (r : renaming)
      (before : list (continuation * continuation_handler))
      (k : continuation) (params : list variable)
      (metadata : handler_metadata) (handler : expr)
      (after : list (continuation * continuation_handler)) (body : expr) :
    code_closed handler = true ->
    fixes_names r
      (free_variables_of_handler (Handler params metadata handler))
      (free_continuations_of_expr handler) ->
    alpha_equivalent
      (Let_cont_recursive
         (before ++ (k, Handler params metadata handler) :: after) body)
      (Let_cont_recursive
         (before
          ++ (k, rename_handler r (Handler params metadata handler)) :: after)
         body)
  (* The binders of code: its parameters, [my_closure] and its return and
     exception continuations, whose scope is its body. Closed code has no
     free name, so there is nothing for the renaming to fix. *)
  | Alpha_code (r : renaming) (before : list static_binding) (id : code_id)
      (c : code) (after : list static_binding) (body : expr) :
    code_is_closed c = true ->
    alpha_equivalent (Let_static (before ++ Bind_code id c :: after) body)
      (Let_static (before ++ Bind_code id (rename_code r c) :: after) body).

(* The continuations of a recursive [Let_cont] need no rule of their own:
   they are bound names of the whole expression ([Alpha_rename]). *)
Definition alpha_let_cont_recursive_canonical_statement : Prop :=
  ∀ (r : renaming) (handlers : list (continuation * continuation_handler))
    (body : expr),
    code_closed (Let_cont_recursive handlers body) = true ->
    fixes_names r
      (free_variables_of_expr (Let_cont_recursive handlers body))
      (free_continuations_of_expr (Let_cont_recursive handlers body)) ->
    alpha_equivalent (Let_cont_recursive handlers body)
      (Let_cont_recursive (rename_handlers r handlers) (rename_expr r body)).

Definition alpha_equivalent_equivariant_statement : Prop :=
  ∀ (r : renaming) (e e' : expr),
    alpha_equivalent e e' ->
    alpha_equivalent (rename_expr r e) (rename_expr r e').

(* Alpha-equivalent expressions have the same free names. *)
Definition alpha_equivalent_free_variables_statement : Prop :=
  ∀ e e' : expr,
    alpha_equivalent e e' ->
    same_names (free_variables_of_expr e) (free_variables_of_expr e').

Definition alpha_equivalent_free_continuations_statement : Prop :=
  ∀ e e' : expr,
    alpha_equivalent e e' ->
    same_names (free_continuations_of_expr e)
      (free_continuations_of_expr e').

(* And the same names free by the older relations, which is another
   fact where code is not closed. *)
Definition alpha_equivalent_free_names_statement : Prop :=
  ∀ e e' : expr,
    alpha_equivalent e e' ->
    (∀ x : variable, var_free_in_expr x e <-> var_free_in_expr x e')
    ∧ (∀ k : continuation,
        cont_free_in_expr k e <-> cont_free_in_expr k e').

(* So the three conditions on binders are conditions on the classes:
   alpha-equivalent expressions have their code closed together, their
   binders distinct together (no rule relates a binder that repeats a
   name to one that does not), and their names in scope together. *)
Definition alpha_equivalent_code_closed_statement : Prop :=
  ∀ e e' : expr, alpha_equivalent e e' -> code_closed e = code_closed e'.

Definition alpha_equivalent_binders_distinct_statement : Prop :=
  ∀ e e' : expr,
    alpha_equivalent e e' -> binders_distinct e = binders_distinct e'.

Definition alpha_equivalent_names_in_scope_statement : Prop :=
  ∀ (unit_return unit_exn : continuation) (e e' : expr),
    alpha_equivalent e e' ->
    names_in_scope unit_return unit_exn e
    = names_in_scope unit_return unit_exn e'.

Definition alpha_equivalent_sound_statement : Prop :=
  ∀ e e' : expr, alpha_equivalent e e' -> expr_equivalent e e'.

(* ======================================================================== *)
(* Execution is equivariant in the variables                                *)
(* ======================================================================== *)

Definition rename_env (r : renaming) (vars : env) : env :=
  map (fun '(x, v) => (rename_variable r x, v)) vars.

(* Renaming an expression and the environment of its variables together
   does not change its behaviour, for a renaming that fixes the free
   continuations, which are observed:
   [rename_variables_equivalent_canonical_statement] of
   FlambdaCanonicalFreeNamesSpec.v. *)
