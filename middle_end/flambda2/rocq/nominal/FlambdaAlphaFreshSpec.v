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

(* Alpha-equivalence at each binder, by the freshness quantifier.

   This file is to be reviewed: [swap_binders], [alpha_handlers],
   [alpha_code], [alpha_binding] and the statements; and against the
   compiler's [pattern_match_pair] of [Non_recursive_let_cont_handler],
   [Continuation_handler] and [Function_params_and_body]
   (terms/flambda.ml), by which compare/compare.ml compares two
   binders: each opens the two at the same fresh names.

   Two scopes agree at fresh names when exchanging their bound names for
   the same fresh names gives alpha-equivalent scopes. The quantifier И
   asks this of every name outside some finite set ([for_fresh]), or of
   every list of the required length whose names are distinct and outside
   some finite set ([for_fresh_names]). [alpha_handlers], [alpha_code] and
   [alpha_binding] compare two binders by this agreement and by what lies
   outside their scopes. A binder is a name abstraction over its scope when
   two such binders are alpha-equivalent exactly when they pass this
   comparison. The statements say this of the continuation of a
   non-recursive [Let_cont] ([alpha_let_cont_body_iff_statement]), of the
   parameters of its handler ([alpha_handler_iff_statement]), of the two
   together ([alpha_let_cont_iff_statement]), and of [my_closure], the
   parameters and the return and exception continuations of code
   ([alpha_code_iff_statement]). A [Let_static] binds no name that a
   renaming moves: two are alpha-equivalent exactly when their bindings
   pass [alpha_binding] one by one and their bodies are alpha-equivalent
   ([alpha_let_static_iff_statement]).
   Each equivalence assumes closed code and distinct binders of the parts
   that vary. [alpha_handlers_repeated_parameter_statement] shows why
   distinct handler parameters matter. FlambdaAlphaGroupSpec.v treats
   recursive [Let_cont]s.

   Nothing is trusted here. The proofs are in FlambdaAlphaFreshProofs.v,
   which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaBindersSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaFreshQuantifierSpec
  FlambdaFreshBindersSpec.
Import ListNotations.

(* ======================================================================== *)
(* Two scopes compared at fresh names                                       *)
(* ======================================================================== *)

(* The renaming that swaps each variable of [xs] with the one at its
   position in [fresh], and each continuation of [ks] likewise, as far as
   the shorter list goes. The swaps of each list apply the last first. *)
Definition swap_binders (xs fresh : list variable)
    (ks fresh_continuations : list continuation) : renaming :=
  Renaming (combine xs fresh) (combine ks fresh_continuations).

(* Two handlers pass when they have the same number of parameters and the
   same metadata, and their bodies are alpha-equivalent at the same fresh
   variables for the parameters. *)
Definition alpha_handlers (h h' : continuation_handler) : Prop :=
  match h, h' with
  | Handler params metadata handler, Handler params' metadata' handler' =>
    length params = length params'
    ∧ metadata = metadata'
    ∧ И[length params] fresh,
        alpha_equivalent (rename_expr (swap_variables params fresh) handler)
          (rename_expr (swap_variables params' fresh) handler')
  end.

(* The same test of code: the same number of parameters, the same metadata,
   and bodies alpha-equivalent at the same fresh variables for [my_closure]
   and the parameters and the same fresh return and exception continuations. *)
Definition alpha_code (c c' : code) : Prop :=
  match c, c' with
  | Code params my_closure return_continuation exn_continuation metadata
      body,
    Code params' my_closure' return_continuation' exn_continuation' metadata'
      body' =>
    length params = length params'
    ∧ metadata = metadata'
    ∧ И[S (length params)] fresh,
        И[2] fresh_continuations,
          alpha_equivalent
            (rename_expr
               (swap_binders (my_closure :: params) fresh
                  [return_continuation; exn_continuation]
                  fresh_continuations)
               body)
            (rename_expr
               (swap_binders (my_closure' :: params') fresh
                  [return_continuation'; exn_continuation']
                  fresh_continuations)
               body')
  end.

(* The test of two static bindings: the same code id with code that passes
   [alpha_code], the same deleted code id, or the same symbol with the same
   constant. *)
Definition alpha_binding (binding binding' : static_binding) : Prop :=
  match binding, binding' with
  | Bind_code id c, Bind_code id' c' => id = id' ∧ alpha_code c c'
  | Bind_deleted_code id, Bind_deleted_code id' => id = id'
  | Bind_symbol s const, Bind_symbol s' const' => s = s' ∧ const = const'
  | _, _ => False
  end.

(* ======================================================================== *)
(* A non-recursive [Let_cont]                                               *)
(* ======================================================================== *)

(* The continuation is a name abstraction over the body. *)
(* CR-someday mshinwell: the variables of a [Let_set_of_closures] have no
   statement of this form, a two-way test that opens both bodies at the
   same fresh variables. *)
Definition alpha_let_cont_body_iff_statement : Prop :=
  ∀ (k k' : continuation) (h : continuation_handler) (body body' : expr),
    code_closed body = true ->
    code_closed body' = true ->
    binders_distinct body = true ->
    binders_distinct body' = true ->
    (alpha_equivalent (Let_cont_non_recursive k h body)
       (Let_cont_non_recursive k' h body')
     <-> И fresh,
           alpha_equivalent (rename_expr (swap_continuation k fresh) body)
             (rename_expr (swap_continuation k' fresh) body')).

(* The parameters are a name abstraction over the handler. *)
Definition alpha_handler_iff_statement : Prop :=
  ∀ (k : continuation) (h h' : continuation_handler) (body : expr),
    handler_code_closed h = true ->
    handler_code_closed h' = true ->
    handler_binders_distinct h = true ->
    handler_binders_distinct h' = true ->
    (alpha_equivalent (Let_cont_non_recursive k h body)
       (Let_cont_non_recursive k h' body)
     <-> alpha_handlers h h').

(* A handler with a repeated parameter can pass [alpha_handlers] with one
   whose parameters are distinct. With the same continuation and a common
   body whose binders are distinct, their [Let_cont]s are not
   alpha-equivalent. *)
Definition alpha_handlers_repeated_parameter_statement : Prop :=
  ∃ h h' : continuation_handler,
    alpha_handlers h h'
    ∧ handler_binders_distinct h = false
    ∧ handler_binders_distinct h' = true
    ∧ ∀ (k : continuation) (body : expr),
        binders_distinct body = true ->
        ~ alpha_equivalent (Let_cont_non_recursive k h body)
            (Let_cont_non_recursive k h' body).

(* The continuation and the parameters of the handler together. *)
Definition alpha_let_cont_iff_statement : Prop :=
  ∀ (k k' : continuation) (h h' : continuation_handler) (body body' : expr),
    code_closed (Let_cont_non_recursive k h body) = true ->
    code_closed (Let_cont_non_recursive k' h' body') = true ->
    binders_distinct (Let_cont_non_recursive k h body) = true ->
    binders_distinct (Let_cont_non_recursive k' h' body') = true ->
    (alpha_equivalent (Let_cont_non_recursive k h body)
       (Let_cont_non_recursive k' h' body')
     <-> alpha_handlers h h'
         ∧ И fresh,
             alpha_equivalent (rename_expr (swap_continuation k fresh) body)
               (rename_expr (swap_continuation k' fresh) body')).

(* ======================================================================== *)
(* Code and static bindings                                                 *)
(* ======================================================================== *)

(* Code is a name abstraction of its binders over its body, wherever it
   is bound in a [Let_static]. *)
Definition alpha_code_iff_statement : Prop :=
  ∀ (before : list static_binding) (id : code_id) (c c' : code)
    (after : list static_binding) (body : expr),
    code_is_closed c = true ->
    code_is_closed c' = true ->
    code_binders_distinct c = true ->
    code_binders_distinct c' = true ->
    (alpha_equivalent (Let_static (before ++ Bind_code id c :: after) body)
       (Let_static (before ++ Bind_code id c' :: after) body)
     <-> alpha_code c c').

Definition alpha_let_static_iff_statement : Prop :=
  ∀ (bindings bindings' : list static_binding) (body body' : expr),
    code_closed (Let_static bindings body) = true ->
    code_closed (Let_static bindings' body') = true ->
    binders_distinct (Let_static bindings body) = true ->
    binders_distinct (Let_static bindings' body') = true ->
    (alpha_equivalent (Let_static bindings body)
       (Let_static bindings' body')
     <-> Forall2 alpha_binding bindings bindings'
         ∧ alpha_equivalent body body').
