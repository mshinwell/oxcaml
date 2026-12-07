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

(* The continuations of a recursive [Let_cont]: a name abstraction.

   This file is to be reviewed: [alpha_group], [list_names],
   [handler_continuations], [group_handler_continuations],
   [group_continuations], [handler_of], [group_term] and the
   statements; and against the compiler's [Recursive_let_cont_handlers]
   (terms/flambda.ml), a name abstraction of the continuations of the
   group over its handlers and its body, which compare/compare.ml opens
   in two terms at the same fresh continuations
   ([Recursive_let_cont_handlers.pattern_match_pair]).

   [Let_cont_recursive handlers body] binds the continuations of
   [handlers] in [body] and in every handler; each handler binds its
   parameters in that handler only.

   - [alpha_let_cont_recursive_iff_statement]: two groups whose code is
     closed and whose binders repeat no name are alpha-equivalent exactly
     when they agree at fresh continuations ([alpha_group]).
   - [group_abstraction_statement]: the group is a name abstraction
     ([name_abstraction]) of its continuations over its handlers, in
     order, and its body. Two abstractions are equal ([equal_abstraction])
     when permutations that fix their free names rename them to the same
     bound names and equal scopes. If two abstractions are equal and the
     first has as many bound continuations as handlers, their terms are
     alpha-equivalent.
   - [group_abstraction_iff_statement]: the converse, if each abstraction
     has as many bound continuations as handlers and no binder of either
     term repeats a name.
   - [group_continuations_nominal_statement]: the scope, a type with a
     renaming, free names and an equality ([contains_names]), has the laws
     of such a type ([nominal]), so the laws of abstractions hold of the
     group.
   - [list_nominal_statement]: lists of such types ([list_names]) have the
     laws when their elements have them.

   Nothing is trusted here. The proofs are in FlambdaAlphaGroupProofs.v,
   which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaBindersSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaNameAbstractionSpec
  FlambdaNominalInstancesSpec FlambdaFreshQuantifierSpec
  FlambdaFreshBindersSpec FlambdaAlphaFreshSpec.
Import ListNotations.
Import Nominal.

(* ======================================================================== *)
(* Two groups compared at fresh continuations                               *)
(* ======================================================================== *)

(* Two groups agree at fresh continuations: both have n handlers and, for
   some finite set, exchanging the continuations of each group in order
   with any n distinct continuations outside it, in its handlers and its
   body, gives handlers related in order by [alpha_handlers] and
   alpha-equivalent bodies ([for_fresh_names]). *)
Definition alpha_group
    (handlers handlers' : list (continuation * continuation_handler))
    (body body' : expr) : Prop :=
  length handlers = length handlers'
  ∧ И[length handlers] fresh,
      Forall2 alpha_handlers
        (map snd
           (rename_handlers (swap_continuations (map fst handlers) fresh)
              handlers))
        (map snd
           (rename_handlers (swap_continuations (map fst handlers') fresh)
              handlers'))
      ∧ alpha_equivalent
          (rename_expr (swap_continuations (map fst handlers) fresh) body)
          (rename_expr (swap_continuations (map fst handlers') fresh) body').

Definition alpha_let_cont_recursive_iff_statement : Prop :=
  ∀ (handlers handlers' : list (continuation * continuation_handler))
    (body body' : expr),
    code_closed (Let_cont_recursive handlers body) = true ->
    code_closed (Let_cont_recursive handlers' body') = true ->
    binders_distinct (Let_cont_recursive handlers body) = true ->
    binders_distinct (Let_cont_recursive handlers' body') = true ->
    (alpha_equivalent (Let_cont_recursive handlers body)
       (Let_cont_recursive handlers' body')
     <-> alpha_group handlers handlers' body body').

(* ======================================================================== *)
(* Lists of things that contain names                                       *)
(* ======================================================================== *)

(* A renaming acts on each element, the free names are those of the
   elements, and two lists are equal when they have as many elements and
   those are equal in order. *)
Definition list_names {T : Type} (N : contains_names T)
    : contains_names (list T) :=
  Contains_names (fun p ts => map (apply_renaming N p) ts)
    (fun ts => flat_map (free_names N) ts) (Forall2 (equal N)).

Definition list_nominal_statement : Prop :=
  ∀ (T : Type) (N : contains_names T), nominal N -> nominal (list_names N).

(* ======================================================================== *)
(* The group as a name abstraction                                          *)
(* ======================================================================== *)

(* A handler without its metadata: its parameters and its expression,
   whose code is closed. *)
Definition abstract_handler : Type :=
  name_abstraction (list variable) closed_expr.

(* A handler as a thing that contains continuations: a renaming acts on
   its expression, its free continuations are those of its expression, and
   two are equal when they are equal as abstractions of their parameters. *)
Definition handler_continuations : contains_names abstract_handler :=
  Contains_names
    (fun p h =>
       create (bound h) (apply_renaming closed_expr_continuations p (scope h)))
    (fun h => free_names closed_expr_continuations (scope h))
    (equal_abstraction list_of_names closed_expr_variables).

Definition handler_continuations_nominal_statement : Prop :=
  nominal handler_continuations.

(* A handler of a group: its metadata, which has no name in it, and the
   rest. Two are equal when they have the same metadata and the rest
   is equal. *)
Definition group_handler : Type := handler_metadata * abstract_handler.

Definition handler_of (h : group_handler) : continuation_handler :=
  Handler (bound (snd h)) (fst h) (proj1_sig (scope (snd h))).

Definition group_handler_continuations : contains_names group_handler :=
  pair_names (no_names handler_metadata) handler_continuations.

(* The scope of the continuations of a group: the handlers, in order,
   and the body. *)
Definition group_scope : Type := list group_handler * closed_expr.

Definition group_continuations : contains_names group_scope :=
  pair_names (list_names group_handler_continuations)
    closed_expr_continuations.

Definition group_continuations_nominal_statement : Prop :=
  nominal group_continuations.

(* The term of a group: each bound continuation with the handler at its
   position. *)
Definition group_term
    (a : name_abstraction (list continuation) group_scope) : expr :=
  Let_cont_recursive
    (combine (bound a) (map handler_of (fst (scope a))))
    (proj1_sig (snd (scope a))).

(* Two equal abstractions give alpha-equivalent terms. The statement
   assumes that the first has as many bound continuations as handlers; the
   second then has as many too. *)
Definition group_abstraction_statement : Prop :=
  ∀ a a' : name_abstraction (list continuation) group_scope,
    length (bound a) = length (fst (scope a)) ->
    equal_abstraction list_of_names group_continuations a a' ->
    alpha_equivalent (group_term a) (group_term a').

(* The statement assumes that each abstraction has as many bound
   continuations as handlers, since [group_term] drops unpaired entries,
   and that no binder of either term repeats a name. Then the two
   abstractions are equal exactly when their terms are alpha-equivalent. *)
Definition group_abstraction_iff_statement : Prop :=
  ∀ a a' : name_abstraction (list continuation) group_scope,
    length (bound a) = length (fst (scope a)) ->
    length (bound a') = length (fst (scope a')) ->
    binders_distinct (group_term a) = true ->
    binders_distinct (group_term a') = true ->
    (equal_abstraction list_of_names group_continuations a a'
     <-> alpha_equivalent (group_term a) (group_term a')).
