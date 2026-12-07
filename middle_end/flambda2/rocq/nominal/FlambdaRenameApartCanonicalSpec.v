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

(* A canonical form for the bound names of a term.

   This file is to be reviewed: the definitions and the statements.

   [canonical_avoiding] gives every binder of a term a new name, taken
   above the free names of the term and the continuations [avoid], so
   for one [avoid] two terms with the same free names and as many
   binders get the same new names. The normalisation
   [rename_apart_avoiding] takes this canonical form as its candidate
   and returns it where the comparison up to bound names ([expr_eqb])
   accepts it, and the term otherwise. [renamed_apart_avoiding], a
   candidate that the normalisation does not use, takes its new names
   above every name of the term. [bound_names] lists the names that the
   binders of a term bind, and [binders_apart] says that they are
   distinct from one another and from a list of names.

   The statements are of the two candidates, except those whose names
   begin with rename_apart, which are of the normalisation. Several
   assume that the code of the term is closed, and some also that the
   names bound at each binder are distinct ([binders_distinct]).

   The README.md of middle_end/flambda2/rocq/ explains the terms
   alpha-equivalent, renaming, closed code and normalisation.

   Nothing is trusted here. The proofs are in
   FlambdaRenameApartCanonicalProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaBindersSpec FlambdaCompareSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaFreshQuantifierSpec
  FlambdaRenameApartSpec.
Import ListNotations.

(* ======================================================================== *)
(* The names that a term binds                                              *)
(* ======================================================================== *)

(* The names that the binders of an expression bind, variables and
   continuations, its code included, in the order in which [apart] gives
   them new names. Their number is [binders] of the expression. *)
Fixpoint bound_names (e : expr) : list positive :=
  match e with
  | Let x _ _ body => x :: bound_names body
  | Let_set_of_closures bound_vars _ _ body => bound_vars ++ bound_names body
  | Let_static bindings body =>
    flat_map bound_names_in_binding bindings ++ bound_names body
  | Let_cont_non_recursive k h body =>
    bound_names_in_handler h ++ k :: bound_names body
  | Let_cont_recursive handlers body =>
    map fst handlers
    ++ flat_map (fun kh => bound_names_in_handler (snd kh)) handlers
    ++ bound_names body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with bound_names_in_handler (h : continuation_handler) : list positive :=
  match h with
  | Handler params _ handler => params ++ bound_names handler
  end
with bound_names_in_binding (binding : static_binding) : list positive :=
  match binding with
  | Bind_code _ c => bound_names_in_code c
  | Bind_deleted_code _ | Bind_symbol _ _ => []
  end
with bound_names_in_code (c : code) : list positive :=
  match c with
  | Code params my_closure return_continuation exn_continuation _ body =>
    my_closure :: params
    ++ return_continuation :: exn_continuation :: bound_names body
  end.

(* The names that the expression binds are distinct from one another
   and from the names [outside]. A name bound twice, even once as a
   variable and once as a continuation, makes it false. *)
Definition binders_apart (outside : list positive) (e : expr) : bool :=
  distinct (bound_names e)
  && forallb (fun name => negb (among name outside)) (bound_names e).

(* ======================================================================== *)
(* Statements                                                               *)
(* ======================================================================== *)

(* Alpha-equivalent expressions have the same canonical form. *)
Definition alpha_equivalent_canonical_statement : Prop :=
  ∀ (avoid : list continuation) (e e' : expr),
    alpha_equivalent e e' ->
    canonical_avoiding avoid e = canonical_avoiding avoid e'.

(* The names that each candidate binds are its new names, in the order
   of [bound_names]. *)
Definition renamed_apart_avoiding_bound_names_statement : Prop :=
  ∀ (avoid : list continuation) (e : expr),
    bound_names (renamed_apart_avoiding avoid e)
    = fresh_names (binders e) (avoid ++ names_of e).

Definition canonical_avoiding_bound_names_statement : Prop :=
  ∀ (avoid : list continuation) (e : expr),
    bound_names (canonical_avoiding avoid e)
    = fresh_names (binders e)
        (avoid ++ free_variables_of_expr e ++ free_continuations_of_expr e).

(* So the binders of each candidate are distinct from one another and
   from the names that its new names are taken above. *)
Definition renamed_apart_avoiding_binders_apart_statement : Prop :=
  ∀ (avoid : list continuation) (e : expr),
    binders_apart (avoid ++ names_of e) (renamed_apart_avoiding avoid e)
    = true.

Definition canonical_avoiding_binders_apart_statement : Prop :=
  ∀ (avoid : list continuation) (e : expr),
    binders_apart
      (avoid ++ free_variables_of_expr e ++ free_continuations_of_expr e)
      (canonical_avoiding avoid e)
    = true.

(* On a term whose code is closed and that passes [binders_distinct],
   the canonical form is alpha-equivalent to the term. Both premises are
   needed, as they are for [renamed_apart_avoiding_alpha_statement]. *)
Definition canonical_avoiding_alpha_statement : Prop :=
  ∀ (avoid : list continuation) (e : expr),
    code_closed e = true ->
    binders_distinct e = true ->
    alpha_equivalent e (canonical_avoiding avoid e).

(* So two such terms are alpha-equivalent exactly when their canonical
   forms are equal. *)
Definition alpha_equivalent_iff_canonical_statement : Prop :=
  ∀ (avoid : list continuation) (e e' : expr),
    code_closed e = true ->
    binders_distinct e = true ->
    code_closed e' = true ->
    binders_distinct e' = true ->
    (alpha_equivalent e e'
     <-> canonical_avoiding avoid e = canonical_avoiding avoid e').

(* The canonical form of such a term is its own canonical form. *)
Definition canonical_avoiding_idempotent_statement : Prop :=
  ∀ (avoid : list continuation) (e : expr),
    code_closed e = true ->
    binders_distinct e = true ->
    canonical_avoiding avoid (canonical_avoiding avoid e)
    = canonical_avoiding avoid e.

(* The canonical form of such a term behaves as the term does, and the
   comparison up to bound names accepts it. *)
Definition canonical_avoiding_equivalent_statement : Prop :=
  ∀ (avoid : list continuation) (e : expr),
    code_closed e = true ->
    binders_distinct e = true ->
    expr_equivalent e (canonical_avoiding avoid e).

Definition canonical_avoiding_accepted_statement : Prop :=
  ∀ (avoid : list continuation) (e : expr),
    code_closed e = true ->
    binders_distinct e = true ->
    expr_eqb [] [] e (canonical_avoiding avoid e) = true.

(* So on such a term the normalisation gives the canonical form. *)
Definition rename_apart_avoiding_candidate_statement : Prop :=
  ∀ (avoid : list continuation) (e : expr),
    code_closed e = true ->
    binders_distinct e = true ->
    rename_apart_avoiding avoid e = canonical_avoiding avoid e.

(* The free names of each candidate are among those of the term. *)
Definition renamed_apart_avoiding_free_names_statement : Prop :=
  ∀ (avoid : list continuation) (e : expr),
    incl (free_variables_of_expr (renamed_apart_avoiding avoid e))
      (free_variables_of_expr e)
    ∧ incl (free_continuations_of_expr (renamed_apart_avoiding avoid e))
        (free_continuations_of_expr e).

Definition canonical_avoiding_free_names_statement : Prop :=
  ∀ (avoid : list continuation) (e : expr),
    incl (free_variables_of_expr (canonical_avoiding avoid e))
      (free_variables_of_expr e)
    ∧ incl (free_continuations_of_expr (canonical_avoiding avoid e))
        (free_continuations_of_expr e).

(* The canonical form after renaming the term and [avoid] is that of
   the term and the original [avoid] under a second renaming, which
   agrees with the first on [avoid] and on the free names of that form. *)
Definition canonical_avoiding_equivariant_up_to_statement : Prop :=
  ∀ (r : renaming) (avoid : list continuation) (e : expr),
    ∃ r' : renaming,
      (∀ x : variable,
        among x (free_variables_of_expr (canonical_avoiding avoid e)) = true
        ->
        rename_variable r' x = rename_variable r x)
      ∧ (∀ k : continuation,
          among k (free_continuations_of_expr (canonical_avoiding avoid e))
          = true ->
          rename_continuation r' k = rename_continuation r k)
      ∧ (∀ k : continuation,
          among k avoid = true ->
          rename_continuation r' k = rename_continuation r k)
      ∧ canonical_avoiding (map (rename_continuation r) avoid)
          (rename_expr r e)
        = rename_expr r' (canonical_avoiding avoid e).

(* The stronger form, in which the second renaming agrees with the
   first on every name of the term, bound names included, does not hold
   of the canonical form: a new name may be a name that the term binds. *)
Definition canonical_avoiding_not_equivariant_up_to_names_statement : Prop :=
  ~ (∀ (r : renaming) (e : expr),
      ∃ r' : renaming,
        (∀ x : variable,
          among x (variables_of e) = true ->
          rename_variable r' x = rename_variable r x)
        ∧ (∀ k : continuation,
            among k (continuations_of e) = true ->
            rename_continuation r' k = rename_continuation r k)
        ∧ canonical_avoiding [] (rename_expr r e)
          = rename_expr r' (canonical_avoiding [] e)).

(* Each candidate of a term whose code is closed has closed code,
   whatever the binders of the term. *)
Definition renamed_apart_avoiding_code_closed_statement : Prop :=
  ∀ (avoid : list continuation) (e : expr),
    code_closed e = true ->
    code_closed (renamed_apart_avoiding avoid e) = true.

Definition canonical_avoiding_code_closed_statement : Prop :=
  ∀ (avoid : list continuation) (e : expr),
    code_closed e = true ->
    code_closed (canonical_avoiding avoid e) = true.

(* ======================================================================== *)
(* The normalisation, under a renaming                                      *)
(* ======================================================================== *)

(* On a term whose code is closed, the normalisation commutes with a
   renaming up to a second renaming, which agrees with the first on the
   free variables and continuations of the term. *)
Definition rename_apart_equivariant_up_to_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    code_closed e = true ->
    ∃ r' : renaming,
      (∀ x : variable,
        among x (free_variables_of_expr e) = true ->
        rename_variable r' x = rename_variable r x)
      ∧ (∀ k : continuation,
          among k (free_continuations_of_expr e) = true ->
          rename_continuation r' k = rename_continuation r k)
      ∧ rename_apart (rename_expr r e) = rename_expr r' (rename_apart e).

(* The same holds with continuations to avoid: they are renamed with the
   term, and the second renaming agrees with the first on them too. *)
Definition rename_apart_avoiding_equivariant_up_to_statement : Prop :=
  ∀ (r : renaming) (avoid : list continuation) (e : expr),
    code_closed e = true ->
    ∃ r' : renaming,
      (∀ x : variable,
        among x (free_variables_of_expr e) = true ->
        rename_variable r' x = rename_variable r x)
      ∧ (∀ k : continuation,
          among k (free_continuations_of_expr e) = true ->
          rename_continuation r' k = rename_continuation r k)
      ∧ (∀ k : continuation,
          among k avoid = true ->
          rename_continuation r' k = rename_continuation r k)
      ∧ rename_apart_avoiding (map (rename_continuation r) avoid)
          (rename_expr r e)
        = rename_expr r' (rename_apart_avoiding avoid e).

(* Without the premise that the code is closed,
   [rename_apart_equivariant_up_to_statement] does not hold. *)
Definition rename_apart_not_equivariant_up_to_open_code_statement : Prop :=
  ~ (∀ (r : renaming) (e : expr),
      ∃ r' : renaming,
        (∀ x : variable,
          among x (free_variables_of_expr e) = true ->
          rename_variable r' x = rename_variable r x)
        ∧ (∀ k : continuation,
            among k (free_continuations_of_expr e) = true ->
            rename_continuation r' k = rename_continuation r k)
        ∧ rename_apart (rename_expr r e)
          = rename_expr r' (rename_apart e)).
