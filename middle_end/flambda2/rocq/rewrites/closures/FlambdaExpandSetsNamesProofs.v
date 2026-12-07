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

(* Proofs of the statements of FlambdaExpandSetsNamesSpec.v. Nothing
   here needs review.

   Renaming: the term of [let_closures] for renamed variables, value
   slots and body is the term of [let_closures], renamed, and a
   renaming keeps a list of names distinct; so the rewrite of one node
   commutes with renaming. The three rewrites that [expand_sets] is
   made of each have the law from the rewrite that they are given
   (FlambdaSpineWalkNamesProofs.v, FlambdaValidatorEquivarianceProofs.v).

   Scope: a variable that is free in the term of [let_closures] is in a
   value slot, or is free in the body and is none of the variables of
   the binding. The three rewrites keep scope where the rewrite that
   they are given does (FlambdaSpineWalkNamesProofs.v,
   FlambdaLoopsScopeProofs.v, FlambdaKeepsScopeProofs.v). *)

From Stdlib Require Import ZArith List Bool Arith.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaNominalSpec FlambdaNominalProofs
  FlambdaBindersSpec FlambdaNormaliseSpec FlambdaRecHandlersSpec
  FlambdaSpineWalkSpec FlambdaValidatorEquivarianceSpec
  FlambdaValidatorEquivarianceProofs FlambdaScopedProofs
  FlambdaKeepsScopeSpec FlambdaKeepsScopeProofs FlambdaLoopsScopeSpec
  FlambdaLoopsScopeProofs FlambdaSpineWalkNamesSpec
  FlambdaSpineWalkNamesProofs FlambdaEquivarianceTactic
  FlambdaExpandSetsSpec FlambdaExpandSetsNamesSpec.
From OxCamlFlambda2 Require Import FlambdaClosureTermsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The rewrite commutes with renaming                                       *)
(* ======================================================================== *)

Lemma let_projections_renamed (r : renaming) (base : variable)
    (base_slot : function_slot) (bound : list (variable * function_slot))
    (body : expr) :
  rename_expr r (let_projections base base_slot bound body)
  = let_projections (rename_variable r base) base_slot
      (map (fun '(x, slot) => (rename_variable r x, slot)) bound)
      (rename_expr r body).
Proof.
  induction bound as [ | [x slot] bound IH];
    cbn [let_projections map rename_expr rename_named rename_simple];
    [ reflexivity | ].
  rewrite IH. reflexivity.
Qed.

Lemma combine_variables_renamed (r : renaming) (xs : list variable) :
  ∀ slots : list function_slot,
    combine (map (rename_variable r) xs) slots
    = map (fun '(x, slot) => (rename_variable r x, slot)) (combine xs slots).
Proof.
  induction xs as [ | x xs IH]; intros [ | slot slots]; cbn [map combine];
    try reflexivity.
  rewrite IH. reflexivity.
Qed.

Lemma let_closures_renamed (r : renaming) (xs : list variable)
    (decls : list (function_slot * code_id))
    (slots : list (value_slot * simple)) (body : expr) :
  let_closures (map (rename_variable r) xs) decls
    (map (fun slot => (fst slot, rename_simple r (snd slot))) slots)
    (rename_expr r body)
  = option_map (rename_expr r) (let_closures xs decls slots body).
Proof.
  destruct xs as [ | x xs]; [ reflexivity | ].
  destruct decls as [ | [slot code] decls]; [ reflexivity | ].
  cbn [let_closures map]. rewrite length_map.
  destruct (Nat.eqb (length xs) (length decls)); [ | reflexivity ].
  cbn [option_map rename_expr rename_named].
  rewrite let_projections_renamed, combine_variables_renamed. reflexivity.
Qed.

Lemma distinct_variables_renamed (r : renaming) (names : list variable) :
  distinct (map (rename_variable r) names) = distinct names.
Proof. equivariance. Qed.

Lemma expand_set_equivariant : rewrite_equivariant expand_set.
Proof.
  intros r e.
  destruct e as [ | xs decls slots body | | | | | | | ]; try reflexivity.
  cbn [expand_set rename_expr].
  rewrite distinct_variables_renamed, let_closures_renamed.
  destruct (distinct xs); [ | reflexivity ].
  destruct (let_closures xs decls slots body); reflexivity.
Qed.

Lemma expand_sets_outside_code_equivariant :
  rewrite_equivariant expand_sets_outside_code.
Proof.
  intros r e. unfold expand_sets_outside_code.
  rewrite (walk_spine_equivariant _ expand_set_equivariant).
  exact
    (rewrite_rec_handlers_equivariant _
       (walk_spine_equivariant _ expand_set_equivariant) r _).
Qed.

Theorem expand_sets_equivariant : expand_sets_equivariant_statement.
Proof.
  intros r e. unfold expand_sets.
  rewrite expand_sets_outside_code_equivariant.
  exact
    (rewrite_code_equivariant _ expand_sets_outside_code_equivariant r _).
Qed.

(* ======================================================================== *)
(* The rewrite keeps scope                                                  *)
(* ======================================================================== *)

Lemma let_projections_code_closed (base : variable)
    (base_slot : function_slot) (bound : list (variable * function_slot))
    (body : expr) :
  code_closed (let_projections base base_slot bound body) = code_closed body.
Proof.
  induction bound as [ | [x slot] bound IH];
    cbn [let_projections code_closed]; [ reflexivity | exact IH ].
Qed.

Lemma let_projections_free_continuations (base : variable)
    (base_slot : function_slot) (bound : list (variable * function_slot))
    (body : expr) :
  free_continuations_of_expr (let_projections base base_slot bound body)
  = free_continuations_of_expr body.
Proof.
  induction bound as [ | [x slot] bound IH];
    cbn [let_projections free_continuations_of_expr];
    [ reflexivity | exact IH ].
Qed.

(* A variable that is free in the projections is the closure that they
   project from, or is free in the body and is not bound by one of
   them. *)
Lemma let_projections_free_variables (base : variable)
    (base_slot : function_slot) (bound : list (variable * function_slot))
    (body : expr) (z : variable) :
  In z (free_variables_of_expr (let_projections base base_slot bound body)) ->
  z = base ∨ (In z (free_variables_of_expr body) ∧ ~ In z (map fst bound)).
Proof.
  induction bound as [ | [x slot] bound IH];
    cbn [let_projections free_variables_of_expr free_variables_of_named
         free_variables_of_simple map fst].
  - intros Hz. right. split; [ exact Hz | intros [] ].
  - intros Hz. apply in_app_or in Hz.
    destruct Hz as [[<- | []] | Hz]; [ left; reflexivity | ].
    apply in_without in Hz. destruct Hz as [Hz Hx].
    destruct (IH Hz) as [-> | [Hbody Hbound]]; [ left; reflexivity | right ].
    split; [ exact Hbody | ].
    intros [<- | Hin]; [ apply Hx; left; reflexivity | exact (Hbound Hin) ].
Qed.

Lemma map_fst_combine_same {A B : Type} (l : list A) :
  ∀ l' : list B, length l = length l' -> map fst (combine l l') = l.
Proof.
  induction l as [ | a l IH]; intros [ | b l'] Hlength; try discriminate;
    cbn [combine map fst]; [ reflexivity | ].
  rewrite IH; [ reflexivity | ]. simpl in Hlength. congruence.
Qed.

Lemma let_closures_scoped (xs : list variable)
    (decls : list (function_slot * code_id))
    (slots : list (value_slot * simple)) (body expanded : expr) :
  let_closures xs decls slots body = Some expanded ->
  scoped (Let_set_of_closures xs decls slots body) expanded.
Proof.
  intros Hlet Hclosed.
  destruct xs as [ | x xs]; [ discriminate Hlet | ].
  destruct decls as [ | [slot code] decls]; [ discriminate Hlet | ].
  cbn [let_closures] in Hlet.
  destruct (Nat.eqb (length xs) (length decls)) eqn:Hlength;
    [ | discriminate Hlet ].
  injection Hlet as <-. apply Nat.eqb_eq in Hlength.
  cbn [code_closed] in Hclosed.
  cbn [code_closed free_variables_of_expr free_continuations_of_expr
       free_variables_of_named].
  rewrite let_projections_code_closed, let_projections_free_continuations.
  split; [ exact Hclosed | split; [ | apply incl_refl ] ].
  intros z Hz. apply in_app_or in Hz. apply in_or_app.
  destruct Hz as [Hz | Hz]; [ left; exact Hz | right ].
  apply in_without in Hz. destruct Hz as [Hz Hx].
  apply let_projections_free_variables in Hz.
  destruct Hz as [-> | [Hbody Hbound]];
    [ exfalso; apply Hx; left; reflexivity | ].
  rewrite map_fst_combine_same in Hbound
    by (rewrite length_map; exact Hlength).
  apply in_without. split; [ exact Hbody | ].
  intros [<- | Hin]; [ apply Hx; left; reflexivity | exact (Hbound Hin) ].
Qed.

Lemma expand_set_scoped (e : expr) : scoped e (expand_set e).
Proof.
  destruct e as [ | xs decls slots body | | | | | | | ];
    try apply scoped_refl.
  cbn [expand_set].
  destruct (distinct xs); [ | apply scoped_refl ].
  destruct (let_closures xs decls slots body) as [expanded | ] eqn:Hlet;
    [ | apply scoped_refl ].
  exact (let_closures_scoped xs decls slots body expanded Hlet).
Qed.

Lemma expand_sets_outside_code_keeps_scope :
  keeps_scope expand_sets_outside_code.
Proof.
  assert (Hwalk : keeps_scope (walk_spine expand_set))
    by (apply keeps_scope_intro, walk_spine_scoped, expand_set_scoped).
  apply keeps_scope_intro. intros e. unfold expand_sets_outside_code.
  apply (scoped_trans _ (walk_spine expand_set e));
    [ apply keeps_scope_scoped, Hwalk | ].
  apply keeps_scope_scoped.
  exact (rewrite_rec_handlers_keeps_scope _ Hwalk).
Qed.

Theorem expand_sets_keeps_scope : expand_sets_keeps_scope_statement.
Proof.
  apply keeps_scope_intro. intros e. unfold expand_sets.
  apply (scoped_trans _ (expand_sets_outside_code e));
    [ apply keeps_scope_scoped, expand_sets_outside_code_keeps_scope | ].
  apply keeps_scope_scoped.
  exact (rewrite_code_keeps_scope _ expand_sets_outside_code_keeps_scope).
Qed.
