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


(* Proofs of the statements of FlambdaTypingEnvFitsSpec.v. Nothing here
   needs review.

   The four first conditions of [typing_env_fits] come from the
   theorems of the model for one function each; this file adds
   [no_bottom_types], which reads the types of the names and whether the
   environment is bottom. The parameters are defined one at a time, by
   induction on their list. [bump_current_level_scope] changes the
   scope of the current level only, which no condition reads but that
   the scopes decrease. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaCodeAgeRelation FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvKindedProofs FlambdaTypingEnvCodeAgeSpec
  FlambdaTypingEnvCodeAgeProofs FlambdaMeetSpec FlambdaMeetEnvProofs
  FlambdaTypingEnvFitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The start                                                                *)
(* ======================================================================== *)

Theorem create_no_bottom_types : create_no_bottom_types_statement.
Proof.
  intros _ n ty binding_time_and_mode Hlookup. discriminate Hlookup.
Qed.

Theorem create_fits : create_fits_statement.
Proof.
  split; [ exact create_invariant | ].
  split; [ exact create_types_well_formed | ].
  split; [ exact create_kinded | ].
  split; [ exact create_equations_kinded | ].
  exact create_no_bottom_types.
Qed.

(* ======================================================================== *)
(* No name has an obviously bottom type                                     *)
(* ======================================================================== *)

Theorem make_bottom_no_bottom_types
    : make_bottom_no_bottom_types_statement.
Proof. intros tenv Hnot_bottom. discriminate Hnot_bottom. Qed.

Theorem increment_scope_no_bottom_types
    : increment_scope_no_bottom_types_statement.
Proof. intros tenv Hbottom. exact Hbottom. Qed.

Theorem closure_env_no_bottom_types
    : closure_env_no_bottom_types_statement.
Proof. intros tenv Hbottom. exact Hbottom. Qed.

Theorem add_symbol_definition_no_bottom_types
    : add_symbol_definition_no_bottom_types_statement.
Proof. intros tenv sym Hbottom. exact Hbottom. Qed.

Theorem add_variable_definition_no_bottom_types
    : add_variable_definition_no_bottom_types_statement.
Proof.
  intros tenv var kind name_mode Hbottom Hnot_bottom n ty
    binding_time_and_mode Hlookup.
  rewrite add_variable_definition_names in Hlookup.
  destruct (keyed_eqb_spec name_eqb name_eqb_eq n (Name_var var))
    as [-> | Hne].
  - rewrite (keyed_lookup_head name_eqb name_eqb_eq) in Hlookup.
    injection Hlookup as <- _. apply is_obviously_bottom_unknown.
  - rewrite (keyed_lookup_other name_eqb name_eqb_eq) in Hlookup;
      [ | exact Hne ].
    exact (Hbottom Hnot_bottom n ty binding_time_and_mode Hlookup).
Qed.

Theorem add_definitions_of_params_no_bottom_types
    : add_definitions_of_params_no_bottom_types_statement.
Proof.
  intros tenv params. revert tenv.
  induction params as [ | [x kind] params IH ]; intros tenv Hbottom;
    [ exact Hbottom | ].
  exact (IH _ (add_variable_definition_no_bottom_types tenv x kind
                 Name_mode.normal Hbottom)).
Qed.

Theorem replace_equation_no_bottom_types
    : replace_equation_no_bottom_types_statement.
Proof.
  intros tenv n ty Hty Hbottom Hnot_bottom m ty0 binding_time_and_mode
    Hlookup.
  change (Typing_env.is_bottom tenv = false) in Hnot_bottom.
  assert (Hty_not_bottom : is_obviously_bottom ty = false).
  { destruct Hty as [Hty | Hty]; [ exact Hty | congruence ]. }
  destruct (keyed_eqb_spec name_eqb name_eqb_eq m n) as [-> | Hne].
  - rewrite replace_equation_lookup in Hlookup. destruct n as [x | s].
    + destruct (Keyed.lookup name_eqb (Name_var x)
                  (Typing_env.names_to_types tenv)) as [entry | ];
        cbn [option_map] in Hlookup; [ | discriminate Hlookup ].
      injection Hlookup as <- _. exact Hty_not_bottom.
    + injection Hlookup as <- _. exact Hty_not_bottom.
  - rewrite replace_equation_lookup_other in Hlookup; [ | exact Hne ].
    exact (Hbottom Hnot_bottom m ty0 binding_time_and_mode Hlookup).
Qed.

Theorem add_alias_no_bottom_types : add_alias_no_bottom_types_statement.
Proof.
  intros tenv canonical_element1 canonical_element2 result Hadd Hbottom.
  destruct (add_alias_some tenv canonical_element1 canonical_element2 result
              Hadd) as [added [_ ->]].
  exact Hbottom.
Qed.

(* ======================================================================== *)
(* The parameters defined                                                   *)
(* ======================================================================== *)

Theorem add_definitions_of_params_types_well_formed
    : add_definitions_of_params_types_well_formed_statement.
Proof.
  intros tenv params. revert tenv.
  induction params as [ | [x kind] params IH ]; intros tenv Hwf;
    [ exact Hwf | ].
  exact (IH _ (add_variable_definition_types_well_formed tenv x kind
                 Name_mode.normal Hwf)).
Qed.

(* The premises on the parameters pass to the tail of the list, in the
   environment where the first parameter is defined. *)
Lemma params_tail_fresh (tenv : Typing_env.t) (x : variable)
    (kind : flambda_kind) (params : list (variable * flambda_kind)) :
  distinct (map fst ((x, kind) :: params)) = true ->
  (∀ y : variable,
    y ∈ map fst ((x, kind) :: params) ->
    Typing_env.mem None tenv (Name_var y) = false) ->
  Typing_env.mem None tenv (Name_var x) = false
  ∧ distinct (map fst params) = true
  ∧ (∀ y : variable,
      y ∈ map fst params ->
      Typing_env.mem None
        (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
        (Name_var y)
      = false).
Proof.
  intros Hdistinct Hfresh.
  change (negb (among x (map fst params)) && distinct (map fst params)
          = true) in Hdistinct.
  apply andb_true_iff in Hdistinct. destruct Hdistinct as [Hx Hdistinct].
  apply negb_true_iff in Hx.
  split; [ apply Hfresh; left; reflexivity | ].
  split; [ exact Hdistinct | ].
  intros y Hin. rewrite mem_add_variable_definition.
  - apply Hfresh. right. exact Hin.
  - intros ->. apply among_In in Hin. congruence.
Qed.

Theorem add_definitions_of_params_kinded
    : add_definitions_of_params_kinded_statement.
Proof.
  intros tenv params. revert tenv.
  induction params as [ | [x kind] params IH ];
    intros tenv Hinvariant Hdistinct Hfresh Hkinded; [ exact Hkinded | ].
  destruct (params_tail_fresh tenv x kind params Hdistinct Hfresh)
    as (Hfresh_x & Hdistinct' & Hfresh').
  apply (IH (Typing_env.add_variable_definition tenv x kind
               Name_mode.normal)).
  - exact (add_variable_definition_invariant tenv x kind Name_mode.normal
             Hinvariant Hfresh_x).
  - exact Hdistinct'.
  - exact Hfresh'.
  - exact (add_variable_definition_kinded tenv x kind Name_mode.normal
             (proj1 Hinvariant) Hfresh_x Hkinded).
Qed.

Theorem add_definitions_of_params_equations_kinded
    : add_definitions_of_params_equations_kinded_statement.
Proof.
  intros tenv params. revert tenv.
  induction params as [ | [x kind] params IH ];
    intros tenv Hdistinct Hfresh Hequations; [ exact Hequations | ].
  destruct (params_tail_fresh tenv x kind params Hdistinct Hfresh)
    as (Hfresh_x & Hdistinct' & Hfresh').
  apply (IH (Typing_env.add_variable_definition tenv x kind
               Name_mode.normal)).
  - exact Hdistinct'.
  - exact Hfresh'.
  - exact (add_variable_definition_equations_kinded tenv x kind
             Name_mode.normal Hfresh_x Hequations).
Qed.

(* ======================================================================== *)
(* The code age relation                                                    *)
(* ======================================================================== *)

Theorem same_but_code_age_relation_fits
    : same_but_code_age_relation_fits_statement.
Proof.
  intros tenv tenv' Hsame.
  destruct (same_but_code_age_relation_reads tenv tenv' Hsame)
    as (Htypes & _).
  destruct (same_but_code_age_relation_invariant tenv tenv' Hsame)
    as (Hinvariant & Hwf & Hkinded).
  destruct Hsame as (Hsymbols & _ & _ & _ & _ & _ & Hbottom_eq).
  assert (Hkind :
    ∀ (s : simple) (kind : flambda_kind),
      simple_of_kind tenv' s kind <-> simple_of_kind tenv s kind).
  { intros s kind. exact (simple_of_kind_same tenv tenv' s kind Htypes
                            Hsymbols). }
  assert (Hequations :
    types_equations_kinded tenv' <-> types_equations_kinded tenv).
  { split; intros Hequations.
    - exact (types_equations_kinded_same tenv' tenv (eq_sym Htypes)
               (fun s kind Hs => proj1 (Hkind s kind) Hs) Hequations).
    - exact (types_equations_kinded_same tenv tenv' Htypes
               (fun s kind Hs => proj2 (Hkind s kind) Hs) Hequations). }
  assert (Hno_bottom : no_bottom_types tenv' <-> no_bottom_types tenv).
  { unfold no_bottom_types. rewrite Htypes, Hbottom_eq. reflexivity. }
  split; [ exact Hequations | ]. split; [ exact Hno_bottom | ].
  unfold typing_env_fits.
  split; intros (Hi & Hw & Hk & He & Hn);
    (split; [ apply Hinvariant; exact Hi | ]);
    (split; [ apply Hwf; exact Hw | ]);
    (split; [ apply Hkinded; exact Hk | ]);
    (split; [ apply Hequations; exact He | apply Hno_bottom; exact Hn ]).
Qed.

(* ======================================================================== *)
(* Three functions that no other file has a statement for                   *)
(* ======================================================================== *)

(* The invariant: the scope of the current level grows, and stays
   greater than those of the earlier levels. Every other condition reads
   no scope. *)
Lemma bump_current_level_scope_invariant (tenv : Typing_env.t) :
  typing_env_invariant tenv ->
  typing_env_invariant (Typing_env.bump_current_level_scope tenv).
Proof.
  intros Hinvariant. invariant_parts Hinvariant.
  apply invariant_intro; [ | exact Hagree ].
  apply conditions_intro;
    try first
      [ exact Hbounded | exact Hrange | exact Hdistinct | exact Hclosed
      | exact Hsymbols | exact Hsym_recorded | exact Hdisjoint
      | exact Hdefined | exact Hindexed | exact Hrecorded
      | exact Hlevel_range | exact Hvar_defined | exact Hconsistent
      | exact Hmodes | exact Hknown | exact Hconcrete ].
  change (scopes_decreasing
            (Typing_env.current_scope tenv
             :: map Typing_env.One_level.scope (Typing_env.prev_levels tenv)))
    in Hscopes.
  change (scopes_decreasing
            (Scope.next (Typing_env.current_scope tenv)
             :: map Typing_env.One_level.scope
                  (Typing_env.prev_levels tenv))).
  destruct Hscopes as [Hhead Htail]. split; [ | exact Htail ].
  destruct (map Typing_env.One_level.scope (Typing_env.prev_levels tenv))
    as [ | earlier scopes ]; [ exact I | ].
  unfold Scope.next. lia.
Qed.

Theorem bump_current_level_scope_fits
    : bump_current_level_scope_fits_statement.
Proof.
  intros tenv (Hinvariant & Hwf & Hkinded & Hequations & Hbottom).
  split; [ exact (bump_current_level_scope_invariant tenv Hinvariant) | ].
  split; [ exact Hwf | ]. split; [ exact Hkinded | ].
  split; [ exact Hequations | exact Hbottom ].
Qed.

(* A symbol is defined. *)
Lemma add_symbol_definition_fits (tenv : Typing_env.t) (sym : symbol) :
  typing_env_fits tenv ->
  typing_env_fits (Typing_env.add_symbol_definition tenv sym).
Proof.
  intros (Hinvariant & Hwf & Hkinded & Hequations & Hbottom).
  split; [ exact (add_symbol_definition_invariant tenv sym Hinvariant) | ].
  split; [ exact (add_symbol_definition_types_well_formed tenv sym Hwf) | ].
  split.
  { exact (add_symbol_definition_kinded tenv sym (proj1 Hinvariant)
             Hkinded). }
  split.
  { exact (add_symbol_definition_equations_kinded tenv sym Hequations). }
  exact (add_symbol_definition_no_bottom_types tenv sym Hbottom).
Qed.

(* A variable is defined that is not bound. *)
Lemma add_variable_definition_fits (tenv : Typing_env.t) (var : variable)
    (kind : flambda_kind) (name_mode : Name_mode.t) :
  typing_env_fits tenv ->
  Typing_env.mem None tenv (Name_var var) = false ->
  typing_env_fits
    (Typing_env.add_variable_definition tenv var kind name_mode).
Proof.
  intros (Hinvariant & Hwf & Hkinded & Hequations & Hbottom) Hfresh.
  split.
  { exact (add_variable_definition_invariant tenv var kind name_mode
             Hinvariant Hfresh). }
  split.
  { exact (add_variable_definition_types_well_formed tenv var kind
             name_mode Hwf). }
  split.
  { exact (add_variable_definition_kinded tenv var kind name_mode
             (proj1 Hinvariant) Hfresh Hkinded). }
  split.
  { exact (add_variable_definition_equations_kinded tenv var kind
             name_mode Hfresh Hequations). }
  exact (add_variable_definition_no_bottom_types tenv var kind name_mode
           Hbottom).
Qed.

(* The symbols of a list are defined: prepending the list is defining
   its symbols one at a time, the last first. *)
Lemma add_symbol_definitions_nil (tenv : Typing_env.t) :
  Typing_env.add_symbol_definitions tenv [] = tenv.
Proof. destruct tenv. reflexivity. Qed.

Lemma add_symbol_definitions_cons (tenv : Typing_env.t) (sym : symbol)
    (syms : list symbol) :
  Typing_env.add_symbol_definitions tenv (sym :: syms)
  = Typing_env.add_symbol_definition
      (Typing_env.add_symbol_definitions tenv syms) sym.
Proof. reflexivity. Qed.

Theorem add_symbol_definitions_fits
    : add_symbol_definitions_fits_statement.
Proof.
  intros tenv syms Hfits.
  induction syms as [ | sym syms IH ].
  - rewrite add_symbol_definitions_nil. exact Hfits.
  - rewrite add_symbol_definitions_cons.
    exact (add_symbol_definition_fits _ sym IH).
Qed.

Theorem add_definition_fits : add_definition_fits_statement.
Proof.
  intros tenv tenv' n name_mode kind Hadd Hfresh Hfits.
  destruct n as [var | sym];
    cbv beta iota delta [Typing_env.add_definition] in Hadd.
  - injection Hadd as <-.
    exact (add_variable_definition_fits tenv var kind name_mode Hfits
             (Hfresh var eq_refl)).
  - destruct (Name_mode.equal name_mode Name_mode.normal);
      [ | discriminate Hadd ].
    injection Hadd as <-. exact (add_symbol_definition_fits tenv sym Hfits).
Qed.
