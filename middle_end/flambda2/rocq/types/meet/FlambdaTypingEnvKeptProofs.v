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


(* Proofs of the statements of FlambdaTypingEnvKeptSpec.v. Nothing here
   needs review.

   A type that has [type_fits] in the first environment has it in the
   second where the kinds of the [Simple]s and the names bound are
   kept (FlambdaMeetEnvProofs.type_fits_kept), so each statement is
   proved from three parts: the second environment has
   [typing_env_fits], the kinds are kept and the names bound are
   kept. These come from the statements of the model for each
   function; [Typing_env.mem None] reads the types of the names and the
   symbols defined only. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaCodeAgeRelation FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvOperationsSpec FlambdaTypingEnvOperationsProofs
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvKindedProofs
  FlambdaTypingEnvCodeAgeSpec FlambdaTypingEnvCodeAgeProofs FlambdaMeetSpec
  FlambdaMeetKeepsSpec FlambdaMeetEnvProofs FlambdaTypingEnvFitsSpec
  FlambdaTypingEnvFitsProofs FlambdaTypingEnvKeptSpec.
Import ListNotations.

(* ======================================================================== *)
(* The three parts                                                          *)
(* ======================================================================== *)

(* [typing_env_kept] holds where the second environment has
   [typing_env_fits], and the kinds of the [Simple]s and the names
   bound are kept. *)
Lemma typing_env_kept_of_parts (tenv tenv' : Typing_env.t) :
  typing_env_fits tenv' ->
  (∀ (s : simple) (kind : flambda_kind),
     simple_of_kind tenv s kind -> simple_of_kind tenv' s kind) ->
  (∀ n : name,
     Typing_env.mem None tenv n = true ->
     Typing_env.mem None tenv' n = true) ->
  typing_env_kept tenv tenv'.
Proof.
  intros Hfits Hkind Hmem.
  split; [ exact Hfits | ].
  split; [ | split; [ exact Hkind | exact Hmem ] ].
  intros ty Hty. apply (type_fits_kept tenv tenv' ty); [ | exact Hkind | ].
  - intros x Hx. exact (Hmem (Name_var x) Hx).
  - exact Hty.
Qed.

(* [Typing_env.mem None] reads the types of the names and the symbols
   defined, and nothing else. *)
Lemma mem_none_same (tenv tenv' : Typing_env.t) (n : name) :
  Typing_env.names_to_types tenv' = Typing_env.names_to_types tenv ->
  Typing_env.defined_symbols tenv' = Typing_env.defined_symbols tenv ->
  Typing_env.mem None tenv' n = Typing_env.mem None tenv n.
Proof.
  intros Htypes Hsymbols. destruct n as [ x | sym ]; unfold Typing_env.mem.
  - rewrite Htypes.
    destruct (Keyed.lookup name_eqb (Name_var x)
                (Typing_env.names_to_types tenv)) as [ [ty btm] | ];
      reflexivity.
  - rewrite Hsymbols. reflexivity.
Qed.

(* ======================================================================== *)
(* The relation                                                             *)
(* ======================================================================== *)

Theorem typing_env_kept_refl : typing_env_kept_refl_statement.
Proof.
  intros tenv Hfits. apply typing_env_kept_of_parts; [ exact Hfits | | ].
  - intros s kind Hs. exact Hs.
  - intros n Hn. exact Hn.
Qed.

Theorem typing_env_kept_trans : typing_env_kept_trans_statement.
Proof.
  intros tenv1 tenv2 tenv3 (_ & Hty12 & Hkind12 & Hmem12)
    (Hfits3 & Hty23 & Hkind23 & Hmem23).
  split; [ exact Hfits3 | ].
  split; [ intros ty Hty; exact (Hty23 ty (Hty12 ty Hty)) | ].
  split.
  - intros s kind Hs. exact (Hkind23 s kind (Hkind12 s kind Hs)).
  - intros n Hn. exact (Hmem23 n (Hmem12 n Hn)).
Qed.

(* ======================================================================== *)
(* The functions that ask only that the environment given fits             *)
(* ======================================================================== *)

Theorem make_bottom_kept : make_bottom_kept_statement.
Proof.
  intros tenv (Hinvariant & Hwf & Hkinded & Hequations & _).
  apply typing_env_kept_of_parts.
  - split; [ exact (make_bottom_invariant tenv Hinvariant) | ].
    split; [ exact (make_bottom_types_well_formed tenv Hwf) | ].
    split; [ exact (make_bottom_kinded tenv Hkinded) | ].
    split; [ exact (make_bottom_equations_kinded tenv Hequations) | ].
    exact (make_bottom_no_bottom_types tenv).
  - intros s kind Hs. apply make_bottom_simple_of_kind. exact Hs.
  - intros n Hn.
    rewrite (mem_none_same tenv); [ exact Hn | reflexivity | reflexivity ].
Qed.

Theorem increment_scope_kept : increment_scope_kept_statement.
Proof.
  intros tenv (Hinvariant & Hwf & Hkinded & Hequations & Hbottom).
  apply typing_env_kept_of_parts.
  - split; [ exact (increment_scope_invariant tenv Hinvariant) | ].
    split; [ exact (increment_scope_types_well_formed tenv Hwf) | ].
    split; [ exact (increment_scope_kinded tenv Hkinded) | ].
    split; [ exact (increment_scope_equations_kinded tenv Hequations) | ].
    exact (increment_scope_no_bottom_types tenv Hbottom).
  - intros s kind Hs. apply increment_scope_simple_of_kind. exact Hs.
  - intros n Hn.
    rewrite (mem_none_same tenv); [ exact Hn | reflexivity | reflexivity ].
Qed.

Theorem bump_current_level_scope_kept
    : bump_current_level_scope_kept_statement.
Proof.
  intros tenv Hfits. apply typing_env_kept_of_parts.
  - exact (bump_current_level_scope_fits tenv Hfits).
  - intros s kind Hs.
    apply (proj2 (simple_of_kind_same tenv
                    (Typing_env.bump_current_level_scope tenv) s kind
                    eq_refl eq_refl)).
    exact Hs.
  - intros n Hn.
    rewrite (mem_none_same tenv); [ exact Hn | reflexivity | reflexivity ].
Qed.

Theorem closure_env_kept : closure_env_kept_statement.
Proof.
  intros tenv (Hinvariant & Hwf & Hkinded & Hequations & Hbottom).
  apply typing_env_kept_of_parts.
  - split; [ exact (closure_env_invariant tenv Hinvariant) | ].
    split; [ exact (closure_env_types_well_formed tenv Hwf) | ].
    split; [ exact (closure_env_kinded tenv Hkinded) | ].
    split; [ exact (closure_env_equations_kinded tenv Hequations) | ].
    exact (closure_env_no_bottom_types tenv Hbottom).
  - intros s kind Hs. apply closure_env_simple_of_kind. exact Hs.
  - intros n Hn.
    rewrite (mem_none_same tenv); [ exact Hn | reflexivity | reflexivity ].
Qed.

Theorem add_symbol_definition_kept : add_symbol_definition_kept_statement.
Proof.
  intros tenv sym Hfits. apply typing_env_kept_of_parts.
  - exact (add_symbol_definition_fits tenv sym Hfits).
  - intros s kind Hs. apply add_symbol_definition_simple_of_kind.
    left. exact Hs.
  - intros [ x | sym' ] Hn.
    + exact Hn.
    + change (among sym' (sym :: Typing_env.defined_symbols tenv) = true).
      change (among sym' (Typing_env.defined_symbols tenv) = true) in Hn.
      rewrite among_cons, Hn. apply orb_true_r.
Qed.

Theorem add_symbol_definitions_kept : add_symbol_definitions_kept_statement.
Proof.
  intros tenv syms Hfits.
  induction syms as [ | sym syms IH ].
  - rewrite add_symbol_definitions_nil. exact (typing_env_kept_refl tenv Hfits).
  - rewrite add_symbol_definitions_cons.
    apply (typing_env_kept_trans tenv
             (Typing_env.add_symbol_definitions tenv syms)); [ exact IH | ].
    exact (add_symbol_definition_kept _ sym
             (add_symbol_definitions_fits tenv syms Hfits)).
Qed.

(* ======================================================================== *)
(* A definition                                                             *)
(* ======================================================================== *)

Theorem add_variable_definition_kept
    : add_variable_definition_kept_statement.
Proof.
  intros tenv var kind name_mode Hfits Hfresh.
  apply typing_env_kept_of_parts.
  - exact (add_variable_definition_fits tenv var kind name_mode Hfits
             Hfresh).
  - (* A [Simple] of a kind is bound, so it is not the variable. *)
    intros s kind' Hs. apply add_variable_definition_simple_of_kind.
    right. split; [ | exact Hs ]. intros ->.
    rewrite (simple_of_kind_mem tenv (Name_var var) kind' (proj1 Hfits) Hs)
      in Hfresh.
    discriminate Hfresh.
  - intros [ x | sym ] Hn.
    + destruct (keyed_eqb_spec name_eqb name_eqb_eq (Name_var x)
                  (Name_var var)) as [ Heq | Hne ].
      * rewrite Heq, Hfresh in Hn. discriminate Hn.
      * rewrite mem_add_variable_definition; [ exact Hn | congruence ].
    + exact Hn.
Qed.

Theorem add_definition_kept : add_definition_kept_statement.
Proof.
  intros tenv tenv' n name_mode kind Hfits Hadd Hfresh.
  destruct n as [ var | sym ];
    cbv beta iota delta [Typing_env.add_definition] in Hadd.
  - injection Hadd as <-.
    exact (add_variable_definition_kept tenv var kind name_mode Hfits
             (Hfresh var eq_refl)).
  - destruct (Name_mode.equal name_mode Name_mode.normal);
      [ | discriminate Hadd ].
    injection Hadd as <-. exact (add_symbol_definition_kept tenv sym Hfits).
Qed.

(* ======================================================================== *)
(* An equation and an alias                                                 *)
(* ======================================================================== *)

Theorem replace_equation_kept : replace_equation_kept_statement.
Proof.
  intros tenv n ty Hfits Hty Hkind Halias Hbottom_ty Hunknown.
  assert (Hinvariant := proj1 Hfits).
  destruct Hfits as (_ & Hwf & Hkinded & Hequations & Hbottom).
  destruct Hty as (Hty_wf & Hty_closed & Hty_kinded & Hty_equations).
  assert (Hextends := replace_equation_tenv_extends tenv n ty Hinvariant
                        Hkind).
  apply typing_env_kept_of_parts.
  - split.
    { apply replace_equation_invariant; try assumption.
      - exact (simple_of_kind_mem tenv n (kind ty) Hinvariant Hkind).
      - intros ty0 binding_time_and_mode Hlookup.
        exact (replace_equation_same_kind tenv n ty Hkind ty0
                 binding_time_and_mode Hlookup). }
    split.
    { exact (replace_equation_types_well_formed tenv n ty Hty_wf Hwf). }
    split.
    { exact (replace_equation_kinded tenv n ty Hkind Hty_kinded Hkinded). }
    split.
    { exact (replace_equation_equations_kinded tenv n ty Hkind
               Hty_equations Hequations). }
    exact (replace_equation_no_bottom_types tenv n ty Hbottom_ty Hbottom).
  - intros s kind' Hs.
    exact (proj2 (replace_equation_simple_of_kind tenv n ty s kind' Hkind)
             Hs).
  - intros m Hm. exact (tenv_extends_mem tenv _ m Hextends Hm).
Qed.

(* A name of a kind is bound: it has a type, which for a symbol the
   test asks to be defined, or it is a symbol that is defined. *)
Lemma name_of_kind_bound (tenv : Typing_env.t) (n : name)
    (kind : flambda_kind) :
  symbols_defined tenv ->
  simple_of_kind tenv (simple_of_name n) kind ->
  Typing_env.mem None tenv n = true.
Proof.
  intros Hsymbols Hkind. apply simple_of_kind_name in Hkind.
  destruct Hkind as [ (ty & binding_time_and_mode & Hlookup & _)
                    | (_ & Hmem & _) ]; [ | exact Hmem ].
  destruct n as [ x | sym ].
  - apply mem_var_lookup. exists ty, binding_time_and_mode. exact Hlookup.
  - exact (Hsymbols sym ty binding_time_and_mode Hlookup).
Qed.

Theorem simple_of_kind_bound : simple_of_kind_bound_statement.
Proof.
  intros tenv s kind Hwf Hkind.
  apply typing_env_well_formed_iff in Hwf.
  destruct Hwf as [ [ _ [ _ [ _ [ _ [ Hsymbols _ ] ] ] ] ] _ ].
  destruct s as [ x | sym | c ]; [ | | reflexivity ].
  - exact (name_of_kind_bound tenv (Name_var x) kind Hsymbols Hkind).
  - exact (name_of_kind_bound tenv (Name_symbol sym) kind Hsymbols Hkind).
Qed.

Theorem add_alias_kept : add_alias_kept_statement.
Proof.
  intros tenv canonical_element1 canonical_element2 result kind Hfits Hc1
    Hc2 Hk1 Hk2 Hadd.
  assert (Hwf := proj1 (proj1 Hfits)).
  assert (Hextends := add_alias_tenv_extends tenv canonical_element1
                        canonical_element2 result Hadd).
  apply typing_env_kept_of_parts.
  - exact (add_alias_fits tenv canonical_element1 canonical_element2 result
             Hadd kind Hfits Hc1 Hc2
             (simple_of_kind_bound tenv canonical_element1 kind Hwf Hk1)
             (simple_of_kind_bound tenv canonical_element2 kind Hwf Hk2)
             Hk1 Hk2).
  - intros s kind' Hs.
    exact (proj2 (add_alias_simple_of_kind tenv canonical_element1
                    canonical_element2 result s kind' Hadd) Hs).
  - intros n Hn. exact (tenv_extends_mem tenv _ n Hextends Hn).
Qed.

(* ======================================================================== *)
(* The code age relation                                                    *)
(* ======================================================================== *)

Theorem same_but_code_age_relation_kept
    : same_but_code_age_relation_kept_statement.
Proof.
  intros tenv tenv' Hfits Hsame.
  destruct (same_but_code_age_relation_reads tenv tenv' Hsame)
    as (Htypes & _ & _ & _ & Hmem & _).
  destruct (same_but_code_age_relation_fits tenv tenv' Hsame)
    as (_ & _ & Hfits').
  apply typing_env_kept_of_parts.
  - apply Hfits'. exact Hfits.
  - intros s kind Hs.
    exact (proj2 (simple_of_kind_same tenv tenv' s kind Htypes
                    (proj1 Hsame)) Hs).
  - intros n Hn. rewrite Hmem. exact Hn.
Qed.

Theorem with_code_age_relation_kept
    : with_code_age_relation_kept_statement.
Proof.
  intros tenv rel Hfits.
  exact (same_but_code_age_relation_kept tenv _ Hfits
           (proj2 (with_code_age_relation tenv rel))).
Qed.

Theorem add_to_code_age_relation_kept
    : add_to_code_age_relation_kept_statement.
Proof.
  intros tenv new_code_id old_code_id Hfits.
  exact (same_but_code_age_relation_kept tenv _ Hfits
           (add_to_code_age_relation_same_but tenv new_code_id old_code_id)).
Qed.
