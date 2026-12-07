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


(* Proofs of the statements of FlambdaEnvAliasesRelabelSpec.v. Nothing
   here needs review.

   Each proof has the shape of its companion in
   FlambdaEnvAliasesRenamingProofs.v, whose lemmas on maps with keys
   moved by a function that the equality test of keys does not see are
   used here at [relabel_name]. The laws that hold one way for every
   renaming (the names mentioned, respect, the invariant) give the
   other way at the inverse renaming, which cancels the action. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaNominalProofs
  FlambdaStaticNamesSpec FlambdaStaticNamesProofs
  FlambdaStaticNamesPrimitiveSpec FlambdaStaticNamesPrimitiveProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeMeaningSpec FlambdaTypeRenameSpec
  FlambdaTypeRenameProofs FlambdaTypeRelabelSpec
  FlambdaTypeRelabelMeaningProofs FlambdaTypeRelabelProofs FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaEnvAliasesRenamingSpec FlambdaEnvAliasesRenamingProofs
  FlambdaEnvAliasesRelabelSpec.
Import ListNotations.

(* ======================================================================== *)
(* Names and simples                                                        *)
(* ======================================================================== *)

Lemma relabel_simple_inverse (r : static_renaming) (s : simple) :
  relabel_simple (inverse_static_renaming r) (relabel_simple r s) = s
  ∧ relabel_simple r (relabel_simple (inverse_static_renaming r) s) = s.
Proof.
  destruct s as [x | sym | c]; simpl; try (split; reflexivity).
  destruct (relabel_names_inverse r sym) as [Hafter [Hbefore _]].
  rewrite Hafter, Hbefore. split; reflexivity.
Qed.

Lemma name_of_relabel_simple (r : static_renaming) (s : simple) :
  name_of_simple (relabel_simple r s)
  = option_map (relabel_name r) (name_of_simple s).
Proof. destruct s; reflexivity. Qed.

Lemma name_is_symbol_relabelled (r : static_renaming) (n : name) :
  name_is_symbol (relabel_name r n) = name_is_symbol n.
Proof. destruct n; reflexivity. Qed.

(* ======================================================================== *)
(* Binding times and the order                                              *)
(* ======================================================================== *)

Lemma relabel_resolver_relabelled (r : static_renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (n : name) :
  relabel_resolver r binding_time_resolver (relabel_name r n)
  = binding_time_resolver n.
Proof.
  unfold relabel_resolver. rewrite (proj1 (relabel_name_inverse r n)).
  reflexivity.
Qed.

(* The map relabelled gives a name relabelled the entry that the map
   gives the name. *)
Lemma lookup_binding_time_relabelled {A : Type} (r : static_renaming)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (n : name) :
  Keyed.lookup name_eqb (relabel_name r n)
    (relabel_binding_times r binding_times_and_modes)
  = Keyed.lookup name_eqb n binding_times_and_modes.
Proof.
  unfold relabel_binding_times.
  rewrite (lookup_renamed name_eqb (relabel_name r) (name_eqb_relabelled r)).
  destruct (Keyed.lookup name_eqb n binding_times_and_modes); reflexivity.
Qed.

Lemma name_defined_earlier_relabelled {A : Type} (r : static_renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (n n' : name) :
  Aliases.name_defined_earlier (relabel_resolver r binding_time_resolver)
    (relabel_binding_times r binding_times_and_modes) (relabel_name r n)
    (relabel_name r n')
  = Aliases.name_defined_earlier binding_time_resolver binding_times_and_modes
      n n'.
Proof.
  unfold Aliases.name_defined_earlier.
  rewrite name_eqb_relabelled, !name_is_symbol_relabelled,
    !lookup_binding_time_relabelled, !relabel_resolver_relabelled.
  reflexivity.
Qed.

Lemma defined_earlier_relabelled {A : Type} (r : static_renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (e e' : simple) :
  Aliases.defined_earlier (relabel_resolver r binding_time_resolver)
    (relabel_binding_times r binding_times_and_modes) (relabel_simple r e)
    (relabel_simple r e')
  = Aliases.defined_earlier binding_time_resolver binding_times_and_modes
      e e'.
Proof.
  unfold Aliases.defined_earlier. rewrite !name_of_relabel_simple.
  destruct (name_of_simple e') as [n' | ]; simpl; [ | reflexivity ].
  destruct (name_of_simple e) as [n | ]; simpl; [ | reflexivity ].
  apply name_defined_earlier_relabelled.
Qed.

Lemma binding_time_and_name_mode_relabelled {A : Type} (r : static_renaming)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (e : simple) :
  Aliases.binding_time_and_name_mode
    (relabel_binding_times r binding_times_and_modes) (relabel_simple r e)
  = Aliases.binding_time_and_name_mode binding_times_and_modes e.
Proof.
  destruct e as [x | s | c]; try reflexivity.
  unfold Aliases.binding_time_and_name_mode, relabel_simple.
  change (Name_var x) with (relabel_name r (Name_var x)) at 1.
  rewrite lookup_binding_time_relabelled. reflexivity.
Qed.

Lemma compute_name_mode_unscoped_relabelled {A : Type}
    (r : static_renaming)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (e : simple) :
  Aliases.compute_name_mode_unscoped
    (relabel_binding_times r binding_times_and_modes) (relabel_simple r e)
  = Aliases.compute_name_mode_unscoped binding_times_and_modes e.
Proof.
  unfold Aliases.compute_name_mode_unscoped.
  rewrite binding_time_and_name_mode_relabelled. reflexivity.
Qed.

(* ======================================================================== *)
(* The aliases of one canonical element                                     *)
(* ======================================================================== *)

Lemma all_relabelled (r : static_renaming)
    (aliases : Aliases.Aliases_of_canonical_element.t) :
  Aliases.Aliases_of_canonical_element.all
    (relabel_aliases_of_canonical_element r aliases)
  = map (relabel_name r) (Aliases.Aliases_of_canonical_element.all aliases).
Proof. apply domain_renamed. exact (name_eqb_relabelled r). Qed.

Lemma mem_relabelled (r : static_renaming)
    (aliases : Aliases.Aliases_of_canonical_element.t) (n : name) :
  Aliases.Aliases_of_canonical_element.mem
    (relabel_aliases_of_canonical_element r aliases) (relabel_name r n)
  = Aliases.Aliases_of_canonical_element.mem aliases n.
Proof. apply is_bound_renamed. exact (name_eqb_relabelled r). Qed.

Lemma relabel_aliases_of_canonical_element_symbols_fixed
    (r : static_renaming)
    (aliases : Aliases.Aliases_of_canonical_element.t) :
  (∀ s : symbol, relabel_symbol r s = s) ->
  relabel_aliases_of_canonical_element r aliases = aliases.
Proof.
  intros Hsymbol. apply map_bindings_identity; [ | reflexivity ].
  intros n. apply relabel_name_fixed, Hsymbol.
Qed.

Lemma relabel_aliases_of_canonical_element_compose
    (second first : static_renaming)
    (aliases : Aliases.Aliases_of_canonical_element.t) :
  relabel_aliases_of_canonical_element (compose_static_renaming second first)
    aliases
  = relabel_aliases_of_canonical_element second
      (relabel_aliases_of_canonical_element first aliases).
Proof.
  unfold relabel_aliases_of_canonical_element.
  rewrite map_bindings_compose.
  apply map_bindings_extensional;
    [ apply relabel_name_compose | reflexivity ].
Qed.

Lemma relabel_rename_aliases_of_canonical_element (r : static_renaming)
    (rho : renaming) (aliases : Aliases.Aliases_of_canonical_element.t) :
  relabel_aliases_of_canonical_element r
    (rename_aliases_of_canonical_element rho aliases)
  = rename_aliases_of_canonical_element rho
      (relabel_aliases_of_canonical_element r aliases).
Proof.
  unfold relabel_aliases_of_canonical_element,
    rename_aliases_of_canonical_element.
  rewrite !map_bindings_compose.
  apply map_bindings_extensional;
    [ apply relabel_rename_name | reflexivity ].
Qed.

(* ======================================================================== *)
(* The laws of an action                                                    *)
(* ======================================================================== *)

(* A renaming that fixes every symbol leaves the structure as it is. *)
Lemma relabel_aliases_symbols_fixed (r : static_renaming) (t : Aliases.t) :
  (∀ s : symbol, relabel_symbol r s = s) -> relabel_aliases r t = t.
Proof.
  intros Hsymbol. destruct t as [canonical_elements of_names of_consts].
  unfold relabel_aliases. simpl. f_equal.
  - apply map_bindings_identity; intros k;
      [ apply relabel_name_fixed | apply relabel_simple_fixed ];
      exact Hsymbol.
  - apply map_bindings_identity; intros k;
      [ apply relabel_name_fixed
      | apply relabel_aliases_of_canonical_element_symbols_fixed ];
      exact Hsymbol.
  - apply (map_bindings_identity (fun c : const => c)); [ reflexivity | ].
    intros aliases.
    apply relabel_aliases_of_canonical_element_symbols_fixed, Hsymbol.
Qed.

Theorem relabel_aliases_identity : relabel_aliases_identity_statement.
Proof.
  intros t. apply relabel_aliases_symbols_fixed. intros s. reflexivity.
Qed.

Theorem relabel_aliases_compose : relabel_aliases_compose_statement.
Proof.
  intros second first [canonical_elements of_names of_consts].
  unfold relabel_aliases. simpl. f_equal.
  - rewrite map_bindings_compose.
    apply map_bindings_extensional;
      [ apply relabel_name_compose | apply relabel_simple_compose ].
  - rewrite map_bindings_compose.
    apply map_bindings_extensional;
      [ apply relabel_name_compose
      | apply relabel_aliases_of_canonical_element_compose ].
  - unfold Keyed.map_values. rewrite map_map. apply map_ext.
    intros [c aliases]. simpl.
    rewrite relabel_aliases_of_canonical_element_compose. reflexivity.
Qed.

Theorem relabel_aliases_inverse : relabel_aliases_inverse_statement.
Proof.
  intros r t. split; rewrite <- relabel_aliases_compose;
    apply relabel_aliases_symbols_fixed;
    [ apply (proj1 (inverse_after_fixes r))
    | apply (proj1 (after_inverse_fixes r)) ].
Qed.

(* ======================================================================== *)
(* The action commutes with the renaming of variables                       *)
(* ======================================================================== *)

Theorem relabel_rename_aliases : relabel_rename_aliases_statement.
Proof.
  intros r rho [canonical_elements of_names of_consts].
  unfold relabel_aliases, rename_aliases. simpl. f_equal.
  - rewrite !map_bindings_compose.
    apply map_bindings_extensional;
      [ apply relabel_rename_name | apply relabel_rename_simple ].
  - rewrite !map_bindings_compose.
    apply map_bindings_extensional;
      [ apply relabel_rename_name
      | apply relabel_rename_aliases_of_canonical_element ].
  - unfold Keyed.map_values. rewrite !map_map. apply map_ext.
    intros [c aliases]. simpl.
    rewrite relabel_rename_aliases_of_canonical_element. reflexivity.
Qed.

(* ======================================================================== *)
(* The queries, and the names mentioned                                     *)
(* ======================================================================== *)

(* What [Aliases.canonical] answers, relabelled. *)
Definition relabel_is_canonical_or_alias (r : static_renaming)
    (canonical : Aliases.is_canonical_or_alias)
    : Aliases.is_canonical_or_alias :=
  match canonical with
  | Aliases.Is_canonical => Aliases.Is_canonical
  | Aliases.Alias_of_canonical canonical_element =>
    Aliases.Alias_of_canonical (relabel_simple r canonical_element)
  end.

Lemma canonical_relabelled (r : static_renaming) (t : Aliases.t)
    (e : simple) :
  Aliases.canonical (relabel_aliases r t) (relabel_simple r e)
  = relabel_is_canonical_or_alias r (Aliases.canonical t e).
Proof.
  unfold Aliases.canonical. rewrite name_of_relabel_simple.
  destruct (name_of_simple e) as [n | ]; simpl; [ | reflexivity ].
  rewrite (lookup_renamed name_eqb (relabel_name r) (name_eqb_relabelled r)).
  destruct (Keyed.lookup name_eqb n (Aliases.canonical_elements t));
    reflexivity.
Qed.

Lemma demoted_to_relabelled (r : static_renaming) (t : Aliases.t) (n : name)
    (canonical_element : simple) :
  demoted_to t n canonical_element ->
  demoted_to (relabel_aliases r t) (relabel_name r n)
    (relabel_simple r canonical_element).
Proof.
  unfold demoted_to. intros Hdemoted. simpl.
  rewrite (lookup_renamed name_eqb (relabel_name r) (name_eqb_relabelled r)),
    Hdemoted.
  reflexivity.
Qed.

(* What the structure relabelled demotes is relabelled from what the
   structure demotes. *)
Lemma demoted_to_relabelled_inv (r : static_renaming) (t : Aliases.t)
    (n : name) (canonical_element : simple) :
  demoted_to (relabel_aliases r t) n canonical_element ->
  ∃ (n' : name) (canonical_element' : simple),
    n = relabel_name r n'
    ∧ canonical_element = relabel_simple r canonical_element'
    ∧ demoted_to t n' canonical_element'.
Proof.
  intros Hdemoted. exists (relabel_name (inverse_static_renaming r) n).
  rewrite <- (proj2 (relabel_name_inverse r n)) in Hdemoted.
  unfold demoted_to in Hdemoted. simpl in Hdemoted.
  rewrite (lookup_renamed name_eqb (relabel_name r) (name_eqb_relabelled r))
    in Hdemoted.
  destruct
    (Keyed.lookup name_eqb (relabel_name (inverse_static_renaming r) n)
       (Aliases.canonical_elements t))
    as [canonical_element' | ] eqn:Hlookup;
    [ | discriminate ].
  injection Hdemoted as <-. exists canonical_element'.
  rewrite (proj2 (relabel_name_inverse r n)). repeat split. exact Hlookup.
Qed.

Lemma get_aliases_of_canonical_element_relabelled (r : static_renaming)
    (t : Aliases.t) (e : simple) :
  Aliases.get_aliases_of_canonical_element (relabel_aliases r t)
    (relabel_simple r e)
  = relabel_aliases_of_canonical_element r
      (Aliases.get_aliases_of_canonical_element t e).
Proof.
  unfold Aliases.get_aliases_of_canonical_element.
  destruct e as [x | s | c]; simpl.
  - change (Name_var x) with (relabel_name r (Name_var x)) at 1.
    rewrite
      (lookup_renamed name_eqb (relabel_name r) (name_eqb_relabelled r)).
    destruct
      (Keyed.lookup name_eqb (Name_var x)
         (Aliases.aliases_of_canonical_names t));
      reflexivity.
  - change (Name_symbol (relabel_symbol r s))
      with (relabel_name r (Name_symbol s)).
    rewrite
      (lookup_renamed name_eqb (relabel_name r) (name_eqb_relabelled r)).
    destruct
      (Keyed.lookup name_eqb (Name_symbol s)
         (Aliases.aliases_of_canonical_names t));
      reflexivity.
  - rewrite keyed_lookup_map_values.
    destruct (Keyed.lookup const_eqb c (Aliases.aliases_of_consts t));
      reflexivity.
Qed.

Lemma listed_alias_relabelled (r : static_renaming) (t : Aliases.t)
    (canonical_element : simple) (n : name) :
  listed_alias (relabel_aliases r t) (relabel_simple r canonical_element)
    (relabel_name r n)
  <-> listed_alias t canonical_element n.
Proof.
  unfold listed_alias.
  rewrite get_aliases_of_canonical_element_relabelled, mem_relabelled.
  reflexivity.
Qed.

Lemma mentioned_relabelled (r : static_renaming) (t : Aliases.t) (n : name) :
  aliases_mention t n ->
  aliases_mention (relabel_aliases r t) (relabel_name r n).
Proof.
  intros [[canonical_element Hdemoted] | [[n' Hdemoted] | [[canonical_element
    Hlisted] | [n' Hlisted]]]].
  - left. exists (relabel_simple r canonical_element).
    apply demoted_to_relabelled, Hdemoted.
  - right. left. exists (relabel_name r n').
    rewrite simple_of_relabel_name. apply demoted_to_relabelled, Hdemoted.
  - right. right. left. exists (relabel_simple r canonical_element).
    apply listed_alias_relabelled, Hlisted.
  - right. right. right. exists (relabel_name r n').
    rewrite simple_of_relabel_name. apply listed_alias_relabelled, Hlisted.
Qed.

Theorem relabel_mentioned : relabel_mentioned_statement.
Proof.
  intros r t n. split; [ | apply mentioned_relabelled ].
  intros Hmentioned.
  apply (mentioned_relabelled (inverse_static_renaming r)) in Hmentioned.
  rewrite (proj1 (relabel_aliases_inverse r t)),
    (proj1 (relabel_name_inverse r n)) in Hmentioned.
  exact Hmentioned.
Qed.

Theorem relabel_canonical : relabel_canonical_statement.
Proof.
  intros r t n. unfold Aliases.get_canonical_ignoring_name_mode.
  rewrite simple_of_relabel_name, canonical_relabelled.
  destruct (Aliases.canonical t (simple_of_name n)); reflexivity.
Qed.

(* ======================================================================== *)
(* Respect                                                                  *)
(* ======================================================================== *)

Lemma respected_relabelled (r : static_renaming) (t : Aliases.t)
    (vars : env) :
  aliases_respected t vars ->
  aliases_respected (relabel_aliases r t) (relabel_env r vars).
Proof.
  intros [Hcanonical Hlisted]. split.
  - intros n canonical_element Hdemoted.
    apply demoted_to_relabelled_inv in Hdemoted
      as (n' & canonical_element' & -> & -> & Hdemoted).
    rewrite value_of_name_relabelled, eval_simple_relabelled,
      (Hcanonical n' canonical_element' Hdemoted).
    reflexivity.
  - intros canonical_element n Hlisted'.
    rewrite <- (proj2 (relabel_name_inverse r n)),
      <- (proj2 (relabel_simple_inverse r canonical_element))
      in Hlisted' |- *.
    apply listed_alias_relabelled in Hlisted'.
    rewrite value_of_name_relabelled, eval_simple_relabelled,
      (Hlisted _ _ Hlisted').
    reflexivity.
Qed.

Theorem relabel_respected : relabel_respected_statement.
Proof.
  intros r t vars. split; [ | apply respected_relabelled ].
  intros Hrespected.
  apply (respected_relabelled (inverse_static_renaming r)) in Hrespected.
  rewrite (proj1 (relabel_aliases_inverse r t)),
    (proj1 (relabel_env_inverse r vars)) in Hrespected.
  exact Hrespected.
Qed.

(* ======================================================================== *)
(* The invariant                                                            *)
(* ======================================================================== *)

Lemma well_formed_relabelled {A : Type} (r : static_renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) :
  aliases_well_formed binding_time_resolver binding_times_and_modes t ->
  aliases_well_formed (relabel_resolver r binding_time_resolver)
    (relabel_binding_times r binding_times_and_modes) (relabel_aliases r t).
Proof.
  intros ((Hcanonical & Hlisted) & Hearliest & Hrecorded).
  repeat split.
  - intros n canonical_element Hdemoted.
    apply demoted_to_relabelled_inv in Hdemoted
      as (n' & canonical_element' & -> & -> & Hdemoted).
    unfold is_canonical. rewrite canonical_relabelled.
    rewrite (Hcanonical n' canonical_element' Hdemoted). reflexivity.
  - intros Hdemoted.
    apply demoted_to_relabelled_inv in Hdemoted
      as (n' & canonical_element' & -> & -> & Hdemoted).
    apply listed_alias_relabelled, Hlisted, Hdemoted.
  - intros Hlisted'.
    rewrite <- (proj2 (relabel_name_inverse r n)),
      <- (proj2 (relabel_simple_inverse r canonical_element))
      in Hlisted' |- *.
    apply listed_alias_relabelled in Hlisted'.
    apply demoted_to_relabelled, Hlisted, Hlisted'.
  - intros n canonical_element Hdemoted.
    apply demoted_to_relabelled_inv in Hdemoted
      as (n' & canonical_element' & -> & -> & Hdemoted).
    rewrite simple_of_relabel_name, defined_earlier_relabelled.
    apply Hearliest, Hdemoted.
  - intros canonical_element n name_mode Hlookup.
    rewrite <- (proj2 (relabel_simple_inverse r canonical_element))
      in Hlookup.
    rewrite <- (proj2 (relabel_name_inverse r n)) in Hlookup |- *.
    rewrite get_aliases_of_canonical_element_relabelled in Hlookup.
    unfold relabel_aliases_of_canonical_element in Hlookup.
    rewrite
      (lookup_renamed name_eqb (relabel_name r) (name_eqb_relabelled r))
      in Hlookup.
    rewrite simple_of_relabel_name, compute_name_mode_unscoped_relabelled.
    apply
      (Hrecorded
         (relabel_simple (inverse_static_renaming r) canonical_element)).
    destruct
      (Keyed.lookup name_eqb (relabel_name (inverse_static_renaming r) n)
         (Aliases.get_aliases_of_canonical_element t
            (relabel_simple (inverse_static_renaming r) canonical_element)))
      as [name_mode' | ];
      [ | discriminate ].
    injection Hlookup as <-. reflexivity.
Qed.

Lemma relabel_binding_times_inverse_l {A : Type} (r : static_renaming)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t)) :
  relabel_binding_times (inverse_static_renaming r)
    (relabel_binding_times r binding_times_and_modes)
  = binding_times_and_modes.
Proof.
  unfold relabel_binding_times. rewrite map_bindings_compose.
  apply map_bindings_identity; [ | reflexivity ].
  intros n. apply relabel_name_inverse.
Qed.

Theorem relabel_well_formed : relabel_well_formed_statement.
Proof.
  intros A r binding_time_resolver binding_times_and_modes t.
  split; [ | apply well_formed_relabelled ].
  intros Hwell_formed.
  apply (well_formed_relabelled (inverse_static_renaming r)) in Hwell_formed.
  rewrite (proj1 (relabel_aliases_inverse r t)),
    relabel_binding_times_inverse_l in Hwell_formed.
  revert Hwell_formed. apply well_formed_resolver. intros n.
  unfold relabel_resolver.
  rewrite (proj2 (relabel_name_inverse (inverse_static_renaming r) n)).
  reflexivity.
Qed.

(* No name is in two of the sets of aliases, relabelled, exactly when
   no name is in two of the sets. *)
Lemma disjoint_alias_sets_relabelled (r : static_renaming)
    (sets : list (list name)) :
  Aliases.disjoint_alias_sets (map (map (relabel_name r)) sets)
  = Aliases.disjoint_alias_sets sets.
Proof.
  induction sets as [ | names sets IH]; simpl; [ reflexivity | ].
  rewrite IH. f_equal. apply forallb_renamed. intros names'.
  rewrite
    (inter_keys_renamed name_eqb (relabel_name r) (name_eqb_relabelled r)).
  apply is_empty_map.
Qed.

Theorem relabel_invariant : relabel_invariant_statement.
Proof.
  intros A r binding_time_resolver binding_times_and_modes
    [canonical_elements of_names of_consts].
  unfold Aliases.invariant, relabel_aliases. simpl.
  rewrite
    (compact_keys_renamed name_eqb (relabel_name r) (name_eqb_relabelled r)).
  change (Keyed.map_values (relabel_aliases_of_canonical_element r) of_consts)
    with
      (Keyed.map_bindings (fun c : const => c)
         (relabel_aliases_of_canonical_element r) of_consts).
  rewrite
    (compact_keys_renamed const_eqb (fun c : const => c)
       (fun c c' => eq_refl)).
  unfold Keyed.map_bindings. f_equal.
  - apply forallb_renamed. intros [canonical_element aliases]. simpl.
    rewrite all_relabelled, mem_relabelled. f_equal.
    apply forallb_renamed. intros n. apply name_defined_earlier_relabelled.
  - rewrite <- (disjoint_alias_sets_relabelled r
                  (map _ (Keyed.compact name_eqb of_names) ++ _)).
    f_equal. rewrite map_app, !map_map.
    f_equal; apply map_ext; intros [k aliases]; simpl; apply all_relabelled.
Qed.
