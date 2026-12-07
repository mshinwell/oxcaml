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


(* Proofs of the statements of FlambdaEnvAliasesRelabelAddSpec.v. Nothing
   here needs review.

   Each proof has the shape of its companion in
   FlambdaEnvAliasesRenamingProofs.v, at [relabel_name] and
   [relabel_simple] in place of the renaming of variables. The lemmas
   there on lists and maps whose keys are moved by a function that the
   equality test of keys does not see are used as they are. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaNominalProofs
  FlambdaStaticNamesSpec FlambdaStaticNamesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeRenameSpec FlambdaTypeRelabelSpec
  FlambdaTypeRelabelMeaningProofs FlambdaTypeRelabelProofs FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaEnvAliasesRenamingSpec FlambdaEnvAliasesRenamingProofs
  FlambdaEnvAliasesRelabelSpec FlambdaEnvAliasesRelabelProofs
  FlambdaEnvAliasesRelabelAddSpec.
Import ListNotations.

(* ======================================================================== *)
(* The test of equality and the order                                       *)
(* ======================================================================== *)

Theorem relabel_simple_equal : relabel_simple_equal_statement.
Proof.
  intros r s s'. destruct s, s'; simpl; try reflexivity.
  apply relabel_symbol_eqb.
Qed.

Theorem relabel_defined_earlier : relabel_defined_earlier_statement.
Proof.
  intros A r binding_time_resolver binding_times_and_modes e e'.
  apply defined_earlier_relabelled.
Qed.

Lemma compute_name_mode_relabelled {A : Type} (r : static_renaming)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (e : simple) (min_binding_time : Binding_time.t) :
  Aliases.compute_name_mode (relabel_binding_times r binding_times_and_modes)
    (relabel_simple r e) min_binding_time
  = Aliases.compute_name_mode binding_times_and_modes e min_binding_time.
Proof.
  unfold Aliases.compute_name_mode.
  rewrite binding_time_and_name_mode_relabelled. reflexivity.
Qed.

(* ======================================================================== *)
(* The aliases of one canonical element                                     *)
(* ======================================================================== *)

Lemma at_mode_relabelled (r : static_renaming)
    (aliases : Aliases.Aliases_of_canonical_element.t) (order : Name_mode.t) :
  Aliases.Aliases_of_canonical_element.at_mode
    (relabel_aliases_of_canonical_element r aliases) order
  = map (relabel_name r)
      (Aliases.Aliases_of_canonical_element.at_mode aliases order).
Proof.
  unfold Aliases.Aliases_of_canonical_element.at_mode,
    relabel_aliases_of_canonical_element.
  rewrite
    (filter_bindings_renamed name_eqb (relabel_name r)
       (name_eqb_relabelled r) (fun name_mode : Name_mode.t => name_mode)
       (fun _ name_mode => Name_mode.equal name_mode order)
       (fun _ name_mode => Name_mode.equal name_mode order)).
  - apply keys_renamed.
  - reflexivity.
Qed.

(* The candidates of the aliases relabelled, with a filter that
   commutes with the action, are the candidates relabelled. *)
Lemma find_earliest_candidates_relabelled (r : static_renaming)
    (aliases : Aliases.Aliases_of_canonical_element.t)
    (filter_by_scope filter_by_scope' : Name_mode.t -> list name -> list name)
    (min_name_mode : Name_mode.t) :
  (∀ (order : Name_mode.t) (names : list name),
    filter_by_scope' order (map (relabel_name r) names)
    = map (relabel_name r) (filter_by_scope order names)) ->
  Aliases.Aliases_of_canonical_element.find_earliest_candidates
    (relabel_aliases_of_canonical_element r aliases) filter_by_scope'
    min_name_mode
  = option_map (map (relabel_name r))
      (Aliases.Aliases_of_canonical_element.find_earliest_candidates aliases
         filter_by_scope min_name_mode).
Proof.
  intros Hscope.
  unfold Aliases.Aliases_of_canonical_element.find_earliest_candidates.
  cbn [List.fold_left]. rewrite !at_mode_relabelled, !Hscope, !is_empty_map.
  destruct min_name_mode; cbn;
    repeat
      match goal with
      | |- context [Keyed.is_empty ?names] =>
        destruct names; cbn [Keyed.is_empty map option_map]
      end;
    reflexivity.
Qed.

(* ======================================================================== *)
(* The canonical element at a name mode                                     *)
(* ======================================================================== *)

Lemma find_earliest_alias_relabelled {A : Type} (r : static_renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element : simple)
    (min_binding_time : Binding_time.t) (min_name_mode : Name_mode.t) :
  Aliases.find_earliest_alias (relabel_resolver r binding_time_resolver)
    (relabel_binding_times r binding_times_and_modes) (relabel_aliases r t)
    (relabel_simple r canonical_element) min_binding_time min_name_mode
  = option_map (relabel_simple r)
      (Aliases.find_earliest_alias binding_time_resolver
         binding_times_and_modes t canonical_element min_binding_time
         min_name_mode).
Proof.
  unfold Aliases.find_earliest_alias. cbv zeta.
  rewrite get_aliases_of_canonical_element_relabelled.
  rewrite
    (find_earliest_candidates_relabelled r _
       (fun name_mode names =>
          if Name_mode.equal name_mode Name_mode.in_types
          then names
          else
            filter
              (fun name =>
                 Name_mode.equal name_mode
                   (Aliases.compute_name_mode binding_times_and_modes
                      (simple_of_name name) min_binding_time))
              names)).
  2: {
    intros order names.
    destruct (Name_mode.equal order Name_mode.in_types); [ reflexivity | ].
    apply filter_renamed. intros n.
    rewrite simple_of_relabel_name, compute_name_mode_relabelled.
    reflexivity. }
  match goal with
  | |- context [option_map (map (relabel_name r)) ?candidates] =>
    destruct candidates as [[ | first names] | ]
  end; try reflexivity.
  cbn [option_map].
  change (map (relabel_name r) (first :: names))
    with (relabel_name r first :: map (relabel_name r) names).
  cbv iota.
  change (relabel_name r first :: map (relabel_name r) names)
    with (map (relabel_name r) (first :: names)).
  rewrite
    (fold_earliest_renamed (relabel_name r)
       (Aliases.name_defined_earlier binding_time_resolver
          binding_times_and_modes)).
  - rewrite simple_of_relabel_name. reflexivity.
  - intros n n'. apply name_defined_earlier_relabelled.
Qed.

Theorem relabel_canonical_at_mode : relabel_canonical_at_mode_statement.
Proof.
  intros A r binding_time_resolver binding_times_and_modes t element
    elt_name_mode min_name_mode min_binding_time.
  unfold Aliases.get_canonical_element_exn. cbv zeta.
  rewrite canonical_relabelled.
  destruct (Aliases.canonical t element) as [ | canonical_element];
    cbn [relabel_is_canonical_or_alias].
  - destruct
      (match Name_mode.compare_partial_order elt_name_mode min_name_mode with
       | Some c => (0 <=? c)%Z
       | None => false
       end);
      [ reflexivity | apply find_earliest_alias_relabelled ].
  - rewrite compute_name_mode_relabelled.
    assert
      (Hsame
        : ∀ (b : bool) (found found' : option simple),
            found' = option_map (relabel_simple r) found ->
            (if b then Some (relabel_simple r canonical_element) else found')
            = option_map (relabel_simple r)
                (if b then Some canonical_element else found)).
    { intros [ | ] found found' ->; reflexivity. }
    destruct
      (match Name_mode.compare_partial_order elt_name_mode min_name_mode with
       | Some c => (0 <=? c)%Z
       | None => false
       end);
      apply Hsame, find_earliest_alias_relabelled.
Qed.

(* ======================================================================== *)
(* An alias added                                                           *)
(* ======================================================================== *)

Lemma union_relabelled (r : static_renaming)
    (aliases aliases' : Aliases.Aliases_of_canonical_element.t) :
  Aliases.Aliases_of_canonical_element.union
    (relabel_aliases_of_canonical_element r aliases)
    (relabel_aliases_of_canonical_element r aliases')
  = relabel_aliases_of_canonical_element r
      (Aliases.Aliases_of_canonical_element.union aliases aliases').
Proof. symmetry. apply map_app. Qed.

(* A name relabelled added to the aliases relabelled: the aliases with
   the name added, relabelled, or none where the name is there. *)
Lemma aliases_of_canonical_element_add_relabelled (r : static_renaming)
    (aliases : Aliases.Aliases_of_canonical_element.t) (n : name)
    (name_mode : Name_mode.t) :
  Aliases.Aliases_of_canonical_element.add
    (relabel_aliases_of_canonical_element r aliases) (relabel_name r n)
    name_mode
  = option_map (relabel_aliases_of_canonical_element r)
      (Aliases.Aliases_of_canonical_element.add aliases n name_mode).
Proof.
  unfold Aliases.Aliases_of_canonical_element.add. rewrite mem_relabelled.
  destruct (Aliases.Aliases_of_canonical_element.mem aliases n); reflexivity.
Qed.

Lemma add_alias_between_canonical_elements_relabelled {A : Type}
    (r : static_renaming)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element to_be_demoted : simple) :
  Aliases.add_alias_between_canonical_elements
    (relabel_binding_times r binding_times_and_modes) (relabel_aliases r t)
    (relabel_simple r canonical_element) (relabel_simple r to_be_demoted)
  = match
      Aliases.add_alias_between_canonical_elements binding_times_and_modes t
        canonical_element to_be_demoted
    with
    | None => None
    | Some Or_bottom.Bottom => Some Or_bottom.Bottom
    | Some (Or_bottom.Ok t') => Some (Or_bottom.Ok (relabel_aliases r t'))
    end.
Proof.
  unfold Aliases.add_alias_between_canonical_elements.
  rewrite relabel_simple_equal.
  destruct (simple_equal canonical_element to_be_demoted); [ reflexivity | ].
  rewrite name_of_relabel_simple.
  destruct (name_of_simple to_be_demoted) as [name_to_be_demoted | ];
    [ | reflexivity ].
  cbn [option_map]. cbv zeta.
  rewrite !get_aliases_of_canonical_element_relabelled, union_relabelled,
    aliases_of_canonical_element_add_relabelled,
    compute_name_mode_unscoped_relabelled.
  destruct
    (Aliases.Aliases_of_canonical_element.add
       (Aliases.Aliases_of_canonical_element.union
          (Aliases.get_aliases_of_canonical_element t to_be_demoted)
          (Aliases.get_aliases_of_canonical_element t canonical_element))
       name_to_be_demoted
       (Aliases.compute_name_mode_unscoped binding_times_and_modes
          to_be_demoted))
    as [aliases | ];
    [ | reflexivity ].
  cbn [option_map].
  assert
    (Hcanonical_elements
      : (relabel_name r name_to_be_demoted,
         relabel_simple r canonical_element)
        :: map (fun alias => (alias, relabel_simple r canonical_element))
             (Aliases.Aliases_of_canonical_element.all
                (relabel_aliases_of_canonical_element r
                   (Aliases.get_aliases_of_canonical_element t
                      to_be_demoted)))
           ++ Aliases.canonical_elements (relabel_aliases r t)
        = Keyed.map_bindings (relabel_name r) (relabel_simple r)
            ((name_to_be_demoted, canonical_element)
             :: map (fun alias => (alias, canonical_element))
                  (Aliases.Aliases_of_canonical_element.all
                     (Aliases.get_aliases_of_canonical_element t
                        to_be_demoted))
                ++ Aliases.canonical_elements t)).
  { rewrite all_relabelled. unfold Keyed.map_bindings. simpl.
    rewrite map_app, !map_map. reflexivity. }
  assert
    (Hunbound
      : Keyed.unbind name_eqb (relabel_name r name_to_be_demoted)
          (Aliases.aliases_of_canonical_names (relabel_aliases r t))
        = Keyed.map_bindings (relabel_name r)
            (relabel_aliases_of_canonical_element r)
            (Keyed.unbind name_eqb name_to_be_demoted
               (Aliases.aliases_of_canonical_names t))).
  { apply
      (unbind_renamed name_eqb (relabel_name r) (name_eqb_relabelled r)). }
  rewrite Hcanonical_elements, Hunbound.
  destruct canonical_element as [x | s | c]; reflexivity.
Qed.

Theorem relabel_add : relabel_add_statement.
Proof.
  intros A r binding_time_resolver binding_times_and_modes t canonical_element1
    canonical_element2.
  unfold Aliases.add, Aliases.add0, Aliases.add_alias,
    Aliases.choose_canonical_element_to_be_demoted.
  rewrite defined_earlier_relabelled.
  destruct
    (Aliases.defined_earlier binding_time_resolver binding_times_and_modes
       canonical_element1 canonical_element2);
    cbv zeta; cbv iota; cbv beta;
    rewrite add_alias_between_canonical_elements_relabelled;
    match goal with
    | |- context [Aliases.add_alias_between_canonical_elements ?b ?t ?e ?e'] =>
      destruct (Aliases.add_alias_between_canonical_elements b t e e')
        as [[t' | ] | ]
    end;
    try reflexivity; simpl; rewrite name_of_relabel_simple;
    match goal with
    | |- context [name_of_simple ?e] => destruct (name_of_simple e)
    end;
    reflexivity.
Qed.
