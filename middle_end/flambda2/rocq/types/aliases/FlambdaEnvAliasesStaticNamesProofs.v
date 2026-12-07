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

(* Proofs of the statements of FlambdaEnvAliasesStaticNamesSpec.v.
   Nothing here needs review.

   The action moves each name and each simple of the three maps on its
   own, so each statement is proved at one binding of a map and
   carried to the map by [map], [flat_map] and membership in a list.
   The proofs follow their companions for a renaming of variables in
   FlambdaEnvAliasesRenamingProofs.v. *)

From Stdlib Require Import List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs
  FlambdaNominalSpec FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeRenameSpec FlambdaTypeRelabelSpec
  FlambdaTypeStaticNamesSpec FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaEnvAliasesProofs FlambdaEnvAliasesRenamingSpec
  FlambdaEnvAliasesRenamingProofs FlambdaEnvAliasesRelabelSpec
  FlambdaEnvAliasesRelabelProofs FlambdaEnvAliasesStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* Lists                                                                    *)
(* ======================================================================== *)

(* Two functions whose maps of a list are equal agree at each element
   of the list. *)
Lemma map_equal_at {B C : Type} (f g : B -> C) (l : list B) (b : B) :
  map f l = map g l -> b ∈ l -> f b = g b.
Proof.
  induction l as [ | b' l IH]; simpl; intros Hmap Hin; [ contradiction | ].
  injection Hmap as Hhead Htail.
  destruct Hin as [<- | Hin]; [ exact Hhead | exact (IH Htail Hin) ].
Qed.

(* A map of the bindings whose functions agree at each binding of the
   list gives the same list. *)
Lemma map_bindings_agree {K B C : Type} (f f' : K -> K) (g g' : B -> C)
    (bindings : Keyed.finite_map K B) :
  (∀ binding : K * B,
    binding ∈ bindings ->
    f (fst binding) = f' (fst binding) ∧ g (snd binding) = g' (snd binding)) ->
  Keyed.map_bindings f g bindings = Keyed.map_bindings f' g' bindings.
Proof.
  intros Hagree. unfold Keyed.map_bindings. apply map_ext_in.
  intros binding Hin. destruct (Hagree binding Hin) as [Hf Hg].
  rewrite Hf, Hg. reflexivity.
Qed.

(* [flat_map] of a list mapped by a function that the list of each
   element does not see. *)
Lemma flat_map_map_unchanged {B C D : Type} (g : B -> C) (h : B -> list D)
    (h' : C -> list D) (l : list B) :
  (∀ b : B, h' (g b) = h b) -> flat_map h' (map g l) = flat_map h l.
Proof.
  intros Hsame. induction l as [ | b l IH]; simpl; [ reflexivity | ].
  rewrite Hsame, IH. reflexivity.
Qed.

(* ======================================================================== *)
(* Names, simples and the aliases of one canonical element                  *)
(* ======================================================================== *)

Lemma relabel_name_agree (r r' : static_renaming) (n : name) :
  (∀ s : symbol,
    s ∈ symbols_of_name n -> relabel_symbol r s = relabel_symbol r' s) ->
  relabel_name r n = relabel_name r' n.
Proof.
  destruct n as [x | s]; simpl; intros Hagree; [ reflexivity | ].
  rewrite Hagree; [ reflexivity | left; reflexivity ].
Qed.

Lemma relabel_simple_agree (r r' : static_renaming) (e : simple) :
  (∀ s : symbol,
    s ∈ symbols_of_simple e -> relabel_symbol r s = relabel_symbol r' s) ->
  relabel_simple r e = relabel_simple r' e.
Proof.
  destruct e as [x | s | c]; simpl; intros Hagree; try reflexivity.
  rewrite Hagree; [ reflexivity | left; reflexivity ].
Qed.

Lemma relabel_aliases_of_canonical_element_agree (r r' : static_renaming)
    (aliases : Aliases.Aliases_of_canonical_element.t) :
  (∀ s : symbol,
    s ∈ symbols_of_aliases_of_canonical_element aliases ->
    relabel_symbol r s = relabel_symbol r' s) ->
  relabel_aliases_of_canonical_element r aliases
  = relabel_aliases_of_canonical_element r' aliases.
Proof.
  intros Hagree. apply map_bindings_agree.
  intros binding Hin. split; [ | reflexivity ].
  apply relabel_name_agree. intros s Hs. apply Hagree.
  apply in_flat_map. exists binding. split; assumption.
Qed.

(* Two renamings that move a name alike move each of its symbols
   alike. *)
Lemma relabel_name_alike (r r' : static_renaming) (n : name) :
  relabel_name r n = relabel_name r' n ->
  ∀ s : symbol,
    s ∈ symbols_of_name n -> relabel_symbol r s = relabel_symbol r' s.
Proof.
  destruct n as [x | sym]; simpl; intros Hsame s Hs; [ contradiction | ].
  destruct Hs as [<- | []]. injection Hsame as Hsame. exact Hsame.
Qed.

Lemma relabel_simple_alike (r r' : static_renaming) (e : simple) :
  relabel_simple r e = relabel_simple r' e ->
  ∀ s : symbol,
    s ∈ symbols_of_simple e -> relabel_symbol r s = relabel_symbol r' s.
Proof.
  destruct e as [x | sym | c]; simpl; intros Hsame s Hs; try contradiction.
  destruct Hs as [<- | []]. injection Hsame as Hsame. exact Hsame.
Qed.

Lemma relabel_aliases_of_canonical_element_alike (r r' : static_renaming)
    (aliases : Aliases.Aliases_of_canonical_element.t) :
  relabel_aliases_of_canonical_element r aliases
  = relabel_aliases_of_canonical_element r' aliases ->
  ∀ s : symbol,
    s ∈ symbols_of_aliases_of_canonical_element aliases ->
    relabel_symbol r s = relabel_symbol r' s.
Proof.
  unfold relabel_aliases_of_canonical_element, Keyed.map_bindings.
  intros Hsame s Hs. apply in_flat_map in Hs as [binding [Hbinding Hs]].
  pose proof (map_equal_at _ _ _ _ Hsame Hbinding) as Hat.
  apply (f_equal fst) in Hat.
  exact (relabel_name_alike r r' (fst binding) Hat s Hs).
Qed.

Lemma symbols_of_name_relabelled (r : static_renaming) (n : name) :
  symbols_of_name (relabel_name r n)
  = map (relabel_symbol r) (symbols_of_name n).
Proof. destruct n; reflexivity. Qed.

Lemma symbols_of_simple_relabelled (r : static_renaming) (e : simple) :
  symbols_of_simple (relabel_simple r e)
  = map (relabel_symbol r) (symbols_of_simple e).
Proof. destruct e; reflexivity. Qed.

Lemma symbols_of_aliases_of_canonical_element_relabelled
    (r : static_renaming)
    (aliases : Aliases.Aliases_of_canonical_element.t) :
  symbols_of_aliases_of_canonical_element
    (relabel_aliases_of_canonical_element r aliases)
  = map (relabel_symbol r) (symbols_of_aliases_of_canonical_element aliases).
Proof.
  apply flat_map_renamed. intros [n name_mode].
  apply symbols_of_name_relabelled.
Qed.

Lemma symbols_of_name_renamed (rho : renaming) (n : name) :
  symbols_of_name (rename_name rho n) = symbols_of_name n.
Proof. destruct n; reflexivity. Qed.

Lemma symbols_of_simple_renamed (rho : renaming) (e : simple) :
  symbols_of_simple (rename_simple rho e) = symbols_of_simple e.
Proof. destruct e; reflexivity. Qed.

Lemma symbols_of_aliases_of_canonical_element_renamed (rho : renaming)
    (aliases : Aliases.Aliases_of_canonical_element.t) :
  symbols_of_aliases_of_canonical_element
    (rename_aliases_of_canonical_element rho aliases)
  = symbols_of_aliases_of_canonical_element aliases.
Proof.
  apply flat_map_map_unchanged. intros [n name_mode].
  apply symbols_of_name_renamed.
Qed.

(* A symbol among a set of aliases is among its symbols. *)
Lemma in_symbols_of_aliases_of_canonical_element (s : symbol)
    (aliases : Aliases.Aliases_of_canonical_element.t) :
  Aliases.Aliases_of_canonical_element.mem aliases (Name_symbol s) = true ->
  s ∈ symbols_of_aliases_of_canonical_element aliases.
Proof.
  intros Hmem. apply mem_lookup in Hmem as [name_mode Hlookup].
  apply (keyed_lookup_in name_eqb name_eqb_eq) in Hlookup.
  apply in_flat_map. exists (Name_symbol s, name_mode).
  split; [ exact Hlookup | left; reflexivity ].
Qed.

(* ======================================================================== *)
(* The symbols of the structure are a support                               *)
(* ======================================================================== *)

Theorem relabel_aliases_extensional : relabel_aliases_extensional_statement.
Proof.
  intros r r' [canonical_elements of_names of_consts] Hagree.
  unfold symbols_of_aliases in Hagree. simpl in Hagree.
  unfold relabel_aliases. simpl. f_equal.
  - apply map_bindings_agree. intros binding Hbinding.
    split;
      [ apply relabel_name_agree | apply relabel_simple_agree ];
      intros s Hs; apply Hagree, in_or_app; left; apply in_flat_map;
      exists binding; (split; [ exact Hbinding | ]); apply in_or_app;
      [ left | right ]; exact Hs.
  - apply map_bindings_agree. intros binding Hbinding.
    split;
      [ apply relabel_name_agree
      | apply relabel_aliases_of_canonical_element_agree ];
      intros s Hs; apply Hagree, in_or_app; right; apply in_or_app; left;
      apply in_flat_map; exists binding; (split; [ exact Hbinding | ]);
      apply in_or_app; [ left | right ]; exact Hs.
  - apply (map_bindings_agree (fun c : const => c) (fun c : const => c)).
    intros binding Hbinding. split; [ reflexivity | ].
    apply relabel_aliases_of_canonical_element_agree.
    intros s Hs. apply Hagree, in_or_app. right. apply in_or_app. right.
    apply in_flat_map. exists binding. split; assumption.
Qed.

Theorem relabel_aliases_fixes : relabel_aliases_fixes_statement.
Proof.
  intros r t Hfixed.
  transitivity (relabel_aliases identity_static_renaming t);
    [ | apply relabel_aliases_identity ].
  apply relabel_aliases_extensional. exact Hfixed.
Qed.

Theorem relabel_aliases_alike : relabel_aliases_alike_statement.
Proof.
  intros r r' [canonical_elements of_names of_consts] Hsame s Hs.
  unfold relabel_aliases in Hsame. simpl in Hsame.
  injection Hsame as Hcanonical Hnames Hconsts.
  unfold Keyed.map_bindings in Hcanonical, Hnames.
  unfold Keyed.map_values in Hconsts.
  unfold symbols_of_aliases in Hs. simpl in Hs.
  apply in_app_or in Hs as [Hs | Hs];
    [ | apply in_app_or in Hs as [Hs | Hs] ];
    apply in_flat_map in Hs as [binding [Hbinding Hs]].
  - pose proof (map_equal_at _ _ _ _ Hcanonical Hbinding) as Hat.
    apply in_app_or in Hs as [Hs | Hs].
    + apply (f_equal fst) in Hat.
      exact (relabel_name_alike r r' (fst binding) Hat s Hs).
    + apply (f_equal snd) in Hat.
      exact (relabel_simple_alike r r' (snd binding) Hat s Hs).
  - pose proof (map_equal_at _ _ _ _ Hnames Hbinding) as Hat.
    apply in_app_or in Hs as [Hs | Hs].
    + apply (f_equal fst) in Hat.
      exact (relabel_name_alike r r' (fst binding) Hat s Hs).
    + apply (f_equal snd) in Hat.
      exact
        (relabel_aliases_of_canonical_element_alike r r' (snd binding) Hat
           s Hs).
  - pose proof (map_equal_at _ _ _ _ Hconsts Hbinding) as Hat.
    apply (f_equal snd) in Hat.
    exact
      (relabel_aliases_of_canonical_element_alike r r' (snd binding) Hat s
         Hs).
Qed.

(* ======================================================================== *)
(* What the two actions do to the list                                      *)
(* ======================================================================== *)

Theorem symbols_of_relabel_aliases : symbols_of_relabel_aliases_statement.
Proof.
  intros r [canonical_elements of_names of_consts].
  unfold symbols_of_aliases, relabel_aliases. simpl.
  rewrite !map_app. f_equal; [ | f_equal ].
  - apply flat_map_renamed. intros [n canonical_element]. simpl.
    rewrite map_app, symbols_of_name_relabelled,
      symbols_of_simple_relabelled.
    reflexivity.
  - apply flat_map_renamed. intros [n aliases]. simpl.
    rewrite map_app, symbols_of_name_relabelled,
      symbols_of_aliases_of_canonical_element_relabelled.
    reflexivity.
  - apply flat_map_renamed. intros [c aliases].
    apply symbols_of_aliases_of_canonical_element_relabelled.
Qed.

Theorem symbols_of_rename_aliases : symbols_of_rename_aliases_statement.
Proof.
  intros rho [canonical_elements of_names of_consts].
  unfold symbols_of_aliases, rename_aliases. simpl.
  f_equal; [ | f_equal ].
  - apply flat_map_map_unchanged. intros [n canonical_element]. simpl.
    rewrite symbols_of_name_renamed, symbols_of_simple_renamed.
    reflexivity.
  - apply flat_map_map_unchanged. intros [n aliases]. simpl.
    rewrite symbols_of_name_renamed,
      symbols_of_aliases_of_canonical_element_renamed.
    reflexivity.
  - apply flat_map_map_unchanged. intros [c aliases].
    apply symbols_of_aliases_of_canonical_element_renamed.
Qed.

(* ======================================================================== *)
(* The symbols that the structure mentions                                  *)
(* ======================================================================== *)

Theorem mentioned_symbol : mentioned_symbol_statement.
Proof.
  intros t s Hmentioned. unfold symbols_of_aliases.
  destruct Hmentioned
    as [[canonical_element Hdemoted] | [[n' Hdemoted] | [[canonical_element
         Hlisted] | [n' Hlisted]]]].
  - apply in_or_app. left. apply in_flat_map.
    exists (Name_symbol s, canonical_element).
    split; [ apply (keyed_lookup_in name_eqb name_eqb_eq), Hdemoted | ].
    left. reflexivity.
  - apply in_or_app. left. apply in_flat_map.
    exists (n', Symbol s).
    split; [ apply (keyed_lookup_in name_eqb name_eqb_eq), Hdemoted | ].
    apply in_or_app. right. left. reflexivity.
  - unfold listed_alias in Hlisted.
    destruct canonical_element as [y | sym | c].
    + change (Var y) with (simple_of_name (Name_var y)) in Hlisted.
      rewrite get_aliases_of_name in Hlisted.
      destruct
        (Keyed.lookup name_eqb (Name_var y)
           (Aliases.aliases_of_canonical_names t))
        as [aliases | ] eqn:Hlookup;
        [ | discriminate ].
      apply in_or_app. right. apply in_or_app. left. apply in_flat_map.
      exists (Name_var y, aliases).
      split; [ apply (keyed_lookup_in name_eqb name_eqb_eq), Hlookup | ].
      apply in_or_app. right.
      apply in_symbols_of_aliases_of_canonical_element, Hlisted.
    + change (Symbol sym) with (simple_of_name (Name_symbol sym)) in Hlisted.
      rewrite get_aliases_of_name in Hlisted.
      destruct
        (Keyed.lookup name_eqb (Name_symbol sym)
           (Aliases.aliases_of_canonical_names t))
        as [aliases | ] eqn:Hlookup;
        [ | discriminate ].
      apply in_or_app. right. apply in_or_app. left. apply in_flat_map.
      exists (Name_symbol sym, aliases).
      split; [ apply (keyed_lookup_in name_eqb name_eqb_eq), Hlookup | ].
      apply in_or_app. right.
      apply in_symbols_of_aliases_of_canonical_element, Hlisted.
    + rewrite get_aliases_of_const in Hlisted.
      destruct (Keyed.lookup const_eqb c (Aliases.aliases_of_consts t))
        as [aliases | ] eqn:Hlookup;
        [ | discriminate ].
      apply in_or_app. right. apply in_or_app. right. apply in_flat_map.
      exists (c, aliases).
      split; [ apply (keyed_lookup_in const_eqb const_eqb_eq), Hlookup | ].
      apply in_symbols_of_aliases_of_canonical_element, Hlisted.
  - unfold listed_alias in Hlisted.
    rewrite get_aliases_of_name in Hlisted.
    destruct
      (Keyed.lookup name_eqb (Name_symbol s)
         (Aliases.aliases_of_canonical_names t))
      as [aliases | ] eqn:Hlookup;
      [ | discriminate ].
    apply in_or_app. right. apply in_or_app. left. apply in_flat_map.
    exists (Name_symbol s, aliases).
    split; [ apply (keyed_lookup_in name_eqb name_eqb_eq), Hlookup | ].
    apply in_or_app. left. left. reflexivity.
Qed.
