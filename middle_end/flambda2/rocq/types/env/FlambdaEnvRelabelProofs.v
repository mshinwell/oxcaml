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


(* Proofs of the statements of FlambdaEnvRelabelSpec.v. Nothing here
   needs review.

   Each proof has the shape of its companion in FlambdaEnvRenameProofs.v.
   The laws of the action are had field by field, from those of the
   action on types (FlambdaTypeRelabelProofs.v) and on the aliases
   (FlambdaEnvAliasesRelabelProofs.v). A lookup in a map whose keys are
   names relabelled is the lookup of the name relabelled back. Each
   condition that holds one way for every renaming gives the other way
   at the inverse renaming, which cancels the action. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaSemanticsSpec
  FlambdaNominalSpec
  FlambdaStaticNamesSpec FlambdaStaticNamesProofs
  FlambdaStaticNamesPrimitiveSpec FlambdaStaticNamesPrimitiveProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeMeaningSpec FlambdaBindingTime
  FlambdaCodeAgeRelation FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaEnvAliasesProofs FlambdaEnvAliasesRenamingSpec
  FlambdaEnvAliasesRenamingProofs FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvKindedSpec FlambdaTypeRenameSpec FlambdaTypeRenameProofs
  FlambdaEnvRenameSpec FlambdaEnvRenameProofs FlambdaTypeRelabelSpec
  FlambdaTypeRelabelMeaningProofs FlambdaTypeRelabelProofs
  FlambdaEnvAliasesRelabelSpec FlambdaEnvAliasesRelabelProofs
  FlambdaEnvRelabelSpec.
Import ListNotations.

(* ======================================================================== *)
(* Names, symbols, and maps whose keys are names                            *)
(* ======================================================================== *)

Lemma relabel_name_identity (n : name) :
  relabel_name identity_static_renaming n = n.
Proof. destruct n; reflexivity. Qed.

Lemma relabel_symbol_inverse (r : static_renaming) (s : symbol) :
  relabel_symbol (inverse_static_renaming r) (relabel_symbol r s) = s
  ∧ relabel_symbol r (relabel_symbol (inverse_static_renaming r) s) = s.
Proof.
  destruct (relabel_names_inverse r s) as [Hafter [Hbefore _]].
  split; assumption.
Qed.

Lemma relabel_simple_injective (r : static_renaming) (s s' : simple) :
  relabel_simple r s = relabel_simple r s' -> s = s'.
Proof.
  intros Hsame. rewrite <- (proj1 (relabel_simple_inverse r s)), Hsame.
  apply relabel_simple_inverse.
Qed.

(* A lookup at a name relabelled, in a map whose keys are relabelled,
   is the lookup at the name, mapped. *)
Lemma lookup_named_relabelled {B C : Type} (r : static_renaming)
    (g : B -> C) (n : name) (bindings : Keyed.finite_map name B) :
  Keyed.lookup name_eqb (relabel_name r n)
    (Keyed.map_bindings (relabel_name r) g bindings)
  = option_map g (Keyed.lookup name_eqb n bindings).
Proof.
  exact (lookup_renamed name_eqb (relabel_name r) (name_eqb_relabelled r) g n
           bindings).
Qed.

Lemma is_bound_named_relabelled {B C : Type} (r : static_renaming)
    (g : B -> C) (n : name) (bindings : Keyed.finite_map name B) :
  Keyed.is_bound name_eqb (relabel_name r n)
    (Keyed.map_bindings (relabel_name r) g bindings)
  = Keyed.is_bound name_eqb n bindings.
Proof.
  exact (is_bound_renamed name_eqb (relabel_name r) (name_eqb_relabelled r) g
           n bindings).
Qed.

(* A symbol relabelled is among the symbols of a list relabelled
   exactly when the symbol is among those of the list. *)
Lemma among_relabelled (r : static_renaming) (s : symbol)
    (syms : list symbol) :
  among (relabel_symbol r s) (map (relabel_symbol r) syms) = among s syms.
Proof.
  unfold among. induction syms as [ | s' syms IH]; simpl; [ reflexivity | ].
  rewrite relabel_symbol_eqb, IH. reflexivity.
Qed.

(* Two environments are equal where their fields are. *)
Lemma typing_env_ext (tenv tenv' : Typing_env.t) :
  Typing_env.defined_symbols tenv = Typing_env.defined_symbols tenv' ->
  Typing_env.code_age_relation tenv = Typing_env.code_age_relation tenv' ->
  Typing_env.prev_levels tenv = Typing_env.prev_levels tenv' ->
  Typing_env.current_level tenv = Typing_env.current_level tenv' ->
  Typing_env.just_after_level tenv = Typing_env.just_after_level tenv' ->
  Typing_env.next_binding_time tenv = Typing_env.next_binding_time tenv' ->
  Typing_env.min_binding_time tenv = Typing_env.min_binding_time tenv' ->
  Typing_env.is_bottom tenv = Typing_env.is_bottom tenv' ->
  tenv = tenv'.
Proof.
  destruct tenv, tenv'; cbn. intros -> -> -> -> -> -> -> ->. reflexivity.
Qed.

Ltac fields :=
  cbn [Typing_env.defined_symbols Typing_env.code_age_relation
       Typing_env.prev_levels Typing_env.current_level
       Typing_env.just_after_level Typing_env.next_binding_time
       Typing_env.min_binding_time Typing_env.is_bottom].

Ltac level_fields :=
  cbn [Typing_env_level.defined_vars Typing_env_level.binding_times
       Typing_env_level.equations].

(* ======================================================================== *)
(* A renaming that fixes every symbol and every code id                     *)
(* ======================================================================== *)

Section Fixed_env.

Variable r : static_renaming.
Hypothesis Hsymbol : ∀ s : symbol, relabel_symbol r s = s.
Hypothesis Hcode_id : ∀ id : code_id, relabel_code_id r id = id.

Lemma relabel_type_fixed (t : flambda_type) : relabel_type r t = t.
Proof. exact (proj1 (relabel_type_fixed_all r Hsymbol Hcode_id) t). Qed.

Lemma relabel_level_fixed (level : Typing_env_level.t) :
  relabel_level r level = level.
Proof.
  destruct level as [defined_vars binding_times equations].
  unfold relabel_level. level_fields. f_equal.
  apply map_bindings_same. intros n ty _.
  split; [ apply relabel_name_fixed, Hsymbol | apply relabel_type_fixed ].
Qed.

Lemma relabel_one_level_fixed (one_level : Typing_env.One_level.t) :
  relabel_one_level r one_level = one_level.
Proof.
  destruct one_level as [scope level]. unfold relabel_one_level.
  cbn [Typing_env.One_level.scope Typing_env.One_level.level].
  rewrite relabel_level_fixed. reflexivity.
Qed.

Lemma relabel_cached_level_fixed (cached : Cached_level.t) :
  relabel_cached_level r cached = cached.
Proof.
  destruct cached as [names_to_types aliases]. unfold relabel_cached_level.
  cbn [Cached_level.names_to_types Cached_level.aliases].
  rewrite (relabel_aliases_symbols_fixed r aliases Hsymbol).
  f_equal. apply map_bindings_same. intros n [ty binding_time] _.
  split; [ apply relabel_name_fixed, Hsymbol | ].
  unfold relabel_binding. cbn [fst snd]. rewrite relabel_type_fixed.
  reflexivity.
Qed.

Lemma relabel_code_age_relation_fixed (relation : Code_age_relation.t) :
  relabel_code_age_relation r relation = relation.
Proof.
  unfold relabel_code_age_relation.
  rewrite (map_ext _ (fun pair => pair)); [ apply map_id | ].
  intros [id id']. cbn [fst snd]. rewrite !Hcode_id. reflexivity.
Qed.

Lemma relabel_typing_env_fixed (tenv : Typing_env.t) :
  relabel_typing_env r tenv = tenv.
Proof.
  apply typing_env_ext; unfold relabel_typing_env; fields.
  - rewrite (map_ext _ (fun s => s) Hsymbol). apply map_id.
  - apply relabel_code_age_relation_fixed.
  - rewrite (map_ext _ (fun l => l) relabel_one_level_fixed). apply map_id.
  - apply relabel_one_level_fixed.
  - apply relabel_cached_level_fixed.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

End Fixed_env.

(* ======================================================================== *)
(* The composition                                                          *)
(* ======================================================================== *)

Section Compose_env.

Variables second first : static_renaming.

Lemma relabel_level_twice (level : Typing_env_level.t) :
  relabel_level (compose_static_renaming second first) level
  = relabel_level second (relabel_level first level).
Proof.
  unfold relabel_level. level_fields. f_equal.
  rewrite map_bindings_twice. apply map_bindings_alike. intros n ty _.
  split; [ apply relabel_name_compose | apply (proj1 relabel_type_compose) ].
Qed.

Lemma relabel_binding_twice
    (binding : flambda_type * Binding_time.With_name_mode.t) :
  relabel_binding (compose_static_renaming second first) binding
  = relabel_binding second (relabel_binding first binding).
Proof.
  unfold relabel_binding. cbn [fst snd].
  rewrite (proj1 relabel_type_compose). reflexivity.
Qed.

Lemma relabel_cached_level_twice (cached : Cached_level.t) :
  relabel_cached_level (compose_static_renaming second first) cached
  = relabel_cached_level second (relabel_cached_level first cached).
Proof.
  unfold relabel_cached_level.
  cbn [Cached_level.names_to_types Cached_level.aliases].
  rewrite relabel_aliases_compose, map_bindings_twice. f_equal.
  apply map_bindings_alike. intros n binding _.
  split; [ apply relabel_name_compose | apply relabel_binding_twice ].
Qed.

Lemma relabel_one_level_twice (one_level : Typing_env.One_level.t) :
  relabel_one_level (compose_static_renaming second first) one_level
  = relabel_one_level second (relabel_one_level first one_level).
Proof.
  unfold relabel_one_level.
  cbn [Typing_env.One_level.scope Typing_env.One_level.level].
  rewrite relabel_level_twice. reflexivity.
Qed.

Lemma relabel_code_age_relation_twice (relation : Code_age_relation.t) :
  relabel_code_age_relation (compose_static_renaming second first) relation
  = relabel_code_age_relation second
      (relabel_code_age_relation first relation).
Proof.
  unfold relabel_code_age_relation. rewrite map_map. apply map_ext.
  intros [id id']. cbn [fst snd]. rewrite !relabel_code_id_compose.
  reflexivity.
Qed.

Lemma relabel_typing_env_twice (tenv : Typing_env.t) :
  relabel_typing_env (compose_static_renaming second first) tenv
  = relabel_typing_env second (relabel_typing_env first tenv).
Proof.
  apply typing_env_ext; unfold relabel_typing_env; fields.
  - rewrite map_map. apply map_ext. intros s. apply relabel_symbol_compose.
  - apply relabel_code_age_relation_twice.
  - rewrite map_map. apply map_ext. apply relabel_one_level_twice.
  - apply relabel_one_level_twice.
  - apply relabel_cached_level_twice.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

End Compose_env.

(* ======================================================================== *)
(* The laws of an action                                                    *)
(* ======================================================================== *)

Theorem relabel_typing_env_identity : relabel_typing_env_identity_statement.
Proof.
  intros tenv. apply relabel_typing_env_fixed; intros name; reflexivity.
Qed.

Theorem relabel_typing_env_compose : relabel_typing_env_compose_statement.
Proof. exact relabel_typing_env_twice. Qed.

Theorem relabel_typing_env_inverse : relabel_typing_env_inverse_statement.
Proof.
  intros r tenv. rewrite <- !relabel_typing_env_twice.
  destruct (inverse_after_fixes r) as [Hsymbol Hcode_id].
  destruct (after_inverse_fixes r) as [Hsymbol' Hcode_id'].
  split; apply relabel_typing_env_fixed; assumption.
Qed.

(* ======================================================================== *)
(* The action commutes with the renaming of variables                       *)
(* ======================================================================== *)

Lemma relabel_rename_level (r : static_renaming) (rho : renaming)
    (level : Typing_env_level.t) :
  relabel_level r (rename_level rho level)
  = rename_level rho (relabel_level r level).
Proof.
  unfold relabel_level, rename_level. level_fields. f_equal.
  rewrite !map_bindings_twice. apply map_bindings_alike. intros n ty _.
  split; [ apply relabel_rename_name | apply (proj1 relabel_rename_type) ].
Qed.

Lemma relabel_rename_cached_level (r : static_renaming) (rho : renaming)
    (cached : Cached_level.t) :
  relabel_cached_level r (rename_cached_level rho cached)
  = rename_cached_level rho (relabel_cached_level r cached).
Proof.
  unfold relabel_cached_level, rename_cached_level.
  cbn [Cached_level.names_to_types Cached_level.aliases].
  rewrite relabel_rename_aliases, !map_bindings_twice. f_equal.
  apply map_bindings_alike. intros n [ty binding_time] _.
  split; [ apply relabel_rename_name | ].
  unfold relabel_binding, rename_binding. cbn [fst snd].
  rewrite (proj1 relabel_rename_type). reflexivity.
Qed.

Lemma relabel_rename_one_level (r : static_renaming) (rho : renaming)
    (one_level : Typing_env.One_level.t) :
  relabel_one_level r (rename_one_level rho one_level)
  = rename_one_level rho (relabel_one_level r one_level).
Proof.
  unfold relabel_one_level, rename_one_level.
  cbn [Typing_env.One_level.scope Typing_env.One_level.level].
  rewrite relabel_rename_level. reflexivity.
Qed.

Theorem relabel_rename_typing_env : relabel_rename_typing_env_statement.
Proof.
  intros r rho tenv.
  apply typing_env_ext; unfold relabel_typing_env, rename_typing_env; fields.
  - reflexivity.
  - reflexivity.
  - rewrite !map_map. apply map_ext. intros one_level.
    apply relabel_rename_one_level.
  - apply relabel_rename_one_level.
  - apply relabel_rename_cached_level.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(* ======================================================================== *)
(* What the environment relabelled answers                                  *)
(* ======================================================================== *)

Lemma names_to_types_relabelled (r : static_renaming) (tenv : Typing_env.t) :
  Typing_env.names_to_types (relabel_typing_env r tenv)
  = Keyed.map_bindings (relabel_name r) (relabel_binding r)
      (Typing_env.names_to_types tenv).
Proof. reflexivity. Qed.

(* The entry of a variable: the variable is not moved. *)
Lemma lookup_variable_relabelled (r : static_renaming) (tenv : Typing_env.t)
    (x : variable) :
  Keyed.lookup name_eqb (Name_var x)
    (Typing_env.names_to_types (relabel_typing_env r tenv))
  = option_map (relabel_binding r)
      (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)).
Proof.
  exact (lookup_named_relabelled r (relabel_binding r) (Name_var x) _).
Qed.

Theorem aliases_relabel : aliases_relabel_statement.
Proof. intros r tenv. reflexivity. Qed.

Theorem names_to_types_relabel : names_to_types_relabel_statement.
Proof. exact names_to_types_relabelled. Qed.

Lemma check_optional_kind_matches_relabelled (r : static_renaming)
    (ty : flambda_type) (kind : option flambda_kind) :
  Typing_env.check_optional_kind_matches (relabel_type r ty) kind
  = Typing_env.check_optional_kind_matches ty kind.
Proof.
  destruct kind as [kind | ]; cbn [Typing_env.check_optional_kind_matches];
    [ rewrite kind_relabel_type | ]; reflexivity.
Qed.

Lemma relabel_type_bottom (r : static_renaming) (k : flambda_kind) :
  relabel_type r (bottom k) = bottom k.
Proof. destruct k as [ | nk | | ]; try destruct nk; reflexivity. Qed.

Ltac open_binding :=
  cbn [option_map fst snd]; unfold relabel_binding; cbn [fst snd].

(* [Typing_env.find_with_binding_time_and_mode'], the one that does not
   scope the name mode, at a name relabelled: the binding found,
   relabelled. A defined symbol with no entry keeps its first type,
   which holds no symbol. *)
Lemma find_unscoped_relabelled (r : static_renaming) (tenv : Typing_env.t)
    (n : name) (kind : option flambda_kind) :
  Typing_env.find_with_binding_time_and_mode' (relabel_typing_env r tenv)
    (relabel_name r n) kind
  = option_map (relabel_binding r)
      (Typing_env.find_with_binding_time_and_mode' tenv n kind).
Proof.
  unfold Typing_env.find_with_binding_time_and_mode'.
  rewrite names_to_types_relabelled, lookup_named_relabelled.
  destruct (Keyed.lookup name_eqb n (Typing_env.names_to_types tenv))
    as [[ty binding_time] | ];
    open_binding.
  - rewrite check_optional_kind_matches_relabelled.
    destruct (Typing_env.check_optional_kind_matches ty kind);
      [ | reflexivity ].
    change (Typing_env.is_bottom (relabel_typing_env r tenv))
      with (Typing_env.is_bottom tenv).
    destruct (Typing_env.is_bottom tenv); open_binding;
      rewrite ?kind_relabel_type, ?relabel_type_bottom; reflexivity.
  - destruct n as [x | s]; [ reflexivity | ].
    cbn [relabel_name].
    change (Typing_env.defined_symbols (relabel_typing_env r tenv))
      with (map (relabel_symbol r) (Typing_env.defined_symbols tenv)).
    rewrite among_relabelled.
    destruct
      (among s (Typing_env.defined_symbols tenv)
       && Typing_env.check_optional_kind_matches
            (fst Typing_env.initial_symbol_type) kind);
      reflexivity.
Qed.

Theorem find_relabel : find_relabel_statement.
Proof.
  intros r tenv n kind. unfold Typing_env.find.
  rewrite find_unscoped_relabelled.
  destruct (Typing_env.find_with_binding_time_and_mode' tenv n kind)
    as [[ty binding_time] | ];
    reflexivity.
Qed.

Theorem binding_time_resolver_relabel : binding_time_resolver_relabel_statement.
Proof.
  intros r tenv n. unfold Typing_env.binding_time_resolver.
  rewrite names_to_types_relabelled, lookup_named_relabelled.
  destruct (Keyed.lookup name_eqb n (Typing_env.names_to_types tenv))
    as [[ty binding_time] | ];
    [ reflexivity | destruct n; reflexivity ].
Qed.

Theorem mem_relabel : mem_relabel_statement.
Proof.
  intros r min_name_mode tenv [x | s]; unfold Typing_env.mem;
    cbn [relabel_name].
  - rewrite lookup_variable_relabelled.
    destruct
      (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv))
      as [[ty binding_time] | ];
      reflexivity.
  - exact (among_relabelled r s _).
Qed.

Theorem mem_simple_relabel : mem_simple_relabel_statement.
Proof.
  intros r min_name_mode tenv [x | s | c].
  - exact (mem_relabel r min_name_mode tenv (Name_var x)).
  - exact (mem_relabel r min_name_mode tenv (Name_symbol s)).
  - reflexivity.
Qed.

(* ======================================================================== *)
(* A run that satisfies an environment                                      *)
(* ======================================================================== *)

Lemma relabel_static_env_inverse (r : static_renaming)
    (statics : static_env) :
  relabel_static_env (inverse_static_renaming r)
    (relabel_static_env r statics)
  = statics.
Proof.
  rewrite <- relabel_static_env_compose. apply relabel_static_env_fixed;
    [ apply (proj1 (inverse_after_fixes r))
    | apply (proj2 (inverse_after_fixes r)) ].
Qed.

(* The action fixes a poison constant and makes no other value
   poison. *)
Lemma is_poison_relabelled (r : static_renaming) (v : value) :
  is_poison (relabel_value r v) <-> is_poison v.
Proof.
  unfold is_poison. split; intros [k Hk]; exists k;
    [ apply (proj1 (relabel_value_const r v _))
    | apply (proj2 (relabel_value_const r v _)) ];
    exact Hk.
Qed.

Lemma holds_poison_relabelled (r : static_renaming) (valuation : env)
    (n : name) :
  holds_poison (relabel_env r valuation) (relabel_name r n)
  <-> holds_poison valuation n.
Proof.
  unfold holds_poison. split.
  - intros (v & Hvalue & Hpoison).
    rewrite value_of_name_relabelled in Hvalue.
    destruct (value_of_name valuation n) as [v0 | ]; [ | discriminate ].
    injection Hvalue as <-. exists v0. split; [ reflexivity | ].
    exact (proj1 (is_poison_relabelled r v0) Hpoison).
  - intros (v & Hvalue & Hpoison). exists (relabel_value r v).
    rewrite value_of_name_relabelled, Hvalue. split; [ reflexivity | ].
    exact (proj2 (is_poison_relabelled r v) Hpoison).
Qed.

Lemma relation_on_poison_relabelled (r : static_renaming) (valuation : env)
    (ty : flambda_type) :
  relation_on_poison valuation ty ->
  relation_on_poison (relabel_env r valuation) (relabel_type r ty).
Proof.
  intros (head & relation & scrutinee & -> & Hin & Hrelation & Hpoison).
  exists (relabel_head_of_kind_naked_immediate r head), relation,
    (relabel_name r scrutinee).
  split; [ reflexivity | ]. split; [ | split; [ exact Hrelation | ] ].
  - exact
      (in_map (fun relation => (fst relation, relabel_name r (snd relation)))
         _ _ Hin).
  - exact (proj2 (holds_poison_relabelled r _ _) Hpoison).
Qed.

Lemma exempt_by_poison_relabelled (r : static_renaming) (valuation : env)
    (tenv : Typing_env.t) (n : name) :
  exempt_by_poison valuation tenv n ->
  exempt_by_poison (relabel_env r valuation) (relabel_typing_env r tenv)
    (relabel_name r n).
Proof.
  intros [Hpoison | (ty & binding_time_and_mode & Hlookup & Hrelation)].
  - left. exact (proj2 (holds_poison_relabelled r _ _) Hpoison).
  - right. exists (relabel_type r ty), binding_time_and_mode. split.
    + rewrite names_to_types_relabelled, lookup_named_relabelled, Hlookup.
      reflexivity.
    + exact (relation_on_poison_relabelled r _ _ Hrelation).
Qed.

Theorem exempt_by_poison_relabel : exempt_by_poison_relabel_statement.
Proof.
  intros r valuation tenv n.
  split; [ | apply exempt_by_poison_relabelled ].
  intros Hexempt.
  pose proof
    (exempt_by_poison_relabelled (inverse_static_renaming r) _ _ _ Hexempt)
    as Hback.
  rewrite (proj1 (relabel_env_inverse r valuation)),
    (proj1 (relabel_typing_env_inverse r tenv)),
    (proj1 (relabel_name_inverse r n))
    in Hback.
  exact Hback.
Qed.

Lemma has_type_unless_relabelled (r : static_renaming)
    (exempt exempt' : Prop) (statics : static_env) (valuation : env)
    (v : value) (ty : flambda_type) :
  (exempt -> exempt') ->
  has_type_unless exempt statics valuation v ty ->
  has_type_unless exempt' (relabel_static_env r statics)
    (relabel_env r valuation) (relabel_value r v) (relabel_type r ty).
Proof.
  intros Himplies [[Hexempt Hkind] | Hsatisfied].
  - left. split; [ exact (Himplies Hexempt) | ].
    rewrite kind_of_relabel_value, kind_relabel_type. exact Hkind.
  - right.
    exact (proj2 (type_satisfied_relabel r statics valuation v ty)
             Hsatisfied).
Qed.

(* Every name of the environment relabelled is a name relabelled; its
   entry and its value are those of the name, relabelled. *)
Lemma names_have_their_types_but_relabelled (r : static_renaming)
    (exempt exempt' : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) :
  (∀ n : name, exempt n -> exempt' (relabel_name r n)) ->
  names_have_their_types_but exempt statics valuation tenv ->
  names_have_their_types_but exempt' (relabel_static_env r statics)
    (relabel_env r valuation) (relabel_typing_env r tenv).
Proof.
  intros Himplies Htypes n ty binding_time_and_mode v.
  rewrite <- (proj2 (relabel_name_inverse r n)).
  set (n0 := relabel_name (inverse_static_renaming r) n).
  rewrite names_to_types_relabelled, lookup_named_relabelled,
    value_of_name_relabelled.
  destruct (Keyed.lookup name_eqb n0 (Typing_env.names_to_types tenv))
    as [[ty0 binding_time_and_mode0] | ] eqn:Hlookup;
    [ | discriminate ].
  destruct (value_of_name valuation n0) as [v0 | ] eqn:Hvalue;
    [ | discriminate ].
  open_binding. intros Hrelabelled Hv.
  injection Hrelabelled as <- <-. injection Hv as <-.
  apply (has_type_unless_relabelled r (exempt n0)); [ apply Himplies | ].
  exact (Htypes n0 ty0 binding_time_and_mode0 v0 Hlookup Hvalue).
Qed.

Lemma satisfied_but_relabelled (r : static_renaming)
    (exempt exempt' : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) :
  (∀ n : name, exempt n -> exempt' (relabel_name r n)) ->
  typing_env_satisfied_but exempt statics valuation tenv ->
  typing_env_satisfied_but exempt' (relabel_static_env r statics)
    (relabel_env r valuation) (relabel_typing_env r tenv).
Proof.
  intros Himplies (Hbottom & Htypes & Haliases).
  split; [ exact Hbottom | ]. split.
  - exact
      (names_have_their_types_but_relabelled r _ _ _ _ _ Himplies Htypes).
  - change (Typing_env.aliases (relabel_typing_env r tenv))
      with (relabel_aliases r (Typing_env.aliases tenv)).
    exact (proj2 (relabel_respected r _ _) Haliases).
Qed.

(* The converse, from the inverse renaming. *)
Lemma satisfied_but_relabelled_back (r : static_renaming)
    (exempt exempt' : name -> Prop) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) :
  (∀ n : name,
    exempt' n -> exempt (relabel_name (inverse_static_renaming r) n)) ->
  typing_env_satisfied_but exempt' (relabel_static_env r statics)
    (relabel_env r valuation) (relabel_typing_env r tenv) ->
  typing_env_satisfied_but exempt statics valuation tenv.
Proof.
  intros Himplies Hsatisfied.
  pose proof
    (satisfied_but_relabelled (inverse_static_renaming r) _ _ _ _ _ Himplies
       Hsatisfied)
    as Hback.
  rewrite relabel_static_env_inverse, (proj1 (relabel_env_inverse r valuation)),
    (proj1 (relabel_typing_env_inverse r tenv))
    in Hback.
  exact Hback.
Qed.

Theorem typing_env_satisfied_but_relabel :
  typing_env_satisfied_but_relabel_statement.
Proof.
  intros r exempt statics valuation tenv. split.
  - apply satisfied_but_relabelled_back. intros n Hexempt. exact Hexempt.
  - apply satisfied_but_relabelled. intros n Hexempt. unfold relabel_exempt.
    rewrite (proj1 (relabel_name_inverse r n)). exact Hexempt.
Qed.

Theorem typing_env_satisfied_strictly_relabel :
  typing_env_satisfied_strictly_relabel_statement.
Proof.
  intros r statics valuation tenv. unfold typing_env_satisfied_strictly.
  split.
  - apply satisfied_but_relabelled_back. intros n [].
  - apply satisfied_but_relabelled. intros n [].
Qed.

Theorem typing_env_satisfied_relabel : typing_env_satisfied_relabel_statement.
Proof.
  intros r statics valuation tenv. unfold typing_env_satisfied. split.
  - apply satisfied_but_relabelled_back. intros n Hexempt.
    apply (exempt_by_poison_relabel r).
    rewrite (proj2 (relabel_name_inverse r n)). exact Hexempt.
  - apply satisfied_but_relabelled. intros n.
    apply exempt_by_poison_relabelled.
Qed.

Theorem in_scope_in_terms_relabel : in_scope_in_terms_relabel_statement.
Proof.
  intros r tenv x. unfold in_scope_in_terms.
  rewrite <- (mem_relabel r (Some Name_mode.normal) tenv (Name_var x)).
  reflexivity.
Qed.

Theorem bound_in_terms_relabel : bound_in_terms_relabel_statement.
Proof.
  intros r tenv vars. unfold bound_in_terms. split; intros Hbound x Hin.
  - apply (proj2 (in_scope_in_terms_relabel r tenv x)) in Hin.
    destruct (Hbound x Hin) as [v Hv]. rewrite lookup_relabel_env in Hv.
    destruct (lookup x vars) as [v0 | ]; [ | discriminate ].
    exists v0. reflexivity.
  - apply (proj1 (in_scope_in_terms_relabel r tenv x)) in Hin.
    destruct (Hbound x Hin) as [v Hv]. exists (relabel_value r v).
    rewrite lookup_relabel_env, Hv. reflexivity.
Qed.

Theorem agrees_in_terms_relabel : agrees_in_terms_relabel_statement.
Proof.
  intros r tenv valuation vars. unfold agrees_in_terms.
  split; intros Hagrees x Hin.
  - apply (proj2 (in_scope_in_terms_relabel r tenv x)) in Hin.
    pose proof (Hagrees x Hin) as Hsame. rewrite !lookup_relabel_env in Hsame.
    destruct (lookup x valuation) as [v | ], (lookup x vars) as [w | ];
      cbn [option_map] in Hsame; try discriminate; [ | reflexivity ].
    injection Hsame as Hsame.
    rewrite (relabel_value_injective r v w Hsame). reflexivity.
  - apply (proj1 (in_scope_in_terms_relabel r tenv x)) in Hin.
    rewrite !lookup_relabel_env, (Hagrees x Hin). reflexivity.
Qed.

Theorem env_satisfies_relabel : env_satisfies_relabel_statement.
Proof.
  intros r tenv statics vars. unfold env_satisfies. split.
  - intros (Hbound & valuation & Hsatisfied & Hagrees).
    split; [ exact (proj1 (bound_in_terms_relabel r tenv vars) Hbound) | ].
    exists (relabel_env (inverse_static_renaming r) valuation).
    rewrite <- (proj2 (relabel_env_inverse r valuation))
      in Hsatisfied, Hagrees.
    split.
    + exact (proj1 (typing_env_satisfied_relabel r statics _ tenv)
               Hsatisfied).
    + exact (proj1 (agrees_in_terms_relabel r tenv _ vars) Hagrees).
  - intros (Hbound & valuation & Hsatisfied & Hagrees).
    split; [ exact (proj2 (bound_in_terms_relabel r tenv vars) Hbound) | ].
    exists (relabel_env r valuation). split.
    + exact (proj2 (typing_env_satisfied_relabel r statics valuation tenv)
               Hsatisfied).
    + exact (proj2 (agrees_in_terms_relabel r tenv valuation vars) Hagrees).
Qed.

Theorem env_satisfies_strictly_relabel :
  env_satisfies_strictly_relabel_statement.
Proof.
  intros r tenv statics vars. unfold env_satisfies_strictly. split.
  - intros (Hbound & valuation & Hsatisfied & Hagrees).
    split; [ exact (proj1 (bound_in_terms_relabel r tenv vars) Hbound) | ].
    exists (relabel_env (inverse_static_renaming r) valuation).
    rewrite <- (proj2 (relabel_env_inverse r valuation))
      in Hsatisfied, Hagrees.
    split.
    + exact (proj1 (typing_env_satisfied_strictly_relabel r statics _ tenv)
               Hsatisfied).
    + exact (proj1 (agrees_in_terms_relabel r tenv _ vars) Hagrees).
  - intros (Hbound & valuation & Hsatisfied & Hagrees).
    split; [ exact (proj2 (bound_in_terms_relabel r tenv vars) Hbound) | ].
    exists (relabel_env r valuation). split.
    + exact
        (proj2 (typing_env_satisfied_strictly_relabel r statics valuation tenv)
           Hsatisfied).
    + exact (proj2 (agrees_in_terms_relabel r tenv valuation vars) Hagrees).
Qed.

(* ======================================================================== *)
(* The invariant of an environment relabelled                               *)
(* ======================================================================== *)

(* Each condition of the invariant is kept by the action. The converse
   is the same fact of the inverse renaming. *)

Lemma lookup_of_relabelled (r : static_renaming) (tenv : Typing_env.t)
    (n : name) (ty : flambda_type)
    (binding_time_and_mode : Binding_time.With_name_mode.t) :
  Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
  = Some (ty, binding_time_and_mode) ->
  Keyed.lookup name_eqb (relabel_name r n)
    (Typing_env.names_to_types (relabel_typing_env r tenv))
  = Some (relabel_type r ty, binding_time_and_mode).
Proof.
  intros Hlookup.
  rewrite names_to_types_relabelled, lookup_named_relabelled, Hlookup.
  reflexivity.
Qed.

(* An entry of the environment relabelled is that of the name moved
   back, with its type relabelled. *)
Lemma lookup_in_relabelled (r : static_renaming) (tenv : Typing_env.t)
    (n : name) (ty : flambda_type)
    (binding_time_and_mode : Binding_time.With_name_mode.t) :
  Keyed.lookup name_eqb n
    (Typing_env.names_to_types (relabel_typing_env r tenv))
  = Some (ty, binding_time_and_mode) ->
  ∃ ty0 : flambda_type,
    ty = relabel_type r ty0
    ∧ Keyed.lookup name_eqb (relabel_name (inverse_static_renaming r) n)
        (Typing_env.names_to_types tenv)
      = Some (ty0, binding_time_and_mode).
Proof.
  rewrite <- (proj2 (relabel_name_inverse r n)) at 1.
  rewrite names_to_types_relabelled, lookup_named_relabelled.
  destruct
    (Keyed.lookup name_eqb (relabel_name (inverse_static_renaming r) n)
       (Typing_env.names_to_types tenv))
    as [[ty0 binding_time_and_mode0] | ];
    [ | discriminate ].
  open_binding. intros Hrelabelled.
  injection Hrelabelled as <- <-. exists ty0. split; reflexivity.
Qed.

(* The names and their types. *)

Lemma binding_times_in_range_relabelled (r : static_renaming)
    (tenv : Typing_env.t) :
  binding_times_in_range tenv ->
  binding_times_in_range (relabel_typing_env r tenv).
Proof.
  intros Hrange x ty binding_time_and_mode Hlookup.
  apply lookup_in_relabelled in Hlookup as (ty0 & _ & Hlookup).
  exact (Hrange x _ _ Hlookup).
Qed.

Lemma binding_times_distinct_relabelled (r : static_renaming)
    (tenv : Typing_env.t) :
  binding_times_distinct tenv ->
  binding_times_distinct (relabel_typing_env r tenv).
Proof.
  intros Hdistinct x y ty ty' binding_time_and_mode binding_time_and_mode'
    Hx Hy Hsame.
  apply lookup_in_relabelled in Hx as (ty0 & _ & Hx).
  apply lookup_in_relabelled in Hy as (ty0' & _ & Hy).
  exact (Hdistinct x y _ _ _ _ Hx Hy Hsame).
Qed.

Lemma types_closed_relabelled (r : static_renaming) (tenv : Typing_env.t) :
  types_closed tenv -> types_closed (relabel_typing_env r tenv).
Proof.
  intros Hclosed n ty binding_time_and_mode x Hlookup Hin.
  apply lookup_in_relabelled in Hlookup as (ty0 & -> & Hlookup).
  rewrite (proj1 free_variables_relabel_type) in Hin.
  rewrite names_to_types_relabelled.
  change (Name_var x) with (relabel_name r (Name_var x)).
  rewrite is_bound_named_relabelled. exact (Hclosed _ _ _ _ Hlookup Hin).
Qed.

Lemma symbols_defined_relabelled (r : static_renaming) (tenv : Typing_env.t) :
  symbols_defined tenv -> symbols_defined (relabel_typing_env r tenv).
Proof.
  intros Hdefined s ty binding_time_and_mode Hlookup.
  apply lookup_in_relabelled in Hlookup as (ty0 & _ & Hlookup).
  cbn [relabel_name] in Hlookup.
  pose proof (Hdefined _ _ _ Hlookup) as Hamong.
  change (Typing_env.defined_symbols (relabel_typing_env r tenv))
    with (map (relabel_symbol r) (Typing_env.defined_symbols tenv)).
  rewrite <- (proj2 (relabel_symbol_inverse r s)), among_relabelled.
  exact Hamong.
Qed.

Lemma symbols_recorded_relabelled (r : static_renaming)
    (tenv : Typing_env.t) :
  symbols_recorded tenv -> symbols_recorded (relabel_typing_env r tenv).
Proof.
  intros Hrecorded s ty binding_time_and_mode Hlookup.
  apply lookup_in_relabelled in Hlookup as (ty0 & _ & Hlookup).
  exact (Hrecorded _ _ _ Hlookup).
Qed.

(* The levels: the action keeps the variables that a level defines and
   their binding times. *)

Lemma all_levels_relabelled (r : static_renaming) (tenv : Typing_env.t) :
  all_levels (relabel_typing_env r tenv)
  = map (relabel_level r) (all_levels tenv).
Proof. unfold all_levels. simpl. rewrite !map_map. reflexivity. Qed.

Lemma all_scopes_relabelled (r : static_renaming) (tenv : Typing_env.t) :
  all_scopes (relabel_typing_env r tenv) = all_scopes tenv.
Proof. unfold all_scopes. simpl. rewrite map_map. reflexivity. Qed.

Lemma in_all_levels_relabelled (r : static_renaming) (tenv : Typing_env.t)
    (level : Typing_env_level.t) :
  level ∈ all_levels (relabel_typing_env r tenv) ->
  ∃ level0 : Typing_env_level.t,
    relabel_level r level0 = level ∧ level0 ∈ all_levels tenv.
Proof. rewrite all_levels_relabelled. apply in_map_iff. Qed.

Lemma levels_pairwise_disjoint_relabelled (r : static_renaming)
    (levels : list Typing_env_level.t) :
  levels_pairwise_disjoint levels ->
  levels_pairwise_disjoint (map (relabel_level r) levels).
Proof.
  induction levels as [ | later levels IH];
    cbn [map levels_pairwise_disjoint]; [ trivial | ].
  intros [Hlater Hrest]. split; [ | exact (IH Hrest) ].
  intros earlier Hin. apply in_map_iff in Hin as (earlier0 & <- & Hin).
  exact (Hlater _ Hin).
Qed.

Lemma defined_variables_bound_relabelled (r : static_renaming)
    (tenv : Typing_env.t) :
  defined_variables_bound tenv ->
  defined_variables_bound (relabel_typing_env r tenv).
Proof.
  intros Hbound level x k Hin Hlookup.
  apply in_all_levels_relabelled in Hin as (level0 & <- & Hin).
  destruct (Hbound level0 x k Hin Hlookup)
    as (ty & binding_time_and_mode & Hty & Hk).
  exists (relabel_type r ty), binding_time_and_mode. split.
  - exact (lookup_of_relabelled r tenv (Name_var x) _ _ Hty).
  - rewrite kind_relabel_type. exact Hk.
Qed.

Lemma levels_indexed_relabelled (r : static_renaming) (tenv : Typing_env.t) :
  levels_indexed tenv -> levels_indexed (relabel_typing_env r tenv).
Proof.
  intros Hindexed level Hin.
  apply in_all_levels_relabelled in Hin as (level0 & <- & Hin).
  exact (Hindexed _ Hin).
Qed.

Lemma level_binding_times_recorded_relabelled (r : static_renaming)
    (tenv : Typing_env.t) :
  level_binding_times_recorded tenv ->
  level_binding_times_recorded (relabel_typing_env r tenv).
Proof.
  intros Htimes level binding_time x Hin Hindexed.
  apply in_all_levels_relabelled in Hin as (level0 & <- & Hin).
  destruct (Htimes level0 binding_time x Hin Hindexed)
    as (ty & binding_time_and_mode & Hty & Htime).
  exists (relabel_type r ty), binding_time_and_mode.
  split; [ | exact Htime ].
  exact (lookup_of_relabelled r tenv (Name_var x) _ _ Hty).
Qed.

Lemma level_binding_times_in_range_relabelled (r : static_renaming)
    (tenv : Typing_env.t) :
  level_binding_times_in_range tenv ->
  level_binding_times_in_range (relabel_typing_env r tenv).
Proof.
  intros Hrange level binding_time Hin Hbound.
  apply in_all_levels_relabelled in Hin as (level0 & <- & Hin).
  exact (Hrange level0 binding_time Hin Hbound).
Qed.

Lemma variables_defined_relabelled (r : static_renaming)
    (tenv : Typing_env.t) :
  variables_defined tenv -> variables_defined (relabel_typing_env r tenv).
Proof.
  intros Hdefined x ty binding_time_and_mode Hlookup.
  apply lookup_in_relabelled in Hlookup as (ty0 & _ & Hlookup).
  destruct (Hdefined x ty0 binding_time_and_mode Hlookup)
    as (level & Hin & Hbound).
  exists (relabel_level r level). split; [ | exact Hbound ].
  rewrite all_levels_relabelled. exact (in_map _ _ _ Hin).
Qed.

(* The aliases. *)

Lemma aliases_consistent_relabelled (r : static_renaming) (t : Aliases.t) :
  aliases_consistent t -> aliases_consistent (relabel_aliases r t).
Proof.
  intros [Hcanonical Hlisted]. split.
  - intros n canonical_element Hdemoted.
    apply demoted_to_relabelled_inv in Hdemoted
      as (n' & canonical_element' & -> & -> & Hdemoted).
    unfold is_canonical. rewrite canonical_relabelled.
    rewrite (Hcanonical n' canonical_element' Hdemoted). reflexivity.
  - intros n canonical_element. split.
    + intros Hdemoted.
      apply demoted_to_relabelled_inv in Hdemoted
        as (n' & canonical_element' & -> & -> & Hdemoted).
      apply listed_alias_relabelled, Hlisted, Hdemoted.
    + intros Hlisted'.
      rewrite <- (proj2 (relabel_name_inverse r n)),
        <- (proj2 (relabel_simple_inverse r canonical_element))
        in Hlisted' |- *.
      apply listed_alias_relabelled in Hlisted'.
      apply demoted_to_relabelled, Hlisted, Hlisted'.
Qed.

(* The name mode of a simple relabelled, as the map of the environment
   relabelled has it, is that of the simple in the environment. *)
Lemma name_mode_of_relabelled (r : static_renaming) (tenv : Typing_env.t)
    (e : simple) :
  Aliases.compute_name_mode_unscoped
    (Typing_env.names_to_types (relabel_typing_env r tenv))
    (relabel_simple r e)
  = Aliases.compute_name_mode_unscoped (Typing_env.names_to_types tenv) e.
Proof.
  unfold Aliases.compute_name_mode_unscoped.
  destruct e as [x | s | c]; try reflexivity.
  unfold Aliases.binding_time_and_name_mode. cbn [relabel_simple].
  rewrite lookup_variable_relabelled.
  destruct
    (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv))
    as [[ty binding_time_and_mode] | ];
    reflexivity.
Qed.

Lemma name_modes_recorded_relabelled (r : static_renaming)
    (tenv : Typing_env.t) :
  name_modes_recorded (Typing_env.names_to_types tenv)
    (Typing_env.aliases tenv) ->
  name_modes_recorded (Typing_env.names_to_types (relabel_typing_env r tenv))
    (relabel_aliases r (Typing_env.aliases tenv)).
Proof.
  intros Hrecorded canonical_element n name_mode Hlookup.
  rewrite <- (proj2 (relabel_simple_inverse r canonical_element))
    in Hlookup.
  rewrite <- (proj2 (relabel_name_inverse r n)) in Hlookup |- *.
  rewrite get_aliases_of_canonical_element_relabelled in Hlookup.
  unfold relabel_aliases_of_canonical_element in Hlookup.
  rewrite lookup_named_relabelled in Hlookup.
  rewrite simple_of_relabel_name, name_mode_of_relabelled.
  apply
    (Hrecorded (relabel_simple (inverse_static_renaming r) canonical_element)).
  destruct
    (Keyed.lookup name_eqb (relabel_name (inverse_static_renaming r) n)
       (Aliases.get_aliases_of_canonical_element (Typing_env.aliases tenv)
          (relabel_simple (inverse_static_renaming r) canonical_element)))
    as [name_mode' | ];
    [ | discriminate ].
  injection Hlookup as <-. reflexivity.
Qed.

Lemma aliases_known_relabelled (r : static_renaming) (tenv : Typing_env.t) :
  aliases_known tenv -> aliases_known (relabel_typing_env r tenv).
Proof.
  intros Hknown n canonical_element Hdemoted.
  change (Typing_env.aliases (relabel_typing_env r tenv))
    with (relabel_aliases r (Typing_env.aliases tenv)) in Hdemoted.
  apply demoted_to_relabelled_inv in Hdemoted
    as (n' & canonical_element' & -> & -> & Hdemoted).
  destruct (Hknown _ _ Hdemoted) as [Hn Hcanonical]. split.
  - exact (eq_trans (mem_relabel r None tenv n') Hn).
  - exact (eq_trans (mem_simple_relabel r None tenv canonical_element')
             Hcanonical).
Qed.

Lemma canonical_names_concrete_relabelled (r : static_renaming)
    (tenv : Typing_env.t) :
  canonical_names_concrete tenv ->
  canonical_names_concrete (relabel_typing_env r tenv).
Proof.
  intros Hconcrete n ty binding_time_and_mode alias Hlookup Halias
    Hcanonical.
  apply lookup_in_relabelled in Hlookup as (ty0 & -> & Hlookup).
  rewrite (proj2 (relabel_type_alias r)) in Halias.
  destruct (get_alias_opt ty0) as [alias0 | ] eqn:Halias0;
    [ | discriminate ].
  apply (Hconcrete _ _ _ _ Hlookup Halias0).
  change (Typing_env.aliases (relabel_typing_env r tenv))
    with (relabel_aliases r (Typing_env.aliases tenv)) in Hcanonical.
  rewrite <- (proj2 (relabel_name_inverse r n)) in Hcanonical.
  unfold is_canonical in Hcanonical |- *.
  rewrite simple_of_relabel_name, canonical_relabelled in Hcanonical.
  destruct
    (Aliases.canonical (Typing_env.aliases tenv)
       (simple_of_name (relabel_name (inverse_static_renaming r) n)));
    [ reflexivity | discriminate ].
Qed.

(* The equations of the levels. *)

Lemma all_equations_relabelled (r : static_renaming) (tenv : Typing_env.t) :
  all_equations (relabel_typing_env r tenv)
  = Keyed.map_bindings (relabel_name r) (relabel_type r) (all_equations tenv).
Proof.
  unfold all_equations. rewrite all_levels_relabelled.
  induction (all_levels tenv) as [ | level levels IH]; [ reflexivity | ].
  cbn [map flat_map]. rewrite IH. unfold Keyed.map_bindings.
  rewrite map_app. reflexivity.
Qed.

Lemma levels_agree_relabelled (r : static_renaming) (tenv : Typing_env.t) :
  levels_agree tenv -> levels_agree (relabel_typing_env r tenv).
Proof.
  intros Hagree n ty. rewrite all_equations_relabelled.
  rewrite <- (proj2 (relabel_name_inverse r n)).
  rewrite lookup_named_relabelled.
  destruct
    (Keyed.lookup name_eqb (relabel_name (inverse_static_renaming r) n)
       (all_equations tenv))
    as [ty0 | ] eqn:Hty0;
    [ | discriminate ].
  cbn [option_map]. intros Hsame. injection Hsame as <-.
  destruct (Hagree _ _ Hty0) as [binding_time_and_mode Hfound].
  exists binding_time_and_mode.
  exact (lookup_of_relabelled r tenv _ _ _ Hfound).
Qed.

(* The conditions together. *)

Lemma conditions_relabelled (r : static_renaming) (tenv : Typing_env.t) :
  typing_env_conditions tenv ->
  typing_env_conditions (relabel_typing_env r tenv).
Proof.
  intros ((Hbounded & Hrange & Hdistinct & Hclosed & Hdefined & Hrecorded)
          & (Hdisjoint & Hbound & Hindexed & Htimes & Htimes_range & Hscopes
             & Hvariables)
          & (Hconsistent & Hmodes & Hknown & Hconcrete)).
  refine
    (conj (conj Hbounded (conj _ (conj _ (conj _ (conj _ _)))))
       (conj (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))
          (conj _ (conj _ (conj _ _))))).
  - exact (binding_times_in_range_relabelled r _ Hrange).
  - exact (binding_times_distinct_relabelled r _ Hdistinct).
  - exact (types_closed_relabelled r _ Hclosed).
  - exact (symbols_defined_relabelled r _ Hdefined).
  - exact (symbols_recorded_relabelled r _ Hrecorded).
  - rewrite all_levels_relabelled.
    exact (levels_pairwise_disjoint_relabelled r _ Hdisjoint).
  - exact (defined_variables_bound_relabelled r _ Hbound).
  - exact (levels_indexed_relabelled r _ Hindexed).
  - exact (level_binding_times_recorded_relabelled r _ Htimes).
  - exact (level_binding_times_in_range_relabelled r _ Htimes_range).
  - rewrite all_scopes_relabelled. exact Hscopes.
  - exact (variables_defined_relabelled r _ Hvariables).
  - exact (aliases_consistent_relabelled r _ Hconsistent).
  - exact (name_modes_recorded_relabelled r _ Hmodes).
  - exact (aliases_known_relabelled r _ Hknown).
  - exact (canonical_names_concrete_relabelled r _ Hconcrete).
Qed.

Lemma well_formed_relabelled_true (r : static_renaming) (tenv : Typing_env.t) :
  typing_env_well_formed tenv = true ->
  typing_env_well_formed (relabel_typing_env r tenv) = true.
Proof.
  intros Hwell_formed.
  apply (proj2 (typing_env_well_formed_iff _)), conditions_relabelled.
  exact (proj1 (typing_env_well_formed_iff _) Hwell_formed).
Qed.

Theorem typing_env_well_formed_relabel :
  typing_env_well_formed_relabel_statement.
Proof.
  intros r tenv. destruct (typing_env_well_formed tenv) eqn:Htenv.
  - exact (well_formed_relabelled_true r tenv Htenv).
  - destruct (typing_env_well_formed (relabel_typing_env r tenv))
      eqn:Hrelabelled;
      [ | reflexivity ].
    apply (well_formed_relabelled_true (inverse_static_renaming r))
      in Hrelabelled.
    rewrite (proj1 (relabel_typing_env_inverse r tenv)) in Hrelabelled.
    congruence.
Qed.

Theorem levels_agree_relabel : levels_agree_relabel_statement.
Proof.
  intros r tenv. split; [ | apply levels_agree_relabelled ].
  intros Hagree.
  apply (levels_agree_relabelled (inverse_static_renaming r)) in Hagree.
  rewrite (proj1 (relabel_typing_env_inverse r tenv)) in Hagree.
  exact Hagree.
Qed.

Theorem typing_env_invariant_relabel : typing_env_invariant_relabel_statement.
Proof.
  intros r tenv. unfold typing_env_invariant.
  rewrite (typing_env_well_formed_relabel r tenv).
  split; intros [Hwell_formed Hagree]; (split; [ exact Hwell_formed | ]);
    apply (levels_agree_relabel r tenv); exact Hagree.
Qed.

Lemma types_well_formed_relabelled (r : static_renaming)
    (tenv : Typing_env.t) :
  types_well_formed tenv -> types_well_formed (relabel_typing_env r tenv).
Proof.
  intros Hwell_formed n ty binding_time_and_mode Hlookup.
  apply lookup_in_relabelled in Hlookup as (ty0 & -> & Hlookup).
  rewrite (proj1 type_well_formed_relabel).
  exact (Hwell_formed _ _ _ Hlookup).
Qed.

Theorem types_well_formed_relabel : types_well_formed_relabel_statement.
Proof.
  intros r tenv. split; [ | apply types_well_formed_relabelled ].
  intros Hwell_formed.
  apply (types_well_formed_relabelled (inverse_static_renaming r))
    in Hwell_formed.
  rewrite (proj1 (relabel_typing_env_inverse r tenv)) in Hwell_formed.
  exact Hwell_formed.
Qed.

Theorem types_well_formed_b_relabel : types_well_formed_b_relabel_statement.
Proof.
  intros r tenv. apply Bool.eq_true_iff_eq.
  exact
    (iff_trans (types_well_formed_b_iff (relabel_typing_env r tenv))
       (iff_trans (types_well_formed_relabel r tenv)
          (iff_sym (types_well_formed_b_iff tenv)))).
Qed.

(* ======================================================================== *)
(* The kinds of an environment relabelled                                   *)
(* ======================================================================== *)

Lemma find_of_relabelled (r : static_renaming) (tenv : Typing_env.t)
    (n : name) (kind : option flambda_kind) (ty : flambda_type) :
  Typing_env.find tenv n kind = Some ty ->
  Typing_env.find (relabel_typing_env r tenv) (relabel_name r n) kind
  = Some (relabel_type r ty).
Proof. intros Hfind. rewrite find_relabel, Hfind. reflexivity. Qed.

Lemma simple_of_kind_relabelled (r : static_renaming) (tenv : Typing_env.t)
    (s : simple) (kind : flambda_kind) :
  simple_of_kind tenv s kind ->
  simple_of_kind (relabel_typing_env r tenv) (relabel_simple r s) kind.
Proof.
  destruct s as [x | sym | c]; cbn [relabel_simple simple_of_kind].
  - intros [ty Hfind]. exists (relabel_type r ty).
    exact (find_of_relabelled r tenv (Name_var x) (Some kind) ty Hfind).
  - intros [ty Hfind]. exists (relabel_type r ty).
    exact (find_of_relabelled r tenv (Name_symbol sym) (Some kind) ty Hfind).
  - trivial.
Qed.

Theorem simple_of_kind_relabel : simple_of_kind_relabel_statement.
Proof.
  intros r tenv s kind. split; [ | apply simple_of_kind_relabelled ].
  intros Hkind.
  apply (simple_of_kind_relabelled (inverse_static_renaming r)) in Hkind.
  rewrite (proj1 (relabel_typing_env_inverse r tenv)),
    (proj1 (relabel_simple_inverse r s))
    in Hkind.
  exact Hkind.
Qed.

Lemma types_kinded_relabelled (r : static_renaming) (tenv : Typing_env.t) :
  types_kinded tenv -> types_kinded (relabel_typing_env r tenv).
Proof.
  intros Hkinded n ty binding_time_and_mode Hlookup s kind Hin.
  apply lookup_in_relabelled in Hlookup as (ty0 & -> & Hlookup).
  rewrite (proj1 aliases_with_kinds_relabel_type) in Hin.
  apply in_map_iff in Hin as ([s0 kind0] & Hsame & Hin).
  cbn [fst snd] in Hsame. injection Hsame as <- <-.
  exact
    (simple_of_kind_relabelled r tenv _ _ (Hkinded _ _ _ Hlookup _ _ Hin)).
Qed.

Lemma class_canonical_element_relabelled (r : static_renaming)
    (t : Aliases.t) (e : simple) :
  canonical_element_of (relabel_aliases r t) (relabel_simple r e)
  = relabel_simple r (canonical_element_of t e).
Proof.
  unfold canonical_element_of. rewrite canonical_relabelled.
  destruct (Aliases.canonical t e); reflexivity.
Qed.

Lemma aliased_relabelled_back (r : static_renaming) (t : Aliases.t)
    (e e' : simple) :
  aliased (relabel_aliases r t) (relabel_simple r e) (relabel_simple r e') ->
  aliased t e e'.
Proof.
  unfold aliased. rewrite !class_canonical_element_relabelled.
  apply relabel_simple_injective.
Qed.

Lemma aliases_kinded_relabelled (r : static_renaming) (tenv : Typing_env.t) :
  aliases_kinded tenv -> aliases_kinded (relabel_typing_env r tenv).
Proof.
  intros Hkinded e e' kind kind' Haliased He He'.
  rewrite <- (proj2 (relabel_simple_inverse r e)) in Haliased, He.
  rewrite <- (proj2 (relabel_simple_inverse r e')) in Haliased, He'.
  change (Typing_env.aliases (relabel_typing_env r tenv))
    with (relabel_aliases r (Typing_env.aliases tenv)) in Haliased.
  apply aliased_relabelled_back in Haliased.
  apply (proj1 (simple_of_kind_relabel r tenv _ _)) in He.
  apply (proj1 (simple_of_kind_relabel r tenv _ _)) in He'.
  exact (Hkinded _ _ _ _ Haliased He He').
Qed.

Lemma symbols_of_kind_value_relabelled (r : static_renaming)
    (tenv : Typing_env.t) :
  symbols_of_kind_value tenv ->
  symbols_of_kind_value (relabel_typing_env r tenv).
Proof.
  intros Hvalue s ty binding_time_and_mode Hlookup.
  apply lookup_in_relabelled in Hlookup as (ty0 & -> & Hlookup).
  rewrite kind_relabel_type. exact (Hvalue _ _ _ Hlookup).
Qed.

Lemma kinded_relabelled (r : static_renaming) (tenv : Typing_env.t) :
  typing_env_kinded tenv -> typing_env_kinded (relabel_typing_env r tenv).
Proof.
  intros (Htypes & Haliases & Hsymbols). split; [ | split ].
  - exact (types_kinded_relabelled r _ Htypes).
  - exact (aliases_kinded_relabelled r _ Haliases).
  - exact (symbols_of_kind_value_relabelled r _ Hsymbols).
Qed.

Theorem typing_env_kinded_relabel : typing_env_kinded_relabel_statement.
Proof.
  intros r tenv. split; [ | apply kinded_relabelled ].
  intros Hkinded.
  apply (kinded_relabelled (inverse_static_renaming r)) in Hkinded.
  rewrite (proj1 (relabel_typing_env_inverse r tenv)) in Hkinded.
  exact Hkinded.
Qed.

Lemma type_equations_kinded_relabelled (r : static_renaming)
    (tenv : Typing_env.t) (ty : flambda_type) :
  type_equations_kinded tenv ty ->
  type_equations_kinded (relabel_typing_env r tenv) (relabel_type r ty).
Proof.
  intros Hkinded n kind Hin.
  rewrite (proj1 equation_names_relabel_type) in Hin.
  apply in_map_iff in Hin as ([n0 kind0] & Hsame & Hin).
  cbn [fst snd] in Hsame. injection Hsame as <- <-.
  rewrite simple_of_relabel_name.
  exact (simple_of_kind_relabelled r tenv _ _ (Hkinded _ _ Hin)).
Qed.

Theorem type_equations_kinded_relabel : type_equations_kinded_relabel_statement.
Proof.
  intros r tenv ty. split; [ | apply type_equations_kinded_relabelled ].
  intros Hkinded.
  apply (type_equations_kinded_relabelled (inverse_static_renaming r))
    in Hkinded.
  rewrite (proj1 (relabel_typing_env_inverse r tenv)),
    (proj1 (proj1 relabel_type_inverse r ty))
    in Hkinded.
  exact Hkinded.
Qed.

Lemma types_equations_kinded_relabelled (r : static_renaming)
    (tenv : Typing_env.t) :
  types_equations_kinded tenv ->
  types_equations_kinded (relabel_typing_env r tenv).
Proof.
  intros Hkinded n ty binding_time_and_mode Hlookup.
  apply lookup_in_relabelled in Hlookup as (ty0 & -> & Hlookup).
  exact (type_equations_kinded_relabelled r tenv ty0 (Hkinded _ _ _ Hlookup)).
Qed.

Theorem types_equations_kinded_relabel :
  types_equations_kinded_relabel_statement.
Proof.
  intros r tenv. split; [ | apply types_equations_kinded_relabelled ].
  intros Hkinded.
  apply (types_equations_kinded_relabelled (inverse_static_renaming r))
    in Hkinded.
  rewrite (proj1 (relabel_typing_env_inverse r tenv)) in Hkinded.
  exact Hkinded.
Qed.
