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



(* Proofs of the statements of FlambdaTypingEnvAfterAliasSpec.v.
   Nothing here needs review.

   [Aliases.add] of a variable and a symbol is unfolded once: a symbol
   comes before every variable, so the variable is demoted, and the
   aliases afterwards have the binding of [x] to [Symbol m] in front of
   the canonical elements. Only the aliases change, and the
   replacement of the equation of [x] puts an entry in front of the
   map from names to types and an equation in front of the current
   level, so every lookup at another name answers as in [tenv]. The
   symbols and the code ids are compared by membership in the lists. *)

From Stdlib Require Import ZArith List Bool Setoid.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaNominalSpec
  FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaCodeAgeRelation
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec FlambdaTypeStaticNamesSpec
  FlambdaEnvAliasesStaticNamesSpec FlambdaEnvStaticNamesSpec
  FlambdaTypingEnvAfterAliasSpec.
Import ListNotations.

(* ======================================================================== *)
(* The aliases after                                                        *)
(* ======================================================================== *)

(* [Typing_env.add_alias] of [Var x] and [Symbol m], where it answers a
   result, demotes [x] to [Symbol m]: the aliases afterwards have the
   binding of [x], and of every alias of [x], to [Symbol m] in front of
   the canonical elements, and the aliases of [m] are [x], the aliases
   of [x] and those of [m]; only the aliases of the environment
   change. *)
Lemma add_alias_variable_symbol (tenv : Typing_env.t) (x : variable)
    (m : symbol) (result : Typing_env.add_alias_result) :
  Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
  let t := Typing_env.aliases tenv in
  let aliases_of_x := Aliases.get_aliases_of_canonical_element t (Var x) in
  ∃ name_mode : Name_mode.t,
    Typing_env.demoted_name result = Name_var x
    ∧ Typing_env.canonical_element result = Symbol m
    ∧ Typing_env.add_alias_result_t result
      = Typing_env.with_aliases tenv
          (Aliases.make
             ((Name_var x, Symbol m)
              :: map (fun alias => (alias, Symbol m))
                   (Aliases.Aliases_of_canonical_element.all aliases_of_x)
              ++ Aliases.canonical_elements t)
             ((Name_symbol m,
               (Name_var x, name_mode)
               :: aliases_of_x
                  ++ Aliases.get_aliases_of_canonical_element t (Symbol m))
              :: Keyed.unbind name_eqb (Name_var x)
                   (Aliases.aliases_of_canonical_names t))
             (Aliases.aliases_of_consts t)).
Proof.
  intros Hadd t aliases_of_x.
  unfold Typing_env.add_alias, Typing_env.aliases_add, Aliases.add,
    Aliases.add0, Aliases.add_alias,
    Aliases.choose_canonical_element_to_be_demoted, Aliases.defined_earlier,
    Aliases.name_defined_earlier, Aliases.add_alias_between_canonical_elements
    in Hadd.
  cbn [name_of_simple name_eqb name_is_symbol simple_equal andb orb negb]
    in Hadd.
  unfold Aliases.Aliases_of_canonical_element.add,
    Aliases.Aliases_of_canonical_element.union in Hadd.
  destruct (Aliases.Aliases_of_canonical_element.mem _ (Name_var x));
    [ discriminate | ].
  injection Hadd as <-.
  eexists. split; [ reflexivity | ]. split; reflexivity.
Qed.

(* ======================================================================== *)
(* Types                                                                    *)
(* ======================================================================== *)

(* Facts of the alias types, by the cases of the kind. *)
Lemma after_alias_kind_eqb_refl (k : flambda_kind) : kind_eqb k k = true.
Proof.
  unfold kind_eqb. destruct (kind_eq_dec k k); [ reflexivity | contradiction ].
Qed.

Lemma after_alias_kind_alias_type_of (k : flambda_kind) (s : simple) :
  kind (alias_type_of k s) = k.
Proof.
  destruct k as [ | nk | | ]; [ | destruct nk | | ]; reflexivity.
Qed.

Lemma after_alias_kind_bottom (k : flambda_kind) : kind (bottom k) = k.
Proof.
  destruct k as [ | nk | | ]; [ | destruct nk | | ]; reflexivity.
Qed.

Lemma alias_type_of_not_unknown (k : flambda_kind) (s : simple) :
  is_obviously_unknown (alias_type_of k s) = false.
Proof.
  destruct k as [ | nk | | ]; [ | destruct nk | | ]; reflexivity.
Qed.

Lemma symbols_of_alias_type_of_symbol (k : flambda_kind) (m : symbol) :
  symbols_of_type (alias_type_of k (Symbol m)) = [m].
Proof.
  destruct k as [ | nk | | ]; [ | destruct nk | | ]; reflexivity.
Qed.

Lemma code_ids_of_alias_type_of (k : flambda_kind) (s : simple) :
  code_ids_of_type (alias_type_of k s) = [].
Proof.
  destruct k as [ | nk | | ]; [ | destruct nk | | ]; reflexivity.
Qed.

(* ======================================================================== *)
(* Canonical elements                                                       *)
(* ======================================================================== *)

(* A name whose canonical element is a symbol has that symbol for
   canonical element at every name mode: a symbol has the normal name
   mode, which is at least every name mode. *)
Lemma get_canonical_element_exn_of_symbol {A : Type}
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (e : simple) (elt_name_mode min_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t) (s : symbol) :
  Aliases.canonical t e = Aliases.Alias_of_canonical (Symbol s) ->
  Aliases.get_canonical_element_exn binding_time_resolver
    binding_times_and_modes t e elt_name_mode min_name_mode min_binding_time
  = Some (Symbol s).
Proof.
  intros Hcanonical. unfold Aliases.get_canonical_element_exn.
  rewrite Hcanonical. cbn. destruct min_name_mode; reflexivity.
Qed.

(* ======================================================================== *)
(* The environment after                                                    *)
(* ======================================================================== *)

Section After.

Variables (tenv : Typing_env.t) (x : variable) (k : flambda_kind)
  (m : symbol) (result : Typing_env.add_alias_result).

Hypothesis Hadd :
  Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result).

Let after := env_after_alias_to_symbol result x k m.

(* The map from names to types afterwards: an entry for [x] with the
   alias type in front, if [tenv] has one for [x]. *)
Lemma after_names_to_types :
  Typing_env.names_to_types after
  = match
      Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
    with
    | Some (_, binding_time_and_mode) =>
      (Name_var x, (alias_type_of k (Symbol m), binding_time_and_mode))
      :: Typing_env.names_to_types tenv
    | None => Typing_env.names_to_types tenv
    end.
Proof.
  destruct (add_alias_variable_symbol tenv x m result Hadd)
    as (name_mode & _ & _ & Hresult).
  unfold after, env_after_alias_to_symbol. rewrite Hresult.
  unfold Typing_env.replace_equation, Typing_env.names_to_types,
    Cached_level.replace_variable_binding.
  cbn [Typing_env.with_current_level Typing_env.with_aliases
    Typing_env.just_after_level Cached_level.with_aliases
    Cached_level.names_to_types].
  destruct (Keyed.lookup name_eqb (Name_var x)
              (Cached_level.names_to_types (Typing_env.just_after_level tenv)))
    as [[ty binding_time_and_mode] | ]; reflexivity.
Qed.

(* The aliases are those of the result; the other fields are those of
   [tenv]. *)
Lemma after_fields :
  Typing_env.aliases after
  = Typing_env.aliases (Typing_env.add_alias_result_t result)
  ∧ Typing_env.defined_symbols after = Typing_env.defined_symbols tenv
  ∧ Typing_env.code_age_relation after = Typing_env.code_age_relation tenv
  ∧ Typing_env.prev_levels after = Typing_env.prev_levels tenv
  ∧ Typing_env.next_binding_time after = Typing_env.next_binding_time tenv
  ∧ Typing_env.min_binding_time after = Typing_env.min_binding_time tenv
  ∧ Typing_env.is_bottom after = Typing_env.is_bottom tenv.
Proof.
  destruct (add_alias_variable_symbol tenv x m result Hadd)
    as (name_mode & _ & _ & Hresult).
  unfold after, env_after_alias_to_symbol. rewrite Hresult.
  unfold Typing_env.replace_equation, Typing_env.aliases,
    Cached_level.replace_variable_binding.
  cbn [Typing_env.with_current_level Typing_env.with_aliases
    Typing_env.just_after_level Typing_env.defined_symbols
    Typing_env.code_age_relation Typing_env.prev_levels
    Typing_env.next_binding_time Typing_env.min_binding_time
    Typing_env.is_bottom Cached_level.with_aliases Cached_level.aliases
    Cached_level.names_to_types].
  destruct (Keyed.lookup name_eqb (Name_var x) _)
    as [[ty binding_time_and_mode] | ];
    repeat split; reflexivity.
Qed.

(* The canonical element of [Var x] afterwards is [Symbol m]. *)
Lemma after_canonical_variable :
  Aliases.canonical (Typing_env.aliases after) (Var x)
  = Aliases.Alias_of_canonical (Symbol m).
Proof.
  destruct (add_alias_variable_symbol tenv x m result Hadd)
    as (name_mode & _ & _ & Hresult).
  destruct after_fields as [Haliases _]. rewrite Haliases, Hresult.
  unfold Aliases.canonical.
  cbn [name_of_simple Aliases.canonical_elements Typing_env.aliases
    Typing_env.with_aliases Typing_env.with_current_level
    Typing_env.just_after_level Cached_level.aliases
    Cached_level.with_aliases].
  rewrite (keyed_lookup_head name_eqb name_eqb_eq). reflexivity.
Qed.

(* A name other than [x] is looked up and found as in [tenv]. *)
Lemma after_lookup_other (n : name) :
  n <> Name_var x ->
  Keyed.lookup name_eqb n (Typing_env.names_to_types after)
  = Keyed.lookup name_eqb n (Typing_env.names_to_types tenv).
Proof.
  intros Hother. rewrite after_names_to_types.
  destruct (Keyed.lookup name_eqb (Name_var x) _) as [[ty btm] | ];
    [ | reflexivity ].
  apply (keyed_lookup_other name_eqb name_eqb_eq). exact Hother.
Qed.

Lemma after_find_with_binding_time_and_mode'_other (n : name)
    (kind_opt : option flambda_kind) :
  n <> Name_var x ->
  Typing_env.find_with_binding_time_and_mode' after n kind_opt
  = Typing_env.find_with_binding_time_and_mode' tenv n kind_opt.
Proof.
  intros Hother.
  destruct after_fields as (_ & Hdefined & _ & _ & _ & _ & Hbottom).
  unfold Typing_env.find_with_binding_time_and_mode'.
  rewrite (after_lookup_other n Hother), Hdefined, Hbottom.
  reflexivity.
Qed.

Lemma after_find_with_binding_time_and_mode_other (n : name)
    (kind_opt : option flambda_kind) :
  n <> Name_var x ->
  Typing_env.find_with_binding_time_and_mode after n kind_opt
  = Typing_env.find_with_binding_time_and_mode tenv n kind_opt.
Proof.
  intros Hother.
  destruct after_fields as (_ & _ & _ & _ & _ & Hmin & _).
  unfold Typing_env.find_with_binding_time_and_mode.
  rewrite (after_find_with_binding_time_and_mode'_other n kind_opt Hother),
    Hmin.
  reflexivity.
Qed.

Lemma after_find_other (n : name) (kind_opt : option flambda_kind) :
  n <> Name_var x ->
  Typing_env.find after n kind_opt = Typing_env.find tenv n kind_opt.
Proof.
  intros Hother. unfold Typing_env.find.
  rewrite (after_find_with_binding_time_and_mode'_other n kind_opt Hother).
  reflexivity.
Qed.

End After.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Theorem add_alias_to_symbol_result : add_alias_to_symbol_result_statement.
Proof.
  intros tenv x m result Hadd.
  destruct (add_alias_variable_symbol tenv x m result Hadd)
    as (name_mode & Hdemoted & Hcanonical & _).
  split; [ exact Hdemoted | exact Hcanonical ].
Qed.

Theorem after_alias_fields : after_alias_fields_statement.
Proof.
  intros tenv x k m result Hadd after.
  exact (after_fields tenv x k m result Hadd).
Qed.

Theorem after_alias_other_name : after_alias_other_name_statement.
Proof.
  intros tenv x k m result n Hadd Hother after.
  split; [ exact (after_lookup_other tenv x k m result Hadd n Hother) | ].
  intros kind_opt.
  exact (after_find_other tenv x k m result Hadd n kind_opt Hother).
Qed.

Theorem after_alias_entry : after_alias_entry_statement.
Proof.
  intros tenv x k m result ty binding_time_and_mode Hadd Hentry.
  rewrite (after_names_to_types tenv x k m result Hadd), Hentry.
  apply (keyed_lookup_head name_eqb name_eqb_eq).
Qed.

Theorem after_alias_find : after_alias_find_statement.
Proof.
  intros tenv x k m result Hadd Hbottom Hentry.
  destruct (Keyed.lookup name_eqb (Name_var x)
              (Typing_env.names_to_types tenv))
    as [[ty binding_time_and_mode] | ] eqn:Hlookup;
    [ clear Hentry | contradiction ].
  destruct (after_fields tenv x k m result Hadd)
    as (_ & _ & _ & _ & _ & _ & Hbottom_after).
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  rewrite (after_alias_entry tenv x k m result ty binding_time_and_mode Hadd
             Hlookup).
  unfold Typing_env.check_optional_kind_matches.
  rewrite after_alias_kind_alias_type_of, after_alias_kind_eqb_refl,
    Hbottom_after, Hbottom.
  reflexivity.
Qed.

Theorem after_alias_mem : after_alias_mem_statement.
Proof.
  intros tenv x k m result Hadd. cbv zeta.
  destruct (after_fields tenv x k m result Hadd)
    as (_ & Hdefined & _ & _ & _ & Hmin & _).
  assert (Hname :
    ∀ (min_name_mode : option Name_mode.t) (n : name),
      Typing_env.mem min_name_mode (env_after_alias_to_symbol result x k m) n
      = Typing_env.mem min_name_mode tenv n).
  { intros min_name_mode [y | s].
    - unfold Typing_env.mem. rewrite Hmin.
      destruct (keyed_eqb_spec name_eqb name_eqb_eq (Name_var y) (Name_var x))
        as [Heq | Hother].
      + injection Heq as ->.
        rewrite (after_names_to_types tenv x k m result Hadd).
        destruct (Keyed.lookup name_eqb (Name_var x)
                    (Typing_env.names_to_types tenv))
          as [[ty btm] | ] eqn:Hlookup; [ | rewrite Hlookup; reflexivity ].
        rewrite (keyed_lookup_head name_eqb name_eqb_eq). reflexivity.
      + rewrite (after_lookup_other tenv x k m result Hadd _ Hother).
        reflexivity.
    - unfold Typing_env.mem. rewrite Hdefined. reflexivity. }
  split; [ exact Hname | ].
  intros min_name_mode [y | s | c]; cbn [Typing_env.mem_simple];
    [ apply Hname | apply Hname | reflexivity ].
Qed.

Theorem after_alias_type_simple_in_term
    : after_alias_type_simple_in_term_statement.
Proof.
  intros tenv x k m result min_name_mode Hadd Hentry.
  destruct (Keyed.lookup name_eqb (Name_var x)
              (Typing_env.names_to_types tenv))
    as [[ty binding_time_and_mode] | ] eqn:Hlookup;
    [ clear Hentry | contradiction ].
  unfold Typing_env.type_simple_in_term_exn,
    Typing_env.find_with_binding_time_and_mode,
    Typing_env.find_with_binding_time_and_mode'.
  rewrite (after_alias_entry tenv x k m result ty binding_time_and_mode Hadd
             Hlookup).
  cbn [Typing_env.check_optional_kind_matches].
  destruct (Typing_env.is_bottom (env_after_alias_to_symbol result x k m));
    cbv beta iota;
    (erewrite get_canonical_element_exn_of_symbol;
      [ | exact (after_canonical_variable tenv x k m result Hadd) ]);
    rewrite ?after_alias_kind_bottom, after_alias_kind_alias_type_of;
    reflexivity.
Qed.

Theorem after_alias_canonical_in_terms
    : after_alias_canonical_in_terms_statement.
Proof.
  intros tenv x k m result Hadd Hmem.
  pose proof (after_alias_mem tenv x k m result Hadd) as Hsame.
  cbv zeta in Hsame. destruct Hsame as [_ Hsame_simple].
  split; [ rewrite Hsame_simple; exact Hmem | ].
  exists (alias_type_of k (Symbol m)).
  apply (after_alias_type_simple_in_term tenv x k m result
           (Some Name_mode.normal) Hadd).
  intros Hnone. unfold Typing_env.mem in Hmem. rewrite Hnone in Hmem.
  discriminate.
Qed.

(* ======================================================================== *)
(* The symbols and the code ids                                             *)
(* ======================================================================== *)

(* The equation added to a level: its symbols are those of the name and
   of the type, with those of the level. *)
Lemma in_symbols_of_level_add (level : Typing_env_level.t) (n : name)
    (ty : flambda_type) (s : symbol) :
  is_obviously_unknown ty = false ->
  s ∈ symbols_of_level (Typing_env_level.add_or_replace_equation level n ty)
  <-> s ∈ symbols_of_name n ++ symbols_of_type ty
      ∨ s ∈ symbols_of_level level.
Proof.
  intros Hknown. unfold Typing_env_level.add_or_replace_equation.
  rewrite Hknown. unfold symbols_of_level.
  cbn [Typing_env_level.equations flat_map fst snd].
  apply in_app_iff.
Qed.

(* The same of the code ids. *)
Lemma in_code_ids_of_level_add (level : Typing_env_level.t) (n : name)
    (ty : flambda_type) (c : code_id) :
  is_obviously_unknown ty = false ->
  c ∈ code_ids_of_level (Typing_env_level.add_or_replace_equation level n ty)
  <-> c ∈ code_ids_of_type ty ∨ c ∈ code_ids_of_level level.
Proof.
  intros Hknown. unfold Typing_env_level.add_or_replace_equation.
  rewrite Hknown. unfold code_ids_of_level.
  cbn [Typing_env_level.equations flat_map fst snd].
  apply in_app_iff.
Qed.

(* The replacement of the type of a variable in the map from names to
   types keeps every symbol and adds those of the new type at most. *)
Lemma in_symbols_of_cached_replace (cached : Cached_level.t) (y : variable)
    (ty : flambda_type) (s : symbol) :
  (s ∈ symbols_of_cached_level
         (Cached_level.replace_variable_binding cached y ty)
   -> s ∈ symbols_of_cached_level cached ∨ s ∈ symbols_of_type ty)
  ∧ (s ∈ symbols_of_cached_level cached
     -> s ∈ symbols_of_cached_level
              (Cached_level.replace_variable_binding cached y ty)).
Proof.
  unfold Cached_level.replace_variable_binding.
  destruct (Keyed.lookup name_eqb (Name_var y)
              (Cached_level.names_to_types cached))
    as [[ty0 btm] | ]; [ | tauto ].
  unfold symbols_of_cached_level.
  cbn [Cached_level.names_to_types Cached_level.aliases flat_map fst snd
    symbols_of_name app].
  rewrite !in_app_iff. tauto.
Qed.

(* The same of the code ids. *)
Lemma in_code_ids_of_cached_replace (cached : Cached_level.t)
    (y : variable) (ty : flambda_type) (c : code_id) :
  (c ∈ code_ids_of_cached_level
         (Cached_level.replace_variable_binding cached y ty)
   -> c ∈ code_ids_of_cached_level cached ∨ c ∈ code_ids_of_type ty)
  ∧ (c ∈ code_ids_of_cached_level cached
     -> c ∈ code_ids_of_cached_level
              (Cached_level.replace_variable_binding cached y ty)).
Proof.
  unfold Cached_level.replace_variable_binding.
  destruct (Keyed.lookup name_eqb (Name_var y)
              (Cached_level.names_to_types cached))
    as [[ty0 btm] | ]; [ | tauto ].
  unfold code_ids_of_cached_level.
  cbn [Cached_level.names_to_types flat_map fst snd].
  rewrite !in_app_iff. tauto.
Qed.

Theorem after_alias_static_names : after_alias_static_names_statement.
Proof.
  intros x k m result. cbv zeta.
  set (tenv := Typing_env.add_alias_result_t result).
  unfold env_after_alias_to_symbol. fold tenv.
  split.
  - intros s.
    destruct (in_symbols_of_cached_replace (Typing_env.just_after_level tenv)
                x (alias_type_of k (Symbol m)) s) as [Hcached1 Hcached2].
    rewrite symbols_of_alias_type_of_symbol in Hcached1.
    unfold symbols_of_typing_env, Typing_env.replace_equation.
    cbn [Typing_env.with_current_level Typing_env.defined_symbols
      Typing_env.prev_levels Typing_env.current_level
      Typing_env.just_after_level Typing_env.One_level.level].
    rewrite !in_app_iff.
    rewrite (in_symbols_of_level_add _ _ _ s (alias_type_of_not_unknown k _)).
    rewrite symbols_of_alias_type_of_symbol.
    cbn [symbols_of_name app In] in Hcached1 |- *.
    assert (Hsym : m = s <-> s = m) by (split; intros ->; reflexivity).
    tauto.
  - intros c.
    destruct (in_code_ids_of_cached_replace (Typing_env.just_after_level tenv)
                x (alias_type_of k (Symbol m)) c) as [Hcached1 Hcached2].
    rewrite code_ids_of_alias_type_of in Hcached1.
    unfold code_ids_of_typing_env, Typing_env.replace_equation.
    cbn [Typing_env.with_current_level Typing_env.code_age_relation
      Typing_env.prev_levels Typing_env.current_level
      Typing_env.just_after_level Typing_env.One_level.level].
    rewrite !in_app_iff.
    rewrite (in_code_ids_of_level_add _ _ _ c (alias_type_of_not_unknown k _)).
    rewrite code_ids_of_alias_type_of.
    cbn [In] in Hcached1 |- *.
    tauto.
Qed.

(* Every symbol of the aliases after [x] is made an alias of [m] is a
   symbol of the aliases before or is [m]. *)
Lemma symbols_of_aliases_after (t : Aliases.t) (x : variable) (m : symbol)
    (name_mode : Name_mode.t) (s : symbol) :
  let aliases_of_x := Aliases.get_aliases_of_canonical_element t (Var x) in
  s ∈ symbols_of_aliases
        (Aliases.make
           ((Name_var x, Symbol m)
            :: map (fun alias => (alias, Symbol m))
                 (Aliases.Aliases_of_canonical_element.all aliases_of_x)
            ++ Aliases.canonical_elements t)
           ((Name_symbol m,
             (Name_var x, name_mode)
             :: aliases_of_x
                ++ Aliases.get_aliases_of_canonical_element t (Symbol m))
            :: Keyed.unbind name_eqb (Name_var x)
                 (Aliases.aliases_of_canonical_names t))
           (Aliases.aliases_of_consts t))
  -> s ∈ symbols_of_aliases t ∨ s = m.
Proof.
  intros aliases_of_x Hin.
  assert (Hfound :
    ∀ (n : name) (a : Aliases.Aliases_of_canonical_element.t),
      Keyed.lookup name_eqb n (Aliases.aliases_of_canonical_names t)
      = Some a ->
      s ∈ symbols_of_aliases_of_canonical_element a ->
      s ∈ symbols_of_aliases t).
  { intros n a Hlookup Hs.
    apply (keyed_lookup_in name_eqb name_eqb_eq) in Hlookup.
    unfold symbols_of_aliases. apply in_app_iff. right.
    apply in_app_iff. left. apply in_flat_map. exists (n, a).
    split; [ exact Hlookup | ]. apply in_app_iff. right. exact Hs. }
  assert (Hget :
    ∀ n : name,
      s ∈ symbols_of_aliases_of_canonical_element
            match
              Keyed.lookup name_eqb n (Aliases.aliases_of_canonical_names t)
            with
            | Some a => a
            | None => Aliases.Aliases_of_canonical_element.empty
            end ->
      s ∈ symbols_of_aliases t).
  { intros n.
    destruct (Keyed.lookup name_eqb n (Aliases.aliases_of_canonical_names t))
      as [a | ] eqn:Hlookup; [ exact (Hfound n a Hlookup) | ].
    intros []. }
  assert (Hall :
    ∀ (a : Aliases.Aliases_of_canonical_element.t) (alias : name),
      alias ∈ Aliases.Aliases_of_canonical_element.all a ->
      s ∈ symbols_of_name alias ->
      s ∈ symbols_of_aliases_of_canonical_element a).
  { intros a alias Halias Hs.
    unfold Aliases.Aliases_of_canonical_element.all, Keyed.domain in Halias.
    apply (proj2 (keyed_among_in _ name_eqb name_eqb_eq _ _)) in Halias.
    rewrite (keyed_among_dedup _ name_eqb name_eqb_eq) in Halias.
    apply (proj1 (keyed_among_in _ name_eqb name_eqb_eq _ _)) in Halias.
    apply in_map_iff in Halias.
    destruct Halias as ([alias' mode] & Heq & Hbinding).
    cbn [fst] in Heq. subst alias'.
    unfold symbols_of_aliases_of_canonical_element. apply in_flat_map.
    exists (alias, mode). split; [ exact Hbinding | exact Hs ]. }
  unfold symbols_of_aliases in Hin.
  cbn [Aliases.canonical_elements Aliases.aliases_of_canonical_names
    Aliases.aliases_of_consts flat_map fst snd symbols_of_name
    symbols_of_simple app] in Hin.
  destruct Hin as [<- | Hin]; [ right; reflexivity | ].
  apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
  - rewrite flat_map_app in Hin. apply in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    + apply in_flat_map in Hin. destruct Hin as (binding & Hbinding & Hs).
      apply in_map_iff in Hbinding.
      destruct Hbinding as (alias & <- & Halias).
      cbn [fst snd symbols_of_simple] in Hs. apply in_app_iff in Hs.
      destruct Hs as [Hs | [<- | []]]; [ | right; reflexivity ].
      left. apply (Hget (Name_var x)). exact (Hall _ alias Halias Hs).
    + left. unfold symbols_of_aliases. apply in_app_iff. left. exact Hin.
  - destruct Hin as [<- | Hin]; [ right; reflexivity | ].
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      * unfold symbols_of_aliases_of_canonical_element in Hin.
        cbn [flat_map fst symbols_of_name app] in Hin.
        rewrite flat_map_app in Hin. apply in_app_iff in Hin.
        left. destruct Hin as [Hin | Hin];
          [ apply (Hget (Name_var x)) | apply (Hget (Name_symbol m)) ];
          exact Hin.
      * apply in_flat_map in Hin. destruct Hin as (binding & Hbinding & Hs).
        unfold Keyed.unbind in Hbinding. apply filter_In in Hbinding.
        left. unfold symbols_of_aliases. apply in_app_iff. right.
        apply in_app_iff. left. apply in_flat_map. exists binding.
        split; [ exact (proj1 Hbinding) | exact Hs ].
    + left. unfold symbols_of_aliases. apply in_app_iff. right.
      apply in_app_iff. right. exact Hin.
Qed.

Theorem after_alias_static_names_of_env
    : after_alias_static_names_of_env_statement.
Proof.
  intros tenv x k m result Hadd. cbv zeta.
  destruct (add_alias_variable_symbol tenv x m result Hadd)
    as (name_mode & _ & _ & Hresult).
  pose proof (after_alias_static_names x k m result) as Hstatic.
  cbv zeta in Hstatic. destruct Hstatic as [Hsymbols Hcode_ids].
  split; [ | split ].
  - intros s Hin. apply Hsymbols in Hin.
    destruct Hin as [Hin | ->]; [ | right; reflexivity ].
    rewrite Hresult in Hin.
    pose proof (symbols_of_aliases_after (Typing_env.aliases tenv) x m
                  name_mode s) as Haliases.
    cbv zeta in Haliases.
    unfold symbols_of_typing_env, symbols_of_cached_level in Hin |- *.
    cbn [Typing_env.with_aliases Typing_env.with_current_level
      Typing_env.defined_symbols Typing_env.prev_levels
      Typing_env.current_level Typing_env.just_after_level
      Cached_level.with_aliases Cached_level.names_to_types
      Cached_level.aliases] in Hin.
    rewrite !in_app_iff in Hin |- *.
    unfold Typing_env.aliases in Haliases.
    tauto.
  - apply Hsymbols. right. reflexivity.
  - intros c Hin. apply Hcode_ids in Hin. rewrite Hresult in Hin.
    exact Hin.
Qed.
