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




(* Proofs of the statements of FlambdaTypingEnvObservationsKeptSpec.v.
   Nothing here needs review.

   Each function is unfolded, and each of the eighteen parts of the
   observations after it is reduced to the parts before it. The
   statements about [out_of_scope_env] are proved by computation. *)

From Stdlib Require Import ZArith List Bool Lia Permutation.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaCodeAgeRelation
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaTypingEnv FlambdaTypingEnvObservationsSpec
  FlambdaTypingEnvObservationsProofs FlambdaTypingEnvObservationsKeptSpec.
Import ListNotations.

(* ======================================================================== *)
(* The definition of a variable                                             *)
(* ======================================================================== *)

(* The type that [Typing_env.find] answers after the definition of a
   variable: the unknown type of its kind for the variable, bottom if
   the environment is bottom, and the type before for every other
   name. *)
Lemma find_add_variable_definition (t : Typing_env.t) (x : variable)
    (k : flambda_kind) (mode : Name_mode.t) (n : name)
    (ko : option flambda_kind) :
  Typing_env.find (Typing_env.add_variable_definition t x k mode) n ko
  = if name_eqb n (Name_var x)
    then
      if Typing_env.check_optional_kind_matches (unknown k) ko
      then
        Some
          (if Typing_env.is_bottom t then bottom (kind (unknown k))
           else unknown k)
      else None
    else Typing_env.find t n ko.
Proof.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  cbn.
  destruct (name_eqb n (Name_var x)); [ | reflexivity ].
  destruct (Typing_env.check_optional_kind_matches (unknown k) ko);
    [ destruct (Typing_env.is_bottom t) | ]; reflexivity.
Qed.

(* The binding time and name mode after the definition of a variable:
   the next binding time, with the name mode scoped by the least
   binding time, for the variable, and those before for every other
   name. *)
Lemma btm_add_variable_definition (t : Typing_env.t) (x : variable)
    (k : flambda_kind) (mode : Name_mode.t) (n : name) :
  Typing_env.binding_time_and_mode
    (Typing_env.add_variable_definition t x k mode) n
  = if name_eqb n (Name_var x)
    then
      Some
        (Binding_time.With_name_mode.create (Typing_env.next_binding_time t)
           (Binding_time.With_name_mode.scoped_name_mode
              (Binding_time.With_name_mode.create
                 (Typing_env.next_binding_time t) mode)
              (Typing_env.min_binding_time t)))
    else Typing_env.binding_time_and_mode t n.
Proof.
  destruct n as [v | s]; [ | reflexivity ].
  unfold Typing_env.binding_time_and_mode,
    Typing_env.find_with_binding_time_and_mode,
    Typing_env.find_with_binding_time_and_mode'.
  cbn.
  destruct (Pos.eqb v x); [ destruct (Typing_env.is_bottom t) | ];
    reflexivity.
Qed.

Theorem add_variable_definition_same_observations :
  add_variable_definition_same_observations_statement.
Proof.
  intros P t1 t2 x k mode Hsame. unfold_same_observations_in Hsame.
  destruct Hsame as (Hpart1 & Hpart2 & Hpart3 & Hpart4 & Hpart5 & Hpart6 &
    Hpart7 & Hpart8 & Hpart9 & Hpart10 & Hpart11 & Hpart12 & Hpart13 & Hpart14
    & Hpart15 & Hpart16 & Hpart17 & Hpart18).
  split_same_observations.
  - intros n Hn. rewrite !find_add_variable_definition, Hpart16.
    destruct (name_eqb n (Name_var x)); [ reflexivity | apply Hpart1, Hn ].
  - exact Hpart2.
  - intros n Hn. rewrite !btm_add_variable_definition, Hpart17, Hpart18.
    destruct (name_eqb n (Name_var x)); [ reflexivity | apply Hpart3, Hn ].
  - intros n Hn. rewrite !btm_add_variable_definition, Hpart17, Hpart18.
    destruct (name_eqb n (Name_var x)); [ reflexivity | apply Hpart4, Hn ].
  - exact Hpart5.
  - exact Hpart6.
  - exact Hpart7.
  - exact Hpart8.
  - exact Hpart9.
  - exact Hpart10.
  - intros v. cbn. destruct (Pos.eqb v x); [ reflexivity | apply Hpart11 ].
  - intros b. cbn. rewrite Hpart17.
    destruct (Z.eqb b (Typing_env.next_binding_time t2));
      [ rewrite (Hpart12 (Typing_env.next_binding_time t2)); reflexivity
      | apply Hpart12 ].
  - exact Hpart13.
  - exact Hpart14.
  - exact Hpart15.
  - exact Hpart16.
  - cbn. rewrite Hpart17. reflexivity.
  - exact Hpart18.
Qed.


(* ======================================================================== *)
(* The definition of a symbol                                               *)
(* ======================================================================== *)

(* [among] is membership in the list. *)
Lemma among_iff (s : symbol) (l : list symbol) :
  among s l = true <-> s ∈ l.
Proof.
  unfold among. rewrite existsb_exists. split.
  - intros (s' & Hin & Heq). apply Pos.eqb_eq in Heq. subst s'. exact Hin.
  - intros Hin. exists s. split; [ exact Hin | apply Pos.eqb_refl ].
Qed.

(* Two lists with the same members answer the same [among]. *)
Lemma among_same (l1 l2 : list symbol) :
  (∀ s : symbol, s ∈ l1 <-> s ∈ l2) ->
  ∀ s : symbol, among s l1 = among s l2.
Proof.
  intros Hmembers s.
  destruct (among s l1) eqn:E1, (among s l2) eqn:E2; try reflexivity.
  - apply among_iff, Hmembers, among_iff in E1. congruence.
  - apply among_iff, Hmembers, among_iff in E2. congruence.
Qed.

(* Two lists that are a permutation of each other answer the same
   [among]. *)
Lemma among_perm (l1 l2 : list symbol) :
  Permutation l1 l2 -> ∀ s : symbol, among s l1 = among s l2.
Proof.
  intros Hperm. apply among_same. intros s. split;
    [ apply Permutation_in, Hperm
    | apply Permutation_in, Permutation_sym, Hperm ].
Qed.

(* The type that [Typing_env.find] answers after the definition of a
   symbol: for the symbol, the type before if it has an entry, and the
   type of a symbol with no equation if not; for every other name, the
   type before. *)
Lemma find_add_symbol_definition (t : Typing_env.t) (m : symbol) (n : name) :
  Typing_env.find (Typing_env.add_symbol_definition t m) n None
  = if name_eqb n (Name_symbol m)
    then
      match Keyed.lookup name_eqb n (Typing_env.names_to_types t) with
      | Some _ => Typing_env.find t n None
      | None => Some any_non_null_value
      end
    else Typing_env.find t n None.
Proof.
  destruct n as [v | s]; [ reflexivity | ].
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode',
    Typing_env.names_to_types.
  cbn.
  destruct (Keyed.lookup name_eqb (Name_symbol s)
              (Cached_level.names_to_types (Typing_env.just_after_level t)))
    as [[ty b] | ];
    destruct (Pos.eqb_spec s m) as [-> | Hne]; cbn;
    rewrite ?Pos.eqb_refl; reflexivity.
Qed.

(* Where a symbol has no entry, [Typing_env.find] answers the type of a
   symbol with no equation if it is defined, and nothing otherwise. *)
Lemma find_symbol_no_entry (t : Typing_env.t) (s : symbol) :
  Keyed.lookup name_eqb (Name_symbol s) (Typing_env.names_to_types t) = None ->
  Typing_env.find t (Name_symbol s) None
  = if among s (Typing_env.defined_symbols t)
    then Some any_non_null_value else None.
Proof.
  intros Hnone.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  rewrite Hnone. cbn.
  destruct (among s (Typing_env.defined_symbols t)); reflexivity.
Qed.

(* A symbol with an entry has a type that [Typing_env.find] answers. *)
Lemma find_symbol_entry (t : Typing_env.t) (s : symbol) e :
  Keyed.lookup name_eqb (Name_symbol s) (Typing_env.names_to_types t)
  = Some e ->
  Typing_env.find t (Name_symbol s) None <> None.
Proof.
  intros Hsome.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  rewrite Hsome. destruct e as [ty b]. cbn.
  destruct (Typing_env.is_bottom t); discriminate.
Qed.

Theorem add_symbol_definition_same_observations :
  add_symbol_definition_same_observations_statement.
Proof.
  intros P t1 t2 m Hsame. unfold_same_observations_in Hsame.
  destruct Hsame as (Hpart1 & Hpart2 & Hpart3 & Hpart4 & Hpart5 & Hpart6 &
    Hpart7 & Hpart8 & Hpart9 & Hpart10 & Hpart11 & Hpart12 & Hpart13 & Hpart14
    & Hpart15 & Hpart16 & Hpart17 & Hpart18).
  split_same_observations.
  - intros n HP. rewrite !find_add_symbol_definition.
    destruct (name_eqb n (Name_symbol m)) eqn:Hn; [ | apply Hpart1, HP ].
    apply name_eqb_eq in Hn. subst n.
    pose proof (Hpart1 (Name_symbol m) HP) as Hm.
    destruct (Keyed.lookup name_eqb (Name_symbol m)
                (Typing_env.names_to_types t1)) eqn:L1,
      (Keyed.lookup name_eqb (Name_symbol m)
         (Typing_env.names_to_types t2)) eqn:L2.
    + exact Hm.
    + (* No entry on the right: the type found on the left is that of
         a defined symbol. *)
      rewrite (find_symbol_no_entry t2 m L2) in Hm.
      destruct (among m (Typing_env.defined_symbols t2));
        [ exact Hm | exfalso; exact (find_symbol_entry t1 m _ L1 Hm) ].
    + rewrite (find_symbol_no_entry t1 m L1) in Hm.
      destruct (among m (Typing_env.defined_symbols t1));
        [ exact Hm
        | exfalso; exact (find_symbol_entry t2 m _ L2 (eq_sym Hm)) ].
    + reflexivity.
  - exact Hpart2.
  - intros [v | s] HP; [ exact (Hpart3 (Name_var v) HP) | reflexivity ].
  - intros [v | s] HP; [ exact (Hpart4 (Name_var v) HP) | reflexivity ].
  - exact Hpart5.
  - exact Hpart6.
  - exact Hpart7.
  - exact Hpart8.
  - exact Hpart9.
  - exact Hpart10.
  - exact Hpart11.
  - exact Hpart12.
  - exact Hpart13.
  - cbn. apply perm_skip. exact Hpart14.
  - exact Hpart15.
  - exact Hpart16.
  - exact Hpart17.
  - exact Hpart18.
Qed.


(* ======================================================================== *)
(* The type of a name replaced                                              *)
(* ======================================================================== *)

(* [Typing_env.replace_equation] keeps the aliases. *)
Lemma aliases_replace_equation (t : Typing_env.t) (n : name)
    (ty : flambda_type) :
  Typing_env.aliases (Typing_env.replace_equation t n ty)
  = Typing_env.aliases t.
Proof.
  destruct n as [x | s]; [ | reflexivity ].
  unfold Typing_env.replace_equation, Cached_level.replace_variable_binding.
  cbn. destruct (Keyed.lookup _ _ _) as [[ty0 b] | ]; reflexivity.
Qed.

(* [Typing_env.replace_equation] keeps every canonical element. *)
Lemma canonical_replace_equation (t : Typing_env.t) (n : name)
    (ty : flambda_type) (s : simple) :
  Typing_env.get_canonical_simple_ignoring_name_mode
    (Typing_env.replace_equation t n ty) s
  = Typing_env.get_canonical_simple_ignoring_name_mode t s.
Proof.
  unfold Typing_env.get_canonical_simple_ignoring_name_mode.
  rewrite aliases_replace_equation. reflexivity.
Qed.

(* [Typing_env.replace_equation] keeps the aliases of the canonical
   element of every name. *)
Lemma aliases_of_canonical_replace_equation (t : Typing_env.t) (n : name)
    (ty : flambda_type) (n' : name) :
  aliases_of_canonical_element_of (Typing_env.replace_equation t n ty) n'
  = aliases_of_canonical_element_of t n'.
Proof.
  unfold aliases_of_canonical_element_of.
  rewrite aliases_replace_equation, canonical_replace_equation.
  reflexivity.
Qed.

(* A variable has an entry exactly where [Typing_env.find] answers
   something for it. *)
Lemma variable_entry_find (t : Typing_env.t) (x : variable) :
  Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types t) = None
  <-> Typing_env.find t (Name_var x) None = None.
Proof.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  destruct (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types t))
    as [[ty b] | ]; cbn.
  - destruct (Typing_env.is_bottom t); split; discriminate.
  - split; reflexivity.
Qed.

(* The type that [Typing_env.find] answers after the type of a variable
   is replaced: the new type for the variable, if it has an entry, and
   the type before otherwise and for every other name. *)
Lemma find_replace_variable (t : Typing_env.t) (x : variable)
    (ty : flambda_type) (n : name) (ko : option flambda_kind) :
  Typing_env.find (Typing_env.replace_equation t (Name_var x) ty) n ko
  = match Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types t)
    with
    | Some _ =>
      if name_eqb n (Name_var x)
      then
        if Typing_env.check_optional_kind_matches ty ko
        then
          Some (if Typing_env.is_bottom t then bottom (kind ty) else ty)
        else None
      else Typing_env.find t n ko
    | None => Typing_env.find t n ko
    end.
Proof.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode',
    Typing_env.replace_equation, Cached_level.replace_variable_binding,
    Typing_env.names_to_types.
  cbn.
  destruct (Keyed.lookup name_eqb (Name_var x)
              (Cached_level.names_to_types (Typing_env.just_after_level t)))
    as [[ty0 b] | ]; [ | reflexivity ].
  cbn.
  destruct (name_eqb n (Name_var x)); [ | reflexivity ].
  destruct (Typing_env.check_optional_kind_matches ty ko);
    [ destruct (Typing_env.is_bottom t) | ]; reflexivity.
Qed.

(* The type that [Typing_env.find] answers after the type of a symbol is
   replaced: the new type for the symbol, and the type before for
   every other name. *)
Lemma find_replace_symbol (t : Typing_env.t) (s : symbol)
    (ty : flambda_type) (n : name) (ko : option flambda_kind) :
  Typing_env.find (Typing_env.replace_equation t (Name_symbol s) ty) n ko
  = if name_eqb n (Name_symbol s)
    then
      if Typing_env.check_optional_kind_matches ty ko
      then Some (if Typing_env.is_bottom t then bottom (kind ty) else ty)
      else None
    else Typing_env.find t n ko.
Proof.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  cbn.
  destruct (name_eqb n (Name_symbol s)); [ | reflexivity ].
  destruct (Typing_env.check_optional_kind_matches ty ko);
    [ destruct (Typing_env.is_bottom t) | ]; reflexivity.
Qed.

(* The replacement keeps the binding time and the name mode that every
   name has. *)
Lemma btm_replace_equation (t : Typing_env.t) (n : name)
    (ty : flambda_type) (n' : name) :
  Typing_env.binding_time_and_mode (Typing_env.replace_equation t n ty) n'
  = Typing_env.binding_time_and_mode t n'.
Proof.
  destruct n' as [v | s']; [ | reflexivity ].
  unfold Typing_env.binding_time_and_mode,
    Typing_env.find_with_binding_time_and_mode,
    Typing_env.find_with_binding_time_and_mode',
    Typing_env.replace_equation, Typing_env.names_to_types.
  destruct n as [x | s]; [ | reflexivity ].
  unfold Cached_level.replace_variable_binding.
  cbn.
  destruct (Keyed.lookup name_eqb (Name_var x)
              (Cached_level.names_to_types (Typing_env.just_after_level t)))
    as [[ty0 b] | ] eqn:Hentry; [ | reflexivity ].
  cbn.
  destruct (Pos.eqb_spec v x) as [-> | Hne]; [ | reflexivity ].
  rewrite Hentry.
  destruct (Typing_env.is_bottom t); reflexivity.
Qed.

(* The equations of the current level after the type of a name is
   replaced: the new type for the name, or none if it is obviously
   unknown, and the equations before for every other name. *)
Lemma lookup_equations_replace (t : Typing_env.t) (n : name)
    (ty : flambda_type) (k : name) :
  Keyed.lookup name_eqb k
    (Typing_env_level.equations
       (Typing_env.One_level.level
          (Typing_env.current_level (Typing_env.replace_equation t n ty))))
  = if name_eqb k n
    then if is_obviously_unknown ty then None else Some ty
    else
      Keyed.lookup name_eqb k
        (Typing_env_level.equations
           (Typing_env.One_level.level (Typing_env.current_level t))).
Proof.
  unfold Typing_env.replace_equation, Typing_env_level.add_or_replace_equation.
  cbn.
  destruct (is_obviously_unknown ty); cbn;
    [ rewrite (keyed_lookup_unbind name name_eqb name_eqb_eq) | ];
    destruct (name_eqb k n); reflexivity.
Qed.

Theorem replace_equation_same_observations :
  replace_equation_same_observations_statement.
Proof.
  intros P t1 t2 n ty Hsame. unfold_same_observations_in Hsame.
  destruct Hsame as (Hpart1 & Hpart2 & Hpart3 & Hpart4 & Hpart5 & Hpart6 &
    Hpart7 & Hpart8 & Hpart9 & Hpart10 & Hpart11 & Hpart12 & Hpart13 & Hpart14
    & Hpart15 & Hpart16 & Hpart17 & Hpart18).
  split_same_observations.
  - intros n' Hn'. destruct n as [x | s].
    + rewrite !find_replace_variable.
      destruct (name_eqb n' (Name_var x)) eqn:Hname.
      * apply name_eqb_eq in Hname. subst n'.
        pose proof (variable_entry_find t1 x) as E1.
        pose proof (variable_entry_find t2 x) as E2.
        rewrite (Hpart1 (Name_var x) Hn') in E1.
        destruct (Keyed.lookup name_eqb (Name_var x)
                    (Typing_env.names_to_types t1)) eqn:L1,
          (Keyed.lookup name_eqb (Name_var x)
             (Typing_env.names_to_types t2)) eqn:L2.
        -- rewrite Hpart16. reflexivity.
        -- exfalso. pose proof (proj1 E2 eq_refl) as F.
           apply (proj2 E1) in F. discriminate F.
        -- exfalso. pose proof (proj1 E1 eq_refl) as F.
           apply (proj2 E2) in F. discriminate F.
        -- apply Hpart1, Hn'.
      * destruct (Keyed.lookup name_eqb (Name_var x)
                    (Typing_env.names_to_types t1)),
          (Keyed.lookup name_eqb (Name_var x)
             (Typing_env.names_to_types t2)); apply Hpart1, Hn'.
    + rewrite !find_replace_symbol, Hpart16.
      destruct (name_eqb n' (Name_symbol s));
        [ reflexivity | apply Hpart1, Hn' ].
  - intros n' Hn'. rewrite !canonical_replace_equation. apply Hpart2, Hn'.
  - intros n' Hn'. rewrite !btm_replace_equation. apply Hpart3, Hn'.
  - intros n' Hn'. rewrite !btm_replace_equation. apply Hpart4, Hn'.
  - intros n' Hn'. rewrite !aliases_of_canonical_replace_equation.
    apply Hpart5, Hn'.
  - rewrite !aliases_replace_equation. exact Hpart6.
  - rewrite !aliases_replace_equation. exact Hpart7.
  - rewrite !aliases_replace_equation. exact Hpart8.
  - exact Hpart9.
  - intros k. rewrite !lookup_equations_replace.
    destruct (name_eqb k n); [ reflexivity | apply Hpart10 ].
  - intros v. unfold Typing_env.replace_equation,
      Typing_env_level.add_or_replace_equation.
    destruct (is_obviously_unknown ty); exact (Hpart11 v).
  - intros b. unfold Typing_env.replace_equation,
      Typing_env_level.add_or_replace_equation.
    destruct (is_obviously_unknown ty); exact (Hpart12 b).
  - exact Hpart13.
  - exact Hpart14.
  - exact Hpart15.
  - exact Hpart16.
  - exact Hpart17.
  - exact Hpart18.
Qed.


(* ======================================================================== *)
(* The code age relation                                                    *)
(* ======================================================================== *)

Theorem add_to_code_age_relation_same_observations :
  add_to_code_age_relation_same_observations_statement.
Proof.
  intros P t1 t2 new_code_id old_code_id Hsame.
  unfold_same_observations_in Hsame.
  destruct Hsame as (Hpart1 & Hpart2 & Hpart3 & Hpart4 & Hpart5 & Hpart6 &
    Hpart7 & Hpart8 & Hpart9 & Hpart10 & Hpart11 & Hpart12 & Hpart13 & Hpart14
    & Hpart15 & Hpart16 & Hpart17 & Hpart18).
  split_same_observations; try assumption.
  cbn. rewrite Hpart15. reflexivity.
Qed.


(* ======================================================================== *)
(* The least binding time                                                   *)
(* ======================================================================== *)

Theorem min_binding_time_kept : min_binding_time_kept_statement.
Proof.
  split; [ reflexivity | ].
  split; [ intros; reflexivity | ].
  split; [ intros; reflexivity | ].
  split; [ intros; reflexivity | ].
  split; [ intros; reflexivity | ].
  split; [ | intros; reflexivity ].
  intros t s1 s2 result Hadd.
  unfold Typing_env.add_alias in Hadd.
  destruct (Typing_env.aliases_add t s1 s2) as [answer | ];
    [ destruct answer | ]; try discriminate Hadd.
  injection Hadd as <-. reflexivity.
Qed.

(* ======================================================================== *)
(* A variable made an alias of a symbol                                     *)
(* ======================================================================== *)

(* Two sets of aliases that answer the same at every name have the
   same members. *)
Lemma mem_same (s1 s2 : Aliases.Aliases_of_canonical_element.t) (n : name) :
  same_lookups name_eqb s1 s2 ->
  Aliases.Aliases_of_canonical_element.mem s1 n
  = Aliases.Aliases_of_canonical_element.mem s2 n.
Proof.
  intros Hsame. unfold Aliases.Aliases_of_canonical_element.mem, Keyed.is_bound.
  rewrite Hsame. reflexivity.
Qed.

(* Two pairs of maps that answer the same give two concatenations that
   answer the same. *)
Lemma same_lookups_app {A : Type} (a1 a2 b1 b2 : Keyed.finite_map name A) :
  same_lookups name_eqb a1 a2 -> same_lookups name_eqb b1 b2 ->
  same_lookups name_eqb (a1 ++ b1) (a2 ++ b2).
Proof.
  intros Ha Hb k. rewrite !keyed_lookup_app, Ha, Hb. reflexivity.
Qed.

(* The sets of aliases of every simple agree where the two maps of sets
   agree. *)
Lemma get_aliases_same (a1 a2 : Aliases.t) :
  same_alias_sets_by_key name_eqb (Aliases.aliases_of_canonical_names a1)
    (Aliases.aliases_of_canonical_names a2) ->
  same_alias_sets_by_key const_eqb (Aliases.aliases_of_consts a1)
    (Aliases.aliases_of_consts a2) ->
  ∀ e : simple,
    same_lookups name_eqb (Aliases.get_aliases_of_canonical_element a1 e)
      (Aliases.get_aliases_of_canonical_element a2 e).
Proof.
  intros Hnames Hconsts e.
  destruct e as [x | s | c]; unfold Aliases.get_aliases_of_canonical_element;
    [ specialize (Hnames (Name_var x))
    | specialize (Hnames (Name_symbol s))
    | specialize (Hconsts c) ];
    first
      [ destruct
          (Keyed.lookup name_eqb _ (Aliases.aliases_of_canonical_names a1)),
          (Keyed.lookup name_eqb _ (Aliases.aliases_of_canonical_names a2))
      | destruct (Keyed.lookup const_eqb _ (Aliases.aliases_of_consts a1)),
          (Keyed.lookup const_eqb _ (Aliases.aliases_of_consts a2)) ];
    try contradiction;
    first [ exact Hnames | exact Hconsts | intros k; reflexivity ].
Qed.

(* Part 2 follows from part 6. *)
Lemma canonical_simple_of_canonical_elements (t1 t2 : Typing_env.t) :
  same_lookups name_eqb (Aliases.canonical_elements (Typing_env.aliases t1))
    (Aliases.canonical_elements (Typing_env.aliases t2)) ->
  ∀ n : name,
    Typing_env.get_canonical_simple_ignoring_name_mode t1 (simple_of_name n)
    = Typing_env.get_canonical_simple_ignoring_name_mode t2
        (simple_of_name n).
Proof.
  intros Hsame n.
  destruct n as [x | s]; cbn;
    unfold Aliases.get_canonical_ignoring_name_mode, Aliases.canonical; cbn;
    rewrite Hsame; reflexivity.
Qed.

(* Part 5 follows from parts 2, 7 and 8. *)
Lemma aliases_of_canonical_element_of_same (t1 t2 : Typing_env.t) :
  (∀ n : name,
     Typing_env.get_canonical_simple_ignoring_name_mode t1 (simple_of_name n)
     = Typing_env.get_canonical_simple_ignoring_name_mode t2
         (simple_of_name n)) ->
  same_alias_sets_by_key name_eqb
    (Aliases.aliases_of_canonical_names (Typing_env.aliases t1))
    (Aliases.aliases_of_canonical_names (Typing_env.aliases t2)) ->
  same_alias_sets_by_key const_eqb
    (Aliases.aliases_of_consts (Typing_env.aliases t1))
    (Aliases.aliases_of_consts (Typing_env.aliases t2)) ->
  ∀ n : name,
    same_lookups name_eqb (aliases_of_canonical_element_of t1 n)
      (aliases_of_canonical_element_of t2 n).
Proof.
  intros Hpart2 Hpart7 Hpart8 n. unfold aliases_of_canonical_element_of.
  rewrite Hpart2. apply get_aliases_same; assumption.
Qed.

(* The aliases after the demotion of [x] to [Symbol m], with [mode] the
   name mode recorded for [x]. *)
Definition demoted_to_symbol (al : Aliases.t) (x : variable) (m : symbol)
    (mode : Name_mode.t) : Aliases.t :=
  let aliases_of_x := Aliases.get_aliases_of_canonical_element al (Var x) in
  Aliases.make
    ((Name_var x, Symbol m)
     :: map (fun alias => (alias, Symbol m))
          (Aliases.Aliases_of_canonical_element.all aliases_of_x)
     ++ Aliases.canonical_elements al)
    ((Name_symbol m,
      (Name_var x, mode)
      :: aliases_of_x ++ Aliases.get_aliases_of_canonical_element al (Symbol m))
     :: Keyed.unbind name_eqb (Name_var x)
          (Aliases.aliases_of_canonical_names al))
    (Aliases.aliases_of_consts al).

(* [Typing_env.add_alias] of [Var x] and [Symbol m], in one equation: the
   name mode recorded is the one stored for [x]. *)
Lemma add_alias_variable_symbol_eq (t : Typing_env.t) (x : variable)
    (m : symbol) :
  Typing_env.add_alias t (Var x) (Symbol m)
  = if Aliases.Aliases_of_canonical_element.mem
         (Aliases.get_aliases_of_canonical_element (Typing_env.aliases t)
            (Var x)
          ++ Aliases.get_aliases_of_canonical_element (Typing_env.aliases t)
               (Symbol m))
         (Name_var x)
    then None
    else
      Some
        (Ok
           {| Typing_env.canonical_element := Symbol m;
              Typing_env.demoted_name := Name_var x;
              Typing_env.add_alias_result_t :=
                Typing_env.with_aliases t
                  (demoted_to_symbol (Typing_env.aliases t) x m
                     (Aliases.compute_name_mode_unscoped
                        (Typing_env.names_to_types t) (Var x))) |}).
Proof.
  unfold Typing_env.add_alias, Typing_env.aliases_add, Aliases.add,
    Aliases.add0, Aliases.add_alias,
    Aliases.choose_canonical_element_to_be_demoted, Aliases.defined_earlier,
    Aliases.name_defined_earlier, Aliases.add_alias_between_canonical_elements.
  cbn [name_of_simple name_eqb name_is_symbol simple_equal andb orb negb].
  unfold Aliases.Aliases_of_canonical_element.add,
    Aliases.Aliases_of_canonical_element.union.
  destruct (Aliases.Aliases_of_canonical_element.mem _ (Name_var x));
    reflexivity.
Qed.

(* The canonical elements after the demotion of [x] to [Symbol m]: the
   symbol for [x] and for each alias of [x], and those before for
   every other name. *)
Lemma lookup_demoted_canonical (al : Aliases.t) (x : variable) (m : symbol)
    (mode : Name_mode.t) (n : name) :
  Keyed.lookup name_eqb n
    (Aliases.canonical_elements (demoted_to_symbol al x m mode))
  = if name_eqb n (Name_var x) then Some (Symbol m)
    else if Aliases.Aliases_of_canonical_element.mem
              (Aliases.get_aliases_of_canonical_element al (Var x)) n
    then Some (Symbol m)
    else Keyed.lookup name_eqb n (Aliases.canonical_elements al).
Proof.
  unfold demoted_to_symbol. cbn [Aliases.canonical_elements Keyed.lookup].
  destruct (name_eqb n (Name_var x)); [ reflexivity | ].
  rewrite keyed_lookup_app, lookup_constant_map, among_all.
  destruct (Aliases.Aliases_of_canonical_element.mem _ n); reflexivity.
Qed.

(* The parts 6, 7 and 8 of the aliases after, from those before and the
   name mode recorded. *)
Lemma demoted_to_symbol_same (al1 al2 : Aliases.t) (x : variable)
    (m : symbol) (mode : Name_mode.t) :
  same_lookups name_eqb (Aliases.canonical_elements al1)
    (Aliases.canonical_elements al2) ->
  same_alias_sets_by_key name_eqb (Aliases.aliases_of_canonical_names al1)
    (Aliases.aliases_of_canonical_names al2) ->
  same_alias_sets_by_key const_eqb (Aliases.aliases_of_consts al1)
    (Aliases.aliases_of_consts al2) ->
  same_lookups name_eqb
    (Aliases.canonical_elements (demoted_to_symbol al1 x m mode))
    (Aliases.canonical_elements (demoted_to_symbol al2 x m mode))
  ∧ same_alias_sets_by_key name_eqb
      (Aliases.aliases_of_canonical_names (demoted_to_symbol al1 x m mode))
      (Aliases.aliases_of_canonical_names (demoted_to_symbol al2 x m mode))
  ∧ same_alias_sets_by_key const_eqb
      (Aliases.aliases_of_consts (demoted_to_symbol al1 x m mode))
      (Aliases.aliases_of_consts (demoted_to_symbol al2 x m mode)).
Proof.
  intros Hpart6 Hpart7 Hpart8.
  pose proof (get_aliases_same al1 al2 Hpart7 Hpart8) as Hsets.
  split; [ | split ].
  - intros n. rewrite !lookup_demoted_canonical.
    rewrite (mem_same _ _ n (Hsets (Var x))), Hpart6. reflexivity.
  - intros k. unfold demoted_to_symbol.
    cbn [Aliases.aliases_of_canonical_names Keyed.lookup].
    destruct (name_eqb k (Name_symbol m)).
    + intros n. cbn [Keyed.lookup].
      destruct (name_eqb n (Name_var x)); [ reflexivity | ].
      apply same_lookups_app; [ apply Hsets | apply Hsets ].
    + rewrite !(keyed_lookup_unbind name name_eqb name_eqb_eq).
      destruct (name_eqb k (Name_var x)); [ exact I | exact (Hpart7 k) ].
  - exact Hpart8.
Qed.

(* The two sides agree on whether [Typing_env.add_alias] answers. It
   never answers [Bottom] or [Unknown] for a variable and a symbol. *)
Lemma add_alias_variable_symbol_agree (P : name -> Prop)
    (t1 t2 : Typing_env.t) (x : variable) (m : symbol) :
  same_observations_on P t1 t2 ->
  Aliases.Aliases_of_canonical_element.mem
    (Aliases.get_aliases_of_canonical_element (Typing_env.aliases t1) (Var x)
     ++ Aliases.get_aliases_of_canonical_element (Typing_env.aliases t1)
          (Symbol m))
    (Name_var x)
  = Aliases.Aliases_of_canonical_element.mem
      (Aliases.get_aliases_of_canonical_element (Typing_env.aliases t2)
         (Var x)
       ++ Aliases.get_aliases_of_canonical_element (Typing_env.aliases t2)
            (Symbol m))
      (Name_var x).
Proof.
  intros Hsame. unfold_same_observations_in Hsame.
  destruct Hsame as (_ & _ & _ & _ & _ & _ & Hpart7 & Hpart8 & _).
  pose proof (get_aliases_same _ _ Hpart7 Hpart8) as Hsets.
  apply mem_same. apply same_lookups_app; apply Hsets.
Qed.

(* The law of [Typing_env.add_alias] of a variable and a symbol, under
   the premise that the map from names to types holds one name mode for
   the variable on the two sides. *)
Lemma add_alias_variable_symbol_same_observations (P : name -> Prop)
    (t1 t2 : Typing_env.t) (x : variable) (m : symbol)
    (r1 : Typing_env.add_alias_result) :
  same_observations_on P t1 t2 ->
  Aliases.compute_name_mode_unscoped (Typing_env.names_to_types t1) (Var x)
  = Aliases.compute_name_mode_unscoped (Typing_env.names_to_types t2)
      (Var x) ->
  Typing_env.add_alias t1 (Var x) (Symbol m) = Some (Ok r1) ->
  ∃ r2 : Typing_env.add_alias_result,
    Typing_env.add_alias t2 (Var x) (Symbol m) = Some (Ok r2)
    ∧ Typing_env.demoted_name r2 = Typing_env.demoted_name r1
    ∧ Typing_env.canonical_element r2 = Typing_env.canonical_element r1
    ∧ same_observations_on P (Typing_env.add_alias_result_t r1)
        (Typing_env.add_alias_result_t r2).
Proof.
  intros Hsame Hmode Hadd.
  pose proof (add_alias_variable_symbol_agree P t1 t2 x m Hsame) as Hagree.
  rewrite add_alias_variable_symbol_eq in Hadd |- *.
  rewrite <- Hagree.
  destruct (Aliases.Aliases_of_canonical_element.mem _ (Name_var x));
    [ discriminate Hadd | ].
  injection Hadd as <-.
  eexists. split; [ reflexivity | ]. split; [ reflexivity | ].
  split; [ reflexivity | ].
  cbn [Typing_env.add_alias_result_t].
  rewrite <- Hmode.
  unfold_same_observations_in Hsame.
  destruct Hsame as (Hpart1 & Hpart2 & Hpart3 & Hpart4 & Hpart5 & Hpart6 &
    Hpart7 & Hpart8 & Hpart9 & Hpart10 & Hpart11 & Hpart12 & Hpart13 & Hpart14
    & Hpart15 & Hpart16 & Hpart17 & Hpart18).
  destruct (demoted_to_symbol_same (Typing_env.aliases t1)
              (Typing_env.aliases t2) x m
              (Aliases.compute_name_mode_unscoped
                 (Typing_env.names_to_types t1) (Var x)) Hpart6 Hpart7 Hpart8)
    as (Hpart6' & Hpart7' & Hpart8').
  assert (Hpart2' := canonical_simple_of_canonical_elements
                   (Typing_env.with_aliases t1
                      (demoted_to_symbol (Typing_env.aliases t1) x m
                         (Aliases.compute_name_mode_unscoped
                            (Typing_env.names_to_types t1) (Var x))))
                   (Typing_env.with_aliases t2
                      (demoted_to_symbol (Typing_env.aliases t2) x m
                         (Aliases.compute_name_mode_unscoped
                            (Typing_env.names_to_types t1) (Var x))))
                   Hpart6').
  split_same_observations.
  - exact Hpart1.
  - intros n _. exact (Hpart2' n).
  - exact Hpart3.
  - exact Hpart4.
  - intros n _.
    exact (aliases_of_canonical_element_of_same _ _ Hpart2' Hpart7' Hpart8' n).
  - exact Hpart6'.
  - exact Hpart7'.
  - exact Hpart8'.
  - exact Hpart9.
  - exact Hpart10.
  - exact Hpart11.
  - exact Hpart12.
  - exact Hpart13.
  - exact Hpart14.
  - exact Hpart15.
  - exact Hpart16.
  - exact Hpart17.
  - exact Hpart18.
Qed.

(* Where the least binding time is at most [Binding_time.earliest_var],
   the name mode that [Typing_env.binding_time_and_mode] answers for a
   variable is the one stored for it. *)
Lemma stored_mode_of_early_min (t : Typing_env.t) (x : variable) :
  (Typing_env.min_binding_time t <= Binding_time.earliest_var)%Z ->
  option_map Binding_time.With_name_mode.name_mode
    (Typing_env.binding_time_and_mode t (Name_var x))
  = option_map (fun e => Binding_time.With_name_mode.name_mode (snd e))
      (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types t)).
Proof.
  intros Hmin.
  unfold Typing_env.binding_time_and_mode,
    Typing_env.find_with_binding_time_and_mode,
    Typing_env.find_with_binding_time_and_mode'.
  destruct (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types t))
    as [[ty [bt nm]] | ]; [ | reflexivity ].
  cbn [Typing_env.check_optional_kind_matches].
  destruct (Typing_env.is_bottom t);
    cbn [option_map snd fst Binding_time.With_name_mode.name_mode];
    unfold Binding_time.With_name_mode.scoped_name_mode;
    cbn [Binding_time.With_name_mode.binding_time
      Binding_time.With_name_mode.name_mode];
    destruct (bt <? Binding_time.earliest_var)%Z eqn:Hlt; cbn [orb];
    try reflexivity;
    replace (Typing_env.min_binding_time t <=? bt)%Z with true
      by (symmetry; apply Z.leb_le; apply Z.ltb_ge in Hlt; lia);
    reflexivity.
Qed.

(* The name mode of a variable that the aliases compute, where every
   variable is in scope: that of its entry, or [In_types] if it has
   none. *)
Lemma compute_mode_of_lookup {A : Type}
    (nt : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (x : variable) :
  Aliases.compute_name_mode_unscoped nt (Var x)
  = match Keyed.lookup name_eqb (Name_var x) nt with
    | Some (_, b) => Binding_time.With_name_mode.name_mode b
    | None => Name_mode.in_types
    end.
Proof.
  unfold Aliases.compute_name_mode_unscoped,
    Aliases.binding_time_and_name_mode.
  destruct (Keyed.lookup name_eqb (Name_var x) nt) as [[a b] | ];
    reflexivity.
Qed.

Theorem add_alias_variable_symbol_early_min :
  add_alias_variable_symbol_early_min_statement.
Proof.
  intros P t1 t2 x m r1 Hsame Hx Hmin Hadd.
  apply (add_alias_variable_symbol_same_observations P t1 t2 x m r1 Hsame);
    [ | exact Hadd ].
  pose proof Hsame as Hsame'. unfold_same_observations_in Hsame'.
  destruct Hsame' as (_ & _ & Hpart3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & Hpart18).
  pose proof (Hpart3 (Name_var x) Hx) as Hmode.
  rewrite (stored_mode_of_early_min t1 x Hmin) in Hmode.
  rewrite Hpart18 in Hmin.
  rewrite (stored_mode_of_early_min t2 x Hmin) in Hmode.
  rewrite !compute_mode_of_lookup.
  destruct (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types t1))
    as [[a1 b1] | ],
    (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types t2))
    as [[a2 b2] | ];
    cbn in Hmode; try discriminate Hmode; [ | reflexivity ].
  injection Hmode as Hmode. exact Hmode.
Qed.


(* ======================================================================== *)
(* Without the premise on the least binding time                            *)
(* ======================================================================== *)

Theorem out_of_scope_same_observations :
  out_of_scope_same_observations_statement.
Proof.
  split_same_observations.
  all: try first [ reflexivity | apply Permutation_refl
                 | intros [[v | v | ] | s] _; reflexivity
                 | intros [[v | v | ] | s] _ k; reflexivity
                 | intros k; reflexivity ].
Qed.

(* [Typing_env.add_alias] answers a result on both sides. *)
Theorem out_of_scope_add_alias_answers :
  out_of_scope_add_alias_answers_statement.
Proof. intros mode. destruct mode; vm_compute; split; reflexivity. Qed.

(* The aliases of the symbol 1 record the variable 1 with the name mode
   that the map holds for it, which differs in the two results. *)
Lemma out_of_scope_after_aliases_differ :
  ~ same_alias_sets_by_key name_eqb
      (Aliases.aliases_of_canonical_names
         (Typing_env.aliases (after_alias_of_out_of_scope Name_mode.Normal)))
      (Aliases.aliases_of_canonical_names
         (Typing_env.aliases
            (after_alias_of_out_of_scope Name_mode.Phantom))).
Proof.
  intros Hsets.
  specialize (Hsets (Name_symbol 1%positive)).
  vm_compute in Hsets.
  specialize (Hsets (Name_var 1%positive)). vm_compute in Hsets.
  discriminate Hsets.
Qed.

(* At every property of names, the results do not have the same
   observations: part 7 does not depend on the property. *)
Theorem out_of_scope_after_differ : out_of_scope_after_differ_statement.
Proof.
  intros P Hsame.
  unfold_same_observations_in Hsame.
  destruct Hsame as (_ & _ & _ & _ & _ & _ & Hpart7 & _).
  exact (out_of_scope_after_aliases_differ Hpart7).
Qed.


(* ======================================================================== *)
(* Three lookups                                                            *)
(* ======================================================================== *)

(* The bottom type of a kind is of that kind. *)
Lemma kind_of_bottom (k : flambda_kind) : kind (bottom k) = k.
Proof. destruct k as [ | nk | | ]; [ | destruct nk | | ]; reflexivity. Qed.

(* [Typing_env.find] at a kind is [Typing_env.find] at no kind, kept if
   the type answered is of that kind. *)
Lemma find_at_kind (t : Typing_env.t) (n : name) (k : flambda_kind) :
  Typing_env.find t n (Some k)
  = match Typing_env.find t n None with
    | Some ty => if kind_eqb k (kind ty) then Some ty else None
    | None => None
    end.
Proof.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  destruct (Keyed.lookup name_eqb n (Typing_env.names_to_types t))
    as [[ty b] | ].
  - unfold Typing_env.check_optional_kind_matches. cbn.
    destruct (Typing_env.is_bottom t); cbn;
      [ rewrite kind_of_bottom | ];
      destruct (kind_eqb k (kind ty)); reflexivity.
  - destruct n as [v | s]; [ reflexivity | ].
    unfold Typing_env.check_optional_kind_matches. cbn.
    destruct (among s (Typing_env.defined_symbols t)); cbn;
      [ destruct (kind_eqb k Value) | ]; reflexivity.
Qed.

Theorem find_same_observations : find_same_observations_statement.
Proof.
  intros P t1 t2 n ko Hsame Hn.
  unfold_same_observations_in Hsame.
  destruct Hsame as (Hpart1 & _).
  destruct ko as [k | ];
    [ rewrite !find_at_kind, (Hpart1 n Hn); reflexivity | apply Hpart1, Hn ].
Qed.

(* [Typing_env.mem] at a variable, from the name mode that
   [Typing_env.binding_time_and_mode] answers for it. *)
Lemma mem_variable (mm : option Name_mode.t) (t : Typing_env.t)
    (v : variable) :
  Typing_env.mem mm t (Name_var v)
  = match option_map Binding_time.With_name_mode.name_mode
            (Typing_env.binding_time_and_mode t (Name_var v))
    with
    | None => false
    | Some name_mode =>
      match mm with
      | None => true
      | Some min_name_mode =>
        match Name_mode.compare_partial_order min_name_mode name_mode with
        | None => false
        | Some c => (c <=? 0)%Z
        end
      end
    end.
Proof.
  unfold Typing_env.mem, Typing_env.binding_time_and_mode,
    Typing_env.find_with_binding_time_and_mode,
    Typing_env.find_with_binding_time_and_mode'.
  destruct (Keyed.lookup name_eqb (Name_var v) (Typing_env.names_to_types t))
    as [[ty b] | ]; cbn; [ destruct (Typing_env.is_bottom t) | ];
    reflexivity.
Qed.

Theorem mem_same_observations : mem_same_observations_statement.
Proof.
  intros P t1 t2 mm n Hsame Hn. unfold_same_observations_in Hsame.
  destruct Hsame as (_ & _ & Hpart3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    Hpart14 & _).
  destruct n as [v | s].
  - rewrite !mem_variable, (Hpart3 _ Hn). reflexivity.
  - exact (among_perm _ _ Hpart14 s).
Qed.

Theorem mem_simple_same_observations : mem_simple_same_observations_statement.
Proof.
  intros P t1 t2 mm s Hsame Hs.
  destruct s as [x | sym | c]; [ | | reflexivity ];
    exact (mem_same_observations P t1 t2 mm _ Hsame (Hs _ eq_refl)).
Qed.

(* The binding time and the name mode of a simple, from parts 3 and 4. *)
Lemma btm_of_simple_same_observations (P : name -> Prop)
    (t1 t2 : Typing_env.t) (s : simple) :
  same_observations_on P t1 t2 ->
  (∀ n : name, name_of_simple s = Some n -> P n) ->
  Typing_env.binding_time_and_mode_of_simple t1 s
  = Typing_env.binding_time_and_mode_of_simple t2 s.
Proof.
  intros Hsame Hs.
  unfold_same_observations_in Hsame.
  destruct Hsame as (_ & _ & Hpart3 & Hpart4 & _).
  destruct s as [x | sym | c]; [ | reflexivity | reflexivity ].
  cbn [Typing_env.binding_time_and_mode_of_simple].
  specialize (Hpart3 (Name_var x) (Hs _ eq_refl)).
  specialize (Hpart4 (Name_var x) (Hs _ eq_refl)).
  destruct (Typing_env.binding_time_and_mode t1 (Name_var x)) as [[b1 m1] | ],
    (Typing_env.binding_time_and_mode t2 (Name_var x)) as [[b2 m2] | ];
    cbn in Hpart3, Hpart4; try discriminate; [ | reflexivity ].
  injection Hpart3 as ->. injection Hpart4 as ->. reflexivity.
Qed.

