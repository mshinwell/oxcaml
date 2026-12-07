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



(* Proofs of the statements of FlambdaExpandHeadAfterAliasSpec.v.
   Nothing here needs review.

   At the name mode of types every name mode is enough, so the
   canonical element that [expand_head] looks up is the one of the
   aliases, whatever the binding times. Afterwards that of [Var x] is
   [Symbol m]; if the aliases of [tenv] do not mention [x], that of
   every other simple is what it was and is not [Var x], and the types
   found for every name other than [x] are those of [tenv]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaExpandHead
  FlambdaMeetEnvAliasStepSpec FlambdaTypingEnvAfterAliasSpec
  FlambdaTypingEnvAfterAliasProofs FlambdaExpandHeadAfterAliasSpec.
Import ListNotations.

(* ======================================================================== *)
(* The canonical element at the name mode of types                          *)
(* ======================================================================== *)

(* The alias type of a simple is an alias of that simple. *)
Lemma after_alias_get_alias_opt_alias_type_of (k : flambda_kind)
    (s : simple) :
  get_alias_opt (alias_type_of k s) = Some s.
Proof.
  destruct k as [ | nk | | ]; [ | destruct nk | | ]; reflexivity.
Qed.

(* At the name mode of types, every name mode is enough: the canonical
   element is found, and no other alias is looked for. *)
Lemma get_canonical_element_exn_in_types {A : Type}
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (e : simple) (elt_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t) :
  Aliases.get_canonical_element_exn binding_time_resolver
    binding_times_and_modes t e elt_name_mode Name_mode.in_types
    min_binding_time
  = Some (canonical_element_of t e).
Proof.
  unfold Aliases.get_canonical_element_exn, canonical_element_of.
  destruct (Aliases.canonical t e) as [ | c ].
  - destruct elt_name_mode; reflexivity.
  - cbn. destruct (Aliases.compute_name_mode binding_times_and_modes c
                     min_binding_time); reflexivity.
Qed.

(* A simple that has a binding time and a name mode has, at the name
   mode of types, its canonical element. *)
Lemma get_canonical_simple_exn_in_types (tenv : Typing_env.t) (s : simple)
    (binding_time_and_mode : Binding_time.With_name_mode.t) :
  Typing_env.binding_time_and_mode_of_simple tenv s
  = Some binding_time_and_mode ->
  Typing_env.get_canonical_simple_exn tenv (Some Name_mode.in_types) None s
  = Some (Some (canonical_element_of (Typing_env.aliases tenv) s)).
Proof.
  intros Hbinding. unfold Typing_env.get_canonical_simple_exn.
  rewrite Hbinding. cbn [option_map].
  rewrite get_canonical_element_exn_in_types. reflexivity.
Qed.

(* ======================================================================== *)
(* Two environments that agree off a variable                               *)
(* ======================================================================== *)

(* Two environments that find the same for every name other than [x],
   that have the same least binding time, whose aliases give the same
   canonical element to every simple other than [Var x], and in the
   second of which no simple other than [Var x] has [Var x] for
   canonical element, expand alike every type that is not an alias of
   [Var x]. *)
Lemma expand_head_agree (tenv1 tenv2 : Typing_env.t) (x : variable)
    (ty : flambda_type) :
  (∀ (n : name) (kind_opt : option flambda_kind),
     n <> Name_var x ->
     Typing_env.find_with_binding_time_and_mode' tenv1 n kind_opt
     = Typing_env.find_with_binding_time_and_mode' tenv2 n kind_opt) ->
  Typing_env.min_binding_time tenv1 = Typing_env.min_binding_time tenv2 ->
  (∀ s : simple,
     s <> Var x ->
     canonical_element_of (Typing_env.aliases tenv1) s
     = canonical_element_of (Typing_env.aliases tenv2) s) ->
  (∀ s : simple,
     s <> Var x -> canonical_element_of (Typing_env.aliases tenv2) s <> Var x)
  ->
  get_alias_opt ty <> Some (Var x) ->
  expand_head tenv1 ty = expand_head tenv2 ty.
Proof.
  intros Hfind Hmin Hcanonical Hnot_variable Halias.
  unfold expand_head.
  destruct (get_alias_opt ty) as [s | ]; [ | reflexivity ].
  assert (Hs : s <> Var x) by congruence.
  assert (Hbinding :
    Typing_env.binding_time_and_mode_of_simple tenv1 s
    = Typing_env.binding_time_and_mode_of_simple tenv2 s).
  { destruct s as [y | sym | c];
      cbn [Typing_env.binding_time_and_mode_of_simple];
      [ | reflexivity | reflexivity ].
    unfold Typing_env.binding_time_and_mode,
      Typing_env.find_with_binding_time_and_mode.
    rewrite Hfind, Hmin; [ reflexivity | congruence ]. }
  destruct (Typing_env.binding_time_and_mode_of_simple tenv2 s)
    as [binding_time_and_mode | ] eqn:Hbinding2.
  - rewrite (get_canonical_simple_exn_in_types tenv1 s binding_time_and_mode)
      by exact Hbinding.
    rewrite (get_canonical_simple_exn_in_types tenv2 s binding_time_and_mode
               Hbinding2).
    cbv iota.
    rewrite (Hcanonical s Hs).
    pose proof (Hnot_variable s Hs) as Hc.
    destruct (canonical_element_of (Typing_env.aliases tenv2) s)
      as [y | sym | c]; unfold expand_head_of_alias_type; cbv beta zeta;
      [ | | reflexivity ];
      unfold Typing_env.find; rewrite Hfind;
      [ reflexivity | congruence | reflexivity | discriminate ].
  - unfold Typing_env.get_canonical_simple_exn.
    rewrite Hbinding, Hbinding2. reflexivity.
Qed.

(* ======================================================================== *)
(* Aliases that do not mention the variable                                 *)
(* ======================================================================== *)

(* Aliases that do not mention [x] list no alias of [Var x]. *)
Lemma unmentioned_no_aliases (t : Aliases.t) (x : variable) :
  ~ aliases_mention t (Name_var x) ->
  Aliases.get_aliases_of_canonical_element t (Var x) = [].
Proof.
  intros Hunmentioned.
  destruct (Aliases.get_aliases_of_canonical_element t (Var x))
    as [ | [n name_mode] rest] eqn:Haliases; [ reflexivity | ].
  exfalso. apply Hunmentioned. right. right. right. exists n.
  unfold listed_alias. cbn [simple_of_name]. rewrite Haliases.
  unfold Aliases.Aliases_of_canonical_element.mem, Keyed.is_bound.
  rewrite (keyed_lookup_head name_eqb name_eqb_eq). reflexivity.
Qed.

(* In aliases that do not mention [x], no simple other than [Var x] has
   [Var x] for canonical element. *)
Lemma unmentioned_canonical_not_variable (t : Aliases.t) (x : variable)
    (s : simple) :
  ~ aliases_mention t (Name_var x) ->
  s <> Var x ->
  canonical_element_of t s <> Var x.
Proof.
  intros Hunmentioned Hs.
  unfold canonical_element_of, Aliases.canonical.
  destruct (name_of_simple s) as [n | ]; [ | exact Hs ].
  destruct (Keyed.lookup name_eqb n (Aliases.canonical_elements t))
    as [c | ] eqn:Hlookup; [ | exact Hs ].
  intros ->. apply Hunmentioned. right. left. exists n. exact Hlookup.
Qed.

(* If the aliases of [tenv] do not mention [x], the canonical element of
   every simple other than [Var x] is afterwards what it was. *)
Lemma after_canonical_other (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (m : symbol) (result : Typing_env.add_alias_result)
    (s : simple) :
  Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
  ~ aliases_mention (Typing_env.aliases tenv) (Name_var x) ->
  s <> Var x ->
  canonical_element_of
    (Typing_env.aliases (env_after_alias_to_symbol result x k m)) s
  = canonical_element_of (Typing_env.aliases tenv) s.
Proof.
  intros Hadd Hunmentioned Hs.
  destruct (add_alias_variable_symbol tenv x m result Hadd)
    as (name_mode & _ & _ & Hresult).
  destruct (after_fields tenv x k m result Hadd) as [Haliases _].
  rewrite Haliases, Hresult.
  cbn [Typing_env.aliases Typing_env.with_aliases
    Typing_env.with_current_level Typing_env.just_after_level
    Cached_level.aliases Cached_level.with_aliases].
  rewrite (unmentioned_no_aliases _ x Hunmentioned).
  unfold canonical_element_of, Aliases.canonical.
  cbn [Aliases.canonical_elements Aliases.Aliases_of_canonical_element.all
    Keyed.domain Keyed.dedup map app].
  destruct s as [y | sym | c]; cbn [name_of_simple]; [ | | reflexivity ];
    rewrite (keyed_lookup_other name_eqb name_eqb_eq);
    [ reflexivity | congruence | reflexivity | discriminate ].
Qed.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Theorem after_alias_name_type_found : after_alias_name_type_found_statement.
Proof.
  intros tenv x k m result kind n Hadd Hother.
  unfold name_type_found.
  rewrite (after_find_other tenv x k m result Hadd n (Some kind) Hother).
  reflexivity.
Qed.

Theorem after_alias_expand_head : after_alias_expand_head_statement.
Proof.
  intros tenv x k m result after Hadd Hentry Hcanonical_m.
  unfold after in *. clear after.
  destruct (Keyed.lookup name_eqb (Name_var x)
              (Typing_env.names_to_types tenv))
    as [[ty binding_time_and_mode] | ] eqn:Hlookup;
    [ clear Hentry | contradiction ].
  assert (Hvariable :
    Typing_env.get_canonical_simple_exn
      (env_after_alias_to_symbol result x k m) (Some Name_mode.in_types) None
      (Var x)
    = Some (Some (Symbol m))).
  { rewrite (get_canonical_simple_exn_in_types _ (Var x)
               (Binding_time.With_name_mode.create
                  (Binding_time.With_name_mode.binding_time
                     binding_time_and_mode)
                  (Binding_time.With_name_mode.scoped_name_mode
                     binding_time_and_mode
                     (Typing_env.min_binding_time
                        (env_after_alias_to_symbol result x k m))))).
    - unfold canonical_element_of.
      rewrite (after_canonical_variable tenv x k m result Hadd).
      reflexivity.
    - unfold Typing_env.binding_time_and_mode_of_simple,
        Typing_env.binding_time_and_mode,
        Typing_env.find_with_binding_time_and_mode,
        Typing_env.find_with_binding_time_and_mode'.
      rewrite (after_alias_entry tenv x k m result ty binding_time_and_mode
                 Hadd Hlookup).
      cbn [Typing_env.check_optional_kind_matches].
      destruct (Typing_env.is_bottom _); reflexivity. }
  assert (Hsymbol :
    Typing_env.get_canonical_simple_exn
      (env_after_alias_to_symbol result x k m) (Some Name_mode.in_types) None
      (Symbol m)
    = Some (Some (Symbol m))).
  { rewrite (get_canonical_simple_exn_in_types _ (Symbol m)
               Binding_time.With_name_mode.symbols eq_refl).
    exact (f_equal (fun s => Some (Some s)) Hcanonical_m). }
  unfold expand_head.
  rewrite !after_alias_get_alias_opt_alias_type_of, Hvariable, Hsymbol.
  cbv iota. rewrite !after_alias_kind_alias_type_of.
  split; [ reflexivity | ].
  unfold expand_head_of_alias_type. cbv beta zeta.
  rewrite (after_find_other tenv x k m result Hadd (Name_symbol m) (Some k))
    by discriminate.
  reflexivity.
Qed.

Theorem after_alias_expand_head_other
    : after_alias_expand_head_other_statement.
Proof.
  intros tenv x k m result ty Hadd Hunmentioned Halias.
  destruct (after_fields tenv x k m result Hadd)
    as (_ & _ & _ & _ & _ & Hmin & _).
  apply (expand_head_agree _ tenv x ty); [ | exact Hmin | | | exact Halias ].
  - intros n kind_opt Hother.
    exact (after_find_with_binding_time_and_mode'_other tenv x k m result
             Hadd n kind_opt Hother).
  - intros s Hs. exact (after_canonical_other tenv x k m result s Hadd
                          Hunmentioned Hs).
  - intros s Hs. exact (unmentioned_canonical_not_variable _ x s
                          Hunmentioned Hs).
Qed.
