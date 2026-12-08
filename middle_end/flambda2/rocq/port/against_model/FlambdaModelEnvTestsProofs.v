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


(* The proofs of the statements of FlambdaModelEnvTestsSpec.v. Nothing
   here needs review but that each theorem has the statement of its
   name. This file names the model only, and it moves to the model
   with its Spec file. Nothing is assumed.

   Where the proofs come from. They are written for this file. They
   apply, by name, these lemmas and theorems of the model:
   - FlambdaTypingEnvInvariantProofs.for_all_names_b_iff (what a test
     that goes through a map of names decides) and
     typing_env_well_formed_iff;
   - FlambdaTypingEnvKindedProofs.simple_of_kind_name_iff;
   - FlambdaTypingEnvProofs.kind_bottom;
   - FlambdaPrimitiveLawsProofs.kind_eqb_eq;
   - FlambdaTypeGrammarProofs.name_eqb_eq and
     FlambdaContainerTypesProofs.keyed_lookup_in;
   - FlambdaTypeEqualProofs.type_equal_equivalence;
   - FlambdaSimplifyPruningProofs.types_fit_b_fits.
   One proof follows a proof of the model: [kind_of_name] goes through
   the cases of [Typing_env.find] in the order of
   FlambdaTypingEnvKindedProofs.simple_of_kind_name. The proofs of the
   three environments decide each closed fact by [vm_compute], and
   [wrong_kind_levels_agree] goes through the equations of the
   levels, as the model's
   FlambdaMeetParamsProofs.example_params_env_fits does. Those files
   of the model have the head of this one. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaPrimitiveLawsProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeEqualSpec FlambdaTypeEqualProofs
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaTypingEnv FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvKindedProofs FlambdaTypingEnvExamplesSpec
  FlambdaMeetSpec FlambdaSimplifyPruningSpec FlambdaSimplifyPruningProofs.
From SimplifyAgainstModel Require Import FlambdaModelEnvTestsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The kind of a [Simple]                                                   *)
(* ======================================================================== *)

Lemma kind_of_name (tenv : Typing_env.t) (n : name) (kind : flambda_kind) :
  option_map FlambdaTypeGrammar.kind (Typing_env.find tenv n None) = Some kind
  <-> simple_of_kind tenv (simple_of_name n) kind.
Proof.
  rewrite simple_of_kind_name_iff.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode',
    Typing_env.mem.
  destruct (Keyed.lookup name_eqb n (Typing_env.names_to_types tenv))
    as [[ty btm] | ] eqn:Hlookup.
  - cbn [Typing_env.check_optional_kind_matches]. split.
    + intros Hfound. left. exists ty, btm. split; [ reflexivity | ].
      destruct (Typing_env.is_bottom tenv); cbn [option_map fst] in Hfound;
        [ rewrite kind_bottom in Hfound | ]; congruence.
    + intros [[ty' [btm' [[= <- <-] <-]]] | [Hnone _]]; [ | discriminate ].
      destruct (Typing_env.is_bottom tenv); cbn [option_map fst];
        [ rewrite kind_bottom | ]; reflexivity.
  - destruct n as [x | sym].
    + cbn [option_map]. split; [ discriminate | ].
      intros [[ty [btm [Hsome _]]] | [_ [Hmem _]]]; discriminate.
    + cbn [Typing_env.check_optional_kind_matches]. rewrite andb_true_r.
      destruct (among sym (Typing_env.defined_symbols tenv)).
      * cbn [option_map Typing_env.initial_symbol_type fst].
        change (FlambdaTypeGrammar.kind any_non_null_value) with Value.
        split.
        -- intros [= <-]. right. repeat split; reflexivity.
        -- intros [[ty [btm [Hsome _]]] | [_ [_ ->]]];
             [ discriminate | reflexivity ].
      * cbn [option_map]. split; [ discriminate | ].
        intros [[ty [btm [Hsome _]]] | [_ [Hmem _]]]; discriminate.
Qed.

Theorem kind_of_simple_of_kind : kind_of_simple_of_kind_statement.
Proof.
  intros tenv s kind. destruct s as [x | sym | c].
  - exact (kind_of_name tenv (Name_var x) kind).
  - exact (kind_of_name tenv (Name_symbol sym) kind).
  - cbn [kind_of_simple simple_of_kind]. split; congruence.
Qed.

(* A name that is bound is of a kind. *)
Lemma bound_has_kind (tenv : Typing_env.t) (s : simple) :
  Typing_env.mem_simple None tenv s = true ->
  ∃ kind : flambda_kind, kind_of_simple tenv s = Some kind.
Proof.
  assert (Hname : ∀ n : name,
    Typing_env.mem None tenv n = true ->
    ∃ kind : flambda_kind,
      option_map FlambdaTypeGrammar.kind (Typing_env.find tenv n None)
      = Some kind).
  { intros n Hmem.
    unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
    unfold Typing_env.mem in Hmem.
    destruct (Keyed.lookup name_eqb n (Typing_env.names_to_types tenv))
      as [[ty btm] | ].
    - cbn [Typing_env.check_optional_kind_matches].
      destruct (Typing_env.is_bottom tenv); cbn [option_map fst];
        eexists; reflexivity.
    - destruct n as [x | sym]; [ discriminate | ].
      rewrite Hmem. cbn. eexists. reflexivity. }
  destruct s as [x | sym | c]; cbn [Typing_env.mem_simple kind_of_simple].
  - apply Hname.
  - apply Hname.
  - intros _. eexists. reflexivity.
Qed.

(* ======================================================================== *)
(* The levels agree with the types                                          *)
(* ======================================================================== *)

Theorem levels_agree_by_up_to : levels_agree_by_up_to_statement.
Proof.
  intros same tenv. unfold levels_agree_by, levels_agree_up_to.
  apply for_all_names_b_iff. intros n ty _. unfold equation_agrees_by.
  destruct (Keyed.lookup name_eqb n (Typing_env.names_to_types tenv))
    as [[ty' btm] | ].
  - split.
    + intros Hsame. exists ty', btm. split; [ reflexivity | exact Hsame ].
    + intros [ty'' [btm' [[= <- <-] Hsame]]]. exact Hsame.
  - split; [ discriminate | ].
    intros [ty'' [btm' [Hsome _]]]. discriminate.
Qed.

Theorem levels_agree_by_sound : levels_agree_by_sound_statement.
Proof.
  intros same tenv Hsame Htest n ty Hlookup.
  destruct (proj1 (levels_agree_by_up_to same tenv) Htest n ty Hlookup)
    as [ty' [btm [Hfound Hsame']]].
  apply Hsame in Hsame'. subst ty'. exists btm. exact Hfound.
Qed.

Theorem levels_agree_by_complete : levels_agree_by_complete_statement.
Proof.
  intros same tenv Hrefl Hagree. apply levels_agree_by_up_to.
  intros n ty Hlookup. destruct (Hagree n ty Hlookup) as [btm Hfound].
  exists ty, btm. split; [ exact Hfound | apply Hrefl ].
Qed.

Theorem levels_agree_type_eqb : levels_agree_type_eqb_statement.
Proof.
  intros tenv. apply levels_agree_by_complete.
  exact (proj1 type_equal_equivalence).
Qed.

(* ======================================================================== *)
(* The aliases are kinded                                                   *)
(* ======================================================================== *)

Lemma simple_of_name_of_simple (e : simple) (n : name) :
  name_of_simple e = Some n -> e = simple_of_name n.
Proof. destruct e; cbn; intros [= <-]; reflexivity. Qed.

Lemma name_of_simple_of_name (n : name) :
  name_of_simple (simple_of_name n) = Some n.
Proof. destruct n; reflexivity. Qed.

(* Where the test answers [true], the canonical element of a [Simple]
   of some kind is of that kind. *)
Lemma canonical_kind (tenv : Typing_env.t) (e : simple) (kind : flambda_kind) :
  aliases_kinded_b tenv = true ->
  simple_of_kind tenv e kind ->
  kind_of_simple tenv (canonical_element_of (Typing_env.aliases tenv) e)
  = Some kind.
Proof.
  intros Htest Hkind. unfold canonical_element_of, Aliases.canonical.
  destruct (name_of_simple e) as [n | ] eqn:Hname;
    [ | apply kind_of_simple_of_kind; exact Hkind ].
  destruct (Keyed.lookup name_eqb n
              (Aliases.canonical_elements (Typing_env.aliases tenv)))
    as [canonical_element | ] eqn:Hlookup;
    [ | apply kind_of_simple_of_kind; exact Hkind ].
  apply simple_of_name_of_simple in Hname. subst e.
  unfold aliases_kinded_b in Htest.
  rewrite (for_all_names_b_iff
             (fun n c => alias_kinded_b tenv n c = true)) in Htest;
    [ | intros; reflexivity ].
  specialize (Htest n canonical_element Hlookup).
  unfold alias_kinded_b in Htest.
  rewrite (proj2 (kind_of_simple_of_kind tenv (simple_of_name n) kind) Hkind)
    in Htest.
  destruct (kind_of_simple tenv canonical_element) as [kind' | ];
    [ | discriminate ].
  apply kind_eqb_eq in Htest. subst kind'. reflexivity.
Qed.

Theorem aliases_kinded_b_sound : aliases_kinded_b_sound_statement.
Proof.
  intros tenv Htest e e' kind kind' Haliased Hkind Hkind'.
  pose proof (canonical_kind tenv e kind Htest Hkind) as Hc.
  pose proof (canonical_kind tenv e' kind' Htest Hkind') as Hc'.
  unfold aliased in Haliased. rewrite Haliased in Hc. congruence.
Qed.

Theorem aliases_kinded_b_complete : aliases_kinded_b_complete_statement.
Proof.
  intros tenv Hwf Hkinded.
  apply typing_env_well_formed_iff in Hwf.
  destruct Hwf as [_ [_ [[Hcanonical _] [_ [Hknown _]]]]].
  unfold aliases_kinded_b.
  apply (for_all_names_b_iff (fun n c => alias_kinded_b tenv n c = true));
    [ intros; reflexivity | ].
  intros n canonical_element Hlookup. unfold alias_kinded_b.
  destruct (kind_of_simple tenv (simple_of_name n)) as [kind | ] eqn:Hkind;
    [ | reflexivity ].
  destruct (Hknown n canonical_element Hlookup) as [_ Hbound].
  destruct (bound_has_kind tenv canonical_element Hbound) as [kind' Hkind'].
  rewrite Hkind'. apply kind_eqb_eq.
  apply (Hkinded (simple_of_name n) canonical_element kind kind').
  - unfold aliased, canonical_element_of.
    pose proof (Hcanonical n canonical_element Hlookup) as Hc.
    unfold is_canonical in Hc. rewrite Hc.
    unfold Aliases.canonical. rewrite name_of_simple_of_name.
    unfold demoted_to in Hlookup. rewrite Hlookup. reflexivity.
  - apply kind_of_simple_of_kind. exact Hkind.
  - apply kind_of_simple_of_kind. exact Hkind'.
Qed.

(* ======================================================================== *)
(* Meets may be made                                                        *)
(* ======================================================================== *)

Theorem env_fits_b_fits : env_fits_b_fits_statement.
Proof.
  intros same tenv Hsame Htest. unfold env_fits_b in Htest.
  apply andb_true_iff in Htest. destruct Htest as [Htest Hfit].
  apply andb_true_iff in Htest. destruct Htest as [Htest Haliases].
  apply andb_true_iff in Htest. destruct Htest as [Hwf Hlevels].
  apply types_fit_b_fits.
  - split; [ exact Hwf | ].
    exact (levels_agree_by_sound same tenv Hsame Hlevels).
  - exact (aliases_kinded_b_sound tenv Haliases).
  - exact Hfit.
Qed.

(* ======================================================================== *)
(* Three environments                                                       *)
(* ======================================================================== *)

Theorem example_env_passes : example_env_passes_statement.
Proof.
  eexists. split; [ vm_compute; reflexivity | vm_compute; reflexivity ].
Qed.

(* The environment of [wrong_kind_env], named, so that each fact of it
   is closed. *)
Definition wrong_kind : Typing_env.t :=
  match wrong_kind_env with
  | Some tenv => tenv
  | None => Typing_env.create
  end.

Lemma wrong_kind_levels_agree : levels_agree wrong_kind.
Proof.
  intros n ty Hlookup.
  apply (keyed_lookup_in name_eqb name_eqb_eq) in Hlookup.
  vm_compute in Hlookup. destruct Hlookup.
Qed.

Lemma wrong_kind_not_kinded : ~ aliases_kinded wrong_kind.
Proof.
  intros Hkinded.
  assert (Htest : aliases_kinded_b wrong_kind = false)
    by (vm_compute; reflexivity).
  rewrite (aliases_kinded_b_complete wrong_kind) in Htest;
    [ discriminate | vm_compute; reflexivity | exact Hkinded ].
Qed.

Theorem wrong_kind_env_fails : wrong_kind_env_fails_statement.
Proof.
  exists wrong_kind.
  split; [ vm_compute; reflexivity | ].
  split;
    [ split; [ vm_compute; reflexivity | exact wrong_kind_levels_agree ] | ].
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split; [ exact wrong_kind_not_kinded | ].
  intros [_ [_ [[_ [Hkinded _]] _]]]. exact (wrong_kind_not_kinded Hkinded).
Qed.

Lemma stale_level_not_agree : ~ levels_agree stale_level_env.
Proof.
  intros Hagree. apply levels_agree_type_eqb in Hagree.
  vm_compute in Hagree. discriminate.
Qed.

Theorem stale_level_env_fails : stale_level_env_fails_statement.
Proof.
  split; [ vm_compute; reflexivity | ].
  split; [ apply aliases_kinded_b_sound; vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split; [ exact stale_level_not_agree | ].
  intros [[_ Hagree] _]. exact (stale_level_not_agree Hagree).
Qed.
