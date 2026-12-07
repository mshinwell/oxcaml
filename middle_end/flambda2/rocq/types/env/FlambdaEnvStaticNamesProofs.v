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



(* Proofs of the statements of FlambdaEnvStaticNamesSpec.v. Nothing
   here needs review.

   Each statement is proved field by field of the environment, from
   the statements of the same name on types
   (FlambdaTypeStaticNamesProofs.v) and on the aliases
   (FlambdaEnvAliasesStaticNamesProofs.v), carried to the lists of
   equations and of bindings by [map] and [flat_map]. Two renamings
   that relabel an environment alike move its lists alike, so they
   agree at each element of the lists. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaNominalSpec FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaCodeAgeRelation FlambdaEnvAliases
  FlambdaTypingEnv FlambdaTypeRenameSpec FlambdaTypeRenameProofs
  FlambdaEnvAliasesRenamingSpec FlambdaEnvRenameSpec FlambdaEnvRenameProofs
  FlambdaTypeRelabelSpec FlambdaTypeRelabelProofs
  FlambdaEnvAliasesRelabelSpec FlambdaEnvRelabelSpec FlambdaEnvRelabelProofs
  FlambdaTypeStaticNamesSpec FlambdaTypeStaticNamesProofs
  FlambdaEnvAliasesStaticNamesSpec FlambdaEnvAliasesStaticNamesProofs
  FlambdaEnvStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* Names                                                                    *)
(* ======================================================================== *)

Lemma symbols_of_relabel_name (r : static_renaming) (n : name) :
  symbols_of_name (relabel_name r n)
  = map (relabel_symbol r) (symbols_of_name n).
Proof. destruct n; reflexivity. Qed.

Lemma symbols_of_rename_name (rho : renaming) (n : name) :
  symbols_of_name (rename_name rho n) = symbols_of_name n.
Proof. destruct n; reflexivity. Qed.

(* ======================================================================== *)
(* Two renamings that agree on the symbols and the code ids                 *)
(* ======================================================================== *)

Section Alike.

Variables r r' : static_renaming.

Local Abbreviation symbols_agree :=
  (agree_on (relabel_symbol r) (relabel_symbol r')).
Local Abbreviation ids_agree :=
  (agree_on (relabel_code_id r) (relabel_code_id r')).

Lemma relabel_name_on_symbols (n : name) :
  symbols_agree (symbols_of_name n) -> relabel_name r n = relabel_name r' n.
Proof.
  destruct n as [x | s]; simpl; intros Hagree; [ reflexivity | ].
  rewrite (Hagree s); [ reflexivity | left; reflexivity ].
Qed.

Lemma relabel_level_alike (level : Typing_env_level.t) :
  symbols_agree (symbols_of_level level) ->
  ids_agree (code_ids_of_level level) ->
  relabel_level r level = relabel_level r' level.
Proof.
  unfold symbols_of_level, code_ids_of_level. intros Hsymbols Hids.
  unfold relabel_level. f_equal. apply map_bindings_alike.
  intros n ty Hin.
  pose proof (agree_on_flat_map _ _ _ _ _ Hsymbols Hin) as Hequation.
  simpl in Hequation.
  apply agree_on_app in Hequation as [Hsymbols_name Hsymbols_type].
  split; [ exact (relabel_name_on_symbols n Hsymbols_name) | ].
  apply (proj1 relabel_type_extensional);
    [ exact Hsymbols_type | exact (agree_on_flat_map _ _ _ _ _ Hids Hin) ].
Qed.

Lemma relabel_one_level_alike (one_level : Typing_env.One_level.t) :
  symbols_agree (symbols_of_level (Typing_env.One_level.level one_level)) ->
  ids_agree (code_ids_of_level (Typing_env.One_level.level one_level)) ->
  relabel_one_level r one_level = relabel_one_level r' one_level.
Proof.
  intros Hsymbols Hids. unfold relabel_one_level.
  rewrite (relabel_level_alike _ Hsymbols Hids). reflexivity.
Qed.

Lemma relabel_cached_level_alike (cached : Cached_level.t) :
  symbols_agree (symbols_of_cached_level cached) ->
  ids_agree (code_ids_of_cached_level cached) ->
  relabel_cached_level r cached = relabel_cached_level r' cached.
Proof.
  unfold symbols_of_cached_level, code_ids_of_cached_level.
  intros Hsymbols Hids.
  apply agree_on_app in Hsymbols as [Hsymbols_types Hsymbols_aliases].
  unfold relabel_cached_level.
  rewrite (relabel_aliases_extensional r r' _ Hsymbols_aliases). f_equal.
  apply map_bindings_alike. intros n [ty binding_time] Hin.
  pose proof (agree_on_flat_map _ _ _ _ _ Hsymbols_types Hin) as Hbinding.
  simpl in Hbinding.
  apply agree_on_app in Hbinding as [Hsymbols_name Hsymbols_type].
  split; [ exact (relabel_name_on_symbols n Hsymbols_name) | ].
  unfold relabel_binding. simpl. f_equal.
  apply (proj1 relabel_type_extensional);
    [ exact Hsymbols_type | exact (agree_on_flat_map _ _ _ _ _ Hids Hin) ].
Qed.

Lemma relabel_code_age_relation_alike (relation : Code_age_relation.t) :
  ids_agree (code_ids_of_code_age_relation relation) ->
  relabel_code_age_relation r relation = relabel_code_age_relation r' relation.
Proof.
  unfold code_ids_of_code_age_relation. intros Hids.
  unfold relabel_code_age_relation. apply map_ext_in. intros [id id'] Hin.
  pose proof (agree_on_flat_map _ _ _ _ _ Hids Hin) as Hpair.
  simpl in Hpair. apply agree_on_cons in Hpair as [Hfirst Hpair].
  apply agree_on_cons in Hpair as [Hsecond _]. simpl.
  rewrite Hfirst, Hsecond. reflexivity.
Qed.

Lemma relabel_typing_env_on_names (tenv : Typing_env.t) :
  symbols_agree (symbols_of_typing_env tenv) ->
  ids_agree (code_ids_of_typing_env tenv) ->
  relabel_typing_env r tenv = relabel_typing_env r' tenv.
Proof.
  unfold symbols_of_typing_env, code_ids_of_typing_env. intros Hsymbols Hids.
  apply agree_on_app in Hsymbols as [Hsymbols_defined Hsymbols].
  apply agree_on_app in Hsymbols as [Hsymbols_prev Hsymbols].
  apply agree_on_app in Hsymbols as [Hsymbols_current Hsymbols_cached].
  apply agree_on_app in Hids as [Hids_relation Hids].
  apply agree_on_app in Hids as [Hids_prev Hids].
  apply agree_on_app in Hids as [Hids_current Hids_cached].
  apply typing_env_ext; unfold relabel_typing_env; fields.
  - apply map_ext_in. exact Hsymbols_defined.
  - exact (relabel_code_age_relation_alike _ Hids_relation).
  - apply map_ext_in. intros one_level Hin.
    exact (relabel_one_level_alike one_level
             (agree_on_flat_map _ _ _ _ _ Hsymbols_prev Hin)
             (agree_on_flat_map _ _ _ _ _ Hids_prev Hin)).
  - exact (relabel_one_level_alike _ Hsymbols_current Hids_current).
  - exact (relabel_cached_level_alike _ Hsymbols_cached Hids_cached).
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

End Alike.

(* ======================================================================== *)
(* The lists of an environment relabelled                                   *)
(* ======================================================================== *)

Section Relabelled.

Variable r : static_renaming.

Lemma symbols_of_relabel_level (level : Typing_env_level.t) :
  symbols_of_level (relabel_level r level)
  = map (relabel_symbol r) (symbols_of_level level).
Proof.
  unfold symbols_of_level, relabel_level. level_fields.
  unfold Keyed.map_bindings. rewrite flat_map_map', map_flat_map'.
  apply flat_map_ext_in'. intros [n ty] _. simpl.
  rewrite map_app, (proj1 symbols_of_relabel_type), symbols_of_relabel_name.
  reflexivity.
Qed.

Lemma code_ids_of_relabel_level (level : Typing_env_level.t) :
  code_ids_of_level (relabel_level r level)
  = map (relabel_code_id r) (code_ids_of_level level).
Proof.
  unfold code_ids_of_level, relabel_level. level_fields.
  unfold Keyed.map_bindings. rewrite flat_map_map', map_flat_map'.
  apply flat_map_ext_in'. intros [n ty] _. simpl.
  apply (proj1 code_ids_of_relabel_type).
Qed.

Lemma symbols_of_relabel_one_level (one_level : Typing_env.One_level.t) :
  symbols_of_level (Typing_env.One_level.level (relabel_one_level r one_level))
  = map (relabel_symbol r)
      (symbols_of_level (Typing_env.One_level.level one_level)).
Proof. exact (symbols_of_relabel_level _). Qed.

Lemma code_ids_of_relabel_one_level (one_level : Typing_env.One_level.t) :
  code_ids_of_level
    (Typing_env.One_level.level (relabel_one_level r one_level))
  = map (relabel_code_id r)
      (code_ids_of_level (Typing_env.One_level.level one_level)).
Proof. exact (code_ids_of_relabel_level _). Qed.

Lemma symbols_of_relabel_prev_levels (levels : list Typing_env.One_level.t) :
  flat_map
    (fun one_level => symbols_of_level (Typing_env.One_level.level one_level))
    (map (relabel_one_level r) levels)
  = map (relabel_symbol r)
      (flat_map
         (fun one_level =>
            symbols_of_level (Typing_env.One_level.level one_level))
         levels).
Proof.
  rewrite flat_map_map', map_flat_map'. apply flat_map_ext_in'.
  intros one_level _. apply symbols_of_relabel_one_level.
Qed.

Lemma code_ids_of_relabel_prev_levels (levels : list Typing_env.One_level.t)
  :
  flat_map
    (fun one_level =>
       code_ids_of_level (Typing_env.One_level.level one_level))
    (map (relabel_one_level r) levels)
  = map (relabel_code_id r)
      (flat_map
         (fun one_level =>
            code_ids_of_level (Typing_env.One_level.level one_level))
         levels).
Proof.
  rewrite flat_map_map', map_flat_map'. apply flat_map_ext_in'.
  intros one_level _. apply code_ids_of_relabel_one_level.
Qed.

Lemma symbols_of_relabel_cached_level (cached : Cached_level.t) :
  symbols_of_cached_level (relabel_cached_level r cached)
  = map (relabel_symbol r) (symbols_of_cached_level cached).
Proof.
  unfold symbols_of_cached_level, relabel_cached_level.
  cbn [Cached_level.names_to_types Cached_level.aliases].
  rewrite symbols_of_relabel_aliases, map_app. f_equal.
  unfold Keyed.map_bindings. rewrite flat_map_map', map_flat_map'.
  apply flat_map_ext_in'. intros [n [ty binding_time]] _.
  unfold relabel_binding. simpl.
  rewrite map_app, (proj1 symbols_of_relabel_type), symbols_of_relabel_name.
  reflexivity.
Qed.

Lemma code_ids_of_relabel_cached_level (cached : Cached_level.t) :
  code_ids_of_cached_level (relabel_cached_level r cached)
  = map (relabel_code_id r) (code_ids_of_cached_level cached).
Proof.
  unfold code_ids_of_cached_level, relabel_cached_level.
  cbn [Cached_level.names_to_types].
  unfold Keyed.map_bindings. rewrite flat_map_map', map_flat_map'.
  apply flat_map_ext_in'. intros [n [ty binding_time]] _.
  unfold relabel_binding. simpl.
  apply (proj1 code_ids_of_relabel_type).
Qed.

Lemma code_ids_of_relabel_code_age_relation (relation : Code_age_relation.t)
  :
  code_ids_of_code_age_relation (relabel_code_age_relation r relation)
  = map (relabel_code_id r) (code_ids_of_code_age_relation relation).
Proof.
  unfold code_ids_of_code_age_relation, relabel_code_age_relation.
  rewrite flat_map_map', map_flat_map'. apply flat_map_ext_in'.
  intros [id id'] _. reflexivity.
Qed.

End Relabelled.

(* ======================================================================== *)
(* The lists of an environment renamed                                      *)
(* ======================================================================== *)

Section Renamed.

Variable rho : renaming.

Lemma symbols_of_rename_level (level : Typing_env_level.t) :
  symbols_of_level (rename_level rho level) = symbols_of_level level.
Proof.
  unfold symbols_of_level, rename_level. level_fields.
  unfold Keyed.map_bindings. rewrite flat_map_map'.
  apply flat_map_ext_in'. intros [n ty] _. simpl.
  rewrite (proj1 symbols_of_rename_type), symbols_of_rename_name.
  reflexivity.
Qed.

Lemma code_ids_of_rename_level (level : Typing_env_level.t) :
  code_ids_of_level (rename_level rho level) = code_ids_of_level level.
Proof.
  unfold code_ids_of_level, rename_level. level_fields.
  unfold Keyed.map_bindings. rewrite flat_map_map'.
  apply flat_map_ext_in'. intros [n ty] _. simpl.
  apply (proj1 code_ids_of_rename_type).
Qed.

Lemma symbols_of_rename_prev_levels (levels : list Typing_env.One_level.t) :
  flat_map
    (fun one_level => symbols_of_level (Typing_env.One_level.level one_level))
    (map (rename_one_level rho) levels)
  = flat_map
      (fun one_level =>
         symbols_of_level (Typing_env.One_level.level one_level))
      levels.
Proof.
  rewrite flat_map_map'. apply flat_map_ext_in'.
  intros one_level _. exact (symbols_of_rename_level _).
Qed.

Lemma code_ids_of_rename_prev_levels (levels : list Typing_env.One_level.t) :
  flat_map
    (fun one_level =>
       code_ids_of_level (Typing_env.One_level.level one_level))
    (map (rename_one_level rho) levels)
  = flat_map
      (fun one_level =>
         code_ids_of_level (Typing_env.One_level.level one_level))
      levels.
Proof.
  rewrite flat_map_map'. apply flat_map_ext_in'.
  intros one_level _. exact (code_ids_of_rename_level _).
Qed.

Lemma symbols_of_rename_cached_level (cached : Cached_level.t) :
  symbols_of_cached_level (rename_cached_level rho cached)
  = symbols_of_cached_level cached.
Proof.
  unfold symbols_of_cached_level, rename_cached_level.
  cbn [Cached_level.names_to_types Cached_level.aliases].
  rewrite symbols_of_rename_aliases. f_equal.
  unfold Keyed.map_bindings. rewrite flat_map_map'.
  apply flat_map_ext_in'. intros [n [ty binding_time]] _.
  unfold rename_binding. simpl.
  rewrite (proj1 symbols_of_rename_type), symbols_of_rename_name.
  reflexivity.
Qed.

Lemma code_ids_of_rename_cached_level (cached : Cached_level.t) :
  code_ids_of_cached_level (rename_cached_level rho cached)
  = code_ids_of_cached_level cached.
Proof.
  unfold code_ids_of_cached_level, rename_cached_level.
  cbn [Cached_level.names_to_types].
  unfold Keyed.map_bindings. rewrite flat_map_map'.
  apply flat_map_ext_in'. intros [n [ty binding_time]] _.
  unfold rename_binding. simpl.
  apply (proj1 code_ids_of_rename_type).
Qed.

End Renamed.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Theorem relabel_typing_env_extensional :
  relabel_typing_env_extensional_statement.
Proof. exact relabel_typing_env_on_names. Qed.

Theorem relabel_typing_env_fixes : relabel_typing_env_fixes_statement.
Proof.
  intros r tenv Hsymbols Hids.
  rewrite (relabel_typing_env_extensional r identity_static_renaming tenv);
    [ apply relabel_typing_env_identity | exact Hsymbols | exact Hids ].
Qed.

Theorem symbols_of_relabel_typing_env : symbols_of_relabel_typing_env_statement.
Proof.
  intros r tenv. unfold symbols_of_typing_env, relabel_typing_env. fields.
  rewrite symbols_of_relabel_prev_levels, symbols_of_relabel_one_level,
    symbols_of_relabel_cached_level, !map_app.
  reflexivity.
Qed.

Theorem code_ids_of_relabel_typing_env :
  code_ids_of_relabel_typing_env_statement.
Proof.
  intros r tenv. unfold code_ids_of_typing_env, relabel_typing_env. fields.
  rewrite code_ids_of_relabel_code_age_relation,
    code_ids_of_relabel_prev_levels, code_ids_of_relabel_one_level,
    code_ids_of_relabel_cached_level, !map_app.
  reflexivity.
Qed.

Theorem relabel_typing_env_alike : relabel_typing_env_alike_statement.
Proof.
  intros r r' tenv Hsame. split.
  - apply agree_on_of_map_eq.
    rewrite <- !symbols_of_relabel_typing_env, Hsame. reflexivity.
  - apply agree_on_of_map_eq.
    rewrite <- !code_ids_of_relabel_typing_env, Hsame. reflexivity.
Qed.

Theorem symbols_of_rename_typing_env : symbols_of_rename_typing_env_statement.
Proof.
  intros rho tenv. unfold symbols_of_typing_env, rename_typing_env. fields.
  rewrite symbols_of_rename_prev_levels, symbols_of_rename_cached_level.
  unfold rename_one_level. cbn [Typing_env.One_level.level].
  rewrite symbols_of_rename_level. reflexivity.
Qed.

Theorem code_ids_of_rename_typing_env : code_ids_of_rename_typing_env_statement.
Proof.
  intros rho tenv. unfold code_ids_of_typing_env, rename_typing_env. fields.
  rewrite code_ids_of_rename_prev_levels, code_ids_of_rename_cached_level.
  unfold rename_one_level. cbn [Typing_env.One_level.level].
  rewrite code_ids_of_rename_level. reflexivity.
Qed.

Theorem static_names_of_create : static_names_of_create_statement.
Proof. split; reflexivity. Qed.
