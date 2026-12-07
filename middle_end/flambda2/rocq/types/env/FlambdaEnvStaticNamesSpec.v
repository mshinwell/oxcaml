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


(* The symbols and the code ids of a typing environment.

   A renaming of symbols and code ids ([static_renaming],
   FlambdaStaticNamesSpec.v) acts on a typing environment by
   [relabel_typing_env] (FlambdaEnvRelabelSpec.v).
   [symbols_of_typing_env] and [code_ids_of_typing_env] list what this
   action moves. As [typing_env_free_variables] (FlambdaEnvRenameSpec.v)
   does for variables, they may list a name more than once, and they
   include the names of entries that are shadowed.

   The statements say that, for every environment:
   - two renamings that move each of its symbols and code ids alike
     relabel it alike, so a renaming that fixes them leaves it as it is;
   - two renamings that relabel it alike move each of its symbols and
     code ids alike;
   - its symbols and code ids, once it is relabelled, are its symbols
     and code ids relabelled, in the same order;
   - a renaming of variables ([rename_typing_env],
     FlambdaEnvRenameSpec.v) leaves both lists as they are.
   They also say that [Typing_env.create] has no symbol and no code id.
   The proofs are in FlambdaEnvStaticNamesProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaNominalSpec FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaCodeAgeRelation FlambdaEnvAliases
  FlambdaTypingEnv FlambdaTypeRenameSpec FlambdaEnvRenameSpec
  FlambdaTypeRelabelSpec FlambdaEnvAliasesRelabelSpec FlambdaEnvRelabelSpec
  FlambdaTypeStaticNamesSpec FlambdaEnvAliasesStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The symbols and the code ids                                             *)
(* ======================================================================== *)

(* The symbols of a level are the symbols among the names that have an
   equation and those of the type of each equation; its code ids are those
   of the type of each equation. A shadowed equation counts too. *)
Definition symbols_of_level (level : Typing_env_level.t) : list symbol :=
  flat_map
    (fun equation =>
       symbols_of_name (fst equation) ++ symbols_of_type (snd equation))
    (Typing_env_level.equations level).

Definition code_ids_of_level (level : Typing_env_level.t) : list code_id :=
  flat_map (fun equation => code_ids_of_type (snd equation))
    (Typing_env_level.equations level).

(* The symbols of a [Cached_level.t], which holds the types of the names
   of an environment and its aliases, are the symbols among the names and
   those of each type, then those of the aliases. Its code ids are those
   of each type. *)
Definition symbols_of_cached_level (cached : Cached_level.t) : list symbol :=
  flat_map
    (fun binding =>
       symbols_of_name (fst binding) ++ symbols_of_type (fst (snd binding)))
    (Cached_level.names_to_types cached)
  ++ symbols_of_aliases (Cached_level.aliases cached).

Definition code_ids_of_cached_level (cached : Cached_level.t)
    : list code_id :=
  flat_map (fun binding => code_ids_of_type (fst (snd binding)))
    (Cached_level.names_to_types cached).

(* The code age relation: both code ids of each pair. *)
Definition code_ids_of_code_age_relation (relation : Code_age_relation.t)
    : list code_id :=
  flat_map (fun pair => [fst pair; snd pair]) relation.

(* The symbols of an environment: its [defined_symbols], then those of
   each earlier level, of the current level and of its
   [just_after_level]. *)
Definition symbols_of_typing_env (tenv : Typing_env.t) : list symbol :=
  Typing_env.defined_symbols tenv
  ++ flat_map
       (fun one_level =>
          symbols_of_level (Typing_env.One_level.level one_level))
       (Typing_env.prev_levels tenv)
  ++ symbols_of_level
       (Typing_env.One_level.level (Typing_env.current_level tenv))
  ++ symbols_of_cached_level (Typing_env.just_after_level tenv).

(* The code ids of an environment: those of its code age relation, then
   those of each earlier level, of the current level and of its
   [just_after_level]. *)
Definition code_ids_of_typing_env (tenv : Typing_env.t) : list code_id :=
  code_ids_of_code_age_relation (Typing_env.code_age_relation tenv)
  ++ flat_map
       (fun one_level =>
          code_ids_of_level (Typing_env.One_level.level one_level))
       (Typing_env.prev_levels tenv)
  ++ code_ids_of_level
       (Typing_env.One_level.level (Typing_env.current_level tenv))
  ++ code_ids_of_cached_level (Typing_env.just_after_level tenv).

(* ======================================================================== *)
(* Relabelling depends only on the symbols and the code ids                 *)
(* ======================================================================== *)

(* Two renamings that move each symbol and each code id of an
   environment alike relabel the environment alike. *)
Definition relabel_typing_env_extensional_statement : Prop :=
  ∀ (r r' : static_renaming) (tenv : Typing_env.t),
    (∀ s : symbol,
      s ∈ symbols_of_typing_env tenv ->
      relabel_symbol r s = relabel_symbol r' s) ->
    (∀ id : code_id,
      id ∈ code_ids_of_typing_env tenv ->
      relabel_code_id r id = relabel_code_id r' id) ->
    relabel_typing_env r tenv = relabel_typing_env r' tenv.

(* A renaming that fixes each symbol and each code id of an environment
   leaves the environment as it is. *)
Definition relabel_typing_env_fixes_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    (∀ s : symbol, s ∈ symbols_of_typing_env tenv -> relabel_symbol r s = s)
    ->
    (∀ id : code_id,
      id ∈ code_ids_of_typing_env tenv -> relabel_code_id r id = id) ->
    relabel_typing_env r tenv = tenv.

(* Two renamings that relabel an environment alike move each of its
   symbols and each of its code ids alike. *)
Definition relabel_typing_env_alike_statement : Prop :=
  ∀ (r r' : static_renaming) (tenv : Typing_env.t),
    relabel_typing_env r tenv = relabel_typing_env r' tenv ->
    (∀ s : symbol,
      s ∈ symbols_of_typing_env tenv ->
      relabel_symbol r s = relabel_symbol r' s)
    ∧ (∀ id : code_id,
        id ∈ code_ids_of_typing_env tenv ->
        relabel_code_id r id = relabel_code_id r' id).

(* ======================================================================== *)
(* What the two actions do to the lists                                     *)
(* ======================================================================== *)

(* The symbols of an environment relabelled are the symbols of the
   environment, relabelled, in the same order. *)
Definition symbols_of_relabel_typing_env_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    symbols_of_typing_env (relabel_typing_env r tenv)
    = map (relabel_symbol r) (symbols_of_typing_env tenv).

(* The code ids of an environment relabelled are the code ids of the
   environment, relabelled, in the same order. *)
Definition code_ids_of_relabel_typing_env_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    code_ids_of_typing_env (relabel_typing_env r tenv)
    = map (relabel_code_id r) (code_ids_of_typing_env tenv).

(* A renaming of variables leaves the list of the symbols of an
   environment as it is. *)
Definition symbols_of_rename_typing_env_statement : Prop :=
  ∀ (rho : renaming) (tenv : Typing_env.t),
    symbols_of_typing_env (rename_typing_env rho tenv)
    = symbols_of_typing_env tenv.

(* A renaming of variables leaves the list of the code ids of an
   environment as it is. *)
Definition code_ids_of_rename_typing_env_statement : Prop :=
  ∀ (rho : renaming) (tenv : Typing_env.t),
    code_ids_of_typing_env (rename_typing_env rho tenv)
    = code_ids_of_typing_env tenv.

(* ======================================================================== *)
(* The environment at the start                                             *)
(* ======================================================================== *)

(* [Typing_env.create] has no symbol and no code id. *)
Definition static_names_of_create_statement : Prop :=
  symbols_of_typing_env Typing_env.create = []
  ∧ code_ids_of_typing_env Typing_env.create = [].
