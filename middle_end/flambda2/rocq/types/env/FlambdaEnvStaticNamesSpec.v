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

   A renaming of symbols and code ids
   (FlambdaStaticNamesSpec.static_renaming) acts on a typing
   environment by FlambdaEnvRelabelSpec.relabel_typing_env. This file
   lists what the action moves in an environment.
   - [symbols_of_typing_env tenv]: the symbols that [tenv] defines;
     in each level, the symbols among the names that have an equation
     and the symbols of the type of each equation
     (FlambdaTypeStaticNamesSpec.symbols_of_type); in the types that
     it has for its names, the symbols among the names and the symbols
     of each type; and the symbols of its aliases
     (FlambdaEnvAliasesStaticNamesSpec.symbols_of_aliases).
   - [code_ids_of_typing_env tenv]: both code ids of each pair of its
     code age relation; and the code ids of the type of each equation
     of each level and of each type that it has for its names
     (FlambdaTypeStaticNamesSpec.code_ids_of_type).
   A symbol or a code id may be listed more than once, and those of an
   entry that is shadowed are listed too, as
   FlambdaEnvRenameSpec.typing_env_free_variables lists the variables
   written in an environment.

   What is stated, in this order. Each statement is of every
   environment.
   - Two renamings that move each symbol and each code id of an
     environment alike relabel the environment alike. So a renaming
     that fixes each of them leaves the environment as it is.
   - Two renamings that relabel an environment alike move each of its
     symbols and each of its code ids alike.
   - The symbols and the code ids of an environment relabelled are
     those of the environment, relabelled, in the same order.
   - The action of a renaming of variables
     (FlambdaEnvRenameSpec.rename_typing_env) leaves the two lists of
     an environment as they are.
   - [Typing_env.create] has no symbol and no code id.
   The proofs are in FlambdaEnvStaticNamesProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaNominalSpec FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaCodeAgeRelation FlambdaEnvAliases
  FlambdaTypingEnv FlambdaTypeRenameSpec FlambdaEnvRenameSpec
  FlambdaTypeRelabelSpec FlambdaEnvAliasesRelabelSpec FlambdaEnvRelabelSpec
  FlambdaTypeStaticNamesSpec FlambdaEnvAliasesStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The symbols and the code ids                                             *)
(* ======================================================================== *)

(* A level: the symbols among the names that have an equation, with
   the symbols of the type of each equation; and the code ids of the
   type of each equation. An equation that another shadows is counted
   too. *)
Definition symbols_of_level (level : Typing_env_level.t) : list symbol :=
  flat_map
    (fun equation =>
       symbols_of_name (fst equation) ++ symbols_of_type (snd equation))
    (Typing_env_level.equations level).

Definition code_ids_of_level (level : Typing_env_level.t) : list code_id :=
  flat_map (fun equation => code_ids_of_type (snd equation))
    (Typing_env_level.equations level).

(* The types that the environment has for its names, and its aliases:
   the symbols among the names, with the symbols of each type, then
   the symbols of the aliases; and the code ids of each type. *)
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

(* The environment: the symbols that it defines, then those of each
   earlier level, then those of the current level, then those of what
   it has after its current level ([symbols_of_cached_level]). *)
Definition symbols_of_typing_env (tenv : Typing_env.t) : list symbol :=
  Typing_env.defined_symbols tenv
  ++ flat_map
       (fun one_level =>
          symbols_of_level (Typing_env.One_level.level one_level))
       (Typing_env.prev_levels tenv)
  ++ symbols_of_level
       (Typing_env.One_level.level (Typing_env.current_level tenv))
  ++ symbols_of_cached_level (Typing_env.just_after_level tenv).

(* The environment: the code ids of its code age relation, then those
   of each earlier level, then those of the current level, then those
   of the types that it has after its current level. *)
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
(* The symbols and the code ids of an environment are a support             *)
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

(* So a renaming that fixes each symbol and each code id of an
   environment leaves the environment as it is. *)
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

(* The list of the symbols of an environment renamed by a renaming of
   variables is the list of the symbols of the environment. *)
Definition symbols_of_rename_typing_env_statement : Prop :=
  ∀ (rho : renaming) (tenv : Typing_env.t),
    symbols_of_typing_env (rename_typing_env rho tenv)
    = symbols_of_typing_env tenv.

(* The list of the code ids of an environment renamed by a renaming of
   variables is the list of the code ids of the environment. *)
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
