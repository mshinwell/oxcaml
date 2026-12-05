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


(* The functions that build a typing environment commute with a
   renaming of symbols and code ids.

   FlambdaEnvRelabelSpec.v has the action of a renaming of symbols and
   code ids (FlambdaStaticNamesSpec.static_renaming) on a typing
   environment ([relabel_typing_env]) and states what the environment
   relabelled answers. This file states that the action leaves
   [Typing_env.create] as it is and, for the other functions of
   [Typing_env] listed below, that the function applied to the
   environment relabelled and to its other arguments relabelled gives
   the result of the function, relabelled. A symbol and a code id
   among the arguments are relabelled; a variable, a kind and a name
   mode are kept. The file states also that the action keeps the
   variables of an environment. FlambdaEnvRenameSpec.v states, of a
   renaming of variables, the laws of [create], [with_aliases], the
   five functions that add a definition and [replace_equation].
   FlambdaEnvRelabelAliasSpec.v has the type of a simple in a term and
   the functions that add an alias.

   What is stated, in this order, each with no premise on the
   environment.
   - [Typing_env.create] is left as it is.
   - [Typing_env.with_aliases].
   - A definition: [add_variable_definition], [add_symbol_definition],
     [add_symbol_definitions], [add_definition] and
     [add_definitions_of_params].
   - [add_to_code_age_relation], with the new code id relabelled, and
     the older code id relabelled where there is one.
   - [replace_equation], with the name and the type relabelled.
   - The list of the variables written in a structure of aliases
     relabelled (FlambdaEnvAliasesRenamingSpec.aliases_free_variables)
     is the list of the variables written in the structure.
   - The list of the variables written in the environment relabelled
     (FlambdaEnvRenameSpec.typing_env_free_variables) is the list of
     the variables written in the environment.
   - The environment relabelled mentions a variable
     (FlambdaTypingEnvSpec.typing_env_mentions: it has a type for the
     variable, a type that it has for a name has the variable among
     its free variables, or its aliases mention the variable) if and
     only if the environment mentions it.
   The proofs are in FlambdaEnvRelabelFunctionsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaCodeAgeRelation FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypeRenameSpec
  FlambdaEnvAliasesRenamingSpec FlambdaEnvRenameSpec FlambdaTypeRelabelSpec
  FlambdaEnvAliasesRelabelSpec FlambdaEnvRelabelSpec.
Import ListNotations.

(* ======================================================================== *)
(* The environment at the start, and the aliases put in an environment      *)
(* ======================================================================== *)

(* The action leaves [Typing_env.create] as it is. *)
Definition create_relabelled_statement : Prop :=
  ∀ r : static_renaming,
    relabel_typing_env r Typing_env.create = Typing_env.create.

(* The environment relabelled, with a structure of aliases relabelled
   put in it, is the environment with the structure put in it,
   relabelled. *)
Definition with_aliases_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (aliases : Aliases.t),
    Typing_env.with_aliases (relabel_typing_env r tenv)
      (relabel_aliases r aliases)
    = relabel_typing_env r (Typing_env.with_aliases tenv aliases).

(* ======================================================================== *)
(* Definitions                                                              *)
(* ======================================================================== *)

(* A variable defined in the environment relabelled, at the same kind
   and name mode, gives the environment in which the variable is
   defined, relabelled. The variable is not moved. *)
Definition add_variable_definition_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (var : variable)
    (kind : flambda_kind) (name_mode : Name_mode.t),
    Typing_env.add_variable_definition (relabel_typing_env r tenv) var kind
      name_mode
    = relabel_typing_env r
        (Typing_env.add_variable_definition tenv var kind name_mode).

(* A symbol relabelled, defined in the environment relabelled, gives
   the environment in which the symbol is defined, relabelled. *)
Definition add_symbol_definition_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (sym : symbol),
    Typing_env.add_symbol_definition (relabel_typing_env r tenv)
      (relabel_symbol r sym)
    = relabel_typing_env r (Typing_env.add_symbol_definition tenv sym).

(* The symbols of a list, each relabelled, defined in the environment
   relabelled, give the environment in which the symbols of the list
   are defined, relabelled. *)
Definition add_symbol_definitions_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (syms : list symbol),
    Typing_env.add_symbol_definitions (relabel_typing_env r tenv)
      (map (relabel_symbol r) syms)
    = relabel_typing_env r (Typing_env.add_symbol_definitions tenv syms).

(* [Typing_env.add_definition] of a name relabelled, in the
   environment relabelled, at the same name mode and kind: it answers
   none where [Typing_env.add_definition] of the name in the
   environment answers none, and the environment that it answers,
   relabelled, where it answers one. *)
Definition add_definition_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (name : name)
    (name_mode : Name_mode.t) (kind : flambda_kind),
    Typing_env.add_definition (relabel_typing_env r tenv)
      (relabel_name r name) name_mode kind
    = option_map (relabel_typing_env r)
        (Typing_env.add_definition tenv name name_mode kind).

(* The parameters of a list, defined in the environment relabelled,
   give the environment in which the parameters are defined,
   relabelled. The list, of variables each with its kind, is the same
   on both sides: a variable and a kind are not moved. *)
Definition add_definitions_of_params_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t)
    (params : list (variable * flambda_kind)),
    Typing_env.add_definitions_of_params (relabel_typing_env r tenv) params
    = relabel_typing_env r (Typing_env.add_definitions_of_params tenv params).

(* ======================================================================== *)
(* The code age relation and an equation                                    *)
(* ======================================================================== *)

(* [Typing_env.add_to_code_age_relation] of the environment
   relabelled, the new code id relabelled and the older code id
   relabelled, where there is one, gives
   [Typing_env.add_to_code_age_relation] of the environment, the new
   code id and the older code id, where there is one, relabelled. *)
Definition add_to_code_age_relation_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (new_code_id : code_id)
    (old_code_id : option code_id),
    Typing_env.add_to_code_age_relation (relabel_typing_env r tenv)
      (relabel_code_id r new_code_id)
      (option_map (relabel_code_id r) old_code_id)
    = relabel_typing_env r
        (Typing_env.add_to_code_age_relation tenv new_code_id old_code_id).

(* [Typing_env.replace_equation] of the environment relabelled, the
   name relabelled and the type relabelled gives
   [Typing_env.replace_equation] of the environment, the name and the
   type, relabelled. *)
Definition replace_equation_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (name : name)
    (ty : flambda_type),
    Typing_env.replace_equation (relabel_typing_env r tenv)
      (relabel_name r name) (relabel_type r ty)
    = relabel_typing_env r (Typing_env.replace_equation tenv name ty).

(* ======================================================================== *)
(* The variables of an environment                                          *)
(* ======================================================================== *)

(* The list of the variables written in a structure of aliases
   relabelled is the list of the variables written in the
   structure. *)
Definition free_variables_relabel_aliases_statement : Prop :=
  ∀ (r : static_renaming) (t : Aliases.t),
    aliases_free_variables (relabel_aliases r t) = aliases_free_variables t.

(* The list of the variables written in the environment relabelled is
   the list of the variables written in the environment. *)
Definition free_variables_relabel_typing_env_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    typing_env_free_variables (relabel_typing_env r tenv)
    = typing_env_free_variables tenv.

(* The environment relabelled mentions a variable if and only if the
   environment mentions it. An environment mentions a variable where
   it has a type for the variable, a type that it has for a name has
   the variable among its free variables, or its aliases mention the
   variable. *)
Definition typing_env_mentions_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (x : variable),
    typing_env_mentions (relabel_typing_env r tenv) x
    <-> typing_env_mentions tenv x.
