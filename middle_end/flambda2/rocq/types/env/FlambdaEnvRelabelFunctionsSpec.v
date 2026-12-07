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


(* Relabelling symbols and code ids commutes with typing environment updates.

   [relabel_typing_env] (FlambdaEnvRelabelSpec.v) is the action of a
   renaming of symbols and code ids ([static_renaming]) on a typing
   environment. The statements say that the action leaves
   [Typing_env.create] as it is, and that each other function of
   [Typing_env] below, applied to the environment relabelled and to its
   other arguments relabelled, gives its result relabelled. The symbols
   and code ids among the arguments are relabelled; the variables, kinds
   and name modes are not. The statements are about:
   - [Typing_env.create] and [Typing_env.with_aliases];
   - the functions that add a definition: [add_variable_definition],
     [add_symbol_definition], [add_symbol_definitions], [add_definition]
     and [add_definitions_of_params];
   - [add_to_code_age_relation] and [replace_equation];
   - the lists of the variables written in a structure of aliases and in
     an environment, and whether an environment mentions a variable
     ([typing_env_mentions]): whether it gives the variable a type, gives a
     name a type in which the variable is free, or has aliases that mention
     the variable. The action keeps these.
   FlambdaEnvRelabelAliasSpec.v states how adding an alias commutes with
   relabelling. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaNominalSpec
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

(* Putting a structure of aliases relabelled in the environment
   relabelled gives the result of putting the structure in the
   environment, relabelled. *)
Definition with_aliases_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (aliases : Aliases.t),
    Typing_env.with_aliases (relabel_typing_env r tenv)
      (relabel_aliases r aliases)
    = relabel_typing_env r (Typing_env.with_aliases tenv aliases).

(* ======================================================================== *)
(* Definitions                                                              *)
(* ======================================================================== *)

(* Defining a variable in the environment relabelled, at the same kind
   and name mode, gives the environment with the definition, relabelled. *)
Definition add_variable_definition_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (var : variable)
    (kind : flambda_kind) (name_mode : Name_mode.t),
    Typing_env.add_variable_definition (relabel_typing_env r tenv) var kind
      name_mode
    = relabel_typing_env r
        (Typing_env.add_variable_definition tenv var kind name_mode).

(* Defining a symbol relabelled in the environment relabelled gives the
   environment with the symbol defined, relabelled. *)
Definition add_symbol_definition_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (sym : symbol),
    Typing_env.add_symbol_definition (relabel_typing_env r tenv)
      (relabel_symbol r sym)
    = relabel_typing_env r (Typing_env.add_symbol_definition tenv sym).

(* Relabelling commutes with defining a list of symbols. *)
Definition add_symbol_definitions_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (syms : list symbol),
    Typing_env.add_symbol_definitions (relabel_typing_env r tenv)
      (map (relabel_symbol r) syms)
    = relabel_typing_env r (Typing_env.add_symbol_definitions tenv syms).

(* Defining a name relabelled in the environment relabelled, at the same
   name mode and kind, answers none where defining the name in the
   environment answers none, and otherwise that answer, relabelled. *)
Definition add_definition_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (name : name)
    (name_mode : Name_mode.t) (kind : flambda_kind),
    Typing_env.add_definition (relabel_typing_env r tenv)
      (relabel_name r name) name_mode kind
    = option_map (relabel_typing_env r)
        (Typing_env.add_definition tenv name name_mode kind).

(* Defining a list of parameters, each a variable with its kind, in the
   environment relabelled gives the environment with the parameters
   defined, relabelled. *)
Definition add_definitions_of_params_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t)
    (params : list (variable * flambda_kind)),
    Typing_env.add_definitions_of_params (relabel_typing_env r tenv) params
    = relabel_typing_env r (Typing_env.add_definitions_of_params tenv params).

(* ======================================================================== *)
(* The code age relation and an equation                                    *)
(* ======================================================================== *)

(* [Typing_env.add_to_code_age_relation] of the environment relabelled,
   with the new code id and the older code id, if any, relabelled, gives
   its result on the environment, relabelled. *)
Definition add_to_code_age_relation_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (new_code_id : code_id)
    (old_code_id : option code_id),
    Typing_env.add_to_code_age_relation (relabel_typing_env r tenv)
      (relabel_code_id r new_code_id)
      (option_map (relabel_code_id r) old_code_id)
    = relabel_typing_env r
        (Typing_env.add_to_code_age_relation tenv new_code_id old_code_id).

(* [Typing_env.replace_equation] of the environment relabelled, at the
   name and the type relabelled, gives its result on the environment,
   relabelled. *)
Definition replace_equation_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (name : name)
    (ty : flambda_type),
    Typing_env.replace_equation (relabel_typing_env r tenv)
      (relabel_name r name) (relabel_type r ty)
    = relabel_typing_env r (Typing_env.replace_equation tenv name ty).

(* ======================================================================== *)
(* The variables of an environment                                          *)
(* ======================================================================== *)

(* Relabelling a structure of aliases leaves the list of the variables
   written in it as it is ([aliases_free_variables]). *)
Definition free_variables_relabel_aliases_statement : Prop :=
  ∀ (r : static_renaming) (t : Aliases.t),
    aliases_free_variables (relabel_aliases r t) = aliases_free_variables t.

(* Relabelling an environment leaves the list of the variables written
   in it as it is ([typing_env_free_variables]). *)
Definition free_variables_relabel_typing_env_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    typing_env_free_variables (relabel_typing_env r tenv)
    = typing_env_free_variables tenv.

(* The environment relabelled mentions a variable if and only if the
   environment does ([typing_env_mentions], FlambdaTypingEnvSpec.v). *)
Definition typing_env_mentions_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (x : variable),
    typing_env_mentions (relabel_typing_env r tenv) x
    <-> typing_env_mentions tenv x.
