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


(* Typing a simple and adding an alias commute with renaming static names.

   The action of a renaming of symbols and code ids ([static_renaming],
   FlambdaStaticNamesSpec.v) on a typing environment is
   [relabel_typing_env] (FlambdaEnvRelabelSpec.v). This file states that
   [Typing_env.type_simple_in_term_exn], [Typing_env.aliases_add] and
   [Typing_env.add_alias] commute with this renaming. The proofs are in
   FlambdaEnvRelabelAliasProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaTypingEnv FlambdaTypeRenameSpec FlambdaTypeRelabelSpec
  FlambdaEnvAliasesRelabelSpec FlambdaEnvRelabelSpec
  FlambdaEnvAliasesRelabelAddSpec.
Import ListNotations.

(* ======================================================================== *)
(* The type of a simple in a term                                           *)
(* ======================================================================== *)

(* Relabelling the inputs relabels both the type and the simple returned by
   [Typing_env.type_simple_in_term_exn]. *)
Definition type_simple_in_term_exn_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t)
    (min_name_mode : option Name_mode.t) (simple : simple),
    Typing_env.type_simple_in_term_exn (relabel_typing_env r tenv)
      min_name_mode (relabel_simple r simple)
    = option_map
        (option_map
           (fun typed =>
              (relabel_type r (fst typed), relabel_simple r (snd typed))))
        (Typing_env.type_simple_in_term_exn tenv min_name_mode simple).

(* ======================================================================== *)
(* An alias                                                                 *)
(* ======================================================================== *)

(* Relabelling the environment and the two simples relabels the result of
   [Typing_env.aliases_add] ([relabel_add_result]). *)
Definition aliases_add_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t)
    (canonical_element1 canonical_element2 : simple),
    Typing_env.aliases_add (relabel_typing_env r tenv)
      (relabel_simple r canonical_element1)
      (relabel_simple r canonical_element2)
    = option_map (or_bottom_map (relabel_add_result r))
        (Typing_env.aliases_add tenv canonical_element1 canonical_element2).

(* The result of [Typing_env.add_alias], relabelled: the canonical
   element, the name that is demoted and the environment are each
   relabelled. *)
Definition relabel_add_alias_result (r : static_renaming)
    (result : Typing_env.add_alias_result) : Typing_env.add_alias_result :=
  {| Typing_env.canonical_element :=
       relabel_simple r (Typing_env.canonical_element result);
     Typing_env.demoted_name :=
       relabel_name r (Typing_env.demoted_name result);
     Typing_env.add_alias_result_t :=
       relabel_typing_env r (Typing_env.add_alias_result_t result) |}.

(* Relabelling the environment and the two simples relabels the result of
   [Typing_env.add_alias] by [relabel_add_alias_result]. *)
Definition add_alias_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t)
    (canonical_element1 canonical_element2 : simple),
    Typing_env.add_alias (relabel_typing_env r tenv)
      (relabel_simple r canonical_element1)
      (relabel_simple r canonical_element2)
    = option_map (or_unknown_or_bottom_map (relabel_add_alias_result r))
        (Typing_env.add_alias tenv canonical_element1 canonical_element2).
