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


(* The symbols written in the structure of aliases of a typing environment.

   [symbols_of_aliases t] lists the symbols written in the structure [t], as
   [aliases_free_variables] (FlambdaEnvAliasesRenamingSpec.v) lists its
   variables. A symbol may be listed more than once, and the symbols of a
   shadowed binding are listed too. The structure holds no code id.
   [relabel_aliases] (FlambdaEnvAliasesRelabelSpec.v) relabels the structure:
   it applies to it a renaming of symbols and code ids ([static_renaming],
   FlambdaStaticNamesSpec.v).

   The statements, in this order:
   - two renamings that move each symbol of the structure alike relabel the
     structure alike, so a renaming that fixes each of them leaves the
     structure as it is;
   - two renamings that relabel the structure alike move each of its symbols
     alike;
   - the symbols of the structure relabelled are its symbols relabelled, in
     the same order;
   - a renaming of variables ([rename_aliases],
     FlambdaEnvAliasesRenamingSpec.v) leaves the list of symbols as it is;
   - a symbol that the structure mentions ([aliases_mention],
     FlambdaEnvAliasesSpec.v) is among its symbols.
   The proofs are in FlambdaEnvAliasesStaticNamesProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaNominalSpec FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeRenameSpec FlambdaTypeRelabelSpec FlambdaTypeStaticNamesSpec
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesRenamingSpec
  FlambdaEnvAliasesRelabelSpec.
Import ListNotations.

(* ======================================================================== *)
(* The symbols                                                              *)
(* ======================================================================== *)

(* The symbols among the aliases of one canonical element. *)
Definition symbols_of_aliases_of_canonical_element
    (aliases : Aliases.Aliases_of_canonical_element.t) : list symbol :=
  flat_map (fun binding => symbols_of_name (fst binding)) aliases.

(* The symbols written in the structure: of each binding of the map
   of canonical elements, the name, then the simple; of each binding
   of the map from canonical names to their aliases, the name, then
   the aliases; of each binding of the map from constants to their
   aliases, the aliases. *)
Definition symbols_of_aliases (t : Aliases.t) : list symbol :=
  flat_map
    (fun binding =>
       symbols_of_name (fst binding) ++ symbols_of_simple (snd binding))
    (Aliases.canonical_elements t)
  ++ flat_map
       (fun binding =>
          symbols_of_name (fst binding)
          ++ symbols_of_aliases_of_canonical_element (snd binding))
       (Aliases.aliases_of_canonical_names t)
  ++ flat_map
       (fun binding => symbols_of_aliases_of_canonical_element (snd binding))
       (Aliases.aliases_of_consts t).

(* ======================================================================== *)
(* The symbols of the structure are a support                               *)
(* ======================================================================== *)

(* Two renamings that move each symbol of the structure alike relabel
   the structure alike. *)
Definition relabel_aliases_extensional_statement : Prop :=
  ∀ (r r' : static_renaming) (t : Aliases.t),
    (∀ s : symbol,
      s ∈ symbols_of_aliases t -> relabel_symbol r s = relabel_symbol r' s) ->
    relabel_aliases r t = relabel_aliases r' t.

(* A renaming that fixes each symbol of the structure leaves the structure
   as it is. *)
Definition relabel_aliases_fixes_statement : Prop :=
  ∀ (r : static_renaming) (t : Aliases.t),
    (∀ s : symbol, s ∈ symbols_of_aliases t -> relabel_symbol r s = s) ->
    relabel_aliases r t = t.

(* Two renamings that relabel the structure alike move each of its
   symbols alike. *)
Definition relabel_aliases_alike_statement : Prop :=
  ∀ (r r' : static_renaming) (t : Aliases.t),
    relabel_aliases r t = relabel_aliases r' t ->
    ∀ s : symbol,
      s ∈ symbols_of_aliases t -> relabel_symbol r s = relabel_symbol r' s.

(* ======================================================================== *)
(* What the two actions do to the list                                      *)
(* ======================================================================== *)

(* The symbols of the structure relabelled are the symbols of the
   structure, relabelled, in the same order. *)
Definition symbols_of_relabel_aliases_statement : Prop :=
  ∀ (r : static_renaming) (t : Aliases.t),
    symbols_of_aliases (relabel_aliases r t)
    = map (relabel_symbol r) (symbols_of_aliases t).

(* A renaming of variables leaves the list of the symbols of the structure
   as it is. *)
Definition symbols_of_rename_aliases_statement : Prop :=
  ∀ (rho : renaming) (t : Aliases.t),
    symbols_of_aliases (rename_aliases rho t) = symbols_of_aliases t.

(* ======================================================================== *)
(* The symbols that the structure mentions                                  *)
(* ======================================================================== *)

(* A symbol that the structure mentions is among its symbols. *)
Definition mentioned_symbol_statement : Prop :=
  ∀ (t : Aliases.t) (s : symbol),
    aliases_mention t (Name_symbol s) -> s ∈ symbols_of_aliases t.
