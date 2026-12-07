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



(* [Aliases.get_canonical_element_exn] depends on list order in three examples.

   Each example has two structures of aliases that differ only in the
   order of the list of aliases of one canonical element. Each call is
   given that element with the name mode [In_types], asks for the name
   mode [Normal] and has the scope of the binding time 0, so the function
   does not answer the element. Two names are listed among its aliases,
   both with the name mode [Normal], and neither is earlier than the
   other in the order [Aliases.name_defined_earlier]. The function
   answers the one that is first in the list.
   FlambdaEnvAliasesEarliestUniqueSpec.v states where the answer does
   not depend on the order.

   The invariant of a structure is [aliases_well_formed]
   (FlambdaEnvAliasesSpec.v): [aliases_consistent],
   [canonical_elements_earliest] and [name_modes_recorded].
   - [earliest_symbol_of_variable_depends_on_order_statement]: two
     symbols, aliases of a variable.
   - [earliest_symbol_of_constant_depends_on_order_statement]: two
     symbols, aliases of a constant.
   - [earliest_variable_of_variable_depends_on_order_statement]: two
     variables with one binding time, aliases of a variable.
   The proofs are in FlambdaEnvAliasesOrderExampleProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The resolver and the map of the first two examples                       *)
(* ======================================================================== *)

(* This resolver gives every name the binding time and the name mode
   of a symbol. *)
Definition resolver_of_symbols (n : name) : Binding_time.With_name_mode.t :=
  Binding_time.With_name_mode.symbols.

(* This map of binding times has no entry. *)
Definition no_binding_times
    : Keyed.finite_map name (unit * Binding_time.With_name_mode.t) :=
  [].

(* The two lists have the symbols 1 and 2 with the name mode [Normal].
   They differ only in which symbol is first. *)
Definition symbol_1_first : Aliases.Aliases_of_canonical_element.t :=
  [(Name_symbol 1%positive, Name_mode.Normal);
   (Name_symbol 2%positive, Name_mode.Normal)].

Definition symbol_2_first : Aliases.Aliases_of_canonical_element.t :=
  [(Name_symbol 2%positive, Name_mode.Normal);
   (Name_symbol 1%positive, Name_mode.Normal)].

(* The two structures give every simple the same answer of
   [Aliases.canonical], and, for every simple, every name the same entry,
   or none, in the list of aliases that each has for it. *)
Definition same_canonical_and_aliases (t t' : Aliases.t) : Prop :=
  (∀ e : simple, Aliases.canonical t e = Aliases.canonical t' e)
  ∧ ∀ (canonical_element : simple) (n : name),
      Keyed.lookup name_eqb n
        (Aliases.get_aliases_of_canonical_element t canonical_element)
      = Keyed.lookup name_eqb n
          (Aliases.get_aliases_of_canonical_element t' canonical_element).

(* ======================================================================== *)
(* The first example: two symbols, aliases of a variable                    *)
(* ======================================================================== *)

(* The structure demotes the symbols 1 and 2 to the variable 1, and has
   the list [aliases] for the aliases of the variable 1. *)
Definition symbol_aliases_of_variable
    (aliases : Aliases.Aliases_of_canonical_element.t) : Aliases.t :=
  Aliases.make
    [(Name_symbol 1%positive, Var 1%positive);
     (Name_symbol 2%positive, Var 1%positive)]
    [(Name_var 1%positive, aliases)]
    [].

(* Every symbol is earlier than every variable ([symbol_earlier_statement],
   FlambdaEnvAliasesSpec.v). The empty map gives the variable 1 the name
   mode [In_types] of a variable of another compilation unit. *)
Definition earliest_symbol_of_variable_depends_on_order_statement : Prop :=
  same_canonical_and_aliases (symbol_aliases_of_variable symbol_1_first)
    (symbol_aliases_of_variable symbol_2_first)
  ∧ (∀ aliases : Aliases.Aliases_of_canonical_element.t,
       aliases = symbol_1_first ∨ aliases = symbol_2_first ->
       aliases_consistent (symbol_aliases_of_variable aliases)
       ∧ name_modes_recorded no_binding_times
           (symbol_aliases_of_variable aliases)
       ∧ ~ canonical_elements_earliest resolver_of_symbols no_binding_times
             (symbol_aliases_of_variable aliases))
  ∧ Aliases.get_canonical_element_exn resolver_of_symbols no_binding_times
      (symbol_aliases_of_variable symbol_1_first) (Var 1%positive)
      Name_mode.In_types Name_mode.Normal 0%Z
    = Some (Symbol 1%positive)
  ∧ Aliases.get_canonical_element_exn resolver_of_symbols no_binding_times
      (symbol_aliases_of_variable symbol_2_first) (Var 1%positive)
      Name_mode.In_types Name_mode.Normal 0%Z
    = Some (Symbol 2%positive).

(* ======================================================================== *)
(* The second example: two symbols, aliases of a constant                   *)
(* ======================================================================== *)

(* The structure demotes the symbols 1 and 2 to the tagged immediate 0,
   and has the list [aliases] for the aliases of that constant. *)
Definition symbol_aliases_of_constant
    (aliases : Aliases.Aliases_of_canonical_element.t) : Aliases.t :=
  Aliases.make
    [(Name_symbol 1%positive, Const (Tagged_immediate 0%Z));
     (Name_symbol 2%positive, Const (Tagged_immediate 0%Z))]
    []
    [(Tagged_immediate 0%Z, aliases)].

(* The structures have the invariant. [Aliases.compute_name_mode] gives
   every constant the name mode [Normal], whatever the map; the call gives
   the constant [In_types]. *)
Definition earliest_symbol_of_constant_depends_on_order_statement : Prop :=
  same_canonical_and_aliases (symbol_aliases_of_constant symbol_1_first)
    (symbol_aliases_of_constant symbol_2_first)
  ∧ (∀ aliases : Aliases.Aliases_of_canonical_element.t,
       aliases = symbol_1_first ∨ aliases = symbol_2_first ->
       aliases_well_formed resolver_of_symbols no_binding_times
         (symbol_aliases_of_constant aliases))
  ∧ Aliases.get_canonical_element_exn resolver_of_symbols no_binding_times
      (symbol_aliases_of_constant symbol_1_first)
      (Const (Tagged_immediate 0%Z)) Name_mode.In_types Name_mode.Normal 0%Z
    = Some (Symbol 1%positive)
  ∧ Aliases.get_canonical_element_exn resolver_of_symbols no_binding_times
      (symbol_aliases_of_constant symbol_2_first)
      (Const (Tagged_immediate 0%Z)) Name_mode.In_types Name_mode.Normal 0%Z
    = Some (Symbol 2%positive).

(* ======================================================================== *)
(* The third example: two variables with one binding time                   *)
(* ======================================================================== *)

(* This map of binding times has the variable 1 at the binding time 3
   with the name mode [In_types], and the variables 2 and 3 at the
   binding time 4 with the name mode [Normal]. *)
Definition times_of_three_variables
    : Keyed.finite_map name (unit * Binding_time.With_name_mode.t) :=
  [(Name_var 1%positive,
    (tt, Binding_time.With_name_mode.create 3%Z Name_mode.In_types));
   (Name_var 2%positive,
    (tt, Binding_time.With_name_mode.create 4%Z Name_mode.Normal));
   (Name_var 3%positive,
    (tt, Binding_time.With_name_mode.create 4%Z Name_mode.Normal))].

(* This resolver gives a name of the map what the map has for it. It
   gives any other name the binding time and the name mode of the
   variables of another compilation unit. *)
Definition resolver_of_three_variables (n : name)
    : Binding_time.With_name_mode.t :=
  match Keyed.lookup name_eqb n times_of_three_variables with
  | Some (_, binding_time_and_mode) => binding_time_and_mode
  | None => Binding_time.With_name_mode.imported_variables
  end.

(* The two lists have the variables 2 and 3 with the name mode
   [Normal]. They differ only in which variable is first. *)
Definition variable_2_first : Aliases.Aliases_of_canonical_element.t :=
  [(Name_var 2%positive, Name_mode.Normal);
   (Name_var 3%positive, Name_mode.Normal)].

Definition variable_3_first : Aliases.Aliases_of_canonical_element.t :=
  [(Name_var 3%positive, Name_mode.Normal);
   (Name_var 2%positive, Name_mode.Normal)].

(* The structure demotes the variables 2 and 3 to the variable 1, and
   has the list [aliases] for the aliases of the variable 1. *)
Definition variable_aliases_of_variable
    (aliases : Aliases.Aliases_of_canonical_element.t) : Aliases.t :=
  Aliases.make
    [(Name_var 2%positive, Var 1%positive);
     (Name_var 3%positive, Var 1%positive)]
    [(Name_var 1%positive, aliases)]
    [].

(* The structures have the invariant, although the variables 2 and 3
   have one binding time. *)
Definition earliest_variable_of_variable_depends_on_order_statement : Prop :=
  same_canonical_and_aliases (variable_aliases_of_variable variable_2_first)
    (variable_aliases_of_variable variable_3_first)
  ∧ (∀ aliases : Aliases.Aliases_of_canonical_element.t,
       aliases = variable_2_first ∨ aliases = variable_3_first ->
       aliases_well_formed resolver_of_three_variables
         times_of_three_variables (variable_aliases_of_variable aliases))
  ∧ Aliases.compute_name_mode times_of_three_variables (Var 1%positive)
      0%Z
    = Name_mode.In_types
  ∧ Aliases.get_canonical_element_exn resolver_of_three_variables
      times_of_three_variables
      (variable_aliases_of_variable variable_2_first) (Var 1%positive)
      Name_mode.In_types Name_mode.Normal 0%Z
    = Some (Var 2%positive)
  ∧ Aliases.get_canonical_element_exn resolver_of_three_variables
      times_of_three_variables
      (variable_aliases_of_variable variable_3_first) (Var 1%positive)
      Name_mode.In_types Name_mode.Normal 0%Z
    = Some (Var 3%positive).
