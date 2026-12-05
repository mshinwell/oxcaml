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



(* The earliest alias depends on the order of a list: three examples.

   FlambdaEnvAliasesEarliestUniqueSpec.v describes
   [Aliases.get_canonical_element_exn] and the candidates at a name
   mode. Each example here has two structures of aliases that differ
   only in the order of one list, and a statement that the function
   gives two answers for them.

   Every call of the examples is given a canonical simple and the
   name mode [In_types] for it, asks for the name mode [Normal], and
   has the scope of the binding time 0. So the function may not answer
   the canonical simple. In each structure two names are listed among
   the aliases of that simple, each with the name mode [Normal]. Both
   are candidates at [Normal], and they are equally early. The
   function answers the one that is first in the list.

   The invariant of a structure for a typing environment
   ([aliases_well_formed], FlambdaEnvAliasesSpec.v) has three parts.
   The first: a name is demoted only to a canonical element, and the
   names listed among the aliases of an element are exactly the names
   demoted to it ([aliases_consistent]). The second: every element is
   earlier than each name demoted to it
   ([canonical_elements_earliest]). The third: the name mode with
   which a name is listed is the one that the map of binding times
   gives the name where every variable is in scope
   ([name_modes_recorded]).

   - In the first example the canonical simple is the variable 1 and
     the two names are the symbols 1 and 2. The map of binding times
     is empty, so the name mode that it gives the variable 1 is that
     of the variables of another compilation unit, which is
     [In_types]. The resolver of the example gives every name the
     binding time and the name mode of a symbol. Each structure has
     the first part of the invariant and the third. It does not have
     the second: every symbol is earlier than every variable
     ([symbol_earlier_statement], FlambdaEnvAliasesSpec.v).
   - In the second example the canonical simple is the constant 0, a
     tagged immediate, and the two names are the symbols 1 and 2. The
     map and the resolver are those of the first example. Each
     structure has the invariant. [Aliases.compute_name_mode] gives
     every constant the name mode [Normal], whatever the map; the
     function is given [In_types] for the constant.
   - In the third example the canonical simple is the variable 1 and
     the two names are the variables 2 and 3. The map of binding times
     has the variable 1 at the binding time 3 with the name mode
     [In_types], and the variables 2 and 3 both at the binding time 4
     with the name mode [Normal]. The resolver gives a name of the map
     what the map has for it. Each structure has the invariant, and
     [In_types] is the name mode that [Aliases.compute_name_mode]
     gives the variable 1 in the scope of the binding time 0. Two
     variables have one binding time, which the invariant of the
     aliases does not forbid.
   The proofs are in FlambdaEnvAliasesOrderExampleProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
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

(* For every simple the two structures give the same answer of
   [Aliases.canonical]: that the simple is canonical, or the element
   that it is an alias of. For every simple and every name, the name
   has the same entry, or none, in the list of aliases that each
   structure has for the simple. *)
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

(* The structures of the two lists are the same in the sense above.
   Each has the first part of the invariant and the third, and does
   not have the second. The function is given the variable 1 and
   [In_types] for it, is asked for [Normal], and has the scope of the
   binding time 0. It answers the symbol 1 for the structure whose
   list has the symbol 1 first, and the symbol 2 for the other. *)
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

(* The structures of the two lists are the same in the sense above,
   and each has the invariant. The function is given the constant and
   [In_types] for it, is asked for [Normal], and has the scope of the
   binding time 0. It answers the symbol 1 for the structure whose
   list has the symbol 1 first, and the symbol 2 for the other. *)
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

(* The structures of the two lists are the same in the sense above,
   and each has the invariant. In the scope of the binding time 0,
   [Aliases.compute_name_mode] gives the variable 1 the name mode
   [In_types]. The function is given the variable 1 and [In_types] for
   it, is asked for [Normal], and has the scope of the binding time 0.
   It answers the variable 2 for the structure whose list has the
   variable 2 first, and the variable 3 for the other. *)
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
