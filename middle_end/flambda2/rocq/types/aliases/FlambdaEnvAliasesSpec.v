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

(* What the aliases of the typing environment mean, and what they answer.

   This file is to be reviewed, with FlambdaEnvAliases.v, against
   middle_end/flambda2/types/env/aliases.ml and aliases.mli. In
   FlambdaEnvAliases.v, check against the OCaml the type [Aliases.t], the
   order ([Aliases.name_defined_earlier], [Aliases.defined_earlier]) and
   the three functions that give a name its binding time and name mode
   ([Aliases.binding_time_and_name_mode], [Aliases.compute_name_mode],
   [Aliases.compute_name_mode_unscoped]). The queries and [Aliases.add]
   follow the OCaml too, but need not be checked: what they answer is
   stated here. Binding times and name modes are in FlambdaBindingTime.v.

   [Aliases.t] keeps classes of simples known to be equal: it maps each
   demoted name, one that is not the canonical element of its class, to
   that element, and each canonical element to the names demoted to it.
   An environment respects the structure ([aliases_respected]) when every
   name in either map has the value of the element it is mapped to or
   listed under. Many statements assume [aliases_well_formed] or parts of
   it; under this invariant, a canonical element is the earliest of its class.

   Differences from the OCaml:
   - Simples have no coercions, which only change a closure's recursion depth.
   - [Aliases.name_defined_earlier] does not compare compilation units, and
     the resolver is total. The compiler's may raise
     [Binding_time_resolver_failure], on which [Typing_env] drops the alias,
     and stops with a fatal error for a name of the unit being compiled (T3-1).
   - Maps are association lists in which the first binding of a key counts
     (FlambdaContainerTypesSpec.v). [Aliases_of_canonical_element.t] maps each
     alias
     to the name mode it had when it was demoted.
   - [None] stands for [Not_found] and for two fatal errors that no flag
     guards: adding a name already among the aliases of a canonical element,
     and demoting a constant. Of the checks under a flag, only
     [Aliases.invariant] and [Aliases.invariant_add_result] are modelled.
   - Of equally early aliases, [find_earliest_alias] takes the first of a
     list, where the OCaml uses [Name.compare]. [print] is not modelled.

   The proofs are in FlambdaEnvAliasesProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The classes                                                              *)
(* ======================================================================== *)

(* [simple_equal] decides whether two simples are the same: it is the test
   to use where simples are keys. *)
Definition simple_equal_decides_equality_statement : Prop :=
  decides_equality simple_equal.

(* The structure has demoted the name [n] to [canonical_element]. *)
Definition demoted_to (t : Aliases.t) (n : name) (canonical_element : simple)
    : Prop :=
  Keyed.lookup name_eqb n (Aliases.canonical_elements t)
  = Some canonical_element.

(* The structure lists the name [n] among the aliases of
   [canonical_element]. *)
Definition listed_alias (t : Aliases.t) (canonical_element : simple)
    (n : name) : Prop :=
  Aliases.Aliases_of_canonical_element.mem
    (Aliases.get_aliases_of_canonical_element t canonical_element) n
  = true.

(* A simple that the structure has not demoted: a constant, or a name
   that is alone in its class or is its canonical element. *)
Definition is_canonical (t : Aliases.t) (e : simple) : Prop :=
  Aliases.canonical t e = Aliases.Is_canonical.

(* The canonical element of the class of a simple. *)
Definition canonical_element_of (t : Aliases.t) (e : simple) : simple :=
  match Aliases.canonical t e with
  | Aliases.Is_canonical => e
  | Aliases.Alias_of_canonical canonical_element => canonical_element
  end.

(* Two simples are known to be equal: they are in one class. *)
Definition aliased (t : Aliases.t) (e e' : simple) : Prop :=
  canonical_element_of t e = canonical_element_of t e'.

(* The names that the structure mentions, in any of its maps. *)
Definition aliases_mention (t : Aliases.t) (n : name) : Prop :=
  (∃ canonical_element : simple, demoted_to t n canonical_element)
  ∨ (∃ n' : name, demoted_to t n' (simple_of_name n))
  ∨ (∃ canonical_element : simple, listed_alias t canonical_element n)
  ∨ (∃ n' : name, listed_alias t (simple_of_name n) n').

(* ======================================================================== *)
(* What the structure means                                                 *)
(* ======================================================================== *)

(* Every name that has been demoted has the value of its canonical
   element. *)
Definition canonical_elements_respected (t : Aliases.t) (vars : env)
    : Prop :=
  ∀ (n : name) (canonical_element : simple),
    demoted_to t n canonical_element ->
    value_of_name vars n = eval_simple vars canonical_element.

(* Every name listed among the aliases of a canonical element has its
   value. This adds nothing when the structure is consistent; it lets
   [respected_canonical_at_mode_statement] ask nothing of the structure. *)
Definition listed_aliases_respected (t : Aliases.t) (vars : env) : Prop :=
  ∀ (canonical_element : simple) (n : name),
    listed_alias t canonical_element n ->
    value_of_name vars n = eval_simple vars canonical_element.

(* An environment of the machine respects the structure. Values are
   compared as [eval_simple] gives them, so two aliased variables are
   bound to the same value, or neither is bound. *)
Definition aliases_respected (t : Aliases.t) (vars : env) : Prop :=
  canonical_elements_respected t vars ∧ listed_aliases_respected t vars.

(* Every environment respects the structure that knows nothing. *)
Definition empty_respected_statement : Prop :=
  ∀ vars : env, aliases_respected Aliases.empty vars.

(* Simples that are known to be equal have the same value. *)
Definition respected_aliased_statement : Prop :=
  ∀ (t : Aliases.t) (vars : env) (e e' : simple),
    aliases_respected t vars ->
    aliased t e e' ->
    eval_simple vars e = eval_simple vars e'.

(* In an environment that respects the structure, what either query
   answers has the value of what it was asked about, even when the
   structure is not consistent. *)
Definition respected_canonical_statement : Prop :=
  ∀ (t : Aliases.t) (vars : env) (n : name),
    aliases_respected t vars ->
    eval_simple vars (Aliases.get_canonical_ignoring_name_mode t n)
    = value_of_name vars n.

Definition respected_canonical_at_mode_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (vars : env) (element : simple)
    (elt_name_mode min_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t) (answer : simple),
    aliases_respected t vars ->
    Aliases.get_canonical_element_exn binding_time_resolver
      binding_times_and_modes t element elt_name_mode min_name_mode
      min_binding_time
    = Some answer ->
    eval_simple vars answer = eval_simple vars element.

(* Respect depends on the environment only through the values of the
   names that the structure mentions. So binding a variable that it does
   not mention keeps respect. *)
Definition respected_coincide_statement : Prop :=
  ∀ (t : Aliases.t) (vars vars' : env),
    (∀ n : name,
      aliases_mention t n -> value_of_name vars n = value_of_name vars' n) ->
    aliases_respected t vars ->
    aliases_respected t vars'.

(* A value has the alias type of a name at a kind when it is the value of
   the name and has that kind (FlambdaTypeMeaningSpec.v). In an
   environment that respects the structure, the alias types of a name and
   of its canonical element, at one kind, hold of the same values. *)
Definition respected_alias_type_statement : Prop :=
  ∀ (t : Aliases.t) (statics : static_env) (vars : env) (v : value)
    (k : flambda_kind) (n : name),
    aliases_respected t vars ->
    (type_satisfied statics vars v (alias_type_of k (simple_of_name n))
     <-> type_satisfied statics vars v
           (alias_type_of k (Aliases.get_canonical_ignoring_name_mode t n))).

(* ======================================================================== *)
(* The order                                                                *)
(* ======================================================================== *)

(* On two names, the order on simples is the order on names. *)
Definition defined_earlier_names_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (alias than : name),
    Aliases.defined_earlier binding_time_resolver binding_times_and_modes
      (simple_of_name alias) (simple_of_name than)
    = Aliases.name_defined_earlier binding_time_resolver
        binding_times_and_modes alias than.

(* A constant is earlier than every name, and nothing is earlier than a
   constant. *)
Definition constant_earliest_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (c : const) (e : simple) (n : name),
    Aliases.defined_earlier binding_time_resolver binding_times_and_modes
      (Const c) (simple_of_name n)
    = true
    ∧ Aliases.defined_earlier binding_time_resolver binding_times_and_modes
        e (Const c)
      = false.

(* A symbol is earlier than every variable, and nothing but a constant is
   earlier than a symbol: no variable, and no other symbol. *)
Definition symbol_earlier_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (s : symbol) (x : variable) (n : name),
    Aliases.name_defined_earlier binding_time_resolver
      binding_times_and_modes (Name_symbol s) (Name_var x)
    = true
    ∧ Aliases.name_defined_earlier binding_time_resolver
        binding_times_and_modes n (Name_symbol s)
      = false.

(* The binding time that the typing environment gives a variable, and the
   one that the resolver gives. A variable that the typing environment has
   no entry for has the binding time of the variables of other units. *)
Definition binding_time_in {A : Type}
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (x : variable) : Binding_time.t :=
  Binding_time.With_name_mode.binding_time
    (Aliases.binding_time_and_name_mode binding_times_and_modes (Var x)).

Definition resolved_binding_time
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (x : variable) : Binding_time.t :=
  Binding_time.With_name_mode.binding_time
    (binding_time_resolver (Name_var x)).

(* Of two variables, the earlier is the one with the lesser binding time
   in the typing environment; where the two have the same, the one with
   the lesser binding time by the resolver. *)

(* CR mshinwell: two different variables with the same binding time in
   the typing environment are ordered here by what the resolver says,
   and are not ordered if it says the same of both. The compiler has no
   order there: the resolver is asked only for variables of one
   compilation unit, and for the unit being compiled it stops with a
   fatal error ([Typing_env.binding_time_resolver],
   [Compilenv.get_unit]). So the compiler relies on the variables of
   the unit being compiled having different binding times, which
   nothing there states or checks. The model asks for it: that
   different variables have different binding times is a part of the
   invariant of the typing environment, which the Spec file of the
   typing environment states, and there the model is stricter than the
   compiler (decision D32). It is not certain that the compiler's
   environments have it: a comment in [Typing_env_level.concat] says
   that a join may give several variables one binding time.
   Discrepancy T3-1. *)
Definition variable_earlier_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (x y : variable),
    Aliases.name_defined_earlier binding_time_resolver
      binding_times_and_modes (Name_var x) (Name_var y)
    = true
    <-> (binding_time_in binding_times_and_modes x
         < binding_time_in binding_times_and_modes y
         ∨ (binding_time_in binding_times_and_modes x
            = binding_time_in binding_times_and_modes y
            ∧ resolved_binding_time binding_time_resolver x
              < resolved_binding_time binding_time_resolver y)).

(* The order is strict: nothing is earlier than itself, and it is
   transitive. *)
Definition defined_earlier_strict_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (e e' e'' : simple),
    Aliases.defined_earlier binding_time_resolver binding_times_and_modes
      e e
    = false
    ∧ (Aliases.defined_earlier binding_time_resolver binding_times_and_modes
         e e'
       = true ->
       Aliases.defined_earlier binding_time_resolver binding_times_and_modes
         e' e''
       = true ->
       Aliases.defined_earlier binding_time_resolver binding_times_and_modes
         e e''
       = true).

(* ======================================================================== *)
(* The canonical element                                                    *)
(* ======================================================================== *)

(* Consistency: the three maps describe the same classes. First, what a
   name has been demoted to has not been demoted itself... *)

(* The model is stricter than the compiler here (decision D32): the
   compiler's [invariant], run only with heavy invariant checks, never
   reads [canonical_elements]: nothing in the compiler checks
   [canonical_elements_canonical] or [aliases_listed]. [add] keeps them
   ([add_consistent_statement]). Discrepancy T3-3. *)
Definition canonical_elements_canonical (t : Aliases.t) : Prop :=
  ∀ (n : name) (canonical_element : simple),
    demoted_to t n canonical_element -> is_canonical t canonical_element.

(* ... and the names listed among the aliases of a canonical element are
   those that have been demoted to it. *)
Definition aliases_listed (t : Aliases.t) : Prop :=
  ∀ (n : name) (canonical_element : simple),
    demoted_to t n canonical_element <-> listed_alias t canonical_element n.

Definition aliases_consistent (t : Aliases.t) : Prop :=
  canonical_elements_canonical t ∧ aliases_listed t.

(* Every canonical element is earlier than the names demoted to it. The
   compiler checks this of the canonical elements that are names, in
   [invariant] and [invariant_add_result], only with heavy invariant
   checks (FlambdaEnvAliasesInvariantSpec.v). *)
Definition canonical_elements_earliest {A : Type}
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) : Prop :=
  ∀ (n : name) (canonical_element : simple),
    demoted_to t n canonical_element ->
    Aliases.defined_earlier binding_time_resolver binding_times_and_modes
      canonical_element (simple_of_name n)
    = true.

(* The name mode recorded for an alias when it was demoted is the one
   that the typing environment gives it. Nothing in the compiler checks
   this (decision D32, discrepancy T3-3). [add] keeps it
   ([add_name_modes_recorded_statement]). *)
Definition name_modes_recorded {A : Type}
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) : Prop :=
  ∀ (canonical_element : simple) (n : name) (name_mode : Name_mode.t),
    Keyed.lookup name_eqb n
      (Aliases.get_aliases_of_canonical_element t canonical_element)
    = Some name_mode ->
    name_mode
    = Aliases.compute_name_mode_unscoped binding_times_and_modes
        (simple_of_name n).

(* The invariant of the structure, for a typing environment. *)
Definition aliases_well_formed {A : Type}
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) : Prop :=
  aliases_consistent t
  ∧ canonical_elements_earliest binding_time_resolver
      binding_times_and_modes t
  ∧ name_modes_recorded binding_times_and_modes t.

(* [Aliases.get_canonical_ignoring_name_mode] answers the canonical
   element of the class of the name. *)
Definition get_canonical_ignoring_name_mode_statement : Prop :=
  ∀ (t : Aliases.t) (n : name),
    Aliases.get_canonical_ignoring_name_mode t n
    = canonical_element_of t (simple_of_name n).

(* The canonical element of a class is not demoted: it is its own
   canonical element. *)
Definition canonical_element_canonical_statement : Prop :=
  ∀ (t : Aliases.t) (e : simple),
    aliases_consistent t -> is_canonical t (canonical_element_of t e).

Definition canonical_element_idempotent_statement : Prop :=
  ∀ (t : Aliases.t) (e : simple),
    aliases_consistent t ->
    canonical_element_of t (canonical_element_of t e)
    = canonical_element_of t e.

(* If the canonical element of a name is a name, it is the name itself or
   one that the structure mentions. *)
Definition canonical_element_mentioned_statement : Prop :=
  ∀ (t : Aliases.t) (n n' : name),
    Aliases.get_canonical_ignoring_name_mode t n = simple_of_name n' ->
    n' = n ∨ aliases_mention t n'.

(* A name that the structure does not mention is its own canonical
   element. *)
Definition canonical_element_unmentioned_statement : Prop :=
  ∀ (t : Aliases.t) (n : name),
    ~ aliases_mention t n ->
    Aliases.get_canonical_ignoring_name_mode t n = simple_of_name n.

(* The canonical element of a class is earlier than every other element
   of the class. *)
Definition canonical_element_earliest_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (e : simple),
    canonical_elements_earliest binding_time_resolver
      binding_times_and_modes t ->
    canonical_element_of t e <> e ->
    Aliases.defined_earlier binding_time_resolver binding_times_and_modes
      (canonical_element_of t e) e
    = true.

(* So the classes determine the canonical elements: two consistent
   structures with the same classes, in each of which every canonical
   element is earlier than the names demoted to it, have the same
   canonical elements. [add] keeps the condition on the order unless it
   merges two symbols, or two variables with the same binding times
   ([add_earliest_statement]). *)
Definition canonical_element_determined_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t t' : Aliases.t),
    aliases_consistent t ->
    aliases_consistent t' ->
    canonical_elements_earliest binding_time_resolver
      binding_times_and_modes t ->
    canonical_elements_earliest binding_time_resolver
      binding_times_and_modes t' ->
    (∀ e e' : simple, aliased t e e' <-> aliased t' e e') ->
    ∀ e : simple, canonical_element_of t e = canonical_element_of t' e.

(* The canonical element of a class is its constant, if it has one. *)
Definition canonical_element_constant_statement : Prop :=
  ∀ (t : Aliases.t) (e : simple) (c : const),
    aliased t e (Const c) -> canonical_element_of t e = Const c.

(* If the class has a symbol, its canonical element is that symbol or a
   constant. *)
Definition canonical_element_symbol_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (e : simple) (s : symbol),
    canonical_elements_earliest binding_time_resolver
      binding_times_and_modes t ->
    aliased t e (Symbol s) ->
    canonical_element_of t e = Symbol s
    ∨ (∃ c : const, canonical_element_of t e = Const c).

(* ======================================================================== *)
(* The canonical element at a name mode                                     *)
(* ======================================================================== *)

(* A name of mode [name_mode] may be used where [min_name_mode] is asked
   for. *)
Definition name_mode_at_least (name_mode min_name_mode : Name_mode.t)
    : Prop :=
  ∃ c : Z,
    Name_mode.compare_partial_order name_mode min_name_mode = Some c
    ∧ 0 <= c.

(* The name mode that [Aliases.get_canonical_element_exn] takes the
   canonical element of [element] to have: [elt_name_mode], which its
   caller gives, if [element] is canonical; otherwise its name mode in
   the typing environment with the variables bound at [min_binding_time]
   or later in scope. *)
Definition canonical_name_mode {A : Type}
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (element : simple) (elt_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t) : Name_mode.t :=
  match Aliases.canonical t element with
  | Aliases.Is_canonical => elt_name_mode
  | Aliases.Alias_of_canonical canonical_element =>
    Aliases.compute_name_mode binding_times_and_modes canonical_element
      min_binding_time
  end.

(* Where the canonical element may be used, it is the answer. *)
Definition canonical_at_mode_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (element : simple)
    (elt_name_mode min_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t),
    name_mode_at_least
      (canonical_name_mode binding_times_and_modes t element elt_name_mode
         min_binding_time)
      min_name_mode ->
    Aliases.get_canonical_element_exn binding_time_resolver
      binding_times_and_modes t element elt_name_mode min_name_mode
      min_binding_time
    = Some (canonical_element_of t element).

(* Whatever the answer, it may be used: it is [element] and
   [elt_name_mode] is at least the name mode asked for, or the name mode
   of the answer in the scope given is at least that. *)
Definition canonical_at_mode_name_mode_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (element : simple)
    (elt_name_mode min_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t) (answer : simple),
    Aliases.get_canonical_element_exn binding_time_resolver
      binding_times_and_modes t element elt_name_mode min_name_mode
      min_binding_time
    = Some answer ->
    (answer = element ∧ name_mode_at_least elt_name_mode min_name_mode)
    ∨ name_mode_at_least
        (Aliases.compute_name_mode binding_times_and_modes answer
           min_binding_time)
        min_name_mode.

(* In a consistent structure, the answer is in the class of the element
   asked about. *)
Definition canonical_at_mode_aliased_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (element : simple)
    (elt_name_mode min_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t) (answer : simple),
    aliases_consistent t ->
    Aliases.get_canonical_element_exn binding_time_resolver
      binding_times_and_modes t element elt_name_mode min_name_mode
      min_binding_time
    = Some answer ->
    aliased t answer element.

(* An alias [n] of [canonical_element] that may be used at the name mode
   [order]: it was recorded with that name mode when it was demoted and,
   unless that is [In_types], it still has it in the scope given. *)
Definition alias_candidate {A : Type}
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element : simple)
    (min_binding_time : Binding_time.t) (order : Name_mode.t) (n : name)
    : Prop :=
  Keyed.lookup name_eqb n
    (Aliases.get_aliases_of_canonical_element t canonical_element)
  = Some order
  ∧ (order = Name_mode.In_types
     ∨ Aliases.compute_name_mode binding_times_and_modes (simple_of_name n)
         min_binding_time
       = order).

(* Where the canonical element may not be used, the answer is an alias
   that may. Its recorded name mode is the least among those of the
   aliases that may be used, and no such alias with that name mode is
   earlier than it. So, asked for [Phantom], an alias recorded as
   [Phantom] wins over one recorded as [Normal], even an earlier one. *)
Definition earliest_alias_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (element : simple)
    (elt_name_mode min_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t) (answer : simple),
    ~ name_mode_at_least
        (canonical_name_mode binding_times_and_modes t element elt_name_mode
           min_binding_time)
        min_name_mode ->
    Aliases.get_canonical_element_exn binding_time_resolver
      binding_times_and_modes t element elt_name_mode min_name_mode
      min_binding_time
    = Some answer ->
    ∃ (n : name) (order : Name_mode.t),
      answer = simple_of_name n
      ∧ name_mode_at_least order min_name_mode
      ∧ alias_candidate binding_times_and_modes t
          (canonical_element_of t element) min_binding_time order n
      ∧ ∀ (n' : name) (order' : Name_mode.t),
          name_mode_at_least order' min_name_mode ->
          alias_candidate binding_times_and_modes t
            (canonical_element_of t element) min_binding_time order' n' ->
          name_mode_at_least order' order
          ∧ (order' = order ->
             Aliases.name_defined_earlier binding_time_resolver
               binding_times_and_modes n' n
             = false).

(* Where the canonical element may not be used, there is no answer
   exactly when no alias may be used. *)
Definition no_alias_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (element : simple)
    (elt_name_mode min_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t),
    ~ name_mode_at_least
        (canonical_name_mode binding_times_and_modes t element elt_name_mode
           min_binding_time)
        min_name_mode ->
    (Aliases.get_canonical_element_exn binding_time_resolver
       binding_times_and_modes t element elt_name_mode min_name_mode
       min_binding_time
     = None
     <-> ∀ (n : name) (order : Name_mode.t),
           name_mode_at_least order min_name_mode ->
           ~ alias_candidate binding_times_and_modes t
               (canonical_element_of t element) min_binding_time order n).

(* ======================================================================== *)
(* Adding an alias                                                          *)
(* ======================================================================== *)

(* [Aliases.add] is given two canonical elements found to be equal. When
   it succeeds, the canonical element of the merged class and the name
   demoted are the two arguments, the later of the two demoted; if
   neither is earlier than the other, the first is demoted. *)
Definition add_result_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple)
    (result : Aliases.add_result),
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    = Some (Or_bottom.Ok result) ->
    if Aliases.defined_earlier binding_time_resolver binding_times_and_modes
         canonical_element1 canonical_element2
    then
      Aliases.canonical_element result = canonical_element1
      ∧ simple_of_name (Aliases.demoted_name result) = canonical_element2
    else
      Aliases.canonical_element result = canonical_element2
      ∧ simple_of_name (Aliases.demoted_name result) = canonical_element1.

(* The answer is bottom exactly when the two are different constants,
   which are never equal. *)
Definition add_bottom_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple),
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    = Some Or_bottom.Bottom
    <-> (∃ c1 c2 : const,
          canonical_element1 = Const c1
          ∧ canonical_element2 = Const c2
          ∧ c1 <> c2).

(* [add] answers, with neither of the model's two fatal errors, when the
   structure is consistent and the two are canonical and different. The
   model's resolver is total; the compiler's stops with a fatal error for
   two variables of the unit being compiled with one binding time
   (discrepancy T3-1). *)
Definition add_defined_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple),
    aliases_consistent t ->
    is_canonical t canonical_element1 ->
    is_canonical t canonical_element2 ->
    canonical_element1 <> canonical_element2 ->
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    <> None.

(* In a consistent structure, given a canonical name and a constant, in
   either order, [add] answers and demotes the name. *)
Definition add_name_constant_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (n : name) (c : const),
    aliases_consistent t ->
    is_canonical t (simple_of_name n) ->
    (∃ result : Aliases.add_result,
      Aliases.add binding_time_resolver binding_times_and_modes t
        (simple_of_name n) (Const c)
      = Some (Or_bottom.Ok result)
      ∧ Aliases.demoted_name result = n
      ∧ Aliases.canonical_element result = Const c)
    ∧ (∃ result : Aliases.add_result,
        Aliases.add binding_time_resolver binding_times_and_modes t (Const c)
          (simple_of_name n)
        = Some (Or_bottom.Ok result)
        ∧ Aliases.demoted_name result = n
        ∧ Aliases.canonical_element result = Const c).

(* The classes after [add]: the class of the name demoted is merged into
   that of the new canonical element, and every other class is as it
   was. *)
Definition add_canonical_element_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple)
    (result : Aliases.add_result) (e : simple),
    aliases_consistent t ->
    is_canonical t canonical_element1 ->
    is_canonical t canonical_element2 ->
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    = Some (Or_bottom.Ok result) ->
    canonical_element_of (Aliases.add_result_t result) e
    = if simple_equal (canonical_element_of t e)
           (simple_of_name (Aliases.demoted_name result))
      then Aliases.canonical_element result
      else canonical_element_of t e.

(* The same as a relation: two simples are known to be equal afterwards
   exactly when they were before, or one was known to be equal to one
   argument and the other to the other. *)
Definition add_aliased_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple)
    (result : Aliases.add_result) (e e' : simple),
    aliases_consistent t ->
    is_canonical t canonical_element1 ->
    is_canonical t canonical_element2 ->
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    = Some (Or_bottom.Ok result) ->
    (aliased (Aliases.add_result_t result) e e'
     <-> aliased t e e'
         ∨ (aliased t e canonical_element1 ∧ aliased t e' canonical_element2)
         ∨ (aliased t e canonical_element2 ∧ aliased t e' canonical_element1)).

(* What is canonical afterwards is what was, except the name demoted.
   The two arguments must differ: [add] of a name and itself answers the
   structure as it was, with that name as both [Aliases.demoted_name] and
   [Aliases.canonical_element] of the result. *)
Definition add_is_canonical_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple)
    (result : Aliases.add_result) (e : simple),
    aliases_consistent t ->
    is_canonical t canonical_element1 ->
    is_canonical t canonical_element2 ->
    canonical_element1 <> canonical_element2 ->
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    = Some (Or_bottom.Ok result) ->
    (is_canonical (Aliases.add_result_t result) e
     <-> is_canonical t e ∧ e <> simple_of_name (Aliases.demoted_name result)).

(* A property shared by the simples of each class and by the two
   arguments is shared by the simples of each class afterwards. With the
   kind of a simple as the property, this keeps each class of one kind,
   which [add] does not check. *)
Definition add_classes_uniform_statement : Prop :=
  ∀ (A B : Type)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple)
    (result : Aliases.add_result) (property : simple -> B),
    aliases_consistent t ->
    is_canonical t canonical_element1 ->
    is_canonical t canonical_element2 ->
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    = Some (Or_bottom.Ok result) ->
    (∀ e e' : simple, aliased t e e' -> property e = property e') ->
    property canonical_element1 = property canonical_element2 ->
    ∀ e e' : simple,
      aliased (Aliases.add_result_t result) e e' -> property e = property e'.

(* [add] keeps respect: an environment that respects the structure and
   gives the two arguments the same value respects the result. *)
Definition add_respected_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple)
    (result : Aliases.add_result) (vars : env),
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    = Some (Or_bottom.Ok result) ->
    aliases_respected t vars ->
    eval_simple vars canonical_element1
    = eval_simple vars canonical_element2 ->
    aliases_respected (Aliases.add_result_t result) vars.

(* Conversely, an environment that respects the result gives the two
   arguments the same value, whatever the structure was. *)
Definition add_respected_equal_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple)
    (result : Aliases.add_result) (vars : env),
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    = Some (Or_bottom.Ok result) ->
    aliases_respected (Aliases.add_result_t result) vars ->
    eval_simple vars canonical_element1 = eval_simple vars canonical_element2.

(* And it respects the structure as it was, if that was consistent and
   the two were canonical. So the result says what the structure said and
   that the two are equal, and nothing more. *)
Definition add_respected_before_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple)
    (result : Aliases.add_result) (vars : env),
    aliases_consistent t ->
    is_canonical t canonical_element1 ->
    is_canonical t canonical_element2 ->
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    = Some (Or_bottom.Ok result) ->
    aliases_respected (Aliases.add_result_t result) vars ->
    aliases_respected t vars.

(* [add] keeps each of the three parts of the invariant, under what each
   needs. Consistency needs the two arguments to be canonical. *)
Definition add_consistent_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple)
    (result : Aliases.add_result),
    aliases_consistent t ->
    is_canonical t canonical_element1 ->
    is_canonical t canonical_element2 ->
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    = Some (Or_bottom.Ok result) ->
    aliases_consistent (Aliases.add_result_t result).

(* The name modes recorded need nothing more. *)
Definition add_name_modes_recorded_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple)
    (result : Aliases.add_result),
    name_modes_recorded binding_times_and_modes t ->
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    = Some (Or_bottom.Ok result) ->
    name_modes_recorded binding_times_and_modes (Aliases.add_result_t result).

(* The order needs one of the two arguments to be earlier than the
   other. *)
Definition comparable {A : Type}
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (e e' : simple) : Prop :=
  Aliases.defined_earlier binding_time_resolver binding_times_and_modes e e'
  = true
  ∨ Aliases.defined_earlier binding_time_resolver binding_times_and_modes
      e' e
    = true.

(* CR mshinwell: [add] of two canonical elements neither of which is
   earlier than the other is not said here to keep
   [canonical_elements_earliest], and does not: it demotes its first
   argument. There are two such cases, and the compiler differs on
   them.
   - Two symbols. In the compiler the same [add] succeeds, and its
     result fails [invariant] and [invariant_add_result], which are run
     only with heavy invariant checks
     (FlambdaEnvAliasesInvariantSpec.v,
     [add_two_symbols_invariant_statement]). Two different symbols are
     never equal when the program runs, so it is not certain whether
     [add] is meant never to be given two symbols, or to answer bottom
     for them, or whether [invariant] is too strong. Discrepancy T3-2;
     no decision yet.
   - Two variables with the same binding times. In the compiler [add]
     does not return for two such variables of the unit being compiled:
     the order stops with a fatal error in the resolver (the question
     at [variable_earlier_statement]; discrepancy T3-1). Here the
     resolver is total and [add] answers. The invariant of the typing
     environment rules the case out. *)
Definition add_earliest_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple)
    (result : Aliases.add_result),
    aliases_consistent t ->
    canonical_elements_earliest binding_time_resolver
      binding_times_and_modes t ->
    is_canonical t canonical_element1 ->
    is_canonical t canonical_element2 ->
    comparable binding_time_resolver binding_times_and_modes
      canonical_element1 canonical_element2 ->
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    = Some (Or_bottom.Ok result) ->
    canonical_elements_earliest binding_time_resolver
      binding_times_and_modes (Aliases.add_result_t result).

(* Two different simples are comparable unless they are two constants,
   two symbols, or two variables with the same binding time in the typing
   environment. The invariant of the typing environment gives different
   variables different binding times; there the model is stricter than
   the compiler (decision D32, and the CR at [variable_earlier_statement]). *)
Definition simples_comparable_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (e e' : simple),
    e <> e' ->
    match e, e' with
    (* CR-someday mshinwell: Two different constants, and two different
       symbols, are left out: neither of the two is earlier than the other
       ([constant_earliest_statement], [symbol_earlier_statement]). *)
    | Const _, Const _ | Symbol _, Symbol _ => True
    | Var x, Var y =>
      (* CR-someday mshinwell: Two variables with the same binding time in
         the typing environment are left out, even when the resolver gives
         them different binding times ([variable_earlier_statement]). *)
      binding_time_in binding_times_and_modes x
      <> binding_time_in binding_times_and_modes y ->
      comparable binding_time_resolver binding_times_and_modes e e'
    | _, _ => comparable binding_time_resolver binding_times_and_modes e e'
    end.

(* So a successful [add] of two comparable canonical elements keeps the
   invariant, and the structure that knows nothing has it. *)
Definition add_well_formed_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple)
    (result : Aliases.add_result),
    aliases_well_formed binding_time_resolver binding_times_and_modes t ->
    is_canonical t canonical_element1 ->
    is_canonical t canonical_element2 ->
    comparable binding_time_resolver binding_times_and_modes
      canonical_element1 canonical_element2 ->
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    = Some (Or_bottom.Ok result) ->
    aliases_well_formed binding_time_resolver binding_times_and_modes
      (Aliases.add_result_t result).

Definition empty_well_formed_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t)),
    aliases_well_formed binding_time_resolver binding_times_and_modes
      Aliases.empty.

(* The names that the structure mentions afterwards are among those it
   mentioned and the two arguments. *)
Definition add_mentioned_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple)
    (result : Aliases.add_result) (n : name),
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    = Some (Or_bottom.Ok result) ->
    aliases_mention (Aliases.add_result_t result) n ->
    aliases_mention t n
    ∨ simple_of_name n = canonical_element1
    ∨ simple_of_name n = canonical_element2.

(* The invariant depends on the typing environment only through the
   binding times and name modes of the names that the structure mentions.
   So a change of the types, or a new entry for a name that the structure
   does not mention, keeps it. *)
Definition well_formed_coincide_statement : Prop :=
  ∀ (A A' : Type)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (binding_times_and_modes'
      : Keyed.finite_map name (A' * Binding_time.With_name_mode.t))
    (t : Aliases.t),
    (∀ n : name,
      aliases_mention t n ->
      Aliases.binding_time_and_name_mode binding_times_and_modes
        (simple_of_name n)
      = Aliases.binding_time_and_name_mode binding_times_and_modes'
          (simple_of_name n)) ->
    aliases_well_formed binding_time_resolver binding_times_and_modes t ->
    aliases_well_formed binding_time_resolver binding_times_and_modes' t.

(* The same for the name modes recorded alone, for an invariant without
   the order: a typing environment that gives the same name mode to every
   name that the structure mentions keeps them. *)
Definition name_modes_recorded_coincide_statement : Prop :=
  ∀ (A A' : Type)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (binding_times_and_modes'
      : Keyed.finite_map name (A' * Binding_time.With_name_mode.t))
    (t : Aliases.t),
    (∀ n : name,
      aliases_mention t n ->
      Aliases.compute_name_mode_unscoped binding_times_and_modes
        (simple_of_name n)
      = Aliases.compute_name_mode_unscoped binding_times_and_modes'
          (simple_of_name n)) ->
    name_modes_recorded binding_times_and_modes t ->
    name_modes_recorded binding_times_and_modes' t.

(* [binding_times_alike]: two of the typing environment's maps, from
   names to types and binding times, give every name the same binding
   time and name mode. The functions depend on the map only through
   these, so they answer alike on two such maps and two resolvers that
   answer alike: renaming the types of a typing environment does not
   change what they answer. *)
Definition binding_times_alike {A B : Type}
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (binding_times_and_modes'
      : Keyed.finite_map name (B * Binding_time.With_name_mode.t)) : Prop :=
  ∀ n : name,
    option_map snd (Keyed.lookup name_eqb n binding_times_and_modes)
    = option_map snd (Keyed.lookup name_eqb n binding_times_and_modes').

Definition defined_earlier_alike_statement : Prop :=
  ∀ (A B : Type)
    (binding_time_resolver binding_time_resolver'
      : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (binding_times_and_modes'
      : Keyed.finite_map name (B * Binding_time.With_name_mode.t))
    (alias than : simple),
    (∀ n : name, binding_time_resolver n = binding_time_resolver' n) ->
    binding_times_alike binding_times_and_modes binding_times_and_modes' ->
    Aliases.defined_earlier binding_time_resolver binding_times_and_modes
      alias than
    = Aliases.defined_earlier binding_time_resolver' binding_times_and_modes'
        alias than.

Definition add_alike_statement : Prop :=
  ∀ (A B : Type)
    (binding_time_resolver binding_time_resolver'
      : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (binding_times_and_modes'
      : Keyed.finite_map name (B * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple),
    (∀ n : name, binding_time_resolver n = binding_time_resolver' n) ->
    binding_times_alike binding_times_and_modes binding_times_and_modes' ->
    Aliases.add binding_time_resolver binding_times_and_modes t
      canonical_element1 canonical_element2
    = Aliases.add binding_time_resolver' binding_times_and_modes' t
        canonical_element1 canonical_element2.

Definition get_canonical_element_exn_alike_statement : Prop :=
  ∀ (A B : Type)
    (binding_time_resolver binding_time_resolver'
      : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (binding_times_and_modes'
      : Keyed.finite_map name (B * Binding_time.With_name_mode.t))
    (t : Aliases.t) (element : simple)
    (elt_name_mode min_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t),
    (∀ n : name, binding_time_resolver n = binding_time_resolver' n) ->
    binding_times_alike binding_times_and_modes binding_times_and_modes' ->
    Aliases.get_canonical_element_exn binding_time_resolver
      binding_times_and_modes t element elt_name_mode min_name_mode
      min_binding_time
    = Aliases.get_canonical_element_exn binding_time_resolver'
        binding_times_and_modes' t element elt_name_mode min_name_mode
        min_binding_time.

(* The same of the compiler's check [Aliases.invariant] and of the
   invariant [aliases_well_formed]. *)
Definition invariant_alike_statement : Prop :=
  ∀ (A B : Type)
    (binding_time_resolver binding_time_resolver'
      : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (binding_times_and_modes'
      : Keyed.finite_map name (B * Binding_time.With_name_mode.t))
    (t : Aliases.t),
    (∀ n : name, binding_time_resolver n = binding_time_resolver' n) ->
    binding_times_alike binding_times_and_modes binding_times_and_modes' ->
    Aliases.invariant binding_time_resolver binding_times_and_modes t
    = Aliases.invariant binding_time_resolver' binding_times_and_modes' t.

Definition well_formed_alike_statement : Prop :=
  ∀ (A B : Type)
    (binding_time_resolver binding_time_resolver'
      : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (binding_times_and_modes'
      : Keyed.finite_map name (B * Binding_time.With_name_mode.t))
    (t : Aliases.t),
    (∀ n : name, binding_time_resolver n = binding_time_resolver' n) ->
    binding_times_alike binding_times_and_modes binding_times_and_modes' ->
    (aliases_well_formed binding_time_resolver binding_times_and_modes t
     <-> aliases_well_formed binding_time_resolver' binding_times_and_modes'
           t).

(* ======================================================================== *)
(* The aliases of an element                                                *)
(* ======================================================================== *)

(* A simple is in a set of aliases. *)
Definition alias_set_has (set : Aliases.Alias_set.t) (e : simple) : Prop :=
  match e with
  | Var x => Name_var x ∈ Aliases.Alias_set.set_names set
  | Symbol s => Name_symbol s ∈ Aliases.Alias_set.set_names set
  | Const c => Aliases.Alias_set.set_const set = Some c
  end.

(* [Aliases.get_aliases] answers the class of the element: the simples
   known to be equal to it, itself among them. *)
Definition get_aliases_statement : Prop :=
  ∀ (t : Aliases.t) (element e : simple),
    aliases_consistent t ->
    (alias_set_has (Aliases.get_aliases t element) e <-> aliased t e element).

(* In an environment that respects the structure, every simple of the
   set has the value of the element, even when the structure is not
   consistent. *)
Definition respected_aliases_statement : Prop :=
  ∀ (t : Aliases.t) (vars : env) (element e : simple),
    aliases_respected t vars ->
    alias_set_has (Aliases.get_aliases t element) e ->
    eval_simple vars e = eval_simple vars element.
