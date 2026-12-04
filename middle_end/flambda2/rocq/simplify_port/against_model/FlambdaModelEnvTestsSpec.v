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


(* Two conditions of a typing environment that had no test, as tests,
   and one test of an environment in which meets may be made.

   [typing_env_fits] (the model's types/meet/FlambdaMeetSpec.v) is a
   premise of the model's statements about meets and joins. The model
   has a test of the types of an environment, [types_fit_b]
   (deprecated/simplify/FlambdaSimplifyPruningSpec.v). With the invariant of
   typing environments and [aliases_kinded], [true] of it gives
   [typing_env_fits] ([types_fit_b_fits_statement]). One part of the
   invariant, [typing_env_well_formed], is a test. The other part,
   [levels_agree] (types/env/FlambdaTypingEnvInvariantSpec.v), and
   [aliases_kinded] (types/env/FlambdaTypingEnvKindedSpec.v) had no
   test. Here each of the two has one, with statements of what an
   answer of the test shows.

   [levels_agree]. The equation that the latest level has for a name
   is the type that the environment has for the name: the same type,
   by the equality of Rocq. The model's test of two types, [type_eqb]
   (types/grammar/FlambdaTypeEqualSpec.v), does not decide that
   equality. It decides [type_equal], which is coarser: it compares a
   map as a map and a set as a set. So the test, [levels_agree_by],
   takes the comparison of two types as an argument, [same], and what
   an answer shows depends on [same]:
   - whatever [same] is, the test answers [true] exactly when each
     equation that counts is of a type that [same] accepts with the
     type that the environment has for the name
     ([levels_agree_by_up_to_statement]);
   - if [same] accepts two types only where they are equal, [true]
     shows [levels_agree] ([levels_agree_by_sound_statement]);
   - if [same] accepts every type with itself, [false] shows that
     [levels_agree] fails ([levels_agree_by_complete_statement]), and
     [type_eqb] is such a comparison
     ([levels_agree_type_eqb_statement]).
   No comparison is given here that accepts two types only where they
   are equal. A comparison that is not a function of Rocq (the
   structural equality of OCaml, on the types that the model
   extracts) is trusted to be one where it is used: no statement
   here is about it.

   [aliases_kinded]. Two [Simple]s that the environment knows to be
   equal are of one kind, if each is of a kind. [kind_of_simple] is
   the kind that a [Simple] is of, as a function
   ([kind_of_simple_of_kind_statement]). The test, [aliases_kinded_b],
   goes through the names that the aliases have demoted, and asks of
   each: if the name is of a kind, the canonical element that it has
   been demoted to is of that kind.
   - [true] shows [aliases_kinded], of any environment
     ([aliases_kinded_b_sound_statement]);
   - of an environment that passes [typing_env_well_formed], [false]
     shows that [aliases_kinded] fails
     ([aliases_kinded_b_complete_statement]). The premise is used for
     this: the test asks that the canonical element of a name of some
     kind be of a kind; [aliases_kinded] says nothing of a [Simple]
     that is of no kind; and [aliases_known], a part of
     [typing_env_well_formed], gives that the canonical element is
     bound, so that it is of a kind.

   The conditions together. [env_fits_b] is the four tests
   [typing_env_well_formed], [levels_agree_by], [aliases_kinded_b]
   and [types_fit_b]. With a comparison that accepts two types only
   where they are equal, [true] shows [typing_env_fits]
   ([env_fits_b_fits_statement]). [false] does not show that
   [typing_env_fits] fails: [types_fit_b] asks of every name that its
   type is not obviously bottom, where [no_bottom_types]
   (FlambdaMeetSpec.v) asks it only in an environment that is not
   bottom; and no converse of [types_fit_b_fits_statement] is stated,
   here or in the Spec files of the model.

   Three closed environments, so that each of the two tests is seen
   to answer both ways. Each is a term of Rocq, made by applying the
   functions of the model's typing environment. None is an
   environment that the compiler has built, and nothing here says
   that a run of the compiler reaches one like it.
   - [example_env], the first example of the model's
     types/env/FlambdaTypingEnvExamplesSpec.v, has aliases between
     names and equations in its level. The four tests answer [true]
     of it, with [type_eqb] for the comparison
     ([example_env_passes_statement]).
   - [wrong_kind_env]. A variable of the kind of values and a
     variable of the kind of naked immediates are defined, and
     [Typing_env.add_alias], which takes no kind, makes the two
     equal. The variable that is demoted keeps the unknown type of
     its kind. The invariant holds and [types_fit_b] answers [true];
     [aliases_kinded_b] answers [false]; [aliases_kinded] fails, and
     so does [typing_env_fits] ([wrong_kind_env_fails_statement]).
   - [stale_level_env]. A variable is defined and given the type of
     the tagged immediates 7 and 8; a level is opened
     ([Typing_env.increment_scope]); the variable is given the
     unknown type of values. The new level keeps no equation for it
     ([Typing_env_level.add_or_replace_equation] records no equation
     whose type is obviously unknown), so the equation that counts is
     that of the first level, and the type that the environment has
     for the variable is the unknown one. [typing_env_well_formed]
     and [types_fit_b] answer [true] and [aliases_kinded] holds;
     [levels_agree_by] answers [false] with [type_eqb];
     [levels_agree] fails, and so does [typing_env_fits]
     ([stale_level_env_fails_statement]). The model's comment at
     [levels_agree] names this among the things that break the
     condition.

   Not here. That an environment which the compiler builds passes
   the tests, or fails one: no statement here names Simplify, in Rocq
   or in the compiler. The tests are functions to booleans, of the
   kind that the model extracts to OCaml
   (validation/checks/FlambdaExtract.v); nothing here extracts them.
   Nothing about values: the tests are of an environment alone.

   This file names the model only, and it moves to the model with its
   Proofs file. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeEqualSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvExamplesSpec FlambdaMeetSpec
  FlambdaSimplifyPruningSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The kind of a [Simple]                                                   *)
(* ======================================================================== *)

(* The kind that a [Simple] is of in an environment, if it is of one:
   that of the constant, or that of the type that the environment has
   for the name. *)
Definition kind_of_simple (tenv : Typing_env.t) (s : simple)
    : option flambda_kind :=
  match s with
  | Const c => Some (FlambdaTypeGrammar.kind (type_for_const c))
  | Var x =>
    option_map FlambdaTypeGrammar.kind
      (Typing_env.find tenv (Name_var x) None)
  | Symbol sym =>
    option_map FlambdaTypeGrammar.kind
      (Typing_env.find tenv (Name_symbol sym) None)
  end.

(* It is the kind of [simple_of_kind]. *)
Definition kind_of_simple_of_kind_statement : Prop :=
  ∀ (tenv : Typing_env.t) (s : simple) (kind : flambda_kind),
    kind_of_simple tenv s = Some kind <-> simple_of_kind tenv s kind.

(* ======================================================================== *)
(* The levels agree with the types                                          *)
(* ======================================================================== *)

(* The test of one equation of a level: the environment has a type for
   the name, and [same] accepts the type of the equation with it. *)
Definition equation_agrees_by (same : flambda_type -> flambda_type -> bool)
    (tenv : Typing_env.t) (n : name) (ty : flambda_type) : bool :=
  match Keyed.lookup name_eqb n (Typing_env.names_to_types tenv) with
  | Some (ty', _) => same ty ty'
  | None => false
  end.

(* The test of the equations of the levels: of each name, the one of
   the latest level that has one. *)
Definition levels_agree_by (same : flambda_type -> flambda_type -> bool)
    (tenv : Typing_env.t) : bool :=
  Keyed.for_all_bindings_b name_eqb (equation_agrees_by same tenv)
    (all_equations tenv).

(* [levels_agree], with [same] where it has the equality of Rocq. *)
Definition levels_agree_up_to (same : flambda_type -> flambda_type -> bool)
    (tenv : Typing_env.t) : Prop :=
  ∀ (n : name) (ty : flambda_type),
    Keyed.lookup name_eqb n (all_equations tenv) = Some ty ->
    ∃ (ty' : flambda_type)
      (binding_time_and_mode : Binding_time.With_name_mode.t),
      Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
      = Some (ty', binding_time_and_mode)
      ∧ same ty ty' = true.

(* What the test decides, whatever the comparison. *)
Definition levels_agree_by_up_to_statement : Prop :=
  ∀ (same : flambda_type -> flambda_type -> bool) (tenv : Typing_env.t),
    levels_agree_by same tenv = true <-> levels_agree_up_to same tenv.

(* With a comparison that accepts two types only where they are equal,
   [true] shows that the levels agree. *)
Definition levels_agree_by_sound_statement : Prop :=
  ∀ (same : flambda_type -> flambda_type -> bool) (tenv : Typing_env.t),
    (∀ t t' : flambda_type, same t t' = true -> t = t') ->
    levels_agree_by same tenv = true ->
    levels_agree tenv.

(* With a comparison that accepts every type with itself, the test
   answers [true] where the levels agree: [false] shows that they do
   not. *)
Definition levels_agree_by_complete_statement : Prop :=
  ∀ (same : flambda_type -> flambda_type -> bool) (tenv : Typing_env.t),
    (∀ t : flambda_type, same t t = true) ->
    levels_agree tenv ->
    levels_agree_by same tenv = true.

(* [type_eqb] is such a comparison. *)
Definition levels_agree_type_eqb_statement : Prop :=
  ∀ tenv : Typing_env.t,
    levels_agree tenv -> levels_agree_by type_eqb tenv = true.

(* ======================================================================== *)
(* The aliases are kinded                                                   *)
(* ======================================================================== *)

(* The test of one name that the aliases have demoted: if the name is
   of a kind, the canonical element is of that kind. *)
Definition alias_kinded_b (tenv : Typing_env.t) (n : name)
    (canonical_element : simple) : bool :=
  match kind_of_simple tenv (simple_of_name n) with
  | None => true
  | Some kind =>
    match kind_of_simple tenv canonical_element with
    | None => false
    | Some kind' => kind_eqb kind kind'
    end
  end.

Definition aliases_kinded_b (tenv : Typing_env.t) : bool :=
  Keyed.for_all_bindings_b name_eqb (alias_kinded_b tenv)
    (Aliases.canonical_elements (Typing_env.aliases tenv)).

(* [true] shows that the aliases are kinded. *)
Definition aliases_kinded_b_sound_statement : Prop :=
  ∀ tenv : Typing_env.t, aliases_kinded_b tenv = true -> aliases_kinded tenv.

(* In an environment that passes [typing_env_well_formed], the test
   answers [true] where the aliases are kinded: [false] shows that
   they are not. *)
Definition aliases_kinded_b_complete_statement : Prop :=
  ∀ tenv : Typing_env.t,
    typing_env_well_formed tenv = true ->
    aliases_kinded tenv ->
    aliases_kinded_b tenv = true.

(* ======================================================================== *)
(* Meets may be made                                                        *)
(* ======================================================================== *)

(* The four tests. *)
Definition env_fits_b (same : flambda_type -> flambda_type -> bool)
    (tenv : Typing_env.t) : bool :=
  typing_env_well_formed tenv
  && levels_agree_by same tenv
  && aliases_kinded_b tenv
  && types_fit_b tenv.

(* With a comparison that accepts two types only where they are equal,
   [true] shows that meets may be made in the environment. *)
Definition env_fits_b_fits_statement : Prop :=
  ∀ (same : flambda_type -> flambda_type -> bool) (tenv : Typing_env.t),
    (∀ t t' : flambda_type, same t t' = true -> t = t') ->
    env_fits_b same tenv = true ->
    typing_env_fits tenv.

(* ======================================================================== *)
(* Three environments                                                       *)
(* ======================================================================== *)

(* The model's example, which has aliases between names, passes the
   four tests, with [type_eqb] for the comparison. *)
Definition example_env_passes_statement : Prop :=
  ∃ tenv : Typing_env.t,
    example_env = Some tenv ∧ env_fits_b type_eqb tenv = true.

Definition control_x : variable := 1%positive.
Definition control_y : variable := 2%positive.

(* A variable of the kind of naked immediates is made equal to a
   variable of the kind of values. The two environments below are
   written in the manner of [example_env], and the cases of what
   [Typing_env.add_alias] answers are those of
   [add_alias_of_new_variable]
   (types/env/FlambdaTypingEnvExamplesSpec.v). *)
Definition wrong_kind_env : option Typing_env.t :=
  let tenv := Typing_env.create in
  let tenv :=
    Typing_env.add_variable_definition tenv control_x Value Name_mode.normal
  in
  let tenv :=
    Typing_env.add_variable_definition tenv control_y
      (Naked_number Kind_naked_immediate) Name_mode.normal
  in
  match Typing_env.add_alias tenv (Var control_y) (Var control_x) with
  | Some (Ok result) => Some (Typing_env.add_alias_result_t result)
  | Some Unknown | Some Bottom | None => None
  end.

(* The environment is built; it has the invariant, its types pass
   their test, and it is not bottom; the test of the aliases answers
   [false]; the aliases are not kinded, and meets may not be made. *)
Definition wrong_kind_env_fails_statement : Prop :=
  ∃ tenv : Typing_env.t,
    wrong_kind_env = Some tenv
    ∧ typing_env_invariant tenv
    ∧ types_fit_b tenv = true
    ∧ Typing_env.is_bottom tenv = false
    ∧ aliases_kinded_b tenv = false
    ∧ ~ aliases_kinded tenv
    ∧ ~ typing_env_fits tenv.

(* A variable is given a type in one level and the unknown type in the
   next. *)
Definition stale_level_env : Typing_env.t :=
  let tenv := Typing_env.create in
  let tenv :=
    Typing_env.add_variable_definition tenv control_x Value Name_mode.normal
  in
  let tenv :=
    Typing_env.replace_equation tenv (Name_var control_x)
      (these_tagged_immediates [7; 8])
  in
  let tenv := Typing_env.increment_scope tenv in
  Typing_env.replace_equation tenv (Name_var control_x) (unknown Value).

(* The environment passes [typing_env_well_formed], its aliases are
   kinded, its types pass their test, and it is not bottom; the test
   of the levels answers [false] with [type_eqb]; the levels do not
   agree, and meets may not be made. *)
Definition stale_level_env_fails_statement : Prop :=
  typing_env_well_formed stale_level_env = true
  ∧ aliases_kinded stale_level_env
  ∧ types_fit_b stale_level_env = true
  ∧ Typing_env.is_bottom stale_level_env = false
  ∧ levels_agree_by type_eqb stale_level_env = false
  ∧ ~ levels_agree stale_level_env
  ∧ ~ typing_env_fits stale_level_env.
