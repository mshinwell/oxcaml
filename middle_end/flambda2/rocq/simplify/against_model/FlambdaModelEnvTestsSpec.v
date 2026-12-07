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


(* Boolean tests of the conditions of [typing_env_fits] on a typing
   environment, and statements of what their answers show; the file names
   the model only. README.md explains the terms model and [typing_env_fits].

   The model tests the types of an environment with [types_fit_b]
   (deprecated/simplify/FlambdaSimplifyPruningSpec.v): with
   [typing_env_invariant] and [aliases_kinded], [true] of it gives
   [typing_env_fits] ([types_fit_b_fits_statement]). One part of the
   invariant, [typing_env_well_formed], is a test; the other part,
   [levels_agree] (FlambdaTypingEnvInvariantSpec.v), and [aliases_kinded]
   (FlambdaTypingEnvKindedSpec.v) are not. Here [levels_agree_by] and
   [aliases_kinded_b] test them, and [env_fits_b] is the four tests together.

   [levels_agree] asks that the latest equation of each name be, by the
   equality of Rocq, the type that the environment has for it. [type_eqb]
   (FlambdaTypeEqualSpec.v) does not decide that equality, since it compares
   maps and sets as such, so [levels_agree_by] takes the comparison of types
   [same] as an argument. Where [same] accepts two types only if they are
   equal, [true] of [levels_agree_by] shows [levels_agree], and [true] of
   [env_fits_b] shows [typing_env_fits]. If [same], like [type_eqb], accepts
   each type with itself, [levels_agree_by] fails only if the levels disagree.

   With [type_eqb], the examples illustrate the level and alias tests:
   [example_env] passes the four tests, [wrong_kind_env] fails
   [aliases_kinded_b] and [stale_level_env] fails [levels_agree_by]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec.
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

(* The kind of a [Simple] in an environment, if it has one: that of the
   constant, or that of the type that the environment has for the name. *)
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

(* [kind_of_simple] is [simple_of_kind] written as a function. *)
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

(* The test of the equations of the levels: for each name, the equation
   of the latest level that has one. *)
Definition levels_agree_by (same : flambda_type -> flambda_type -> bool)
    (tenv : Typing_env.t) : bool :=
  Keyed.for_all_bindings_b name_eqb (equation_agrees_by same tenv)
    (all_equations tenv).

(* [levels_agree], with [same] in place of the equality of Rocq. *)
Definition levels_agree_up_to (same : flambda_type -> flambda_type -> bool)
    (tenv : Typing_env.t) : Prop :=
  ∀ (n : name) (ty : flambda_type),
    Keyed.lookup name_eqb n (all_equations tenv) = Some ty ->
    ∃ (ty' : flambda_type)
      (binding_time_and_mode : Binding_time.With_name_mode.t),
      Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
      = Some (ty', binding_time_and_mode)
      ∧ same ty ty' = true.

(* Whatever the comparison, the test answers [true] exactly when
   [levels_agree_up_to] holds. *)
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
   answers [true] where the levels agree, so [false] shows that they do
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
   of a kind, the canonical element that it is demoted to is of that kind. *)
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

(* If the environment passes [typing_env_well_formed] and its aliases are
   kinded, the test answers [true]. The part [aliases_known] makes the
   canonical element of each demoted name bound, and so of a kind. *)
Definition aliases_kinded_b_complete_statement : Prop :=
  ∀ tenv : Typing_env.t,
    typing_env_well_formed tenv = true ->
    aliases_kinded tenv ->
    aliases_kinded_b tenv = true.

(* ======================================================================== *)
(* The four tests together                                                  *)
(* ======================================================================== *)

(* The four tests, with the comparison [same] for [levels_agree_by]. *)
Definition env_fits_b (same : flambda_type -> flambda_type -> bool)
    (tenv : Typing_env.t) : bool :=
  typing_env_well_formed tenv
  && levels_agree_by same tenv
  && aliases_kinded_b tenv
  && types_fit_b tenv.

(* With a comparison that accepts two types only where they are equal,
   [true] shows [typing_env_fits]. *)
Definition env_fits_b_fits_statement : Prop :=
  ∀ (same : flambda_type -> flambda_type -> bool) (tenv : Typing_env.t),
    (∀ t t' : flambda_type, same t t' = true -> t = t') ->
    env_fits_b same tenv = true ->
    typing_env_fits tenv.

(* ======================================================================== *)
(* Three environments                                                       *)
(* ======================================================================== *)

(* The model's example [example_env], which has aliases between names,
   passes the four tests with [type_eqb] for the comparison. *)
Definition example_env_passes_statement : Prop :=
  ∃ tenv : Typing_env.t,
    example_env = Some tenv ∧ env_fits_b type_eqb tenv = true.

Definition control_x : variable := 1%positive.
Definition control_y : variable := 2%positive.

(* [Typing_env.add_alias], which takes no kind, makes a naked immediate
   variable equal to a value variable. As in [add_alias_of_new_variable]
   (FlambdaTypingEnvExamplesSpec.v), only [Ok] gives an environment. *)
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

(* The environment is built, is not bottom, has the invariant and passes
   [types_fit_b]; [aliases_kinded_b] answers [false], and neither
   [aliases_kinded] nor [typing_env_fits] holds. *)
Definition wrong_kind_env_fails_statement : Prop :=
  ∃ tenv : Typing_env.t,
    wrong_kind_env = Some tenv
    ∧ typing_env_invariant tenv
    ∧ types_fit_b tenv = true
    ∧ Typing_env.is_bottom tenv = false
    ∧ aliases_kinded_b tenv = false
    ∧ ~ aliases_kinded tenv
    ∧ ~ typing_env_fits tenv.

(* A variable is given the type of the tagged immediates 7 and 8 and then,
   in a new level, the unknown type of values, of which the new level keeps
   no equation ([Typing_env_level.add_or_replace_equation]). *)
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

(* The environment passes [typing_env_well_formed] and [types_fit_b], its
   aliases are kinded and it is not bottom; [levels_agree_by] answers [false]
   with [type_eqb], and neither [levels_agree] nor [typing_env_fits] holds. *)
Definition stale_level_env_fails_statement : Prop :=
  typing_env_well_formed stale_level_env = true
  ∧ aliases_kinded stale_level_env
  ∧ types_fit_b stale_level_env = true
  ∧ Typing_env.is_bottom stale_level_env = false
  ∧ levels_agree_by type_eqb stale_level_env = false
  ∧ ~ levels_agree stale_level_env
  ∧ ~ typing_env_fits stale_level_env.
