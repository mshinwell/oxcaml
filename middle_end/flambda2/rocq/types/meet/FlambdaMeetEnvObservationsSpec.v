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



(* The statements compare equation steps and [expand_head] in two environments.

   The statements take typing environments [t1] and [t2] that have the
   same observations at a property [P] of names,
   [same_observations_on P t1 t2] (FlambdaTypingEnvObservationsSpec.v):
   eighteen comparisons, the first five only at the names that have [P].
   Under the premises of each statement, four steps that add an equation
   answer environments with the same observations at [P], and
   [expand_head] answers the same in both. Three of the steps use
   [Flambda2_types.add_equation join choices fuel] (FlambdaMeet.v), with
   the same [join], [choices] and nonzero [fuel] for both environments.

   - [alias_step_of_new_variable_same_observations_statement]: a variable
     defined and made an alias of a symbol.
   - [alias_equation_of_new_variable_same_observations_statement]: the
     equation of that step.
   - [expand_head_same_observations_statement]: the head of a type.
   - [unknown_of_new_variable_same_observations_statement]: a variable
     defined and given the unknown type of its kind.
   - [block_to_new_symbol_then_alias_same_observations_statement]: a
     symbol defined and given a block type, then a variable of that type
     made an alias of it.

   The proofs are in FlambdaMeetEnvObservationsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaMeetDepthSpec
  FlambdaTypingEnvObservationsSpec FlambdaMeetEnvAliasStepSpec
  FlambdaMeetEnvAliasToSymbolSpec FlambdaMeetEnvAliasOfBlockSpec.
Import ListNotations.

(* ======================================================================== *)
(* A new variable made an alias of a symbol                                 *)
(* ======================================================================== *)

(* If [env_after_alias_of_new_variable] (FlambdaMeetEnvAliasToSymbolSpec.v)
   relates [t1] to [t1'], it relates [t2] to some [t2'], and [t1'] and [t2']
   have the same observations at [P]. *)
Definition alias_step_of_new_variable_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 t1' : Typing_env.t) (x : variable)
    (k : flambda_kind) (m : symbol),
    same_observations_on P t1 t2 ->
    env_after_alias_of_new_variable t1 x k (Symbol m) t1' ->
    ∃ t2' : Typing_env.t,
      env_after_alias_of_new_variable t2 x k (Symbol m) t2'
      ∧ same_observations_on P t1' t2'.

(* After [x] is defined at [k] with the normal name mode in [t1] and in
   [t2], the equation that gives [x] the alias type of [m] answers
   environments with the same observations at [P]. A successful alias call
   here demotes [Name_var x] and has [Symbol m] as the canonical element
   ([add_alias_to_symbol_result_statement],
   FlambdaTypingEnvAfterAliasSpec.v). *)
Definition alias_equation_of_new_variable_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t) (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (x : variable) (k : flambda_kind)
    (m : symbol) (result1 : Typing_env.add_alias_result),
    same_observations_on P t1 t2 ->
    P (Name_var x) ->
    P (Name_symbol m) ->
    fuel <> 0%nat ->
    Typing_env.is_bottom t1 = false ->
    Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types t1)
    = None ->
    Typing_env.get_canonical_simple_ignoring_name_mode t1 (Var x) = Var x ->
    Typing_env.get_canonical_simple_ignoring_name_mode t1 (Symbol m)
    = Symbol m ->
    Typing_env.add_alias
      (Typing_env.add_variable_definition t1 x k Name_mode.normal) (Var x)
      (Symbol m)
    = Some (Ok result1) ->
    simple_type_found t1 k (Symbol m) ->
    ∃ after1 after2 : Typing_env.t,
      Flambda2_types.add_equation join choices fuel
        (Typing_env.add_variable_definition t1 x k Name_mode.normal)
        (Name_var x) (alias_type_of k (Symbol m))
      = Some after1
      ∧ Flambda2_types.add_equation join choices fuel
          (Typing_env.add_variable_definition t2 x k Name_mode.normal)
          (Name_var x) (alias_type_of k (Symbol m))
        = Some after2
      ∧ same_observations_on P after1 after2.

(* ======================================================================== *)
(* The head of a type                                                       *)
(* ======================================================================== *)

(* If [ty] is the alias type of a simple [s], the statement assumes [P] of
   each name among [s] and its canonical element in [t1]
   ([canonical_element_of], FlambdaEnvAliasesSpec.v). Then [expand_head]
   answers the same for [ty] in [t1] and in [t2]. *)
Definition expand_head_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t) (ty : flambda_type),
    same_observations_on P t1 t2 ->
    (∀ (s : simple) (n : name),
       get_alias_opt ty = Some s ->
       (name_of_simple s = Some n
        ∨ name_of_simple (canonical_element_of (Typing_env.aliases t1) s)
          = Some n) ->
       P n) ->
    expand_head t1 ty = expand_head t2 ty.

(* ======================================================================== *)
(* A new variable given the unknown type                                    *)
(* ======================================================================== *)

(* If [Var x] is its own canonical element in [t1], with the name mode
   ignored, it is its own in [t2] too. After [x] is defined at [k] with the
   same name mode in both, the equation that gives [x] the type [unknown k]
   answers environments with the same observations at [P]. *)
Definition unknown_of_new_variable_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t) (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (x : variable) (k : flambda_kind)
    (name_mode : Name_mode.t),
    same_observations_on P t1 t2 ->
    fuel <> 0%nat ->
    Typing_env.get_canonical_simple_ignoring_name_mode t1 (Var x) = Var x ->
    Typing_env.get_canonical_simple_ignoring_name_mode t2 (Var x) = Var x
    ∧ ∃ after1 after2 : Typing_env.t,
        Flambda2_types.add_equation join choices fuel
          (Typing_env.add_variable_definition t1 x k name_mode) (Name_var x)
          (unknown k)
        = Some after1
        ∧ Flambda2_types.add_equation join choices fuel
            (Typing_env.add_variable_definition t2 x k name_mode)
            (Name_var x) (unknown k)
          = Some after2
        ∧ same_observations_on P after1 after2.

(* ======================================================================== *)
(* A variable with a block type made an alias of a new symbol               *)
(* ======================================================================== *)

(* The two final environments have the same observations at [P]. Where
   [m] is not a defined symbol of [t1] and [t2] is well formed,
   [undefined_symbol_not_bound_statement]
   (FlambdaTypingEnvObservationsBoundSpec.v) gives the premise that [m]
   has no entry in [t2]. *)
Definition block_to_new_symbol_then_alias_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 : Typing_env.t) (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (x : variable) (m : symbol)
    (tag : Z) (symbols : list symbol),
    let ty := block_of_symbols tag symbols in
    let defined1 := Typing_env.add_symbol_definition t1 m in
    let defined2 := Typing_env.add_symbol_definition t2 m in
    let typed1 := Typing_env.replace_equation defined1 (Name_symbol m) ty in
    let typed2 := Typing_env.replace_equation defined2 (Name_symbol m) ty in
    same_observations_on P t1 t2 ->
    P (Name_var x) ->
    (Typing_env.min_binding_time t1 <= Binding_time.earliest_var)%Z ->
    join_of_nothing join ->
    fuel <> 0%nat ->
    Keyed.lookup name_eqb (Name_symbol m) (Typing_env.names_to_types t1)
    = None ->
    Keyed.lookup name_eqb (Name_symbol m) (Typing_env.names_to_types t2)
    = None ->
    Typing_env.get_canonical_simple_ignoring_name_mode t1 (Symbol m)
    = Symbol m ->
    ~ aliases_mention (Typing_env.aliases t1) (Name_var x) ->
    Typing_env.find t1 (Name_var x) (Some Value) = Some ty ->
    (Typing_env.get_canonical_simple_ignoring_name_mode t2 (Symbol m)
     = Symbol m
     ∧ ~ aliases_mention (Typing_env.aliases t2) (Name_var x)
     ∧ Typing_env.find t2 (Name_var x) (Some Value) = Some ty)
    ∧ ∃ result1 result2 : Typing_env.add_alias_result,
        Flambda2_types.add_equation join choices fuel defined1
          (Name_symbol m) ty
        = Some typed1
        ∧ Flambda2_types.add_equation join choices fuel defined2
            (Name_symbol m) ty
          = Some typed2
        ∧ Typing_env.add_alias typed1 (Var x) (Symbol m) = Some (Ok result1)
        ∧ Typing_env.add_alias typed2 (Var x) (Symbol m) = Some (Ok result2)
        ∧ Flambda2_types.add_equation join choices fuel typed1 (Name_var x)
            (alias_type_of Value (Symbol m))
          = Some
              (Typing_env.replace_equation
                 (Typing_env.add_alias_result_t result1) (Name_var x)
                 (alias_type_of Value (Symbol m)))
        ∧ Flambda2_types.add_equation join choices fuel typed2 (Name_var x)
            (alias_type_of Value (Symbol m))
          = Some
              (Typing_env.replace_equation
                 (Typing_env.add_alias_result_t result2) (Name_var x)
                 (alias_type_of Value (Symbol m)))
        ∧ same_observations_on P
            (Typing_env.replace_equation
               (Typing_env.add_alias_result_t result1) (Name_var x)
               (alias_type_of Value (Symbol m)))
            (Typing_env.replace_equation
               (Typing_env.add_alias_result_t result2) (Name_var x)
               (alias_type_of Value (Symbol m))).
