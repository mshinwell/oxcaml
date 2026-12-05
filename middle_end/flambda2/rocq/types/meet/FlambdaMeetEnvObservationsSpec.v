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



(* This file states, for four steps that add an equation to a typing
   environment and for the lookup of the head of a type, that two
   typing environments that have the same observations give answers
   that have the same observations, or the same answer.

   "[t1] and [t2] have the same observations at [P]" means
   [same_observations_on P t1 t2]
   (FlambdaTypingEnvObservationsSpec.v): eighteen comparisons, of
   which the first five are at the names that have the property [P]
   and the other thirteen do not depend on [P]. Every statement here
   has that premise, and is for every [P].

   [Flambda2_types.add_equation join choices fuel] (FlambdaMeet.v)
   adds an equation to a typing environment. [join] is the join of
   environments that the meet can call, [choices] are the choices of
   the meet, and [fuel] bounds the depth of the recursion of the
   meet. In the statements about it, the two environments are given
   the same [join], [choices] and [fuel], and the fuel is not zero.
   Statements 2 and 4 are for every join. Statement 5 has a premise
   on the join.

   1. A variable is defined and made an alias of a symbol.
   [env_after_alias_of_new_variable t x k (Symbol m) t']
   (FlambdaMeetEnvAliasToSymbolSpec.v) holds when: [x] is defined in
   [t] at the kind [k] with the normal name mode;
   [Typing_env.add_alias] of [Var x] and [Symbol m] then answers
   [Some (Ok result)], with [Name_var x] as the name demoted and
   [Symbol m] as the canonical element; and [t'] is the typing
   environment of [result] after [Typing_env.replace_equation] gives
   [x] the type [alias_type_of k (Symbol m)].
   [alias_step_of_new_variable_same_observations_statement]: [t1] and
   [t2] have the same observations at [P], and the relation holds of
   [t1] and [t1']. Then it holds of [t2] and some [t2'], and [t1']
   and [t2'] have the same observations at [P]. The statement has no
   premise that [x] is new, that [x] or [m] has [P], or on the least
   binding time: the step defines [x] with the normal name mode in
   both environments, and that is the name mode that
   [Typing_env.add_alias] records for [x].

   2. The equation of that step.
   FlambdaMeetEnvAliasStepSpec.v gives the answer of
   [Flambda2_types.add_equation] for a variable just defined and the
   alias type of a simple.
   [alias_equation_of_new_variable_same_observations_statement] has
   the premises of that file at [t1], for the symbol [m]: the bottom
   flag of [t1] is false; [x] has no entry in the map from names to
   types of [t1]; the canonical elements of [Var x] and of [Symbol m]
   in [t1], with the name mode ignored, are [Var x] and [Symbol m];
   after [x] is defined at [k] with the normal name mode,
   [Typing_env.add_alias] of [Var x] and [Symbol m] answers
   [Some (Ok result1)]; and [simple_type_found t1 k (Symbol m)],
   which says that [Typing_env.find] answers for [m], at the kind
   [k], a type that is not an alias and whose description is not
   bottom. That file also asks that [Name_var x] is the name demoted
   and [Symbol m] the canonical element of the result; for a
   variable and a symbol this follows
   ([add_alias_to_symbol_result_statement],
   FlambdaTypingEnvAfterAliasSpec.v), and it is not a premise here.
   The statement also asks that [Name_var x] and [Name_symbol m]
   have [P]. It concludes that [Flambda2_types.add_equation], after
   the definition of [x], on [Name_var x] and
   [alias_type_of k (Symbol m)], answers an environment for [t1] and
   one for [t2], and that the two have the same observations at [P].
   The premises are sufficient.

   3. The head of a type. [expand_head tenv ty] (FlambdaExpandHead.v)
   answers an expanded type, or [None]. For a type that is not an
   alias it does not use the environment. For the alias type of a
   simple [s] it looks for the canonical element of [s] that a type
   may use; for a canonical element that is a name it then looks up
   the type of the name. [expand_head_same_observations_statement]:
   [t1] and [t2] have the same observations at [P]; and, if [ty] is
   the alias type of a simple [s], [P] holds of the name of [s] and
   of the name of the canonical element of [s] in [t1]
   ([canonical_element_of], FlambdaEnvAliasesSpec.v). The two can be
   one name, and a constant has no name. Then
   [expand_head t1 ty = expand_head t2 ty]. For a type that is not
   an alias the condition on [P] asks nothing.

   4. A variable is defined and given the unknown type of its kind.
   FlambdaMeetEnvUnknownOfNewVariableSpec.v gives the answer of the
   equation for one environment, and says where Simplify takes this
   step. [unknown_of_new_variable_same_observations_statement]: [t1]
   and [t2] have the same observations at [P], and the canonical
   element of [Var x] in [t1], with the name mode ignored, is
   [Var x]. Then the canonical element of [Var x] in [t2] is
   [Var x]; and after [x] is defined at the kind [k] with one name
   mode in both, [Flambda2_types.add_equation] on [Name_var x] and
   [unknown k] answers an environment for [t1] and one for [t2], and
   the two have the same observations at [P]. The statement has no
   premise that [x] is new.

   5. A symbol is defined and given a block type, and a variable
   that has that type is made an alias of the symbol.
   FlambdaMeetEnvAliasOfBlockSpec.v defines the type,
   [block_of_symbols tag symbols], gives the answers of the two
   equations for one environment
   ([block_to_new_symbol_then_alias_statement]), and says where
   Simplify takes this step.
   [block_to_new_symbol_then_alias_same_observations_statement] has
   these premises. [t1] and [t2] have the same observations at [P],
   and [Name_var x] has [P]. The join has [join_of_nothing]
   (FlambdaMeetDepthSpec.v), the premise on the join of the
   statement for one environment. The least binding time of [t1] is
   at most [Binding_time.earliest_var]; with it the law of
   FlambdaTypingEnvObservationsKeptSpec.v for [Typing_env.add_alias]
   applies. The symbol [m] has no entry in the map from names to
   types of [t1], and none in that of [t2]. In [t1], the canonical
   element of [Symbol m], with the name mode ignored, is [Symbol m];
   the aliases do not mention [x]; and [Typing_env.find] answers the
   block type for [x] at the kind [Value].
   The conclusion has three parts. The last three premises hold of
   [t2]. For [t1] and for [t2]: after [m] is defined, the first
   equation answers the environment in which
   [Typing_env.replace_equation] gives [m] the block type; in that
   environment [Typing_env.add_alias] of [Var x] and [Symbol m]
   answers [Some (Ok result)]; and the second equation answers the
   typing environment of [result] after
   [Typing_env.replace_equation] gives [x] the alias type of [m].
   And the two environments that the second equation answers have
   the same observations at [P]. [Name_symbol m] need not have [P].

   The premise that [m] has no entry is asked of [t1] and of [t2].
   Where [m] is not a defined symbol of [t1] and [t2] is well
   formed, [undefined_symbol_not_bound_statement]
   (FlambdaTypingEnvObservationsBoundSpec.v) gives it for [t2].

   The proofs are in FlambdaMeetEnvObservationsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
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

(* [t1] and [t2] have the same observations at [P], and
   [env_after_alias_of_new_variable] holds of [t1], [x], [k],
   [Symbol m] and [t1']. Then it holds of [t2], [x], [k], [Symbol m]
   and some [t2'], and [t1'] and [t2'] have the same observations at
   [P]. *)
Definition alias_step_of_new_variable_same_observations_statement : Prop :=
  ∀ (P : name -> Prop) (t1 t2 t1' : Typing_env.t) (x : variable)
    (k : flambda_kind) (m : symbol),
    same_observations_on P t1 t2 ->
    env_after_alias_of_new_variable t1 x k (Symbol m) t1' ->
    ∃ t2' : Typing_env.t,
      env_after_alias_of_new_variable t2 x k (Symbol m) t2'
      ∧ same_observations_on P t1' t2'.

(* [t1] and [t2] have the same observations at [P]; [Name_var x] and
   [Name_symbol m] have [P]; the fuel is not zero. The bottom flag of
   [t1] is false; [x] has no entry in [t1]; [Var x] and [Symbol m]
   are their own canonical elements in [t1], with the name mode
   ignored; after [x] is defined at [k] with the normal name mode,
   [Typing_env.add_alias] of [Var x] and [Symbol m] answers
   [Some (Ok result1)]; and [simple_type_found t1 k (Symbol m)].
   Then, after [x] is defined in the same way in [t1] and in [t2],
   [Flambda2_types.add_equation] on [Name_var x] and
   [alias_type_of k (Symbol m)] answers an environment for each, and
   the two have the same observations at [P]. *)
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

(* [t1] and [t2] have the same observations at [P]. If [ty] is the
   alias type of a simple [s], [P] holds of the name of [s] and of
   the name of the canonical element of [s] in [t1], for each of the
   two that has a name. Then [expand_head] answers the same for [ty]
   in [t1] and in [t2]. *)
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

(* [t1] and [t2] have the same observations at [P]; the fuel is not
   zero; and the canonical element of [Var x] in [t1], with the name
   mode ignored, is [Var x]. Then the canonical element of [Var x] in
   [t2], with the name mode ignored, is [Var x]. After [x] is defined
   at [k] with the same name mode in [t1] and in [t2],
   [Flambda2_types.add_equation] on [Name_var x] and [unknown k]
   answers an environment for each, and the two have the same
   observations at [P]. *)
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

(* [ty] is the block type. [defined1] and [defined2] are [t1] and
   [t2] after the symbol [m] is defined, and [typed1] and [typed2]
   are those after [Typing_env.replace_equation] gives [m] the type
   [ty].
   The premises: [t1] and [t2] have the same observations at [P];
   [Name_var x] has [P]; the least binding time of [t1] is at most
   [Binding_time.earliest_var]; the join has [join_of_nothing]; the
   fuel is not zero; [m] has no entry in [t1] and none in [t2]; in
   [t1], [Symbol m] is its own canonical element with the name mode
   ignored, the aliases do not mention [x], and [Typing_env.find]
   answers [ty] for [x] at the kind [Value].
   The conclusion: the last three premises hold of [t2]. The first
   equation, on [defined1] and on [defined2], answers [typed1] and
   [typed2]. [Typing_env.add_alias] of [Var x] and [Symbol m] answers
   [Some (Ok result1)] in [typed1] and [Some (Ok result2)] in
   [typed2]. The second equation, on [typed1] and on [typed2],
   answers the typing environment of [result1] and that of [result2]
   after [Typing_env.replace_equation] gives [x] the alias type of
   [m]. Those two environments have the same observations at [P]. *)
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
