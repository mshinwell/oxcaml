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


(* What the state of the n-way join means, and its invariant.

   To be reviewed: every definition and statement of this file. The proofs
   are in FlambdaJoinStateProofs.v. The README.md of middle_end/flambda2/rocq/
   explains the term valuation.

   The join builds a target environment from a source environment and the
   joined environments, its inputs. An environment knows a variable when it
   binds it ([knows], FlambdaJoinSpec.v). The invariant [state_true] asks
   [state_valid] (FlambdaJoinEnvSpec.v), which is about the names of the
   state; [state_holds], which says what the equations kept in the state mean
   under [target_valuation], a valuation of the target for each valuation of
   an input; and that the source is a given one. The equations of the target
   are asked only of runs in which the value of every [Simple] whose
   variables the input or the source knows, if it is a block, has its tag in
   range ([tags_at]).

   The statements: the three functions that the join of types calls meet
   their contracts of FlambdaJoinSpec.v with this invariant, which has the
   witnesses that the interface asks for; what [recover_inverse_relations]
   does; the state that a join starts from has the invariant, and the phases
   before the variables of the target are defined keep it, given a join of
   types that meets its contract with it. [first_phases_true_statement]
   assumes [parameters_type_eqb_sound] and [expand_const_sound]. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec.
Import ListNotations.

(* ======================================================================== *)
(* One valuation of the target for each valuation of an input               *)
(* ======================================================================== *)

(* The input [use] or the source knows [x]. *)
Definition known_to (s : Join_env.t) (use : Typing_env.t) (x : variable)
    : bool :=
  Typing_env.mem None use (Name_var x)
  || Typing_env.mem None (Join_env.source_env s) (Name_var x).

(* The valuation of the target at an input: a variable that the join has
   made has the value of its definition there, if any; a variable that the
   input or the source knows keeps its value; any other variable has none. *)
Definition target_valuation (s : Join_env.t) (index : Index.t)
    (use : Typing_env.t) (valuation : env) : env :=
  tabulate (value_of_definition s index valuation)
    (domain (Join_env.definitions_of_existentials s))
  ++ filter_bindings (fun x _ => known_to s use x) valuation.

(* At a valid state, [target_valuation] is a witness for
   [valid_states_have_witnesses], and it agrees with the valuation of the
   input on the variables that the source knows. *)
Definition target_valuation_extends_statement : Prop :=
  ∀ (s : Join_env.t) (index : Index.t) (use : Typing_env.t) (valuation : env),
    state_valid s ->
    Join_env.joined_env s index = Some use ->
    extends_input Join_env.joined_env Join_env.definitions_of_existentials s
      index valuation (target_valuation s index use valuation)
    ∧ agrees_on_known (Join_env.source_env s) valuation
        (target_valuation s index use valuation).

(* ======================================================================== *)
(* What the state means                                                     *)
(* ======================================================================== *)

(* A variable that the target has so far, or that a joined environment
   knows. *)
Definition in_reach (s : Join_env.t) (x : variable) : Prop :=
  exists_in_target_env kind_in_target_env s x = true
  ∨ ∃ (index : Index.t) (use : Typing_env.t),
      Join_env.joined_env s index = Some use ∧ knows use x.

(* The value of every [Simple] whose variables the input or the source
   knows, if it is a block, has its tag in range ([blocks_have_tags],
   FlambdaJoinSpec.v). *)
Definition tags_at (s : Join_env.t) (use : Typing_env.t)
    (statics : static_env) (valuation : env) : Prop :=
  blocks_have_tags (fun x => known_to s use x = true) statics valuation.

(* An equation of the target on [x] holds: [x] is in the target, the type
   mentions only variables in reach, and at every input, under a valuation
   that satisfies it strictly and meets [tags_at], the value of [x] under
   [target_valuation], if it has one, has the type. The type may mention
   variables not yet in the target: the join adds an equation first. *)
Definition equation_holds (s : Join_env.t) (x : variable)
    (ty : flambda_type) : Prop :=
  exists_in_target_env kind_in_target_env s x = true
  ∧ (∀ y : variable, y ∈ free_variables ty -> in_reach s y)
  ∧ ∀ (index : Index.t) (use : Typing_env.t) (statics : static_env)
      (valuation : env) (v : value),
      Join_env.joined_env s index = Some use ->
      typing_env_satisfied_strictly statics valuation use ->
      tags_at s use statics valuation ->
      lookup x (target_valuation s index use valuation) = Some v ->
      type_satisfied statics (target_valuation s index use valuation) v ty.

Definition equations_hold (s : Join_env.t) : Prop :=
  ∀ (x : variable) (ty : flambda_type),
    lookup x (Join_env.types_in_target_env s) = Some ty ->
    equation_holds s x ty.

(* The types kept to be joined for [x] hold: each is in scope and kinded in
   the environment of its index, and at an input where [x] has a value there
   is a type for that input, which the value has. *)
Definition types_hold (s : Join_env.t) (x : variable)
    (types : Keyed.finite_map Index.t flambda_type) : Prop :=
  exists_in_target_env kind_in_target_env s x = true
  ∧ (∀ (index : Index.t) (t : flambda_type),
       Keyed.lookup Index.equal index types = Some t ->
       ∃ use : Typing_env.t,
         Join_env.joined_env s index = Some use
         ∧ type_in_scope use t
         ∧ type_kinded use t)
  ∧ ∀ (index : Index.t) (use : Typing_env.t) (statics : static_env)
      (valuation : env) (v : value),
      Join_env.joined_env s index = Some use ->
      typing_env_satisfied_strictly statics valuation use ->
      lookup x (target_valuation s index use valuation) = Some v ->
      ∃ t : flambda_type,
        Keyed.lookup Index.equal index types = Some t
        ∧ type_satisfied statics valuation v t.

Definition types_to_join_hold (s : Join_env.t) : Prop :=
  ∀ (x : variable) (types : Keyed.finite_map Index.t flambda_type),
    lookup x (Join_env.types_in_joined_envs s) = Some types ->
    types_hold s x types.

(* Every input at which the definition of [e], a variable that the join has
   made, has a [Simple] knows [x], the variable that is to be an alias of
   [e]. *)
Definition alias_located (s : Join_env.t) (e x : variable) : Prop :=
  ∀ (simples : Simples_in_joined_envs.t) (kind : flambda_kind)
    (index : Index.t) (simple : simple),
    lookup e (Join_env.definitions_of_existentials s) = Some (simples, kind)
    ->
    Simples_in_joined_envs.find index simples = Some simple ->
    ∃ use : Typing_env.t,
      Join_env.joined_env s index = Some use ∧ knows use x.

(* [x] has an equation in the level kept with every joined environment: the
   equations that the join cut from that environment. *)
Definition joined_everywhere (s : Join_env.t) (x : variable) : Prop :=
  ∀ (index : Index.t) (use : Typing_env.t)
    (equations : Keyed.finite_map name flambda_type),
    Keyed.lookup Index.equal index (Join_env.joined_envs s)
    = Some (use, equations) ->
    Keyed.is_bound name_eqb (Name_var x) equations = true.

(* [x], a variable of the target that is to be an alias of [e], has the value
   of [e] at every input where [x] has a value. It is also located
   ([alias_located]) and, if the source knows it, has an equation in every
   level ([joined_everywhere]). With these two parts, the converse of the
   first follows from two conditions on the run
   ([aliases_have_values_of_values_statement], FlambdaJoinDefineSpec.v). *)
Definition alias_holds (s : Join_env.t) (e x : variable) : Prop :=
  exists_in_target_env kind_in_target_env s x = true
  ∧ is_existential s e
  ∧ (∀ (index : Index.t) (use : Typing_env.t) (statics : static_env)
       (valuation : env) (v : value),
       Join_env.joined_env s index = Some use ->
       typing_env_satisfied_strictly statics valuation use ->
       lookup x (target_valuation s index use valuation) = Some v ->
       lookup e (target_valuation s index use valuation) = Some v)
  ∧ alias_located s e x
  ∧ (knows (Join_env.source_env s) x -> joined_everywhere s x).

Definition aliases_hold (s : Join_env.t) : Prop :=
  ∀ e x : variable,
    x
    ∈ Aliases_of_existentials.aliases_of_existential_var
        (Join_env.aliases_of_existentials s) e ->
    alias_holds s e x.

(* Each [Simple] of the vector is at the index of a joined environment, and
   in its scope. *)
Definition vector_in_envs (s : Join_env.t)
    (simples : Simples_in_joined_envs.t) : Prop :=
  ∀ (index : Index.t) (simple : simple),
    Simples_in_joined_envs.find index simples = Some simple ->
    ∃ use : Typing_env.t,
      Join_env.joined_env s index = Some use ∧ simple_in_scope use simple.

Definition definitions_in_envs (s : Join_env.t) : Prop :=
  ∀ (x : variable) (simples : Simples_in_joined_envs.t)
    (kind : flambda_kind),
    lookup x (Join_env.definitions_of_existentials s) = Some (simples, kind) ->
    vector_in_envs s simples.

(* What the equations kept in the state mean. *)
Definition state_holds (s : Join_env.t) : Prop :=
  equations_hold s
  ∧ types_to_join_hold s
  ∧ aliases_hold s
  ∧ definitions_in_envs s.

(* The invariant of the state of a join whose source is [source]. Since the
   join of types keeps the invariant that it is given, the last conjunct
   shows that it keeps the source. *)
Definition state_true (source : Typing_env.t) (s : Join_env.t) : Prop :=
  state_valid s ∧ state_holds s ∧ Join_env.source_env s = source.

(* ======================================================================== *)
(* The invariant, and the functions that the join of types calls            *)
(* ======================================================================== *)

(* The equality of types that stands for physical equality: if it finds [t]
   equal to [t'], a value of [t'] has [t]. The join compares the type of the
   least index with each of the others, and keeps it if every comparison
   succeeds. *)
Definition parameters_type_eqb_sound (p : Join_env.parameters) : Prop :=
  ∀ (t t' : flambda_type) (statics : static_env) (valuation : env)
    (v : value),
    Join_env.type_eqb p t t' = true ->
    type_satisfied statics valuation v t' ->
    type_satisfied statics valuation v t.

(* The state that a join starts from has the invariant, if the names to
   avoid include every variable that the source or an input knows. *)
Definition created_state_true_statement : Prop :=
  ∀ (avoid : list variable) (source : Typing_env.t) (envs : Joined_envs.t),
    (∀ x : variable, knows source x -> x ∈ avoid) ->
    (∀ (index : Index.t) (use : Typing_env.t) (x : variable),
       Joined_envs.get_nth_joined_env envs index = Some use ->
       knows use x ->
       x ∈ avoid) ->
    state_true source
      (Join_env.create envs
         (Bindings_in_target_env.from_source_env avoid source)).

(* The invariant has the witnesses that the interface with the join of
   types asks for. *)
Definition state_true_has_witnesses_statement : Prop :=
  ∀ source : Typing_env.t,
    valid_states_have_witnesses Join_env.joined_env
      Join_env.definitions_of_existentials (state_true source).

(* This statement and the two after it: the three functions that the join
   of types calls meet their contracts (FlambdaJoinSpec.v) with the
   invariant. *)
Definition n_way_join_simples_true_statement : Prop :=
  ∀ (p : Join_env.parameters) (fuel : nat) (source : Typing_env.t),
    fresh_avoids p ->
    parameters_type_eqb_sound p ->
    n_way_join_simples_sound typing_env_invariant Join_env.joined_env
      Join_env.definitions_of_existentials kind_in_target_env
      (state_true source) state_kinded (Join_env.n_way_join_simples p fuel).

Definition import_type_true_statement : Prop :=
  ∀ (p : Join_env.parameters) (fuel : nat) (source : Typing_env.t),
    fresh_avoids p ->
    parameters_type_eqb_sound p ->
    import_type_sound typing_env_invariant Join_env.joined_env
      Join_env.definitions_of_existentials kind_in_target_env
      (state_true source) state_kinded (Join_env.import_type p fuel).

Definition n_way_join_env_extension_true_statement : Prop :=
  ∀ (p : Join_env.parameters) (fuel : nat) (source : Typing_env.t),
    fresh_avoids p ->
    parameters_type_eqb_sound p ->
    env_extension_eqb_sound p ->
    n_way_join_env_extension_sound typing_env_invariant Join_env.joined_env
      Join_env.definitions_of_existentials kind_in_target_env
      (state_true source) state_kinded
      (Join_env.n_way_join_env_extension p fuel).

(* ======================================================================== *)
(* The aliases of the variables of the source                               *)
(* ======================================================================== *)

(* Each equation of the level kept with a joined environment is a type that
   the environment gives the name. The levels are cut from the environments
   ([cut_equations_found_statement], FlambdaTypingEnvInvariantSpec.v). *)
Definition levels_found (envs : Joined_envs.t) : Prop :=
  ∀ (index : Index.t) (use : Typing_env.t)
    (equations : Keyed.finite_map name flambda_type) (n : name)
    (ty : flambda_type),
    Keyed.lookup Index.equal index envs = Some (use, equations) ->
    Keyed.lookup name_eqb n equations = Some ty ->
    ∃ binding_time_and_mode : Binding_time.With_name_mode.t,
      Keyed.lookup name_eqb n (Typing_env.names_to_types use)
      = Some (ty, binding_time_and_mode).

(* The first phase of the join, [join_aliases_into_bindings], deals with the
   variables of the target that have an equation in every level. From a state
   whose variables are those of the source, a call that answers keeps the
   invariant, and the state grows. *)
Definition join_aliases_true_statement : Prop :=
  ∀ (p : Join_env.parameters) (fuel : nat) (source : Typing_env.t)
    (s s' : Join_env.t),
    fresh_avoids p ->
    parameters_type_eqb_sound p ->
    state_true source s ->
    state_kinded s ->
    joined_envs_are typing_env_invariant s ->
    joined_envs_are typing_env_kinded s ->
    levels_found (Join_env.joined_envs s) ->
    (∀ x : variable,
       exists_in_target_env kind_in_target_env s x = true -> knows source x)
    ->
    Join_env.join_aliases_into_bindings p fuel s (Join_env.joined_envs s)
    = Some s' ->
    state_true source s'
    ∧ state_grows Join_env.joined_env Join_env.definitions_of_existentials
        kind_in_target_env s s'.

(* ======================================================================== *)
(* The relations that the rounds recover                                    *)
(* ======================================================================== *)

(* The relation on [x] whose result [r] holds is true at every input where
   [x] has a value, under a valuation that satisfies the input strictly and
   meets [tags_at]: there [r] holds the number that the relation gives. *)
Definition relation_holds_at (s : Join_env.t) (r : variable)
    (relation : Relation.t) (x : variable) : Prop :=
  exists_in_target_env kind_in_target_env s x = true
  ∧ exists_in_target_env kind_in_target_env s r = true
  ∧ ∀ (index : Index.t) (use : Typing_env.t) (statics : static_env)
      (valuation : env) (v : value),
      Join_env.joined_env s index = Some use ->
      typing_env_satisfied_strictly statics valuation use ->
      tags_at s use statics valuation ->
      lookup x (target_valuation s index use valuation) = Some v ->
      ∃ i : Z,
        lookup r (target_valuation s index use valuation)
        = Some (Value_const (Naked_immediate i))
        ∧ relation_holds statics relation v i.

Definition relations_hold (s : Join_env.t)
    (relations : Join_env.inverse_relations) : Prop :=
  ∀ (r : variable) (relation : Relation.t) (n : name),
    relation_recorded relations r relation n ->
    ∃ x : variable, n = Name_var x ∧ relation_holds_at s r relation x.

(* Given the type joined for [x] and the relations kept so far, the type
   that [recover_inverse_relations] answers, if any, mentions no variable
   that the given type does not mention, except [x]. *)
Definition recover_free_variables_statement : Prop :=
  ∀ (relations relations' : Join_env.inverse_relations) (x : variable)
    (ty ty' : flambda_type) (y : variable),
    Join_env.recover_inverse_relations relations (Name_var x) ty
    = Some (ty', relations') ->
    y ∈ free_variables ty' ->
    y ∈ free_variables ty ∨ y = x.

(* A relation that it adds is on [x], its result is held by a variable of
   the given type, and for a value of that type whose blocks have tags in
   range, that variable holds the number that the relation gives. A type of
   variants says of a block of any tag that its variable for the tag holds
   the tag, but [Get_tag] relates a block to its tag only if the tag is in
   range. *)
Definition recovered_relations_hold_statement : Prop :=
  ∀ (relations relations' : Join_env.inverse_relations) (x : variable)
    (ty ty' : flambda_type) (r : variable) (relation : Relation.t) (n : name),
    Join_env.recover_inverse_relations relations (Name_var x) ty
    = Some (ty', relations') ->
    relation_recorded relations' r relation n ->
    relation_recorded relations r relation n
    ∨ (n = Name_var x
       ∧ r ∈ free_variables ty
       ∧ ∀ (statics : static_env) (vars : env) (v : value),
           (∀ (tag : Z) (fields : list value),
              block_of statics v = Some (tag, fields) -> is_tag tag) ->
           type_satisfied statics vars v ty ->
           ∃ i : Z,
             lookup r vars = Some (Value_const (Naked_immediate i))
             ∧ relation_holds statics relation v i).

(* If the value of [x] has the given type and its blocks have tags in range,
   it has the type answered: the relation that is put in the extension for
   the blocks of a type of variants is true of the variable for the tag. *)
Definition recover_keeps_meaning_statement : Prop :=
  ∀ (relations relations' : Join_env.inverse_relations) (x : variable)
    (ty ty' : flambda_type) (statics : static_env) (vars : env) (v : value),
    Join_env.recover_inverse_relations relations (Name_var x) ty
    = Some (ty', relations') ->
    lookup x vars = Some v ->
    (∀ (tag : Z) (fields : list value),
       block_of statics v = Some (tag, fields) -> is_tag tag) ->
    type_satisfied statics vars v ty ->
    type_satisfied statics vars v ty'.

(* ======================================================================== *)
(* The rounds                                                               *)
(* ======================================================================== *)

(* The type that [expand_const] gives a constant mentions no variable, is
   kinded in every environment, and the constant has it. The compiler's type
   for a tagged immediate is a type of variants whose immediates are an alias
   of a constant, which has its kind in any environment. *)
Definition expand_const_sound (p : Join_env.parameters) : Prop :=
  ∀ c : const,
    free_variables (Join_env.expand_const p c) = []
    ∧ (∀ tenv : Typing_env.t, type_kinded tenv (Join_env.expand_const p c))
    ∧ ∀ (statics : static_env) (valuation : env),
        type_satisfied statics valuation (Value_const c)
          (Join_env.expand_const p c).

(* The rounds that join the types kept ([n_way_join_delayed_equations]) keep
   the invariant and [relations_hold], given a join of types that meets its
   contract with the invariant and equations to join that satisfy
   [types_hold]. This holds whether or not they recover relations. *)
Definition delayed_equations_true_statement : Prop :=
  ∀ (source : Typing_env.t) (jt : Join_env.n_way_join_type)
    (choices : Join_env.choices) (fuel : nat) (s s' : Join_env.t)
    (equations : finite_map (Keyed.finite_map Index.t flambda_type))
    (relations relations' : Join_env.inverse_relations),
    n_way_join_type_sound typing_env_invariant Join_env.joined_env
      Join_env.definitions_of_existentials kind_in_target_env
      (state_true source) state_kinded jt ->
    (∀ (var : variable) (types : Keyed.finite_map Index.t flambda_type),
       lookup var equations = Some types -> types_hold s var types) ->
    state_true source s ->
    joined_envs_are typing_env_invariant s ->
    joined_envs_are typing_env_kinded s ->
    relations_hold s relations ->
    Join_env.n_way_join_delayed_equations fuel choices jt s relations
      equations
    = Some (relations', s') ->
    state_true source s'
    ∧ relations_hold s' relations'
    ∧ state_grows Join_env.joined_env Join_env.definitions_of_existentials
        kind_in_target_env s s'.

(* The loop over the variables that the join has made ([n_way_join_loop])
   keeps them likewise, given definitions that the state has. *)
Definition loop_true_statement : Prop :=
  ∀ (source : Typing_env.t) (jt : Join_env.n_way_join_type)
    (choices : Join_env.choices) (p : Join_env.parameters)
    (depth fuel : nat) (s s' : Join_env.t)
    (relations relations' : Join_env.inverse_relations)
    (existentials : finite_map (Simples_in_joined_envs.t * flambda_kind)),
    n_way_join_type_sound typing_env_invariant Join_env.joined_env
      Join_env.definitions_of_existentials kind_in_target_env
      (state_true source) state_kinded jt ->
    expand_const_sound p ->
    (∀ (x : variable) (definition : Simples_in_joined_envs.t * flambda_kind),
       lookup x existentials = Some definition ->
       lookup x (Join_env.definitions_of_existentials s) = Some definition) ->
    state_true source s ->
    joined_envs_are typing_env_invariant s ->
    joined_envs_are typing_env_kinded s ->
    relations_hold s relations ->
    Join_env.n_way_join_loop depth p fuel choices jt s relations existentials
    = Some (relations', s') ->
    state_true source s'
    ∧ relations_hold s' relations'
    ∧ state_grows Join_env.joined_env Join_env.definitions_of_existentials
        kind_in_target_env s s'.

(* The phases of [cut_and_n_way_join0] before the variables of the target
   are defined keep the invariant and [relations_hold]; their result is what
   [define_or_eliminate_variables_and_add_equations] is given. The theorem
   assumes that the names to avoid include what the source and the joined
   environments know, that each joined environment has its invariant and is
   kinded, [levels_found], and that a variable of the source has the source's
   kind in each joined environment that has it. *)
Definition first_phases_true_statement : Prop :=
  ∀ (source : Typing_env.t) (jt : Join_env.n_way_join_type)
    (choices : Join_env.choices) (p : Join_env.parameters) (fuel : nat)
    (avoid : list variable) (envs : Joined_envs.t) (s1 s2 s3 : Join_env.t)
    (relations2 relations3 : Join_env.inverse_relations),
    n_way_join_type_sound typing_env_invariant Join_env.joined_env
      Join_env.definitions_of_existentials kind_in_target_env
      (state_true source) state_kinded jt ->
    fresh_avoids p ->
    parameters_type_eqb_sound p ->
    expand_const_sound p ->
    (∀ x : variable, knows source x -> x ∈ avoid) ->
    (∀ (index : Index.t) (use : Typing_env.t) (x : variable),
       Joined_envs.get_nth_joined_env envs index = Some use ->
       knows use x ->
       x ∈ avoid) ->
    (∀ (index : Index.t) (use : Typing_env.t),
       Joined_envs.get_nth_joined_env envs index = Some use ->
       typing_env_invariant use) ->
    (∀ (index : Index.t) (use : Typing_env.t),
       Joined_envs.get_nth_joined_env envs index = Some use ->
       typing_env_kinded use) ->
    levels_found envs ->
    (∀ (index : Index.t) (use : Typing_env.t) (x : variable)
       (kind : flambda_kind) (ty : flambda_type)
       (binding_time_and_mode : Binding_time.With_name_mode.t),
       Joined_envs.get_nth_joined_env envs index = Some use ->
       simple_of_kind use (Var x) kind ->
       Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types source)
       = Some (ty, binding_time_and_mode) ->
       FlambdaTypeGrammar.kind ty = kind) ->
    Join_env.join_aliases_into_bindings p fuel
      (Join_env.create envs
         (Bindings_in_target_env.from_source_env avoid source))
      envs
    = Some s1 ->
    Join_env.n_way_join_delayed_equations fuel choices jt s1 []
      (Join_env.new_equations_in_joined_envs s1
         (Join_env.create envs
            (Bindings_in_target_env.from_source_env avoid source)))
    = Some (relations2, s2) ->
    Join_env.n_way_join_loop (Join_env.join_depth p) p fuel choices jt s2
      relations2
      (Join_env.new_definitions_of_existentials s2
         (Join_env.create envs
            (Bindings_in_target_env.from_source_env avoid source)))
    = Some (relations3, s3) ->
    state_true source s3
    ∧ relations_hold s3 relations3
    ∧ state_grows Join_env.joined_env Join_env.definitions_of_existentials
        kind_in_target_env
        (Join_env.create envs
           (Bindings_in_target_env.from_source_env avoid source))
        s3.
