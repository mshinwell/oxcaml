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


(* Statements about the join put together with the meet (FlambdaJoinMeet.v).

   This file is to be reviewed: the statements. The proofs are in
   FlambdaJoinMeetProofs.v, which needs no review.

   The README.md of middle_end/flambda2/rocq/ explains the terms valuation,
   satisfies, contract and fuel. A meet may be made in an environment that
   has [typing_env_fits] (FlambdaMeetSpec.v). A join is given a source and a
   list of uses; the uses that are not bottom are the environments joined,
   and the join answers a target.

   - What FlambdaJoinMeet.v fixes for the join has what the join assumes of
     it, and what [model_join] adds to the target is true.
   - In the environment of the meet, the last phase of the join keeps an
     environment in which a meet may be made.
   - The join that the meet calls ([model_join_scoped_envs]) has the
     conclusions of its contract [join_scoped_envs_sound] that are not about
     values, and the one about values on the runs that have the conditions
     of [last_phase_satisfied_statement].
   - Under premises on its inputs and its run, and if its meet of expanded
     types has [meet_expanded_head_keeps], [model_join] has five of the six
     parts of [join_guarantees] (FlambdaJoinSpec.v). The sixth, about values,
     also needs a valid static environment and the conditions; it is stated
     for any meet of expanded types that has [meet_expanded_head_sound] too
     ([model_join_with_admits_use_statement]).

   The statements about the six parts assume [types_fit_otherwise] and
   [model_join_run]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinStateSpec
  FlambdaJoinDefineSpec FlambdaJoinFitsSpec FlambdaJoinAddsSpec
  FlambdaJoinKindsSpec FlambdaJoinNamesSpec FlambdaTypeAliasKindsSpec
  FlambdaJoinTypes FlambdaJoinTypesSpec FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetStepsSpec
  FlambdaMeetEnvSpec FlambdaMeetExamplesSpec FlambdaMeetKeepsSpec
  FlambdaJoinMeet.
Import ListNotations.

(* Converting an expanded type of FlambdaExpandHead.v to one of
   FlambdaJoinTypes.v ([join_expanded]) keeps the type and the kind. *)
Definition join_expanded_to_type_statement : Prop :=
  ∀ expanded : FlambdaExpandHead.Expanded_type.t,
    FlambdaJoinTypes.Expanded_type.to_type (join_expanded expanded)
    = FlambdaExpandHead.Expanded_type.to_type expanded
    ∧ FlambdaJoinTypes.Expanded_type.kind (join_expanded expanded)
      = FlambdaExpandHead.Expanded_type.kind expanded.

(* At every depth, the parameters of the join ([join_parameters]) have the
   four properties that the statements about the join of environments
   assume of parameters. *)
Definition join_parameters_sound_statement : Prop :=
  ∀ join_depth : nat,
    fresh_avoids (join_parameters join_depth)
    ∧ parameters_type_eqb_sound (join_parameters join_depth)
    ∧ env_extension_eqb_sound (join_parameters join_depth)
    ∧ expand_const_sound (join_parameters join_depth).

(* The expansion of heads given to the join of types meets its contract
   ([expand_head_sound], FlambdaJoinTypesSpec.v), with [typing_env_invariant]
   as the premise under which it keeps scope. *)
Definition expand_head_for_join_sound_statement : Prop :=
  FlambdaJoinTypesSpec.expand_head_sound typing_env_invariant
    expand_head_for_join.

(* [join_adds_true] (FlambdaJoinDefineSpec.v) holds of [model_join], for any
   choices, depth and fuel, under the premises of [join_with_true_statement]
   on the inputs, if some use is not bottom. *)
Definition model_join_true_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (meet_choices : meet_choices)
    (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t) (analysis : Analysis.t A),
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    (* CR-someday mshinwell: This premise leaves out the joins whose uses are
       all bottom. *)
    (∃ (index : Index.t) (use : Typing_env.t),
       use_at inputs index use ∧ Typing_env.is_bottom use = false) ->
    model_join join_choices meet_choices join_depth fuel avoid inputs
    = Some (target, analysis) ->
    join_adds_true meet_env_functions
      (model_meet_expanded_head join_choices meet_choices join_depth fuel)
      inputs target analysis.

(* ======================================================================== *)
(* The variables that the join defines, in the environment of the meet      *)
(* ======================================================================== *)

(* In an environment in which a meet may be made, defining variables that it
   does not know, each once, keeps it ([meet_env_kept], FlambdaMeetEnvSpec.v).
   The environment answered knows each of them at its kind and no other new
   variable, and has the same names to avoid. *)
Definition variables_defined_kept_statement : Prop :=
  ∀ (vars : list (variable * flambda_kind)) (menv : Meet_env.t),
    typing_env_fits (Meet_env.typing_env menv) ->
    NoDup (map fst vars) ->
    (∀ x : variable,
       x ∈ map fst vars ->
       Typing_env.mem None (Meet_env.typing_env menv) (Name_var x) = false) ->
    meet_env_kept menv (variables_defined meet_env_functions menv vars)
    ∧ (∀ (x : variable) (kind : flambda_kind),
         (x, kind) ∈ vars ->
         simple_of_kind
           (Meet_env.typing_env
              (variables_defined meet_env_functions menv vars))
           (Var x) kind)
    ∧ (∀ x : variable,
         Typing_env.mem None
           (Meet_env.typing_env
              (variables_defined meet_env_functions menv vars))
           (Name_var x)
         = true
         <-> Typing_env.mem None (Meet_env.typing_env menv) (Name_var x) = true
             ∨ x ∈ map fst vars)
    ∧ Meet_env.names_to_avoid (variables_defined meet_env_functions menv vars)
      = Meet_env.names_to_avoid menv.

(* None of these variables may occur in a term: each is defined at the name
   mode of the variables that exist only in types, so the environment
   answered does not know it at the normal mode. *)
Definition variables_defined_not_in_terms_statement : Prop :=
  ∀ (vars : list (variable * flambda_kind)) (menv : Meet_env.t)
    (x : variable),
    typing_env_fits (Meet_env.typing_env menv) ->
    NoDup (map fst vars) ->
    (∀ y : variable,
       y ∈ map fst vars ->
       Typing_env.mem None (Meet_env.typing_env menv) (Name_var y) = false) ->
    x ∈ map fst vars ->
    Typing_env.mem (Some Name_mode.normal)
      (Meet_env.typing_env (variables_defined meet_env_functions menv vars))
      (Name_var x)
    = false.

(* For a valid state of the join whose source is the typing environment of
   [menv], in which a meet may be made, defining the variables that the join
   brings in and then the variables [kept] that it has made, each once, keeps
   [menv]. The environment answered knows exactly the variables that the
   target is to have ([in_final_target], FlambdaJoinFitsSpec.v), each at the
   kind that the state gives it. *)
Definition target_variables_defined_statement : Prop :=
  ∀ (s : Join_env.t) (menv : Meet_env.t)
    (kept : list (variable * flambda_kind)),
    state_valid s ->
    Meet_env.typing_env menv = Join_env.source_env s ->
    typing_env_fits (Meet_env.typing_env menv) ->
    (∀ binding : variable * flambda_kind,
       binding ∈ kept ->
       binding
       ∈ Bindings_in_target_env.existential_variables_in_order
           (Join_env.bindings s)) ->
    NoDup (map fst kept) ->
    let menv' :=
      variables_defined meet_env_functions menv
        (Bindings_in_target_env.imported_variables_in_order
           (Join_env.bindings s)
         ++ kept)
    in
    meet_env_kept menv menv'
    ∧ (∀ x : variable,
         in_final_target s kept x
         <-> Typing_env.mem None (Meet_env.typing_env menv') (Name_var x)
             = true)
    ∧ (∀ (x : variable) (kind : flambda_kind),
         in_final_target s kept x ->
         kind_in_target_env s x = Some kind ->
         simple_of_kind (Meet_env.typing_env menv') (Var x) kind)
    ∧ Meet_env.names_to_avoid menv' = Meet_env.names_to_avoid menv.

(* The names of the equations that the last phase adds, and the variables of
   their types, are known to the environment in which the variables of the
   target are defined, the one to which the first extension is added. *)
Definition last_phase_names_known_statement : Prop :=
  ∀ (tenv : Typing_env.t) (fuel : nat) (source : Typing_env.t)
    (s : Join_env.t) (relations : Join_env.inverse_relations)
    (menv : Meet_env.t) (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)),
    state_true source s ->
    relations_hold s relations ->
    relations_nonempty relations ->
    state_scoped s ->
    Meet_env.typing_env menv = source ->
    typing_env_fits (Meet_env.typing_env menv) ->
    last_phase_adds tenv fuel s relations kept equations relation_equations
      definitions ->
    let menv' :=
      variables_defined meet_env_functions menv
        (Bindings_in_target_env.imported_variables_in_order
           (Join_env.bindings s)
         ++ kept)
    in
    meet_env_kept menv menv'
    ∧ ∀ (n : name) (ty : flambda_type),
        (n, ty) ∈ equations ++ relation_equations ->
        Typing_env.mem None (Meet_env.typing_env menv') n = true
        ∧ ∀ x : variable,
            x ∈ free_variables ty ->
            Typing_env.mem None (Meet_env.typing_env menv') (Name_var x)
            = true.

(* Every symbol that an environment joined knows is known to the source. The
   contract of [model_join] assumes it ([symbols_of_uses_in_source],
   FlambdaJoinSpec.v), and so does the contract that the meet has for its
   join, in [scoped_env_of] (FlambdaMeetSpec.v). *)
Definition symbols_of_joined_envs_in_source (source : Typing_env.t)
    (s : Join_env.t) : Prop :=
  ∀ (index : Index.t) (use : Typing_env.t) (sym : symbol),
    Join_env.joined_env s index = Some use ->
    Typing_env.mem None use (Name_symbol sym) = true ->
    Typing_env.mem None source (Name_symbol sym) = true.

(* In the environment in which the variables of the target are defined, the
   name of each equation that the last phase adds
   is of the kind of its type, and the type is kinded ([type_kinded],
   FlambdaTypingEnvKindedSpec.v). The theorem assumes that the environments
   joined have the invariant of typing environments, are kinded, and know no
   symbol that the source does not. *)
Definition last_phase_kinds_known_statement : Prop :=
  ∀ (tenv : Typing_env.t) (fuel : nat) (source : Typing_env.t)
    (s : Join_env.t) (relations : Join_env.inverse_relations)
    (menv : Meet_env.t) (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)),
    state_true source s ->
    relations_hold s relations ->
    relations_nonempty relations ->
    state_scoped s ->
    state_kinded s ->
    joined_envs_are typing_env_invariant s ->
    joined_envs_are typing_env_kinded s ->
    symbols_of_joined_envs_in_source source s ->
    equations_kinded s ->
    relations_kinded s relations ->
    Meet_env.typing_env menv = source ->
    typing_env_fits (Meet_env.typing_env menv) ->
    last_phase_adds tenv fuel s relations kept equations relation_equations
      definitions ->
    let menv' :=
      variables_defined meet_env_functions menv
        (Bindings_in_target_env.imported_variables_in_order
           (Join_env.bindings s)
         ++ kept)
    in
    ∀ (n : name) (ty : flambda_type),
      (n, ty) ∈ equations ++ relation_equations ->
      simple_of_kind (Meet_env.typing_env menv') (simple_of_name n) (kind ty)
      ∧ type_kinded (Meet_env.typing_env menv') ty.

(* What the types of [equations] need, beside what this file shows, to fit
   [tenv] ([type_fits], FlambdaMeetSpec.v): each is well formed, and the
   names of the equations inside it are of the kinds of their types in
   [tenv]. FlambdaJoinMeetFitsSpec.v shows it of what the last phase of
   [model_join_scoped_envs] adds and, given [uses_fit_otherwise], of what
   the last phase of a [model_join_run] adds. *)
Definition types_fit_otherwise (tenv : Typing_env.t)
    (equations : list (name * flambda_type)) : Prop :=
  ∀ (n : name) (ty : flambda_type),
    (n, ty) ∈ equations ->
    type_well_formed ty = true ∧ type_equations_kinded tenv ty.

(* The last phase in the environment of the meet, given a meet of expanded
   types [mh] that has [meet_expanded_head_keeps] and types that fit
   otherwise. Defining the variables keeps [menv], and each of the two
   extensions keeps the environment it is added to and defines only new
   variables ([meet_env_kept_by_meet], FlambdaMeetEnvSpec.v). The premises on
   the state hold of what the first phases of the join answer. *)
Definition last_phase_kept_statement : Prop :=
  ∀ (tenv : Typing_env.t) (fuel : nat) (source : Typing_env.t)
    (s : Join_env.t) (relations : Join_env.inverse_relations)
    (mh : meet_expanded_head) (menv menv1 target : Meet_env.t)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)),
    state_true source s ->
    relations_hold s relations ->
    relations_nonempty relations ->
    state_scoped s ->
    state_kinded s ->
    joined_envs_are typing_env_invariant s ->
    joined_envs_are typing_env_kinded s ->
    symbols_of_joined_envs_in_source source s ->
    equations_kinded s ->
    relations_kinded s relations ->
    Meet_env.typing_env menv = source ->
    typing_env_fits (Meet_env.typing_env menv) ->
    last_phase_adds tenv fuel s relations kept equations relation_equations
      definitions ->
    let menv0 :=
      variables_defined meet_env_functions menv
        (Bindings_in_target_env.imported_variables_in_order
           (Join_env.bindings s)
         ++ kept)
    in
    types_fit_otherwise (Meet_env.typing_env menv0)
      (equations ++ relation_equations) ->
    meet_expanded_head_keeps mh ->
    Meet_env.add_env_extension menv0 (Env_extension equations) mh
    = Some menv1 ->
    Meet_env.add_env_extension menv1 (Env_extension relation_equations) mh
    = Some target ->
    meet_env_kept menv menv0
    ∧ meet_env_kept_by_meet menv0 menv1
    ∧ meet_env_kept_by_meet menv1 target.

(* ======================================================================== *)
(* The contract that the meet has for its join, apart from values           *)
(* ======================================================================== *)

(* The types of the equations that the last phase of [model_join_scoped_envs]
   adds fit otherwise, in the environment in which its variables are defined,
   on inputs that its contract assumes. The states of the run are named by
   the equations of the first phases. FlambdaJoinMeetFitsSpec.v shows that
   it holds ([model_join_adds_types_that_fit_otherwise_statement]). *)
Definition join_adds_types_that_fit_otherwise
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    : Prop :=
  ∀ (initial_env : Meet_env.t) (scoped_envs : list Typing_env.t)
    (envs : Joined_envs.t) (s1 s2 s3 : Join_env.t)
    (relations2 relations3 : Join_env.inverse_relations)
    (tenv : Typing_env.t) (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)),
    let initial_tenv := Meet_env.typing_env initial_env in
    let p := join_parameters join_depth in
    let jt := model_join_of_types join_depth fuel in
    let avoid :=
      Meet_env.names_to_avoid initial_env
      ++ Join_env.variables_of_env initial_tenv
      ++ flat_map Join_env.variables_of_env scoped_envs
    in
    let s0 :=
      Join_env.create envs
        (Bindings_in_target_env.from_source_env avoid initial_tenv)
    in
    typing_env_fits initial_tenv ->
    (∀ scoped_env : Typing_env.t,
      scoped_env ∈ scoped_envs -> scoped_env_of initial_tenv scoped_env) ->
    scoped_envs_agree scoped_envs ->
    Join_env.cut_for_joins (Typing_env.current_scope initial_tenv)
      (Index.number scoped_envs)
    = Some envs ->
    Join_env.join_aliases_into_bindings p (fuel_of_env fuel) s0 envs
    = Some s1 ->
    Join_env.n_way_join_delayed_equations (fuel_of_env fuel) join_choices jt
      s1 [] (Join_env.new_equations_in_joined_envs s1 s0)
    = Some (relations2, s2) ->
    Join_env.n_way_join_loop join_depth p (fuel_of_env fuel) join_choices jt
      s2 relations2 (Join_env.new_definitions_of_existentials s2 s0)
    = Some (relations3, s3) ->
    last_phase_adds tenv (fuel_of_env fuel) s3 relations3 kept equations
      relation_equations definitions ->
    types_fit_otherwise
      (Meet_env.typing_env
         (variables_defined meet_env_functions
            (Meet_env.with_names_to_avoid initial_env
               (Bindings_in_target_env.names_to_avoid (Join_env.bindings s3)))
            (Bindings_in_target_env.imported_variables_in_order
               (Join_env.bindings s3)
             ++ kept)))
      (equations ++ relation_equations).

(* Given that its last phase adds types that fit otherwise, the join that the
   meet calls has the conclusions of its contract that are not about values
   ([join_scoped_envs_keeps], FlambdaMeetKeepsSpec.v). *)
Definition model_join_scoped_envs_keeps_statement : Prop :=
  ∀ (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels),
    join_adds_types_that_fit_otherwise join_choices join_depth fuel ->
    join_scoped_envs_keeps
      (model_join_scoped_envs join_choices join_depth fuel).

(* ======================================================================== *)
(* The target is satisfied, on the runs that have the conditions            *)
(* ======================================================================== *)

(* The last phase at the run of the environment joined [use], under the
   premises of [last_phase_kept_statement] and these: [mh] has
   [meet_expanded_head_sound], the names to avoid of [menv] include those of
   the state, the static environment is valid, the valuation strictly
   satisfies the source and [use], and the run has the conditions. The
   conditions are [tags_at], [aliases_have_values],
   [relation_scrutinees_have_values], and that every name of an equation
   added has a value in [target_valuation]. Then some valuation agrees with
   the one given on what [use] and the source know, strictly satisfies the
   target, keeps the equations valued ([keeps_equations_valued],
   FlambdaMeetSpec.v), and makes the definitions that the last phase answers
   hold. *)
Definition last_phase_satisfied_statement : Prop :=
  ∀ (tenv : Typing_env.t) (fuel : nat) (source : Typing_env.t)
    (s : Join_env.t) (relations : Join_env.inverse_relations)
    (mh : meet_expanded_head) (menv menv1 target : Meet_env.t)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) (use : Typing_env.t) (statics : static_env)
    (valuation : env),
    state_true source s ->
    relations_hold s relations ->
    relations_nonempty relations ->
    state_scoped s ->
    state_kinded s ->
    joined_envs_are typing_env_invariant s ->
    joined_envs_are typing_env_kinded s ->
    symbols_of_joined_envs_in_source source s ->
    equations_kinded s ->
    relations_kinded s relations ->
    Meet_env.typing_env menv = source ->
    typing_env_fits (Meet_env.typing_env menv) ->
    (∀ x : variable,
       x ∈ names_to_avoid s ->
       among x (Meet_env.names_to_avoid menv) = true) ->
    last_phase_adds tenv fuel s relations kept equations relation_equations
      definitions ->
    let menv0 :=
      variables_defined meet_env_functions menv
        (Bindings_in_target_env.imported_variables_in_order
           (Join_env.bindings s)
         ++ kept)
    in
    types_fit_otherwise (Meet_env.typing_env menv0)
      (equations ++ relation_equations) ->
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    Meet_env.add_env_extension menv0 (Env_extension equations) mh
    = Some menv1 ->
    Meet_env.add_env_extension menv1 (Env_extension relation_equations) mh
    = Some target ->
    Join_env.joined_env s index = Some use ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation source ->
    typing_env_satisfied_strictly statics valuation use ->
    (* CR-someday mshinwell: This premise, the two after it and the one on
       [target_valuation] leave out the runs that do not have the conditions,
       here and in the statements below about valuations. They are not
       premises of [join_scoped_envs_sound] and do not follow from its premise
       [equations_valued]; that they follow from [values_are_read]
       (FlambdaJoinSpec.v) is not shown. *)
    tags_at s use statics valuation ->
    aliases_have_values s index use valuation ->
    relation_scrutinees_have_values s relations index use valuation ->
    let tv := target_valuation s index use valuation in
    (∀ (n : name) (ty : flambda_type),
       (n, ty) ∈ equations ++ relation_equations ->
       ∃ v : value, value_of_name tv n = Some v) ->
    ∃ valuation' : env,
      extended_from use valuation valuation'
      ∧ typing_env_satisfied_strictly statics valuation'
          (Meet_env.typing_env target)
      ∧ keeps_equations_valued source (Meet_env.typing_env target) valuation
          valuation'
      ∧ extended_from source valuation valuation'
      ∧ definitions_hold definitions index valuation valuation'.

(* The same of the join that the meet calls, at the environment joined
   [scoped_env] of a given index. The premises are those of its contract
   [join_scoped_envs_sound] (FlambdaMeetSpec.v) with the conditions in the
   place of [equations_valued], and that of
   [model_join_scoped_envs_keeps_statement]. Then a valuation that strictly
   satisfies the environment given and [scoped_env] extends to one that
   strictly satisfies the result and keeps the equations valued. *)
Definition model_join_scoped_envs_satisfied_statement : Prop :=
  ∀ (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels),
    join_adds_types_that_fit_otherwise join_choices join_depth fuel ->
    ∀ (meet_head : meet_expanded_head) (initial_env result : Meet_env.t)
      (scoped_envs : list Typing_env.t) (envs : Joined_envs.t)
      (s1 s2 s3 : Join_env.t)
      (relations2 relations3 : Join_env.inverse_relations)
      (kept : list (variable * flambda_kind))
      (equations relation_equations : list (name * flambda_type))
      (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
      (index : Index.t) (scoped_env : Typing_env.t) (statics : static_env)
      (valuation : env),
      let initial_tenv := Meet_env.typing_env initial_env in
      let p := join_parameters join_depth in
      let jt := model_join_of_types join_depth fuel in
      let avoid :=
        Meet_env.names_to_avoid initial_env
        ++ Join_env.variables_of_env initial_tenv
        ++ flat_map Join_env.variables_of_env scoped_envs
      in
      let s0 :=
        Join_env.create envs
          (Bindings_in_target_env.from_source_env avoid initial_tenv)
      in
      let menv :=
        Meet_env.with_names_to_avoid initial_env
          (Bindings_in_target_env.names_to_avoid (Join_env.bindings s3))
      in
      meet_expanded_head_sound meet_head ->
      meet_expanded_head_keeps meet_head ->
      typing_env_fits initial_tenv ->
      (∀ scoped_env : Typing_env.t,
        scoped_env ∈ scoped_envs -> scoped_env_of initial_tenv scoped_env) ->
      scoped_envs_agree scoped_envs ->
      model_join_scoped_envs join_choices join_depth fuel meet_head
        (Typing_env.current_scope initial_tenv) initial_env initial_tenv
        scoped_envs
      = Some result ->
      Join_env.cut_for_joins (Typing_env.current_scope initial_tenv)
        (Index.number scoped_envs)
      = Some envs ->
      Join_env.join_aliases_into_bindings p (fuel_of_env fuel) s0 envs
      = Some s1 ->
      Join_env.n_way_join_delayed_equations (fuel_of_env fuel) join_choices jt
        s1 [] (Join_env.new_equations_in_joined_envs s1 s0)
      = Some (relations2, s2) ->
      Join_env.n_way_join_loop join_depth p (fuel_of_env fuel) join_choices jt
        s2 relations2 (Join_env.new_definitions_of_existentials s2 s0)
      = Some (relations3, s3) ->
      last_phase_adds
        (Meet_env.typing_env
           (variables_defined meet_env_functions menv
              (Bindings_in_target_env.imported_variables_in_order
                 (Join_env.bindings s3))))
        (fuel_of_env fuel) s3 relations3 kept equations relation_equations
        definitions ->
      Join_env.joined_env s3 index = Some scoped_env ->
      statics_valid statics ->
      typing_env_satisfied_strictly statics valuation initial_tenv ->
      typing_env_satisfied_strictly statics valuation scoped_env ->
      tags_at s3 scoped_env statics valuation ->
      aliases_have_values s3 index scoped_env valuation ->
      relation_scrutinees_have_values s3 relations3 index scoped_env valuation
      ->
      (∀ (n : name) (ty : flambda_type),
         (n, ty) ∈ equations ++ relation_equations ->
         ∃ v : value,
           value_of_name (target_valuation s3 index scoped_env valuation) n
           = Some v) ->
      ∃ valuation' : env,
        extended_from scoped_env valuation valuation'
        ∧ typing_env_satisfied_strictly statics valuation'
            (Meet_env.typing_env result)
        ∧ keeps_equations_valued initial_tenv (Meet_env.typing_env result)
            valuation valuation'.

(* ======================================================================== *)
(* The join that Simplify calls, in the environment of the meet             *)
(* ======================================================================== *)

(* A run of [model_join] on [inputs]: the environments joined, the state and
   relations that the first phases answer, and what the last phase adds,
   each named by the equation that determines it. The statements below take
   it as a premise. *)
(* CR-someday mshinwell: The statements that take this premise require
   equations for all the phases. Where no use is cut, the join answers
   without running those phases. *)
Definition model_join_run {A : Type} (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (envs : Joined_envs.t) (s3 : Join_env.t)
    (relations3 : Join_env.inverse_relations)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    : Prop :=
  let p := join_parameters join_depth in
  let jt := model_join_of_types join_depth fuel in
  let s0 :=
    Join_env.create envs
      (Bindings_in_target_env.from_source_env avoid (source inputs))
  in
  ∃ (s1 s2 : Join_env.t) (relations2 : Join_env.inverse_relations),
    Join_env.cut_for_joins (cut_after inputs)
      (map (fun binding => (fst binding, snd (snd binding)))
         (Index.number (uses inputs)))
    = Some envs
    ∧ Join_env.join_aliases_into_bindings p (fuel_of_env fuel) s0 envs
      = Some s1
    ∧ Join_env.n_way_join_delayed_equations (fuel_of_env fuel) join_choices
        jt s1 [] (Join_env.new_equations_in_joined_envs s1 s0)
      = Some (relations2, s2)
    ∧ Join_env.n_way_join_loop join_depth p (fuel_of_env fuel) join_choices
        jt s2 relations2 (Join_env.new_definitions_of_existentials s2 s0)
      = Some (relations3, s3)
    ∧ last_phase_adds
        (Meet_env.typing_env
           (variables_defined meet_env_functions
              (Meet_env.with_names_to_avoid
                 (Meet_env.create (source inputs))
                 (Bindings_in_target_env.names_to_avoid
                    (Join_env.bindings s3)))
              (Bindings_in_target_env.imported_variables_in_order
                 (Join_env.bindings s3))))
        (fuel_of_env fuel) s3 relations3 kept equations relation_equations
        definitions.

(* The environment of the meet in which the last phase of that run defines
   its variables. *)
Definition model_join_defined {A : Type} (inputs : join_inputs A)
    (s3 : Join_env.t) (kept : list (variable * flambda_kind)) : Meet_env.t :=
  variables_defined meet_env_functions
    (Meet_env.with_names_to_avoid (Meet_env.create (source inputs))
       (Bindings_in_target_env.names_to_avoid (Join_env.bindings s3)))
    (Bindings_in_target_env.imported_variables_in_order (Join_env.bindings s3)
     ++ kept).

(* On inputs of the contract of [model_join] (FlambdaJoinSpec.v), the theorem
   assumes that the model's meet of expanded types has
   [meet_expanded_head_keeps], that each use agrees with the source on the
   kinds of the names that both know, that a meet may be made in the source,
   and that the types that the last phase adds fit otherwise. Then a meet may
   be made in the target, the target keeps the source, and its new variables
   are as [join_introduces] says: four of the six parts of
   [join_guarantees]. *)
Definition model_join_keeps_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (meet_choices : meet_choices)
    (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t) (analysis : Analysis.t A)
    (envs : Joined_envs.t) (s3 : Join_env.t)
    (relations3 : Join_env.inverse_relations)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)),
    meet_expanded_head_keeps
      (model_meet_expanded_head join_choices meet_choices join_depth fuel) ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    model_join join_choices meet_choices join_depth fuel avoid inputs
    = Some (target, analysis) ->
    model_join_run join_choices join_depth fuel avoid inputs envs s3
      relations3 kept equations relation_equations definitions ->
    types_fit_otherwise
      (Meet_env.typing_env (model_join_defined inputs s3 kept))
      (equations ++ relation_equations) ->
    typing_env_fits target
    ∧ join_keeps_source (source inputs) target
    ∧ join_introduces avoid inputs target.

(* Under the same premises, the analysis describes the uses as the contract
   says ([analysis_describes_uses], FlambdaJoinSpec.v). *)
Definition model_join_describes_uses_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (meet_choices : meet_choices)
    (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t) (analysis : Analysis.t A)
    (envs : Joined_envs.t) (s3 : Join_env.t)
    (relations3 : Join_env.inverse_relations)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)),
    meet_expanded_head_keeps
      (model_meet_expanded_head join_choices meet_choices join_depth fuel) ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    model_join join_choices meet_choices join_depth fuel avoid inputs
    = Some (target, analysis) ->
    model_join_run join_choices join_depth fuel avoid inputs envs s3
      relations3 kept equations relation_equations definitions ->
    types_fit_otherwise
      (Meet_env.typing_env (model_join_defined inputs s3 kept))
      (equations ++ relation_equations) ->
    analysis_describes_uses inputs target analysis.

(* Under the same premises, at a use that is not bottom, with a valid static
   environment, the model's meet of expanded types also having
   [meet_expanded_head_sound], and on a run that has the conditions of
   [last_phase_satisfied_statement]: the conclusion of [join_admits_use]
   (FlambdaJoinSpec.v). *)
Definition model_join_admits_use_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (meet_choices : meet_choices)
    (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t) (analysis : Analysis.t A)
    (envs : Joined_envs.t) (s3 : Join_env.t)
    (relations3 : Join_env.inverse_relations)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) (use : Typing_env.t) (statics : static_env)
    (valuation : env),
    meet_expanded_head_keeps
      (model_meet_expanded_head join_choices meet_choices join_depth fuel) ->
    (* CR mshinwell: The model's meet of expanded types does not have
       [meet_expanded_head_sound] at join depth 5 and [example_fuel], with the
       repaired and with the compiler's choices. FlambdaJoinMeetTagRangeSpec.v
       shows it by a block whose tag is out of range
       ([model_meet_not_sound_statement]), and FlambdaJoinMeetCarriedSpec.v
       on a run whose blocks have tags in range
       ([model_meet_not_sound_in_range_statement]). *)
    meet_expanded_head_sound
      (model_meet_expanded_head join_choices meet_choices join_depth fuel) ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    model_join join_choices meet_choices join_depth fuel avoid inputs
    = Some (target, analysis) ->
    model_join_run join_choices join_depth fuel avoid inputs envs s3
      relations3 kept equations relation_equations definitions ->
    types_fit_otherwise
      (Meet_env.typing_env (model_join_defined inputs s3 kept))
      (equations ++ relation_equations) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    (* CR-someday mshinwell: Unlike [join_admits_use], this statement and
       [model_join_with_admits_use_statement] cover only valid static
       environments. *)
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    tags_at s3 use statics valuation ->
    aliases_have_values s3 index use valuation ->
    relation_scrutinees_have_values s3 relations3 index use valuation ->
    (∀ (n : name) (ty : flambda_type),
       (n, ty) ∈ equations ++ relation_equations ->
       ∃ v : value,
         value_of_name (target_valuation s3 index use valuation) n = Some v) ->
    ∃ valuation' : env,
      typing_env_satisfied_strictly statics valuation' target
      ∧ agrees_on_known use valuation valuation'
      ∧ agrees_on_known (source inputs) valuation valuation'
      ∧ definitions_hold (Analysis.definitions_in_joined_envs analysis) index
          valuation valuation'
      ∧ definitions_hold
          (Analysis.canonical_definitions_at_normal_mode analysis) index
          valuation valuation'.

(* The join of environments made with the model's join of types, the
   functions of [Meet_env] and a given meet of expanded types [mh].
   [model_join] (FlambdaJoinMeet.v) is this join at the model's meet. *)
Definition model_join_with {A : Type} (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) (mh : meet_expanded_head)
    : join_of_environments A :=
  join_with join_choices meet_env_functions (join_parameters join_depth)
    (fuel_of_env fuel) (model_join_of_types join_depth fuel) mh.

(* [model_join_admits_use_statement] for [model_join_with] at any meet of
   expanded types [mh] that has the two contracts, [meet_expanded_head_keeps]
   and [meet_expanded_head_sound]. A meet that has them is
   given by [meet_with_forgetful_join_has_contracts_statement]. *)
Definition model_join_with_admits_use_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t) (analysis : Analysis.t A)
    (envs : Joined_envs.t) (s3 : Join_env.t)
    (relations3 : Join_env.inverse_relations)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) (use : Typing_env.t) (statics : static_env)
    (valuation : env),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    model_join_run join_choices join_depth fuel avoid inputs envs s3
      relations3 kept equations relation_equations definitions ->
    types_fit_otherwise
      (Meet_env.typing_env (model_join_defined inputs s3 kept))
      (equations ++ relation_equations) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    tags_at s3 use statics valuation ->
    aliases_have_values s3 index use valuation ->
    relation_scrutinees_have_values s3 relations3 index use valuation ->
    (∀ (n : name) (ty : flambda_type),
       (n, ty) ∈ equations ++ relation_equations ->
       ∃ v : value,
         value_of_name (target_valuation s3 index use valuation) n = Some v) ->
    ∃ valuation' : env,
      typing_env_satisfied_strictly statics valuation' target
      ∧ agrees_on_known use valuation valuation'
      ∧ agrees_on_known (source inputs) valuation valuation'
      ∧ definitions_hold (Analysis.definitions_in_joined_envs analysis) index
          valuation valuation'
      ∧ definitions_hold
          (Analysis.canonical_definitions_at_normal_mode analysis) index
          valuation valuation'.

(* The meet of expanded types made with the join that forgets and
   [repaired_choices] has the two contracts at every fuel. It is not the
   model's meet. *)
Definition meet_with_forgetful_join_has_contracts_statement : Prop :=
  ∀ fuel : nat,
    meet_expanded_head_keeps
      (Meet.meet_expanded_head forgetful_join repaired_choices fuel)
    ∧ meet_expanded_head_sound
        (Meet.meet_expanded_head forgetful_join repaired_choices fuel).
