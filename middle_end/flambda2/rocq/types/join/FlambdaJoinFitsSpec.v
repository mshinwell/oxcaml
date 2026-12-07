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


(* Variable scope in the n-way join and properties of type projection.

   This file is to be reviewed: the statements. The proofs are in
   FlambdaJoinFitsProofs.v, which needs no review. The README.md of
   middle_end/flambda2/rocq/ explains the term contract.

   The meet's soundness contract for adding an environment extension
   assumes that it fits ([env_extension_fits], FlambdaMeetSpec.v). The
   last phase of the join adds two extensions to its target, with types
   built by [project_variables_out] (FlambdaTypeProject.v), which removes
   some of the variables that the join has made and puts a type in their
   place.

   Projection keeps the kind of a type. For types and extensions it keeps
   well-formedness and properties of the free variables, of the aliases
   with their kinds and of the names of equations with their kinds, under
   the premises that each statement gives. [Join_env.expand_variable]
   gives the types put; its statements are about their free variables and
   their well-formedness.

   The other statements say that every variable of the equations of the
   two extensions is one that the target is to have. The first phases give
   the scope conditions that the last phase needs when the join of types
   keeps them, as the join of FlambdaJoinTypes.v does. The statement on
   [cut_and_n_way_join0] is about a join of at least one environment.
   Nothing is assumed of the functions of the meet's environment. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeWellFormedSpec FlambdaTypeProject FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinStateSpec
  FlambdaJoinDefineSpec FlambdaJoinTypes.
Import ListNotations.

(* The type answered is of the kind of the type given. *)
Definition project_variables_out_kind_statement : Prop :=
  ∀ (to_project : list variable) (expand : variable -> option flambda_type)
    (t t' : flambda_type),
    project_variables_out to_project expand t = Some t' -> kind t' = kind t.

(* If every variable of the type given that is not removed, and every
   variable of a type put for a removed one, satisfies [in_target], so
   does every variable of the type answered; and the same holds of an
   environment extension. *)
Definition project_variables_out_scope_statement : Prop :=
  ∀ (to_project : list variable) (expand : variable -> option flambda_type)
    (in_target : variable -> Prop),
    (∀ (e : variable) (ty : flambda_type) (x : variable),
       among e to_project = true ->
       expand e = Some ty ->
       x ∈ free_variables ty ->
       in_target x) ->
    (∀ t t' : flambda_type,
       project_variables_out to_project expand t = Some t' ->
       (∀ x : variable,
          x ∈ free_variables t -> among x to_project = false -> in_target x)
       ->
       ∀ x : variable, x ∈ free_variables t' -> in_target x)
    ∧ ∀ extension extension' : env_extension,
        project_env_extension to_project expand extension = Some extension'
        ->
        (∀ x : variable,
           x ∈ free_variables_of_env_extension extension ->
           among x to_project = false ->
           in_target x) ->
        ∀ x : variable,
          x ∈ free_variables_of_env_extension extension' -> in_target x.

(* What is asked of an alias of the type given, at a kind: if it is a
   removed variable, the type put for it is of that kind; otherwise
   [of_kind] holds of it. *)
Definition alias_before (to_project : list variable)
    (expand : variable -> option flambda_type)
    (of_kind : simple -> flambda_kind -> Prop)
    (alias : simple * flambda_kind) : Prop :=
  match fst alias with
  | Var e =>
    if among e to_project
    then ∀ ty : flambda_type, expand e = Some ty -> kind ty = snd alias
    else of_kind (fst alias) (snd alias)
  | Symbol _ | Const _ => of_kind (fst alias) (snd alias)
  end.

(* The same for the aliases with their kinds ([aliases_with_kinds]): if
   those of the type given satisfy [alias_before] and those of the types
   put satisfy [of_kind], those of the type answered satisfy [of_kind]. *)
Definition project_variables_out_kinded_statement : Prop :=
  ∀ (to_project : list variable) (expand : variable -> option flambda_type)
    (of_kind : simple -> flambda_kind -> Prop),
    (∀ (e : variable) (ty : flambda_type) (s : simple) (k : flambda_kind),
       among e to_project = true ->
       expand e = Some ty ->
       (s, k) ∈ aliases_with_kinds ty ->
       of_kind s k) ->
    (∀ t t' : flambda_type,
       project_variables_out to_project expand t = Some t' ->
       (∀ alias : simple * flambda_kind,
          alias ∈ aliases_with_kinds t ->
          alias_before to_project expand of_kind alias) ->
       ∀ (s : simple) (k : flambda_kind),
         (s, k) ∈ aliases_with_kinds t' -> of_kind s k)
    ∧ ∀ extension extension' : env_extension,
        project_env_extension to_project expand extension = Some extension'
        ->
        (∀ alias : simple * flambda_kind,
           alias ∈ aliases_of_env_extension extension ->
           alias_before to_project expand of_kind alias) ->
        ∀ (s : simple) (k : flambda_kind),
          (s, k) ∈ aliases_of_env_extension extension' -> of_kind s k.

(* A name that is not a removed variable. *)
Definition name_kept (to_project : list variable) (n : name) : Prop :=
  match n with
  | Name_var e => among e to_project = false
  | Name_symbol _ => True
  end.

(* The same for the names of the equations inside a type, with their
   kinds ([equation_names_with_kinds]). An equation on a removed variable
   is dropped, so nothing is asked of it. *)
Definition project_variables_out_equations_kinded_statement : Prop :=
  ∀ (to_project : list variable) (expand : variable -> option flambda_type)
    (of_kind : name -> flambda_kind -> Prop),
    (∀ (e : variable) (ty : flambda_type) (n : name) (k : flambda_kind),
       among e to_project = true ->
       expand e = Some ty ->
       (n, k) ∈ equation_names_with_kinds ty ->
       of_kind n k) ->
    (∀ t t' : flambda_type,
       project_variables_out to_project expand t = Some t' ->
       (∀ (n : name) (k : flambda_kind),
          (n, k) ∈ equation_names_with_kinds t ->
          name_kept to_project n ->
          of_kind n k) ->
       ∀ (n : name) (k : flambda_kind),
         (n, k) ∈ equation_names_with_kinds t' -> of_kind n k)
    ∧ ∀ extension extension' : env_extension,
        project_env_extension to_project expand extension = Some extension'
        ->
        (∀ (n : name) (k : flambda_kind),
           (n, k) ∈ equation_names_of_env_extension extension ->
           name_kept to_project n ->
           of_kind n k) ->
        ∀ (n : name) (k : flambda_kind),
          (n, k) ∈ equation_names_of_env_extension extension' -> of_kind n k.

(* The type answered is well formed if the type given and the types put
   for the removed variables are; and the same holds of an environment
   extension. *)
Definition project_variables_out_well_formed_statement : Prop :=
  ∀ (to_project : list variable) (expand : variable -> option flambda_type),
    (∀ (e : variable) (ty : flambda_type),
       among e to_project = true ->
       expand e = Some ty ->
       type_well_formed ty = true) ->
    (∀ t t' : flambda_type,
       project_variables_out to_project expand t = Some t' ->
       type_well_formed t = true ->
       type_well_formed t' = true)
    ∧ ∀ extension extension' : env_extension,
        project_env_extension to_project expand extension = Some extension'
        ->
        env_extension_well_formed extension = true ->
        env_extension_well_formed extension' = true.

(* ======================================================================== *)
(* The types put for the variables that the last phase removes              *)
(* ======================================================================== *)

(* The variables of a type that [Join_env.expand_variable] answers have
   a property if the variables of the types in [to_expand], other than
   the removed ones, have it. A property that excludes the removed
   variables shows that none of them is left. *)
Definition expand_variable_scope_statement : Prop :=
  ∀ (to_expand : finite_map flambda_type) (in_target : variable -> Prop),
    (∀ (e : variable) (ty : flambda_type) (x : variable),
       lookup e to_expand = Some ty ->
       x ∈ free_variables ty ->
       among x (domain to_expand) = false ->
       in_target x) ->
    ∀ (fuel : nat) (e : variable) (ty : flambda_type) (x : variable),
      Join_env.expand_variable fuel to_expand e = Some ty ->
      x ∈ free_variables ty ->
      in_target x.

(* A type that [Join_env.expand_variable] answers is well formed if the
   types in [to_expand] are. *)
Definition expand_variable_well_formed_statement : Prop :=
  ∀ to_expand : finite_map flambda_type,
    (∀ (e : variable) (ty : flambda_type),
       lookup e to_expand = Some ty -> type_well_formed ty = true) ->
    ∀ (fuel : nat) (e : variable) (ty : flambda_type),
      Join_env.expand_variable fuel to_expand e = Some ty ->
      type_well_formed ty = true.

(* ======================================================================== *)
(* The variables of the two extensions that the last phase adds             *)
(* ======================================================================== *)

(* The types of the equations that the state holds mention only
   variables of the target so far. The invariant of the state allows a
   variable that only a joined environment knows, until the join brings
   it into the target. *)
Definition equations_in_target (s : Join_env.t) : Prop :=
  ∀ (x : variable) (ty : flambda_type),
    lookup x (Join_env.types_in_target_env s) = Some ty ->
    type_in_target kind_in_target_env s ty.

(* No variable that is to be an alias of a variable that the join has
   made is itself one that the join has made. *)
Definition aliases_not_made (s : Join_env.t) : Prop :=
  ∀ e x : variable,
    x
    ∈ Aliases_of_existentials.aliases_of_existential_var
        (Join_env.aliases_of_existentials s) e ->
    ~ is_existential s x.

(* A variable that the target is to have after the last phase, given the
   variables made by the join that the phase defines ([kept]): one that
   the source knows, one brought in, or one of [kept]. It is defined from
   the state of the join, not from the environment answered. *)
Definition in_final_target (s : Join_env.t)
    (kept : list (variable * flambda_kind)) (x : variable) : Prop :=
  knows (Join_env.source_env s) x ∨ is_imported s x ∨ x ∈ map fst kept.

(* Every variable on the left or in the type of an equation satisfies
   [in_final_target]. *)
Definition equations_in_final_target (s : Join_env.t)
    (kept : list (variable * flambda_kind))
    (equations : list (name * flambda_type)) : Prop :=
  ∀ (n : name) (ty : flambda_type),
    (n, ty) ∈ equations ->
    (∀ x : variable,
       x ∈ free_variables_of_name n -> in_final_target s kept x)
    ∧ ∀ x : variable, x ∈ free_variables ty -> in_final_target s kept x.

(* Suppose the state satisfies [state_true], [equations_in_target] and
   [aliases_not_made], and the inverse relations hold and have no empty
   entry. If the last phase succeeds, it defines the variables brought in
   and those of a list [kept] of variables made by the join, and adds two
   extensions whose equations satisfy [equations_in_final_target]. *)
Definition define_variables_in_scope_statement : Prop :=
  ∀ (meet_env meet_expanded_head : Type)
    (ops : Join_env.meet_env_functions meet_env meet_expanded_head)
    (fuel : nat) (mh : meet_expanded_head) (source : Typing_env.t)
    (s : Join_env.t) (menv target : meet_env)
    (relations : Join_env.inverse_relations)
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)),
    state_true source s ->
    relations_hold s relations ->
    relations_nonempty relations ->
    equations_in_target s ->
    aliases_not_made s ->
    Join_env.define_or_eliminate_variables_and_add_equations ops fuel mh s
      menv relations
    = Some (target, definitions) ->
    ∃ (kept : list (variable * flambda_kind))
      (equations relation_equations : list (name * flambda_type))
      (menv' : meet_env),
      (∀ binding : variable * flambda_kind,
         binding ∈ kept ->
         binding
         ∈ Bindings_in_target_env.existential_variables_in_order
             (Join_env.bindings s))
      ∧ Join_env.add_env_extension ops
          (variables_defined ops menv
             (Bindings_in_target_env.imported_variables_in_order
                (Join_env.bindings s)
              ++ kept))
          (Env_extension equations) mh
        = Some menv'
      ∧ Join_env.add_env_extension ops menv' (Env_extension relation_equations)
          mh
        = Some target
      ∧ equations_in_final_target s kept equations
      ∧ equations_in_final_target s kept relation_equations.

(* ======================================================================== *)
(* The state that the first phases answer                                   *)
(* ======================================================================== *)

(* A variable that is to be an alias of a variable that the join has
   made is one that the source knows, or one brought in. *)
Definition aliases_from_envs (s : Join_env.t) : Prop :=
  ∀ e x : variable,
    x
    ∈ Aliases_of_existentials.aliases_of_existential_var
        (Join_env.aliases_of_existentials s) e ->
    knows (Join_env.source_env s) x ∨ is_imported s x.

(* Every variable listed as brought in is recorded with a kind: the
   first part of [imports_recorded] (FlambdaJoinEnvSpec.v), which a valid
   state has. *)
Definition imports_listed (s : Join_env.t) : Prop :=
  ∀ x : variable,
    among x (Join_env.imported_vars s) = true -> is_imported s x.

(* What the first phases keep: [equations_in_target] and
   [aliases_from_envs]. *)
Definition state_scoped (s : Join_env.t) : Prop :=
  equations_in_target s ∧ aliases_from_envs s.

(* At a valid state, [aliases_from_envs] gives [aliases_not_made], a
   premise of [define_variables_in_scope_statement], since no environment
   knows a variable that the join has made. *)
Definition scoped_aliases_not_made_statement : Prop :=
  ∀ s : Join_env.t,
    state_valid s -> aliases_from_envs s -> aliases_not_made s.

(* What is asked of the join of types: if every listed import is
   recorded, a successful join of types preserves [state_scoped]. *)
Definition join_of_types_keeps_scoped (jt : Join_env.n_way_join_type) : Prop :=
  ∀ (s s' : Join_env.t) (ts : list (Index.t * flambda_type))
    (joined : Or_unknown.t flambda_type),
    jt s ts = Some (joined, s') ->
    imports_listed s ->
    state_scoped s ->
    state_scoped s'.

(* The join of types of FlambdaJoinTypes.v, given the three functions of
   the join of environments, satisfies [join_of_types_keeps_scoped],
   whatever its other four functions. *)
Definition n_way_join_keeps_scoped_statement : Prop :=
  ∀ (p : Join_env.parameters) (fuel_of_env fuel : nat)
    (expand_head : Typing_env.t -> flambda_type -> option Expanded_type.t)
    (reduce_head_of_kind_naked_immediate :
       Typing_env.t -> head_of_kind_naked_immediate
       -> Or_bottom.t head_of_kind_naked_immediate)
    (type_eqb : flambda_type -> flambda_type -> bool)
    (block_shape_eqb : block_shape -> block_shape -> bool),
    join_of_types_keeps_scoped
      (n_way_join Join_env.joined_env
         (Join_env.n_way_join_simples p fuel_of_env)
         (Join_env.import_type p fuel_of_env)
         (Join_env.n_way_join_env_extension p fuel_of_env) expand_head
         reduce_head_of_kind_naked_immediate type_eqb block_shape_eqb fuel).

(* Under the premises of [first_phases_true_statement]
   (FlambdaJoinStateSpec.v), and with a join of types that satisfies
   [join_of_types_keeps_scoped], the first phases answer a state that
   satisfies [state_scoped]. *)
Definition first_phases_scoped_statement : Prop :=
  ∀ (source : Typing_env.t) (jt : Join_env.n_way_join_type)
    (choices : Join_env.choices) (p : Join_env.parameters) (fuel : nat)
    (avoid : list variable) (envs : Joined_envs.t) (s1 s2 s3 : Join_env.t)
    (relations2 relations3 : Join_env.inverse_relations),
    n_way_join_type_sound typing_env_invariant Join_env.joined_env
      Join_env.definitions_of_existentials kind_in_target_env
      (state_true source) state_kinded jt ->
    join_of_types_keeps_scoped jt ->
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
    state_scoped s3.

(* ======================================================================== *)
(* The join, up to what it adds to the target                               *)
(* ======================================================================== *)

(* Under the premises of [cut_and_n_way_join0_true_statement]
   (FlambdaJoinDefineSpec.v), with a join of types that satisfies
   [join_of_types_keeps_scoped]: for some state [s] with the invariant,
   the list [names] answered is the names to avoid of [s], and the
   conclusion of [define_variables_in_scope_statement] holds of [s] for
   the environment given with [names] to avoid. *)
Definition cut_and_n_way_join0_in_scope_statement : Prop :=
  ∀ (meet_env meet_expanded_head : Type)
    (ops : Join_env.meet_env_functions meet_env meet_expanded_head)
    (p : Join_env.parameters) (fuel : nat) (choices : Join_env.choices)
    (jt : Join_env.n_way_join_type) (mh : meet_expanded_head)
    (avoid : list variable) (menv target : meet_env) (source : Typing_env.t)
    (envs : Joined_envs.t)
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (names : list variable),
    n_way_join_type_sound typing_env_invariant Join_env.joined_env
      Join_env.definitions_of_existentials kind_in_target_env
      (state_true source) state_kinded jt ->
    join_of_types_keeps_scoped jt ->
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
    (* CR-someday mshinwell: This premise excludes the case where there
       are no environments to join. *)
    Keyed.is_empty envs = false ->
    Join_env.cut_and_n_way_join0 ops p fuel choices jt mh avoid menv source
      envs
    = Some (target, definitions, names) ->
    ∃ (s : Join_env.t) (kept : list (variable * flambda_kind))
      (equations relation_equations : list (name * flambda_type))
      (menv' : meet_env),
      state_true source s
      ∧ names = Bindings_in_target_env.names_to_avoid (Join_env.bindings s)
      ∧ (∀ binding : variable * flambda_kind,
           binding ∈ kept ->
           binding
           ∈ Bindings_in_target_env.existential_variables_in_order
               (Join_env.bindings s))
      ∧ Join_env.add_env_extension ops
          (variables_defined ops (Join_env.with_names_to_avoid ops menv names)
             (Bindings_in_target_env.imported_variables_in_order
                (Join_env.bindings s)
              ++ kept))
          (Env_extension equations) mh
        = Some menv'
      ∧ Join_env.add_env_extension ops menv' (Env_extension relation_equations)
          mh
        = Some target
      ∧ equations_in_final_target s kept equations
      ∧ equations_in_final_target s kept relation_equations.
