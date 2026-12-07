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


(* The invariant of a typing environment.

   This file is to be reviewed: the conditions, with what is said of
   where the compiler has each; the test [typing_env_well_formed]; and
   the statements. The environment is FlambdaTypingEnv.v, to be read
   against middle_end/flambda2/types/env/typing_env.ml and
   typing_env_level.ml.

   The compiler checks some of the conditions when invariant checks are
   on, has others by construction, and relies on others unchecked. The
   comment on each says which, and where the model is stricter than the
   compiler (decision D32).

   [typing_env_conditions] gathers the conditions on the names and their
   types, on the levels, and on the aliases, the last including
   [aliases_consistent] and [name_modes_recorded]
   (FlambdaEnvAliasesSpec.v). The order of the canonical elements is not
   a condition: [Aliases.add] does not keep it for two symbols
   (discrepancy T3-2). [typing_env_well_formed] is the test of the
   conditions, and [typing_env_invariant] is the test with
   [levels_agree], which compares types and has no test.
   [types_well_formed], at the end, is not part of the invariant.

   The statements say that the tests answer [true] exactly when the
   conditions hold, what the invariant gives to the aliases and to
   [Typing_env.cut], and which functions keep the invariant or
   [types_well_formed]. FlambdaTypingEnvInvariantProofs.v, which proves
   them, needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeWellFormedSpec FlambdaTypeMeaningSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesInvariantSpec
  FlambdaTypingEnv.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The names and their types                                                *)
(* ======================================================================== *)

(* The binding time of an entry of [names_to_types]. *)
Definition binding_time_of
    (entry : flambda_type * Binding_time.With_name_mode.t) : Binding_time.t :=
  Binding_time.With_name_mode.binding_time (snd entry).

(* The first binding time of the variables in scope, [min_binding_time],
   is between the first binding time of a variable and the next binding
   time. The compiler has this by construction and checks nothing. *)
Definition binding_times_bounded (tenv : Typing_env.t) : Prop :=
  Binding_time.earliest_var <= Typing_env.min_binding_time tenv
  ∧ Typing_env.min_binding_time tenv <= Typing_env.next_binding_time tenv.

Definition binding_times_bounded_b (tenv : Typing_env.t) : bool :=
  (Binding_time.earliest_var <=? Typing_env.min_binding_time tenv)
  && (Typing_env.min_binding_time tenv <=? Typing_env.next_binding_time tenv).

(* The binding time of every variable is at least
   [Binding_time.earliest_var] and before the next binding time. The
   compiler gives the variables of the unit being compiled binding times
   in this range, and checks nothing. *)
Definition binding_times_in_range (tenv : Typing_env.t) : Prop :=
  ∀ (x : variable) (ty : flambda_type)
    (binding_time_and_mode : Binding_time.With_name_mode.t),
    Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
    = Some (ty, binding_time_and_mode) ->
    Binding_time.earliest_var
    <= Binding_time.With_name_mode.binding_time binding_time_and_mode
    ∧ Binding_time.With_name_mode.binding_time binding_time_and_mode
      < Typing_env.next_binding_time tenv.

Definition binding_times_in_range_b (tenv : Typing_env.t) : bool :=
  Keyed.for_all_bindings_b name_eqb
    (fun n entry =>
       match n with
       | Name_var _ =>
         (Binding_time.earliest_var <=? binding_time_of entry)
         && (binding_time_of entry <? Typing_env.next_binding_time tenv)
       | Name_symbol _ => true
       end)
    (Typing_env.names_to_types tenv).

(* Different variables have different binding times. The model is
   stricter than the compiler (decision D32), which gives the variables of
   the unit being compiled distinct binding times and checks nothing. For
   two such variables of one binding time, [Aliases.add] stops with a
   fatal error (discrepancy T3-1). *)
Definition binding_times_distinct (tenv : Typing_env.t) : Prop :=
  ∀ (x y : variable) (ty ty' : flambda_type)
    (binding_time_and_mode binding_time_and_mode'
      : Binding_time.With_name_mode.t),
    Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
    = Some (ty, binding_time_and_mode) ->
    Keyed.lookup name_eqb (Name_var y) (Typing_env.names_to_types tenv)
    = Some (ty', binding_time_and_mode') ->
    Binding_time.With_name_mode.binding_time binding_time_and_mode
    = Binding_time.With_name_mode.binding_time binding_time_and_mode' ->
    x = y.

Definition binding_times_distinct_b (tenv : Typing_env.t) : bool :=
  Keyed.for_all_bindings_b name_eqb
    (fun n entry =>
       Keyed.for_all_bindings_b name_eqb
         (fun n' entry' =>
            match n, n' with
            | Name_var x, Name_var y =>
              Pos.eqb x y
              || negb (binding_time_of entry =? binding_time_of entry')
            | _, _ => true
            end)
         (Typing_env.names_to_types tenv))
    (Typing_env.names_to_types tenv).

(* The variables that the type of a name mentions are bound. The model is
   stricter than the compiler (decision D32), which checks this of the
   variables and the symbols of a type, but only in
   [invariant_for_new_equation] when invariant checks are on
   (discrepancy T2-2). *)
Definition types_closed (tenv : Typing_env.t) : Prop :=
  ∀ (n : name) (ty : flambda_type)
    (binding_time_and_mode : Binding_time.With_name_mode.t) (x : variable),
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (ty, binding_time_and_mode) ->
    x ∈ free_variables ty ->
    Keyed.is_bound name_eqb (Name_var x) (Typing_env.names_to_types tenv)
    = true.

Definition types_closed_b (tenv : Typing_env.t) : bool :=
  Keyed.for_all_bindings_b name_eqb
    (fun _ entry =>
       forallb
         (fun x =>
            Keyed.is_bound name_eqb (Name_var x)
              (Typing_env.names_to_types tenv))
         (free_variables (fst entry)))
    (Typing_env.names_to_types tenv).

(* A symbol that has a type is defined. The model is stricter than the
   compiler (decision D32), in which [Typing_env.replace_equation] gives
   a type to any symbol and nothing checks this (discrepancy T2-1). *)
Definition symbols_defined (tenv : Typing_env.t) : Prop :=
  ∀ (s : symbol) (ty : flambda_type)
    (binding_time_and_mode : Binding_time.With_name_mode.t),
    Keyed.lookup name_eqb (Name_symbol s) (Typing_env.names_to_types tenv)
    = Some (ty, binding_time_and_mode) ->
    among s (Typing_env.defined_symbols tenv) = true.

(* A symbol that has a type has the binding time and the name mode of
   symbols. The compiler has this by construction: only
   [Typing_env.replace_equation] gives a symbol of the unit being
   compiled a type, and it gives it these. Nothing checks it. *)
Definition symbols_recorded (tenv : Typing_env.t) : Prop :=
  ∀ (s : symbol) (ty : flambda_type)
    (binding_time_and_mode : Binding_time.With_name_mode.t),
    Keyed.lookup name_eqb (Name_symbol s) (Typing_env.names_to_types tenv)
    = Some (ty, binding_time_and_mode) ->
    binding_time_and_mode = Binding_time.With_name_mode.symbols.

Definition symbols_recorded_b (tenv : Typing_env.t) : bool :=
  Keyed.for_all_bindings_b name_eqb
    (fun n entry =>
       match n with
       | Name_symbol _ =>
         Binding_time.With_name_mode.equal (snd entry)
           Binding_time.With_name_mode.symbols
       | Name_var _ => true
       end)
    (Typing_env.names_to_types tenv).

Definition symbols_defined_b (tenv : Typing_env.t) : bool :=
  Keyed.for_all_bindings_b name_eqb
    (fun n _ =>
       match n with
       | Name_symbol s => among s (Typing_env.defined_symbols tenv)
       | Name_var _ => true
       end)
    (Typing_env.names_to_types tenv).

(* ======================================================================== *)
(* The levels                                                               *)
(* ======================================================================== *)

(* The levels of an environment, the latest first; their scopes; and
   their equations as one map, in which the equation of the latest
   level that has one for a name is the one that counts. *)
Definition all_levels (tenv : Typing_env.t) : list Typing_env_level.t :=
  map Typing_env.One_level.level
    (Typing_env.current_level tenv :: Typing_env.prev_levels tenv).

Definition all_scopes (tenv : Typing_env.t) : list Scope.t :=
  map Typing_env.One_level.scope
    (Typing_env.current_level tenv :: Typing_env.prev_levels tenv).

Definition all_equations (tenv : Typing_env.t)
    : Keyed.finite_map name flambda_type :=
  flat_map Typing_env_level.equations (all_levels tenv).

(* Two levels define no variable in common and have no binding time in
   common. [Typing_env_level.concat] stops with a fatal error on levels
   that are not disjoint. *)
Definition levels_disjoint (earlier later : Typing_env_level.t) : Prop :=
  (∀ x : variable,
    is_bound x (Typing_env_level.defined_vars earlier) = true ->
    is_bound x (Typing_env_level.defined_vars later) = false)
  ∧ (∀ binding_time : Binding_time.t,
      Keyed.is_bound Z.eqb binding_time
        (Typing_env_level.binding_times earlier)
      = true ->
      Keyed.is_bound Z.eqb binding_time (Typing_env_level.binding_times later)
      = false).

Definition levels_disjoint_b (earlier later : Typing_env_level.t) : bool :=
  Keyed.is_empty
    (inter (domain (Typing_env_level.defined_vars earlier))
       (domain (Typing_env_level.defined_vars later)))
  && Keyed.is_empty
       (Keyed.inter Z.eqb
          (Keyed.domain Z.eqb (Typing_env_level.binding_times earlier))
          (Keyed.domain Z.eqb (Typing_env_level.binding_times later))).

(* No two of the levels have a variable or a binding time in common. The
   model is stricter than the compiler (decision D32), which finds out
   only when it cuts, by the fatal error of [Typing_env_level.concat];
   [Typing_env.add_variable_definition] refuses a variable that is bound
   only when invariant checks are on (discrepancy T2-2). *)
Fixpoint levels_pairwise_disjoint (levels : list Typing_env_level.t)
    : Prop :=
  match levels with
  | [] => True
  | later :: levels =>
    (∀ earlier : Typing_env_level.t,
      earlier ∈ levels -> levels_disjoint earlier later)
    ∧ levels_pairwise_disjoint levels
  end.

Fixpoint levels_pairwise_disjoint_b (levels : list Typing_env_level.t)
    : bool :=
  match levels with
  | [] => true
  | later :: levels =>
    forallb (fun earlier => levels_disjoint_b earlier later) levels
    && levels_pairwise_disjoint_b levels
  end.

(* A variable that a level defines has a type in the environment, of the
   kind that the level defined it with. The model is stricter than the
   compiler (decision D32): [Typing_env.replace_equation] gives a variable
   a type of any kind, and only its callers in [Meet_env] keep the kind,
   with a fatal error if the kinds differ (discrepancy T2-8). *)
Definition defined_variables_bound (tenv : Typing_env.t) : Prop :=
  ∀ (level : Typing_env_level.t) (x : variable) (k : flambda_kind),
    level ∈ all_levels tenv ->
    lookup x (Typing_env_level.defined_vars level) = Some k ->
    ∃ (ty : flambda_type)
      (binding_time_and_mode : Binding_time.With_name_mode.t),
      Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
      = Some (ty, binding_time_and_mode)
      ∧ kind ty = k.

Definition defined_variables_bound_b (tenv : Typing_env.t) : bool :=
  forallb
    (fun level =>
       for_all_bindings_b
         (fun x k =>
            match
              Keyed.lookup name_eqb (Name_var x)
                (Typing_env.names_to_types tenv)
            with
            | Some (ty, _) => kind_eqb (kind ty) k
            | None => false
            end)
         (Typing_env_level.defined_vars level))
    (all_levels tenv).

(* A level has [x] at [binding_time] when [x] is among the variables
   that the level has for that binding time
   ([Typing_env_level.variables_by_binding_time]). *)
Definition indexed_at (level : Typing_env_level.t)
    (binding_time : Binding_time.t) (x : variable) : Prop :=
  ∃ vars : list variable,
    Keyed.lookup Z.eqb binding_time (Typing_env_level.binding_times level)
    = Some vars
    ∧ x ∈ vars.

Definition indexed_at_b (level : Typing_env_level.t)
    (binding_time : Binding_time.t) (x : variable) : bool :=
  match
    Keyed.lookup Z.eqb binding_time (Typing_env_level.binding_times level)
  with
  | Some vars => among x vars
  | None => false
  end.

(* The variables that a level has by binding time are those that it
   defines. The model is stricter than the compiler (decision D32), which
   checks this in [Typing_env_level.create] only when invariant checks
   are on, but relies on it always in
   [Typing_env_level.fold_on_defined_vars] (discrepancy T2-2). *)
Definition level_indexed (level : Typing_env_level.t) : Prop :=
  ∀ x : variable,
    is_bound x (Typing_env_level.defined_vars level) = true
    <-> ∃ binding_time : Binding_time.t, indexed_at level binding_time x.

Definition level_indexed_b (level : Typing_env_level.t) : bool :=
  Keyed.for_all_bindings_b Z.eqb
    (fun _ vars =>
       all_among vars (domain (Typing_env_level.defined_vars level)))
    (Typing_env_level.binding_times level)
  && forallb
       (fun x =>
          existsb (fun binding_time => indexed_at_b level binding_time x)
            (Keyed.domain Z.eqb (Typing_env_level.binding_times level)))
       (domain (Typing_env_level.defined_vars level)).

Definition levels_indexed (tenv : Typing_env.t) : Prop :=
  ∀ level : Typing_env_level.t,
    level ∈ all_levels tenv -> level_indexed level.

Definition levels_indexed_b (tenv : Typing_env.t) : bool :=
  forallb level_indexed_b (all_levels tenv).

(* A variable that a level has at a binding time has that binding time
   in the environment. The compiler has this by construction:
   [Typing_env.add_variable_definition] gives the level and the
   environment the same binding time. Nothing checks it. *)
Definition level_binding_times_recorded (tenv : Typing_env.t) : Prop :=
  ∀ (level : Typing_env_level.t) (binding_time : Binding_time.t)
    (x : variable),
    level ∈ all_levels tenv ->
    indexed_at level binding_time x ->
    ∃ (ty : flambda_type)
      (binding_time_and_mode : Binding_time.With_name_mode.t),
      Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
      = Some (ty, binding_time_and_mode)
      ∧ Binding_time.With_name_mode.binding_time binding_time_and_mode
        = binding_time.

Definition level_binding_times_recorded_b (tenv : Typing_env.t) : bool :=
  forallb
    (fun level =>
       Keyed.for_all_bindings_b Z.eqb
         (fun binding_time vars =>
            forallb
              (fun x =>
                 match
                   Keyed.lookup name_eqb (Name_var x)
                     (Typing_env.names_to_types tenv)
                 with
                 | Some entry => binding_time_of entry =? binding_time
                 | None => false
                 end)
              vars)
         (Typing_env_level.binding_times level))
    (all_levels tenv).

(* The binding times of the levels are before the next one. The compiler
   has this by construction. *)
Definition level_binding_times_in_range (tenv : Typing_env.t) : Prop :=
  ∀ (level : Typing_env_level.t) (binding_time : Binding_time.t),
    level ∈ all_levels tenv ->
    Keyed.is_bound Z.eqb binding_time (Typing_env_level.binding_times level)
    = true ->
    binding_time < Typing_env.next_binding_time tenv.

Definition level_binding_times_in_range_b (tenv : Typing_env.t) : bool :=
  forallb
    (fun level =>
       forallb
         (fun binding_time =>
            binding_time <? Typing_env.next_binding_time tenv)
         (Keyed.domain Z.eqb (Typing_env_level.binding_times level)))
    (all_levels tenv).

(* Of the scopes of the levels, the latest first, each is greater than
   the one after it. The compiler has this by construction
   ([Typing_env.increment_scope]). *)
Fixpoint scopes_decreasing (scopes : list Scope.t) : Prop :=
  match scopes with
  | [] => True
  | later :: scopes =>
    match scopes with
    | [] => True
    | earlier :: _ => earlier < later
    end
    ∧ scopes_decreasing scopes
  end.

Fixpoint scopes_decreasing_b (scopes : list Scope.t) : bool :=
  match scopes with
  | [] => true
  | later :: scopes =>
    match scopes with
    | [] => true
    | earlier :: _ => earlier <? later
    end
    && scopes_decreasing_b scopes
  end.

(* A variable that has a type is defined by one of the levels: the
   converse of [defined_variables_bound]. The compiler has this by
   construction for the variables of the unit being compiled, and checks
   nothing. A variable of another unit that gets an equation also gets an
   entry, which no level defines; the model has no such variable. *)
Definition variables_defined (tenv : Typing_env.t) : Prop :=
  ∀ (x : variable) (ty : flambda_type)
    (binding_time_and_mode : Binding_time.With_name_mode.t),
    Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
    = Some (ty, binding_time_and_mode) ->
    ∃ level : Typing_env_level.t,
      level ∈ all_levels tenv
      ∧ is_bound x (Typing_env_level.defined_vars level) = true.

Definition variables_defined_b (tenv : Typing_env.t) : bool :=
  Keyed.for_all_bindings_b name_eqb
    (fun n _ =>
       match n with
       | Name_var x =>
         existsb
           (fun level => is_bound x (Typing_env_level.defined_vars level))
           (all_levels tenv)
       | Name_symbol _ => true
       end)
    (Typing_env.names_to_types tenv).

(* The equation that the latest level has for a name is the type that the
   environment has for it. The model is stricter than the compiler
   (decision D32), which relies on this when it cuts and checks nothing.
   See the premises of [replace_equation_invariant_statement]
   (discrepancies T2-1 and T2-4). *)
Definition levels_agree (tenv : Typing_env.t) : Prop :=
  ∀ (n : name) (ty : flambda_type),
    Keyed.lookup name_eqb n (all_equations tenv) = Some ty ->
    ∃ binding_time_and_mode : Binding_time.With_name_mode.t,
      Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
      = Some (ty, binding_time_and_mode).

(* ======================================================================== *)
(* The aliases                                                              *)
(* ======================================================================== *)

(* A name that has been demoted, and the canonical element that it has
   been demoted to, are bound: a variable has a type, a symbol is
   defined. The model is stricter than the compiler (decision D32), in
   which nothing checks this, and [Aliases.add] takes a variable with no
   entry to be one of another compilation unit. *)
Definition aliases_known (tenv : Typing_env.t) : Prop :=
  ∀ (n : name) (canonical_element : simple),
    demoted_to (Typing_env.aliases tenv) n canonical_element ->
    Typing_env.mem None tenv n = true
    ∧ Typing_env.mem_simple None tenv canonical_element = true.

Definition aliases_known_b (tenv : Typing_env.t) : bool :=
  Keyed.for_all_bindings_b name_eqb
    (fun n canonical_element =>
       Typing_env.mem None tenv n
       && Typing_env.mem_simple None tenv canonical_element)
    (Aliases.canonical_elements (Typing_env.aliases tenv)).

(* A name whose type is an alias is not canonical. The model is stricter
   than the compiler (decision D32), which checks this in
   [invariant_for_alias] only when light invariant checks are on, but
   relies on it always in [Expand_head.expand_head] (discrepancy T2-2). *)
Definition canonical_names_concrete (tenv : Typing_env.t) : Prop :=
  ∀ (n : name) (ty : flambda_type)
    (binding_time_and_mode : Binding_time.With_name_mode.t) (alias : simple),
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (ty, binding_time_and_mode) ->
    get_alias_opt ty = Some alias ->
    ~ is_canonical (Typing_env.aliases tenv) (simple_of_name n).

Definition canonical_names_concrete_b (tenv : Typing_env.t) : bool :=
  Keyed.for_all_bindings_b name_eqb
    (fun n entry =>
       match get_alias_opt (fst entry) with
       | Some _ =>
         negb (is_canonical_b (Typing_env.aliases tenv) (simple_of_name n))
       | None => true
       end)
    (Typing_env.names_to_types tenv).

(* ======================================================================== *)
(* The invariant                                                            *)
(* ======================================================================== *)

(* The conditions that have a test, and the test. *)
Definition typing_env_conditions (tenv : Typing_env.t) : Prop :=
  (binding_times_bounded tenv
   ∧ binding_times_in_range tenv
   ∧ binding_times_distinct tenv
   ∧ types_closed tenv
   ∧ symbols_defined tenv
   ∧ symbols_recorded tenv)
  ∧ (levels_pairwise_disjoint (all_levels tenv)
     ∧ defined_variables_bound tenv
     ∧ levels_indexed tenv
     ∧ level_binding_times_recorded tenv
     ∧ level_binding_times_in_range tenv
     ∧ scopes_decreasing (all_scopes tenv)
     ∧ variables_defined tenv)
  ∧ (aliases_consistent (Typing_env.aliases tenv)
     ∧ name_modes_recorded (Typing_env.names_to_types tenv)
         (Typing_env.aliases tenv)
     ∧ aliases_known tenv
     ∧ canonical_names_concrete tenv).

Definition typing_env_well_formed (tenv : Typing_env.t) : bool :=
  (binding_times_bounded_b tenv
   && binding_times_in_range_b tenv
   && binding_times_distinct_b tenv
   && types_closed_b tenv
   && symbols_defined_b tenv
   && symbols_recorded_b tenv)
  && (levels_pairwise_disjoint_b (all_levels tenv)
      && defined_variables_bound_b tenv
      && levels_indexed_b tenv
      && level_binding_times_recorded_b tenv
      && level_binding_times_in_range_b tenv
      && scopes_decreasing_b (all_scopes tenv)
      && variables_defined_b tenv)
  && (aliases_consistent_b (Typing_env.aliases tenv)
      && name_modes_recorded_b (Typing_env.names_to_types tenv)
           (Typing_env.aliases tenv)
      && aliases_known_b tenv
      && canonical_names_concrete_b tenv).

(* The invariant of a typing environment. *)
Definition typing_env_invariant (tenv : Typing_env.t) : Prop :=
  typing_env_well_formed tenv = true ∧ levels_agree tenv.

(* The test of two levels answers [true] exactly when they are
   disjoint, which is when [Typing_env_level.concat] answers. *)
Definition levels_disjoint_b_iff_statement : Prop :=
  ∀ earlier later : Typing_env_level.t,
    levels_disjoint_b earlier later = true <-> levels_disjoint earlier later.

Definition concat_defined_statement : Prop :=
  ∀ earlier later : Typing_env_level.t,
    Typing_env_level.concat earlier later <> None
    <-> levels_disjoint earlier later.

(* The test of the index of a level answers [true] exactly when the
   variables that the level has by binding time are those that it
   defines. *)
Definition level_indexed_b_iff_statement : Prop :=
  ∀ level : Typing_env_level.t,
    level_indexed_b level = true <-> level_indexed level.

(* [Typing_env_level.concat] keeps [level_indexed], and its result has a
   variable at a binding time only where one of the two levels has it. *)
Definition concat_indexed_statement : Prop :=
  ∀ earlier later result : Typing_env_level.t,
    Typing_env_level.concat earlier later = Some result ->
    level_indexed earlier ->
    level_indexed later ->
    level_indexed result
    ∧ ∀ (binding_time : Binding_time.t) (x : variable),
        indexed_at result binding_time x ->
        indexed_at earlier binding_time x ∨ indexed_at later binding_time x.

(* The test of an environment answers [true] exactly when the
   conditions hold. *)
Definition typing_env_well_formed_iff_statement : Prop :=
  ∀ tenv : Typing_env.t,
    typing_env_well_formed tenv = true <-> typing_env_conditions tenv.

(* ======================================================================== *)
(* What the invariant gives                                                 *)
(* ======================================================================== *)

(* For the order of the aliases (FlambdaEnvAliasesSpec.v,
   [simples_comparable_statement]): two variables that are bound and
   have the same binding time in the environment are the same. *)
Definition well_formed_binding_times_distinct_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x y : variable),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = true ->
    Typing_env.mem None tenv (Name_var y) = true ->
    binding_time_in (Typing_env.names_to_types tenv) x
    = binding_time_in (Typing_env.names_to_types tenv) y ->
    x = y.

(* Every name that the aliases speak of is bound. *)
Definition well_formed_mentioned_known_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name),
    typing_env_well_formed tenv = true ->
    aliases_mention (Typing_env.aliases tenv) n ->
    Typing_env.mem None tenv n = true.

(* The variables of a type that [Typing_env.find] answers are bound. *)
Definition find_closed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (kind : option flambda_kind)
    (ty : flambda_type) (x : variable),
    types_closed tenv ->
    Typing_env.find tenv n kind = Some ty ->
    x ∈ free_variables ty ->
    Typing_env.mem None tenv (Name_var x) = true.

(* If a simple is bound, the canonical element answered for it at a name
   mode is bound at that name mode. *)
Definition get_canonical_simple_bound_statement : Prop :=
  ∀ (tenv : Typing_env.t) (min_name_mode : Name_mode.t)
    (s canonical : simple),
    typing_env_well_formed tenv = true ->
    (* CR-someday mshinwell: This premise leaves out a symbol that is not
       defined and that the aliases do not mention: it is its own canonical
       element at every name mode, and is not bound. *)
    Typing_env.mem_simple None tenv s = true ->
    Typing_env.get_canonical_simple_exn tenv (Some min_name_mode) None s
    = Some (Some canonical) ->
    Typing_env.mem_simple (Some min_name_mode) tenv canonical = true.

(* The extension that a level makes has the equations of the level,
   one for each name. *)
Definition as_extension_without_bindings_equations_statement : Prop :=
  ∀ (level : Typing_env_level.t)
    (equations : Keyed.finite_map name flambda_type),
    Typing_env_level.as_extension_without_bindings level
    = Env_extension equations ->
    (∀ n : name,
      Keyed.lookup name_eqb n equations
      = Keyed.lookup name_eqb n (Typing_env_level.equations level))
    ∧ Keyed.distinct name_eqb (map fst equations) = true.

(* [Typing_env.cut] answers, whatever the scope: the fatal error of
   [Typing_env_level.concat] does not happen. *)
Definition cut_defined_statement : Prop :=
  ∀ (tenv : Typing_env.t) (cut_after : Scope.t),
    typing_env_well_formed tenv = true ->
    ∃ level : Typing_env_level.t, Typing_env.cut tenv cut_after = Some level.

(* An equation that lookup finds in the level that [Typing_env.cut]
   answers is the type that the environment has for the name. *)
Definition cut_equations_found_statement : Prop :=
  ∀ (tenv : Typing_env.t) (cut_after : Scope.t) (level : Typing_env_level.t)
    (n : name) (ty : flambda_type),
    levels_agree tenv ->
    Typing_env.cut tenv cut_after = Some level ->
    Keyed.lookup name_eqb n (Typing_env_level.equations level) = Some ty ->
    ∃ binding_time_and_mode : Binding_time.With_name_mode.t,
      Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
      = Some (ty, binding_time_and_mode).

(* Every equation of the level that [Typing_env.cut] answers is an
   equation of a level whose scope is after [cut_after]. *)
Definition cut_equations_member_statement : Prop :=
  ∀ (tenv : Typing_env.t) (cut_after : Scope.t) (level : Typing_env_level.t)
    (n : name) (ty : flambda_type),
    Typing_env.cut tenv cut_after = Some level ->
    (n, ty) ∈ Typing_env_level.equations level ->
    ∃ one_level : Typing_env.One_level.t,
      one_level ∈ Typing_env.current_level tenv :: Typing_env.prev_levels tenv
      ∧ cut_after < Typing_env.One_level.scope one_level
      ∧ (n, ty)
        ∈ Typing_env_level.equations (Typing_env.One_level.level one_level).

(* Each variable defined by the level that [Typing_env.cut] answers has a
   type in the environment, of the kind that the level has for it. *)
Definition cut_defined_variables_found_statement : Prop :=
  ∀ (tenv : Typing_env.t) (cut_after : Scope.t) (level : Typing_env_level.t)
    (x : variable) (k : flambda_kind),
    typing_env_well_formed tenv = true ->
    Typing_env.cut tenv cut_after = Some level ->
    lookup x (Typing_env_level.defined_vars level) = Some k ->
    ∃ (ty : flambda_type)
      (binding_time_and_mode : Binding_time.With_name_mode.t),
      Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
      = Some (ty, binding_time_and_mode)
      ∧ kind ty = k.

(* The variables defined by the level that [Typing_env.cut] answers are
   those defined by the levels whose scope is after [cut_after], each
   with the kind that its level has for it. *)
Definition cut_defined_variables_statement : Prop :=
  ∀ (tenv : Typing_env.t) (cut_after : Scope.t) (level : Typing_env_level.t)
    (x : variable) (k : flambda_kind),
    typing_env_well_formed tenv = true ->
    Typing_env.cut tenv cut_after = Some level ->
    (lookup x (Typing_env_level.defined_vars level) = Some k
     <-> ∃ one_level : Typing_env.One_level.t,
           one_level
           ∈ Typing_env.current_level tenv :: Typing_env.prev_levels tenv
           ∧ cut_after < Typing_env.One_level.scope one_level
           ∧ lookup x
               (Typing_env_level.defined_vars
                  (Typing_env.One_level.level one_level))
             = Some k).

(* The level that [Typing_env.cut] answers passes [level_indexed], and a
   variable that it has at a binding time has that binding time in the
   environment. So [Typing_env_level.fold_on_defined_vars] on that level
   finds the kind of every variable that it comes to, and comes to every
   variable that the level defines. *)
Definition cut_indexed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (cut_after : Scope.t) (level : Typing_env_level.t),
    typing_env_well_formed tenv = true ->
    Typing_env.cut tenv cut_after = Some level ->
    level_indexed level
    ∧ ∀ (binding_time : Binding_time.t) (x : variable),
        indexed_at level binding_time x ->
        ∃ (ty : flambda_type)
          (binding_time_and_mode : Binding_time.With_name_mode.t),
          Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
          = Some (ty, binding_time_and_mode)
          ∧ Binding_time.With_name_mode.binding_time binding_time_and_mode
            = binding_time.

(* [Typing_env_level.variables_in_order], the variables that
   [Typing_env_level.fold_on_defined_vars] goes through, are those that
   the level has at some binding time. *)
Definition variables_in_order_indexed_statement : Prop :=
  ∀ (level : Typing_env_level.t) (x : variable),
    x ∈ Typing_env_level.variables_in_order level
    <-> ∃ binding_time : Binding_time.t, indexed_at level binding_time x.

(* Where no variable of a level is at two binding times,
   [Typing_env_level.variables_in_order] lists each variable once. *)
Definition variables_in_order_distinct_statement : Prop :=
  ∀ level : Typing_env_level.t,
    (∀ (x : variable) (binding_time binding_time' : Binding_time.t),
      indexed_at level binding_time x ->
      indexed_at level binding_time' x ->
      binding_time = binding_time') ->
    NoDup (Typing_env_level.variables_in_order level).

(* [Typing_env_level.variables_in_order] is in order of binding time: a
   variable that comes before another is at a binding time that is not
   later. *)
Definition variables_in_order_sorted_statement : Prop :=
  ∀ (level : Typing_env_level.t) (before between after : list variable)
    (x y : variable),
    Typing_env_level.variables_in_order level
    = before ++ x :: between ++ y :: after ->
    ∃ binding_time binding_time' : Binding_time.t,
      indexed_at level binding_time x
      ∧ indexed_at level binding_time' y
      ∧ binding_time <= binding_time'.

(* On a level that passes [level_indexed],
   [Typing_env_level.variables_in_order] lists the variables that the
   level defines, and [Typing_env_level.fold_on_defined_vars] answers: the
   exception [Not_found] of the compiler does not happen. Its answer is
   the fold over those variables, with the kind of each. *)
Definition variables_in_order_defined_statement : Prop :=
  ∀ (level : Typing_env_level.t) (x : variable),
    level_indexed level ->
    (x ∈ Typing_env_level.variables_in_order level
     <-> is_bound x (Typing_env_level.defined_vars level) = true).

Definition fold_on_defined_vars_defined_statement : Prop :=
  ∀ (A : Type) (f : variable -> flambda_kind -> A -> A)
    (level : Typing_env_level.t) (init : A),
    level_indexed level ->
    Typing_env_level.fold_on_defined_vars f level init
    = Some
        (List.fold_left
           (fun acc x =>
              match Typing_env_level.find_kind level x with
              | Some kind => f x kind acc
              | None => acc
              end)
           (Typing_env_level.variables_in_order level) init).

(* On the level that [Typing_env.cut] answers,
   [Typing_env_level.variables_in_order] lists each variable once. *)
Definition cut_variables_in_order_distinct_statement : Prop :=
  ∀ (tenv : Typing_env.t) (cut_after : Scope.t) (level : Typing_env_level.t),
    typing_env_well_formed tenv = true ->
    Typing_env.cut tenv cut_after = Some level ->
    NoDup (Typing_env_level.variables_in_order level).

(* ======================================================================== *)
(* The functions keep the invariant                                         *)
(* ======================================================================== *)

Definition create_invariant_statement : Prop :=
  typing_env_invariant Typing_env.create.

Definition make_bottom_invariant_statement : Prop :=
  ∀ tenv : Typing_env.t,
    typing_env_invariant tenv ->
    typing_env_invariant (Typing_env.make_bottom tenv).

Definition increment_scope_invariant_statement : Prop :=
  ∀ tenv : Typing_env.t,
    typing_env_invariant tenv ->
    typing_env_invariant (Typing_env.increment_scope tenv).

Definition closure_env_invariant_statement : Prop :=
  ∀ tenv : Typing_env.t,
    typing_env_invariant tenv ->
    typing_env_invariant (Typing_env.closure_env tenv).

Definition add_symbol_definition_invariant_statement : Prop :=
  ∀ (tenv : Typing_env.t) (sym : symbol),
    typing_env_invariant tenv ->
    typing_env_invariant (Typing_env.add_symbol_definition tenv sym).

(* The theorem assumes that the variable defined is not bound. *)
Definition add_variable_definition_invariant_statement : Prop :=
  ∀ (tenv : Typing_env.t) (var : variable) (kind : flambda_kind)
    (name_mode : Name_mode.t),
    typing_env_invariant tenv ->
    (* CR-someday mshinwell: This premise leaves out the definition of a
       variable that is bound already, which the compiler refuses only when
       invariant checks are on. *)
    Typing_env.mem None tenv (Name_var var) = false ->
    typing_env_invariant
      (Typing_env.add_variable_definition tenv var kind name_mode).

(* The theorem assumes that the parameters are distinct variables, none of
   which is bound. *)
Definition add_definitions_of_params_invariant_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list (variable * flambda_kind)),
    typing_env_invariant tenv ->
    (* CR-someday mshinwell: These premises leave out a parameter that is
       repeated and a parameter that is bound already. *)
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    typing_env_invariant (Typing_env.add_definitions_of_params tenv params).

(* A name gets a new type. The theorem assumes that the name and the
   variables of the type are bound, that the type has the kind of the
   name's type if the name has one, and that the name is not canonical if
   the type is an alias. The two CRs below describe the other premises. *)
Definition replace_equation_invariant_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    typing_env_invariant tenv ->
    (* CR-someday mshinwell: This premise leaves out a name that is not
       bound. An equation on such a variable can enter the current level
       without giving the variable a type, and one on such a symbol gives
       it a type without defining it (discrepancy T2-1). *)
    Typing_env.mem None tenv n = true ->
    (∀ x : variable,
      x ∈ free_variables ty ->
      Typing_env.mem None tenv (Name_var x) = true) ->
    (∀ (ty' : flambda_type)
       (binding_time_and_mode : Binding_time.With_name_mode.t),
      Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
      = Some (ty', binding_time_and_mode) ->
      kind ty = kind ty') ->
    (∀ alias : simple,
      get_alias_opt ty = Some alias ->
      ~ is_canonical (Typing_env.aliases tenv) (simple_of_name n)) ->
    (* CR-someday mshinwell: This premise leaves out an obviously unknown
       type for a name on which an earlier level has an equation. The
       current level drops its own equation on the name, and the earlier
       one, which can differ from the new type, becomes the latest
       (discrepancy T2-4). *)
    is_obviously_unknown ty = false
    ∨ Keyed.lookup name_eqb n
        (flat_map Typing_env_level.equations
           (map Typing_env.One_level.level (Typing_env.prev_levels tenv)))
      = None ->
    typing_env_invariant (Typing_env.replace_equation tenv n ty).

(* Two canonical elements that are bound are made aliases. *)
Definition add_alias_invariant_statement : Prop :=
  ∀ (tenv : Typing_env.t) (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result),
    typing_env_invariant tenv ->
    is_canonical (Typing_env.aliases tenv) canonical_element1 ->
    is_canonical (Typing_env.aliases tenv) canonical_element2 ->
    Typing_env.mem_simple None tenv canonical_element1 = true ->
    Typing_env.mem_simple None tenv canonical_element2 = true ->
    Typing_env.add_alias tenv canonical_element1 canonical_element2
    = Some (Ok result) ->
    typing_env_invariant (Typing_env.add_alias_result_t result).

(* [Typing_env.add_alias] answers for two canonical elements that are
   different: the fatal errors of [Aliases.add] do not happen. *)
Definition add_alias_defined_statement : Prop :=
  ∀ (tenv : Typing_env.t) (canonical_element1 canonical_element2 : simple),
    typing_env_invariant tenv ->
    is_canonical (Typing_env.aliases tenv) canonical_element1 ->
    is_canonical (Typing_env.aliases tenv) canonical_element2 ->
    canonical_element1 <> canonical_element2 ->
    Typing_env.add_alias tenv canonical_element1 canonical_element2 <> None.

(* ======================================================================== *)
(* Well-formed types                                                        *)
(* ======================================================================== *)

(* Every type that the environment has for a name is well formed. This
   is not part of [typing_env_invariant]. The test [type_well_formed]
   (FlambdaTypeWellFormedSpec.v) is meant to hold of every type that the
   compiler builds. *)
Definition types_well_formed (tenv : Typing_env.t) : Prop :=
  ∀ (n : name) (ty : flambda_type)
    (binding_time_and_mode : Binding_time.With_name_mode.t),
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (ty, binding_time_and_mode) ->
    type_well_formed ty = true.

Definition types_well_formed_b (tenv : Typing_env.t) : bool :=
  Keyed.for_all_bindings_b name_eqb
    (fun _ entry => type_well_formed (fst entry))
    (Typing_env.names_to_types tenv).

Definition types_well_formed_b_iff_statement : Prop :=
  ∀ tenv : Typing_env.t,
    types_well_formed_b tenv = true <-> types_well_formed tenv.

(* The type found for a name is well formed. *)
Definition find_well_formed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (kind : option flambda_kind)
    (ty : flambda_type),
    types_well_formed tenv ->
    Typing_env.find tenv n kind = Some ty ->
    type_well_formed ty = true.

Definition create_types_well_formed_statement : Prop :=
  types_well_formed Typing_env.create.

Definition make_bottom_types_well_formed_statement : Prop :=
  ∀ tenv : Typing_env.t,
    types_well_formed tenv -> types_well_formed (Typing_env.make_bottom tenv).

Definition increment_scope_types_well_formed_statement : Prop :=
  ∀ tenv : Typing_env.t,
    types_well_formed tenv ->
    types_well_formed (Typing_env.increment_scope tenv).

Definition closure_env_types_well_formed_statement : Prop :=
  ∀ tenv : Typing_env.t,
    types_well_formed tenv -> types_well_formed (Typing_env.closure_env tenv).

Definition add_symbol_definition_types_well_formed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (sym : symbol),
    types_well_formed tenv ->
    types_well_formed (Typing_env.add_symbol_definition tenv sym).

Definition add_variable_definition_types_well_formed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (var : variable) (kind : flambda_kind)
    (name_mode : Name_mode.t),
    types_well_formed tenv ->
    types_well_formed
      (Typing_env.add_variable_definition tenv var kind name_mode).

(* The theorem assumes that the type given is well formed. *)
Definition replace_equation_types_well_formed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    type_well_formed ty = true ->
    types_well_formed tenv ->
    types_well_formed (Typing_env.replace_equation tenv n ty).

Definition add_alias_types_well_formed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result),
    Typing_env.add_alias tenv canonical_element1 canonical_element2
    = Some (Ok result) ->
    types_well_formed tenv ->
    types_well_formed (Typing_env.add_alias_result_t result).
