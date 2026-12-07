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

(* This file specifies operations on typing environment extensions.

   This file is to be reviewed, with FlambdaTypingEnvExtension.v,
   against middle_end/flambda2/types/env/typing_env_extension.ml and
   its interface. FlambdaTypingEnvExtension.v defines the functions, to
   be checked against the OCaml; this file states what they answer.

   An extension is a list of equations: types that names are known to
   have under some condition. A case of a variant holds one, the meet
   adds them to an environment, and a level cut out of an environment is
   made into one. A valuation satisfies an extension when every name
   with an equation has a value of the type of the equation
   ([env_extension_satisfied], FlambdaTypeMeaningSpec.v). The README.md
   of middle_end/flambda2/rocq/ explains the terms valuation, satisfies
   and renaming.

   The statements give the equations and the meaning of the answers of
   the functions, relate an extension to the typing environment that its
   types come from, and give the renaming laws for extensions.

   The model differs from the OCaml on purpose:
   - The equations are an association list in which the first equation
     of a name counts (FlambdaContainerTypesSpec.v), and [fold] follows the
     list,
     not the order of the names.
   - [disjoint_union] answers [None] where [Name.Map.disjoint_union]
     stops with a fatal error.
   - The functions do not make the checks that the OCaml makes under a
     flag; [check_equation] and [invariant] are functions of their own.
   - [With_extra_variables.add_definition] ignores the kind it is given,
     since a variable of the model has no kind.
   - [print] and [ids_for_export] are not modelled.
   - [with_extra_variables_satisfied] binds the extra variables, which
     the OCaml does not treat as bound. As in the OCaml, [free_names]
     lists them and [apply_renaming] renames them.

   The proofs, in FlambdaTypingEnvExtensionProofs.v, need no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaAlphaSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeRenameSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvExtension.
Import ListNotations.

(* ======================================================================== *)
(* The equations                                                            *)
(* ======================================================================== *)

Definition to_map_from_map_statement : Prop :=
  (∀ equations : Keyed.finite_map name flambda_type,
    Typing_env_extension.to_map (Typing_env_extension.from_map equations)
    = equations)
  ∧ (∀ t : Typing_env_extension.t,
      Typing_env_extension.from_map (Typing_env_extension.to_map t) = t).

(* [bindings] has the equations that count, each name once. *)
Definition bindings_lookup_statement : Prop :=
  ∀ (t : Typing_env_extension.t) (n : name) (ty : flambda_type),
    (n, ty) ∈ Typing_env_extension.bindings t
    <-> Keyed.lookup name_eqb n (Typing_env_extension.to_map t) = Some ty.

Definition bindings_distinct_statement : Prop :=
  ∀ t : Typing_env_extension.t,
    Keyed.distinct name_eqb (map fst (Typing_env_extension.bindings t))
    = true.

(* Where no name has two equations, [bindings] is the list of equations
   itself, in its order. *)
Definition bindings_of_distinct_statement : Prop :=
  ∀ t : Typing_env_extension.t,
    Keyed.distinct name_eqb (map fst (Typing_env_extension.to_map t)) = true ->
    Typing_env_extension.bindings t = Typing_env_extension.to_map t.

Definition is_empty_lookup_statement : Prop :=
  ∀ t : Typing_env_extension.t,
    Typing_env_extension.is_empty t = true
    <-> (∀ n : name,
          Keyed.lookup name_eqb n (Typing_env_extension.to_map t) = None).

Definition has_equation_lookup_statement : Prop :=
  ∀ (t : Typing_env_extension.t) (n : name),
    Typing_env_extension.has_equation n t = true
    <-> (∃ ty : flambda_type,
          Keyed.lookup name_eqb n (Typing_env_extension.to_map t) = Some ty).

(* ======================================================================== *)
(* Making an extension                                                      *)
(* ======================================================================== *)

(* The name has a value, and the value has the type [ty]. *)
Definition name_has_type (statics : static_env) (vars : env) (n : name)
    (ty : flambda_type) : Prop :=
  ∃ v : value, value_of_name vars n = Some v ∧ type_satisfied statics vars v ty.

Definition empty_satisfied_statement : Prop :=
  ∀ (statics : static_env) (vars : env),
    env_extension_satisfied statics vars Typing_env_extension.empty.

Definition one_equation_satisfied_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (n : name) (ty : flambda_type),
    env_extension_satisfied statics vars
      (Typing_env_extension.one_equation n ty)
    <-> name_has_type statics vars n ty.

(* The equation that the answer of [add_or_replace_equation] has for a
   name: the new one for the name given, and the old one for any other
   name. *)
Definition add_or_replace_equation_lookup_statement : Prop :=
  ∀ (t : Typing_env_extension.t) (n : name) (ty : flambda_type) (n' : name),
    Keyed.lookup name_eqb n'
      (Typing_env_extension.to_map
         (Typing_env_extension.add_or_replace_equation t n ty))
    = if name_eqb n' n
      then Some ty
      else Keyed.lookup name_eqb n' (Typing_env_extension.to_map t).

(* [add_or_replace_equation] takes out the earlier equations of the name,
   so if no name has two equations in [t], none has two in the answer. *)
Definition add_or_replace_equation_distinct_statement : Prop :=
  ∀ (t : Typing_env_extension.t) (n : name) (ty : flambda_type),
    Keyed.distinct name_eqb (map fst (Typing_env_extension.to_map t)) = true ->
    Keyed.distinct name_eqb
      (map fst
         (Typing_env_extension.to_map
            (Typing_env_extension.add_or_replace_equation t n ty)))
    = true.

(* What satisfies the answer: the name has the new type, and the other
   names have the types that they had. *)
Definition add_or_replace_equation_satisfied_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (t : Typing_env_extension.t)
    (n : name) (ty : flambda_type),
    env_extension_satisfied statics vars
      (Typing_env_extension.add_or_replace_equation t n ty)
    <-> name_has_type statics vars n ty
        ∧ (∀ (n' : name) (ty' : flambda_type),
            n' <> n ->
            Keyed.lookup name_eqb n' (Typing_env_extension.to_map t)
            = Some ty' ->
            name_has_type statics vars n' ty').

Definition replace_equation_statement : Prop :=
  ∀ (t : Typing_env_extension.t) (n : name) (ty : flambda_type),
    Typing_env_extension.replace_equation t n ty
    = Typing_env_extension.add_or_replace_equation t n ty.

(* [disjoint_union] answers when no name has an equation in both... *)
Definition disjoint_union_defined_statement : Prop :=
  ∀ t1 t2 : Typing_env_extension.t,
    Typing_env_extension.disjoint_union t1 t2 <> None
    <-> (∀ n : name,
          Typing_env_extension.has_equation n t1 = true ->
          Typing_env_extension.has_equation n t2 = false).

(* ... and what satisfies the answer satisfies both, and conversely. *)
Definition disjoint_union_satisfied_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (t1 t2 t : Typing_env_extension.t),
    Typing_env_extension.disjoint_union t1 t2 = Some t ->
    (env_extension_satisfied statics vars t
     <-> env_extension_satisfied statics vars t1
         ∧ env_extension_satisfied statics vars t2).

(* ======================================================================== *)
(* An extension taken from an environment                                   *)
(* ======================================================================== *)

(* An extension whose equations are the types that a typing environment
   gives their names is satisfied by a valuation that satisfies the
   environment strictly, if the valuation gives those names values. *)

(* CR mshinwell: the last premise is needed because an extension is
   satisfied only if every name with an equation has a value
   ([env_extension_satisfied]), while a valuation that satisfies a
   typing environment may give a name of the environment no value, and
   then nothing is asked of its type (FlambdaTypingEnvSpec.v,
   [names_have_their_types_but]). So the extension of a level cut out
   of an environment is not, as it stands, a consequence of the
   environment: the valuation has to give values to the names of the
   level's equations. It is not certain which of the two meanings is
   to move: an extension could ask a type only of a name that has a
   value, as the environment does. Decided overnight: the premise is
   kept and the meanings are left as they are. *)
Definition environment_extension_satisfied_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t : Typing_env_extension.t),
    typing_env_satisfied_strictly statics valuation tenv ->
    (∀ (n : name) (ty : flambda_type),
      Keyed.lookup name_eqb n (Typing_env_extension.to_map t) = Some ty ->
      ∃ binding_time_and_mode : Binding_time.With_name_mode.t,
        Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
        = Some (ty, binding_time_and_mode)) ->
    (∀ (n : name) (ty : flambda_type),
      Keyed.lookup name_eqb n (Typing_env_extension.to_map t) = Some ty ->
      ∃ v : value, value_of_name valuation n = Some v) ->
    env_extension_satisfied statics valuation t.

(* The same for the extension that
   [Typing_env_level.as_extension_without_bindings] makes of a level,
   stated with the equations of the level. *)
Definition level_extension_satisfied_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (level : Typing_env_level.t),
    typing_env_satisfied_strictly statics valuation tenv ->
    (∀ (n : name) (ty : flambda_type),
      Keyed.lookup name_eqb n (Typing_env_level.equations level) = Some ty ->
      ∃ binding_time_and_mode : Binding_time.With_name_mode.t,
        Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
        = Some (ty, binding_time_and_mode)) ->
    (∀ (n : name) (ty : flambda_type),
      Keyed.lookup name_eqb n (Typing_env_level.equations level) = Some ty ->
      ∃ v : value, value_of_name valuation n = Some v) ->
    env_extension_satisfied statics valuation
      (Typing_env_level.as_extension_without_bindings level).

(* ======================================================================== *)
(* Extensions with extra variables                                          *)
(* ======================================================================== *)

(* An extension with extra variables is satisfied by a valuation when a
   valuation that differs from it only at the extra variables satisfies
   its equations. *)

(* CR mshinwell: this meaning binds the extra variables: what they hold
   in the environment given does not count. The OCaml does not treat
   them as bound ([With_extra_variables.free_names] lists them and
   [apply_renaming] renames them; the interface says "At present
   [existential_vars] is not treated as a binding site"). They are made
   by [Expand_head.make_suitable_for_environment] as fresh variables
   that stand for names the target environment does not have, which is
   why they are read here as existential. It is not certain that every
   use agrees. Decided overnight. *)
Definition with_extra_variables_satisfied (statics : static_env) (vars : env)
    (t : Typing_env_extension.With_extra_variables.t) : Prop :=
  ∃ vars' : env,
    (∀ x : variable,
      ~ x ∈ Typing_env_extension.With_extra_variables.existential_vars t ->
      lookup x vars' = lookup x vars)
    ∧ env_extension_satisfied statics vars'
        (Env_extension
           (Typing_env_extension.With_extra_variables.equations t)).

Definition with_extra_variables_empty_statement : Prop :=
  ∀ (statics : static_env) (vars : env),
    with_extra_variables_satisfied statics vars
      Typing_env_extension.With_extra_variables.empty.

(* With no extra variable it is the plain extension. *)
Definition with_no_extra_variables_statement : Prop :=
  ∀ (statics : static_env) (vars : env)
    (equations : Keyed.finite_map name flambda_type),
    with_extra_variables_satisfied statics vars
      (Typing_env_extension.With_extra_variables.create [] equations)
    <-> env_extension_satisfied statics vars (Env_extension equations).

(* Adding an extra variable keeps the extension satisfied. *)
Definition add_definition_satisfied_statement : Prop :=
  ∀ (statics : static_env) (vars : env)
    (t : Typing_env_extension.With_extra_variables.t) (var : variable)
    (kind : flambda_kind),
    with_extra_variables_satisfied statics vars t ->
    with_extra_variables_satisfied statics vars
      (Typing_env_extension.With_extra_variables.add_definition t var kind).

(* [With_extra_variables.add_or_replace_equation] gives the equations
   that [add_or_replace_equation] gives, and keeps the extra
   variables. *)
Definition with_extra_variables_add_or_replace_equation_statement : Prop :=
  ∀ (t : Typing_env_extension.With_extra_variables.t) (n : name)
    (ty : flambda_type) (n' : name),
    Typing_env_extension.With_extra_variables.existential_vars
      (Typing_env_extension.With_extra_variables.add_or_replace_equation t n
         ty)
    = Typing_env_extension.With_extra_variables.existential_vars t
    ∧ Keyed.lookup name_eqb n'
        (Typing_env_extension.With_extra_variables.equations
           (Typing_env_extension.With_extra_variables.add_or_replace_equation
              t n ty))
      = if name_eqb n' n
        then Some ty
        else
          Keyed.lookup name_eqb n'
            (Typing_env_extension.With_extra_variables.equations t).

(* ======================================================================== *)
(* Renaming                                                                 *)
(* ======================================================================== *)

(* Renaming an extension renames the names and types in its map. *)

Definition apply_renaming_to_map_statement : Prop :=
  ∀ (r : renaming) (t : Typing_env_extension.t),
    Typing_env_extension.to_map (Typing_env_extension.apply_renaming t r)
    = Keyed.map_bindings (rename_name r) (rename_type r)
        (Typing_env_extension.to_map t).

Definition apply_renaming_bindings_statement : Prop :=
  ∀ (r : renaming) (t : Typing_env_extension.t),
    Typing_env_extension.bindings (Typing_env_extension.apply_renaming t r)
    = Keyed.map_bindings (rename_name r) (rename_type r)
        (Typing_env_extension.bindings t).

Definition apply_renaming_is_empty_statement : Prop :=
  ∀ (r : renaming) (t : Typing_env_extension.t),
    Typing_env_extension.is_empty (Typing_env_extension.apply_renaming t r)
    = Typing_env_extension.is_empty t.

Definition apply_renaming_has_equation_statement : Prop :=
  ∀ (r : renaming) (t : Typing_env_extension.t) (n : name),
    Typing_env_extension.has_equation (rename_name r n)
      (Typing_env_extension.apply_renaming t r)
    = Typing_env_extension.has_equation n t.

Definition apply_renaming_one_equation_statement : Prop :=
  ∀ (r : renaming) (n : name) (ty : flambda_type),
    Typing_env_extension.apply_renaming
      (Typing_env_extension.one_equation n ty) r
    = Typing_env_extension.one_equation (rename_name r n) (rename_type r ty).

Definition apply_renaming_add_or_replace_equation_statement : Prop :=
  ∀ (r : renaming) (t : Typing_env_extension.t) (n : name)
    (ty : flambda_type),
    Typing_env_extension.apply_renaming
      (Typing_env_extension.add_or_replace_equation t n ty) r
    = Typing_env_extension.add_or_replace_equation
        (Typing_env_extension.apply_renaming t r) (rename_name r n)
        (rename_type r ty).

Definition apply_renaming_disjoint_union_statement : Prop :=
  ∀ (r : renaming) (t1 t2 : Typing_env_extension.t),
    Typing_env_extension.disjoint_union
      (Typing_env_extension.apply_renaming t1 r)
      (Typing_env_extension.apply_renaming t2 r)
    = option_map (fun t => Typing_env_extension.apply_renaming t r)
        (Typing_env_extension.disjoint_union t1 t2).

(* [state] renames the accumulator. If [equation'] on renamed arguments
   gives the renamed result of [equation], [fold] of [equation'] over the
   renamed extension gives the renamed result of [fold] of [equation]. *)
Definition apply_renaming_fold_statement : Prop :=
  ∀ (B B' : Type) (r : renaming) (state : B -> B')
    (equation : name -> flambda_type -> B -> B)
    (equation' : name -> flambda_type -> B' -> B')
    (t : Typing_env_extension.t) (acc : B),
    (∀ (n : name) (ty : flambda_type) (acc : B),
      equation' (rename_name r n) (rename_type r ty) (state acc)
      = state (equation n ty acc)) ->
    Typing_env_extension.fold equation'
      (Typing_env_extension.apply_renaming t r) (state acc)
    = state (Typing_env_extension.fold equation t acc).

(* Each check gives the same answer on renamed arguments. *)
Definition apply_renaming_checks_statement : Prop :=
  (∀ (r : renaming) (n : name) (ty : flambda_type),
    Typing_env_extension.check_equation (rename_name r n) (rename_type r ty)
    = Typing_env_extension.check_equation n ty)
  ∧ (∀ (r : renaming) (t : Typing_env_extension.t),
      Typing_env_extension.invariant (Typing_env_extension.apply_renaming t r)
      = Typing_env_extension.invariant t).

(* Renamings act on extensions with extra variables as they do on
   types. *)

Definition with_extra_variables_rename_identity_statement : Prop :=
  ∀ t : Typing_env_extension.With_extra_variables.t,
    Typing_env_extension.With_extra_variables.apply_renaming t
      identity_renaming
    = t.

Definition with_extra_variables_rename_compose_statement : Prop :=
  ∀ (second first : renaming)
    (t : Typing_env_extension.With_extra_variables.t),
    Typing_env_extension.With_extra_variables.apply_renaming t
      (compose_renaming second first)
    = Typing_env_extension.With_extra_variables.apply_renaming
        (Typing_env_extension.With_extra_variables.apply_renaming t first)
        second.

(* The free names of the renamed extension are the renamed free names. *)
Definition with_extra_variables_free_names_renamed_statement : Prop :=
  ∀ (r : renaming) (t : Typing_env_extension.With_extra_variables.t),
    Typing_env_extension.With_extra_variables.free_names
      (Typing_env_extension.With_extra_variables.apply_renaming t r)
    = map (rename_name r)
        (Typing_env_extension.With_extra_variables.free_names t).

(* A renaming that fixes the variables among the free names of an
   extension leaves it as it is. *)
Definition with_extra_variables_rename_fixes_statement : Prop :=
  ∀ (r : renaming) (t : Typing_env_extension.With_extra_variables.t),
    (∀ x : variable,
      Name_var x ∈ Typing_env_extension.With_extra_variables.free_names t ->
      rename_variable r x = x) ->
    Typing_env_extension.With_extra_variables.apply_renaming t r = t.

(* Adding a definition or an equation commutes with renaming. *)
Definition with_extra_variables_rename_add_definition_statement : Prop :=
  ∀ (r : renaming) (t : Typing_env_extension.With_extra_variables.t)
    (var : variable) (kind : flambda_kind),
    Typing_env_extension.With_extra_variables.apply_renaming
      (Typing_env_extension.With_extra_variables.add_definition t var kind) r
    = Typing_env_extension.With_extra_variables.add_definition
        (Typing_env_extension.With_extra_variables.apply_renaming t r)
        (rename_variable r var) kind.

Definition with_extra_variables_rename_add_equation_statement : Prop :=
  ∀ (r : renaming) (t : Typing_env_extension.With_extra_variables.t)
    (n : name) (ty : flambda_type),
    Typing_env_extension.With_extra_variables.apply_renaming
      (Typing_env_extension.With_extra_variables.add_or_replace_equation t n
         ty)
      r
    = Typing_env_extension.With_extra_variables.add_or_replace_equation
        (Typing_env_extension.With_extra_variables.apply_renaming t r)
        (rename_name r n) (rename_type r ty).

(* The same for [map_types], given functions [f] and [f'] such that [f']
   of a renamed type is the renamed result of [f]. *)
Definition with_extra_variables_rename_map_types_statement : Prop :=
  ∀ (r : renaming) (f f' : flambda_type -> flambda_type)
    (t : Typing_env_extension.With_extra_variables.t),
    (∀ ty : flambda_type, f' (rename_type r ty) = rename_type r (f ty)) ->
    Typing_env_extension.With_extra_variables.apply_renaming
      (Typing_env_extension.With_extra_variables.map_types t f) r
    = Typing_env_extension.With_extra_variables.map_types
        (Typing_env_extension.With_extra_variables.apply_renaming t r) f'.

(* This fold commutes with renaming when both callbacks do. It goes
   through the extra variables in the order of their list, then the
   equations. *)
Definition with_extra_variables_rename_fold_statement : Prop :=
  ∀ (B B' : Type) (r : renaming) (state : B -> B')
    (variable : FlambdaIdentifiers.variable -> B -> B)
    (variable' : FlambdaIdentifiers.variable -> B' -> B')
    (equation : name -> flambda_type -> B -> B)
    (equation' : name -> flambda_type -> B' -> B')
    (t : Typing_env_extension.With_extra_variables.t) (acc : B),
    (∀ (x : FlambdaIdentifiers.variable) (acc : B),
      variable' (rename_variable r x) (state acc) = state (variable x acc)) ->
    (∀ (n : name) (ty : flambda_type) (acc : B),
      equation' (rename_name r n) (rename_type r ty) (state acc)
      = state (equation n ty acc)) ->
    Typing_env_extension.With_extra_variables.fold variable' equation'
      (Typing_env_extension.With_extra_variables.apply_renaming t r)
      (state acc)
    = state
        (Typing_env_extension.With_extra_variables.fold variable equation t
           acc).

(* The renamed valuation satisfies the renamed extension exactly when the
   valuation satisfies the extension. *)
Definition with_extra_variables_satisfied_rename_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (vars : env)
    (t : Typing_env_extension.With_extra_variables.t),
    with_extra_variables_satisfied statics (rename_env r vars)
      (Typing_env_extension.With_extra_variables.apply_renaming t r)
    <-> with_extra_variables_satisfied statics vars t.

(* The meaning binds the extra variables: whether a valuation satisfies
   an extension does not depend on the values that it gives them. *)
Definition with_extra_variables_bound_statement : Prop :=
  ∀ (statics : static_env) (vars vars' : env)
    (t : Typing_env_extension.With_extra_variables.t),
    (∀ x : variable,
      ~ x ∈ Typing_env_extension.With_extra_variables.existential_vars t ->
      lookup x vars' = lookup x vars) ->
    with_extra_variables_satisfied statics vars t ->
    with_extra_variables_satisfied statics vars' t.
