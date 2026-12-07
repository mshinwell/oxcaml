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


(* Relabelling a typing environment permutes its symbols and code ids.

   A renaming of symbols and code ids ([static_renaming],
   FlambdaStaticNamesSpec.v) is a permutation of the symbols and one of
   the code ids. [relabel_typing_env r tenv] moves every symbol and code
   id that [tenv] holds: the symbols that it defines, the code age
   relation, the names and types of the equations of each level, the
   types that it has for its names, and its aliases. It acts on the lists
   as they are written, shadowed entries included. It moves no variable,
   and keeps every scope, binding time and name mode, and whether the
   environment is bottom. [rename_typing_env] (FlambdaEnvRenameSpec.v) is
   the action of a renaming of variables.

   The statements give:
   - the laws of an action, and that it commutes with [rename_typing_env];
   - what the environment relabelled answers at a name relabelled;
   - equivalences for satisfaction, scope in terms, binding in terms and
     agreement in terms, when the environment, the static environment
     ([relabel_static_env]) and the values of the variables ([relabel_env])
     are relabelled together;
   - equivalences for the invariant, well-formedness of types and the
     kind conditions, and equalities for [typing_env_well_formed] and
     [types_well_formed_b]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaCodeAgeRelation
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaTypeRenameSpec FlambdaEnvRenameSpec
  FlambdaTypeRelabelSpec FlambdaEnvAliasesRelabelSpec.
Import ListNotations.

(* ======================================================================== *)
(* The action                                                               *)
(* ======================================================================== *)

(* A level: the name and the type of each equation are relabelled,
   shadowed equations included. The variables that the level defines and
   their binding times are kept. *)
Definition relabel_level (r : static_renaming) (level : Typing_env_level.t)
    : Typing_env_level.t :=
  Typing_env_level.create (Typing_env_level.defined_vars level)
    (Typing_env_level.binding_times level)
    (Keyed.map_bindings (relabel_name r) (relabel_type r)
       (Typing_env_level.equations level)).

(* What the environment has for a name: the type is moved, and the
   binding time and the name mode are kept. *)
Definition relabel_binding (r : static_renaming)
    (binding : flambda_type * Binding_time.With_name_mode.t)
    : flambda_type * Binding_time.With_name_mode.t :=
  (relabel_type r (fst binding), snd binding).

Definition relabel_cached_level (r : static_renaming)
    (cached : Cached_level.t) : Cached_level.t :=
  {| Cached_level.names_to_types :=
       Keyed.map_bindings (relabel_name r) (relabel_binding r)
         (Cached_level.names_to_types cached);
     Cached_level.aliases :=
       relabel_aliases r (Cached_level.aliases cached) |}.

Definition relabel_one_level (r : static_renaming)
    (one_level : Typing_env.One_level.t) : Typing_env.One_level.t :=
  Typing_env.One_level.create (Typing_env.One_level.scope one_level)
    (relabel_level r (Typing_env.One_level.level one_level)).

(* The code age relation: both code ids of each pair are moved, and
   the pairs keep their order. *)
Definition relabel_code_age_relation (r : static_renaming)
    (relation : Code_age_relation.t) : Code_age_relation.t :=
  map (fun pair => (relabel_code_id r (fst pair), relabel_code_id r (snd pair)))
    relation.

(* The environment: the symbols that it defines, in their order; the
   code age relation; each level; and the types and the aliases that
   it has after its current level. *)
Definition relabel_typing_env (r : static_renaming) (tenv : Typing_env.t)
    : Typing_env.t :=
  {| Typing_env.defined_symbols :=
       map (relabel_symbol r) (Typing_env.defined_symbols tenv);
     Typing_env.code_age_relation :=
       relabel_code_age_relation r (Typing_env.code_age_relation tenv);
     Typing_env.prev_levels :=
       map (relabel_one_level r) (Typing_env.prev_levels tenv);
     Typing_env.current_level :=
       relabel_one_level r (Typing_env.current_level tenv);
     Typing_env.just_after_level :=
       relabel_cached_level r (Typing_env.just_after_level tenv);
     Typing_env.next_binding_time := Typing_env.next_binding_time tenv;
     Typing_env.min_binding_time := Typing_env.min_binding_time tenv;
     Typing_env.is_bottom := Typing_env.is_bottom tenv |}.

(* ======================================================================== *)
(* The laws of an action                                                    *)
(* ======================================================================== *)

Definition relabel_typing_env_identity_statement : Prop :=
  ∀ tenv : Typing_env.t,
    relabel_typing_env identity_static_renaming tenv = tenv.

(* [compose_static_renaming second first] acts as [first], then
   [second]. *)
Definition relabel_typing_env_compose_statement : Prop :=
  ∀ (second first : static_renaming) (tenv : Typing_env.t),
    relabel_typing_env (compose_static_renaming second first) tenv
    = relabel_typing_env second (relabel_typing_env first tenv).

(* A renaming and its inverse cancel, in either order. *)
Definition relabel_typing_env_inverse_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    relabel_typing_env (inverse_static_renaming r) (relabel_typing_env r tenv)
    = tenv
    ∧ relabel_typing_env r
        (relabel_typing_env (inverse_static_renaming r) tenv)
      = tenv.

(* ======================================================================== *)
(* The action commutes with the renaming of variables                       *)
(* ======================================================================== *)

Definition relabel_rename_typing_env_statement : Prop :=
  ∀ (r : static_renaming) (rho : renaming) (tenv : Typing_env.t),
    relabel_typing_env r (rename_typing_env rho tenv)
    = rename_typing_env rho (relabel_typing_env r tenv).

(* ======================================================================== *)
(* What the environment relabelled answers                                  *)
(* ======================================================================== *)

(* The aliases of the environment relabelled are those of the
   environment, relabelled. Its list of the types that it has for its
   names is that of the environment with each name and each type
   relabelled, shadowed entries included. *)
Definition aliases_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    Typing_env.aliases (relabel_typing_env r tenv)
    = relabel_aliases r (Typing_env.aliases tenv).

Definition names_to_types_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    Typing_env.names_to_types (relabel_typing_env r tenv)
    = Keyed.map_bindings (relabel_name r) (relabel_binding r)
        (Typing_env.names_to_types tenv).

(* With the same optional kind, [Typing_env.find] of a name relabelled
   answers the type that the environment finds for the name, relabelled,
   or none where the environment finds none. *)
Definition find_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (name : name)
    (kind : option flambda_kind),
    Typing_env.find (relabel_typing_env r tenv) (relabel_name r name) kind
    = option_map (relabel_type r) (Typing_env.find tenv name kind).

(* [Typing_env.binding_time_resolver] gives a name relabelled, in the
   environment relabelled, the binding time and the name mode that it
   gives the name in the environment. *)
Definition binding_time_resolver_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (name : name),
    Typing_env.binding_time_resolver (relabel_typing_env r tenv)
      (relabel_name r name)
    = Typing_env.binding_time_resolver tenv name.

(* With the same optional least name mode, [Typing_env.mem] and
   [Typing_env.mem_simple] answer the same for a name or a simple
   relabelled, in the environment relabelled, as for the name or the
   simple in the environment. *)
Definition mem_relabel_statement : Prop :=
  ∀ (r : static_renaming) (min_name_mode : option Name_mode.t)
    (tenv : Typing_env.t) (name : name),
    Typing_env.mem min_name_mode (relabel_typing_env r tenv)
      (relabel_name r name)
    = Typing_env.mem min_name_mode tenv name.

Definition mem_simple_relabel_statement : Prop :=
  ∀ (r : static_renaming) (min_name_mode : option Name_mode.t)
    (tenv : Typing_env.t) (simple : simple),
    Typing_env.mem_simple min_name_mode (relabel_typing_env r tenv)
      (relabel_simple r simple)
    = Typing_env.mem_simple min_name_mode tenv simple.

(* ======================================================================== *)
(* A run that satisfies an environment                                      *)
(* ======================================================================== *)

(* The exempt names, relabelled: a name is exempt when the inverse
   renaming moves it to an exempt name. *)
Definition relabel_exempt (r : static_renaming) (exempt : name -> Prop)
    (n : name) : Prop :=
  exempt (relabel_name (inverse_static_renaming r) n).

(* [exempt_by_poison] holds of a name relabelled, for the valuation
   relabelled and the environment relabelled, exactly when it holds of
   the name for the valuation and the environment. *)
Definition exempt_by_poison_relabel_statement : Prop :=
  ∀ (r : static_renaming) (valuation : env) (tenv : Typing_env.t) (n : name),
    exempt_by_poison (relabel_env r valuation) (relabel_typing_env r tenv)
      (relabel_name r n)
    <-> exempt_by_poison valuation tenv n.

(* One renaming is applied to the exempt names, the static environment,
   the valuation and the environment. [typing_env_satisfied_but] holds
   after the action exactly when it holds before. *)
Definition typing_env_satisfied_but_relabel_statement : Prop :=
  ∀ (r : static_renaming) (exempt : name -> Prop) (statics : static_env)
    (valuation : env) (tenv : Typing_env.t),
    typing_env_satisfied_but (relabel_exempt r exempt)
      (relabel_static_env r statics) (relabel_env r valuation)
      (relabel_typing_env r tenv)
    <-> typing_env_satisfied_but exempt statics valuation tenv.

(* The same holds of [typing_env_satisfied_strictly], where no name is
   exempt, and of [typing_env_satisfied], where the names of
   [exempt_by_poison] are exempt. *)
Definition typing_env_satisfied_strictly_relabel_statement : Prop :=
  ∀ (r : static_renaming) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t),
    typing_env_satisfied_strictly (relabel_static_env r statics)
      (relabel_env r valuation) (relabel_typing_env r tenv)
    <-> typing_env_satisfied_strictly statics valuation tenv.

Definition typing_env_satisfied_relabel_statement : Prop :=
  ∀ (r : static_renaming) (statics : static_env) (valuation : env)
    (tenv : Typing_env.t),
    typing_env_satisfied (relabel_static_env r statics)
      (relabel_env r valuation) (relabel_typing_env r tenv)
    <-> typing_env_satisfied statics valuation tenv.

(* A variable may occur in a term under the environment relabelled
   exactly when it may under the environment. The variable is not
   moved. *)
Definition in_scope_in_terms_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (x : variable),
    in_scope_in_terms (relabel_typing_env r tenv) x
    <-> in_scope_in_terms tenv x.

(* [bound_in_terms] asks that the machine binds each variable that may
   occur in terms. It holds of the environment relabelled and the
   machine's variables with their values relabelled exactly when it holds
   before. The variables are not moved. *)
Definition bound_in_terms_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (vars : env),
    bound_in_terms (relabel_typing_env r tenv) (relabel_env r vars)
    <-> bound_in_terms tenv vars.

(* [agrees_in_terms] asks that the valuation and the machine have equal
   lookups on the variables that may occur in terms. It holds of the
   environment, the valuation and the machine's values, all relabelled,
   exactly when it holds before. *)
Definition agrees_in_terms_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (valuation vars : env),
    agrees_in_terms (relabel_typing_env r tenv) (relabel_env r valuation)
      (relabel_env r vars)
    <-> agrees_in_terms tenv valuation vars.

(* [env_satisfies] and [env_satisfies_strictly] hold of the environment,
   the static environment and the machine's values, all relabelled,
   exactly when they hold before. *)
Definition env_satisfies_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (statics : static_env)
    (vars : env),
    env_satisfies (relabel_typing_env r tenv) (relabel_static_env r statics)
      (relabel_env r vars)
    <-> env_satisfies tenv statics vars.

Definition env_satisfies_strictly_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (statics : static_env)
    (vars : env),
    env_satisfies_strictly (relabel_typing_env r tenv)
      (relabel_static_env r statics) (relabel_env r vars)
    <-> env_satisfies_strictly tenv statics vars.

(* ======================================================================== *)
(* The invariant of an environment relabelled                               *)
(* ======================================================================== *)

(* The boolean [typing_env_well_formed] is the same of the environment
   relabelled and of the environment. [levels_agree], that the latest
   equation on a name is the type that the environment has for it, holds
   after the action exactly when it holds before, and so does
   [typing_env_invariant], which is the two together. *)
Definition typing_env_well_formed_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    typing_env_well_formed (relabel_typing_env r tenv)
    = typing_env_well_formed tenv.

Definition levels_agree_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    levels_agree (relabel_typing_env r tenv) <-> levels_agree tenv.

Definition typing_env_invariant_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    typing_env_invariant (relabel_typing_env r tenv)
    <-> typing_env_invariant tenv.

(* [types_well_formed], that every type that the environment has for a
   name is well formed, holds after the action exactly when it holds
   before, and its boolean [types_well_formed_b] is the same. *)
Definition types_well_formed_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    types_well_formed (relabel_typing_env r tenv) <-> types_well_formed tenv.

Definition types_well_formed_b_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    types_well_formed_b (relabel_typing_env r tenv)
    = types_well_formed_b tenv.

(* ======================================================================== *)
(* The kinds of an environment relabelled                                   *)
(* ======================================================================== *)

(* A simple relabelled is of a kind in the environment relabelled exactly
   when the simple is of that kind in the environment, and
   [typing_env_kinded] holds after the action exactly when it holds
   before. *)
Definition simple_of_kind_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (s : simple)
    (kind : flambda_kind),
    simple_of_kind (relabel_typing_env r tenv) (relabel_simple r s) kind
    <-> simple_of_kind tenv s kind.

Definition typing_env_kinded_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    typing_env_kinded (relabel_typing_env r tenv) <-> typing_env_kinded tenv.

(* [type_equations_kinded] asks that each name that has an equation in
   an extension inside a type is of the kind of the type of that
   equation. It holds of a type relabelled in the environment relabelled
   exactly when it holds of the type in the environment; the same goes
   for [types_equations_kinded], which asks it of every type that the
   environment has for a name in [names_to_types]. *)
Definition type_equations_kinded_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t) (ty : flambda_type),
    type_equations_kinded (relabel_typing_env r tenv) (relabel_type r ty)
    <-> type_equations_kinded tenv ty.

Definition types_equations_kinded_relabel_statement : Prop :=
  ∀ (r : static_renaming) (tenv : Typing_env.t),
    types_equations_kinded (relabel_typing_env r tenv)
    <-> types_equations_kinded tenv.
