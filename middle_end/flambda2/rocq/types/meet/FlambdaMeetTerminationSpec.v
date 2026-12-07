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


(* The fuel of the meet: what can be said of it without a bound on it.

   This file is to be reviewed: the definitions and the statements,
   which are about the functions of FlambdaMeet.v and FlambdaMeetEnv.v.
   The contract of the meet is FlambdaMeetSpec.v. The proofs are in
   FlambdaMeetTerminationProofs.v, which needs no review.

   The README.md of middle_end/flambda2/rocq/ explains the terms fuel, the
   transcribed meet, the join that forgets and the contract of a join.

   [Meet.meet_expanded_head] (FlambdaMeet.v) recurses on its fuel: at zero
   it answers [None], and at one more it is [meet_expanded_head_step] of
   the meet at one less. The compiler's meet has no fuel. No statement
   here shows that it ends on every input. A [None] of the model is a
   fatal error of the compiler, a [None] of the join, the one state at
   which the model stops and the compiler does not
   (FlambdaMeetEnv.v, "A name that is no longer canonical"), or fuel that
   has run out.

   But for the example at the end, the statements hold for any [meet_choices]
   and assume nothing of the contract of the join. They say:
   - More fuel changes no answer, for a join that is monotone in the meet
     that it is given ([join_monotone]); an input then has at most one
     answer.
   - The fuel is enough on an input if the answer does not depend on what
     is answered where the fuel runs out ([fuel_enough], [meet_fuel_enough]).
     More fuel than enough is enough and gives the same answer, [None]
     included. For a monotone join, a fuel at which the meet answers is
     enough, if the typing environment is not bottom.
   - One unit of fuel is enough for two flat expanded types ([flat]), and
     where one of two expanded types is unknown or bottom. The last
     statements say when one unit is enough for the meet of an alias with
     the type of a constant, as Simplify makes for an arm of a [Switch]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec.
From OxCamlFlambda2Types Require FlambdaMeetExamplesSpec.
Import ListNotations.

(* ======================================================================== *)
(* A meet that answers more                                                 *)
(* ======================================================================== *)

(* Wherever [mh] answers, [mh'] gives the same answer. *)
Definition meet_head_le (mh mh' : meet_expanded_head) : Prop :=
  ∀ (menv : Meet_env.t) (e1 e2 : Expanded_type.t)
    (result : Meet_result.t Expanded_type.t),
    mh menv e1 e2 = Some result -> mh' menv e1 e2 = Some result.

(* Where the join answers with [mh], it gives the same answer with any
   [mh'] such that [meet_head_le mh mh']. *)
Definition join_monotone (join : join_scoped_envs) : Prop :=
  ∀ (mh mh' : meet_expanded_head) (cut_after : Scope.t)
    (initial_env result : Meet_env.t) (initial_tenv : Typing_env.t)
    (scoped_envs : list Typing_env.t),
    meet_head_le mh mh' ->
    join mh cut_after initial_env initial_tenv scoped_envs = Some result ->
    join mh' cut_after initial_env initial_tenv scoped_envs = Some result.

(* The join that forgets is monotone. *)
Definition forgetful_join_monotone_statement : Prop :=
  join_monotone FlambdaMeetExamplesSpec.forgetful_join.

(* ======================================================================== *)
(* More fuel changes no answer                                              *)
(* ======================================================================== *)

(* For a monotone join, [meet_expanded_head_step] keeps [meet_head_le]. *)
Definition meet_expanded_head_step_monotone_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices)
    (mh mh' : meet_expanded_head),
    join_monotone join ->
    meet_head_le mh mh' ->
    meet_head_le (meet_expanded_head_step join choices mh)
      (meet_expanded_head_step join choices mh').

(* For a monotone join, the meet of expanded types answers at a greater
   fuel what it answers at a lesser. *)
Definition meet_expanded_head_fuel_monotone_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel fuel' : nat),
    join_monotone join ->
    fuel <= fuel' ->
    meet_head_le (Meet.meet_expanded_head join choices fuel)
      (Meet.meet_expanded_head join choices fuel').

(* The same for the meet of types. *)
Definition meet_fuel_monotone_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel fuel' : nat)
    (tenv : Typing_env.t) (t1 t2 : flambda_type)
    (result : Or_bottom.t (flambda_type * Typing_env.t)),
    join_monotone join ->
    fuel <= fuel' ->
    Meet.meet join choices fuel tenv t1 t2 = Some result ->
    Meet.meet join choices fuel' tenv t1 t2 = Some result.

(* The same for [Meet.meet_shape]. *)
Definition meet_shape_fuel_monotone_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel fuel' : nat)
    (tenv : Typing_env.t) (t shape : flambda_type)
    (result : Or_bottom.t Typing_env.t),
    join_monotone join ->
    fuel <= fuel' ->
    Meet.meet_shape join choices fuel tenv t shape = Some result ->
    Meet.meet_shape join choices fuel' tenv t shape = Some result.

(* For a monotone join, an input has one answer at most, whatever the fuel. *)
Definition meet_answer_unique_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel fuel' : nat)
    (tenv : Typing_env.t) (t1 t2 : flambda_type)
    (result result' : Or_bottom.t (flambda_type * Typing_env.t)),
    join_monotone join ->
    Meet.meet join choices fuel tenv t1 t2 = Some result ->
    Meet.meet join choices fuel' tenv t1 t2 = Some result' ->
    result = result'.

(* For a monotone join, the functions that add to a typing environment
   (types/flambda2_types.ml) answer at a greater fuel what they answer at a
   lesser. *)
Definition typing_env_functions_fuel_monotone_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel fuel' : nat)
    (tenv tenv' : Typing_env.t),
    join_monotone join ->
    fuel <= fuel' ->
    (∀ (n : name) (ty : flambda_type),
      Flambda2_types.add_equation join choices fuel tenv n ty = Some tenv' ->
      Flambda2_types.add_equation join choices fuel' tenv n ty = Some tenv')
    ∧ (∀ extension : env_extension,
        Flambda2_types.add_env_extension join choices fuel tenv extension
        = Some tenv' ->
        Flambda2_types.add_env_extension join choices fuel' tenv extension
        = Some tenv')
    ∧ (∀ (params : list (variable * flambda_kind))
         (param_types : list flambda_type),
        Flambda2_types.add_equations_on_params join choices fuel tenv params
          param_types
        = Some tenv' ->
        Flambda2_types.add_equations_on_params join choices fuel' tenv params
          param_types
        = Some tenv')
    ∧ (∀ (n : name) (scrutinee : simple) (name_ty : flambda_type)
         (scrutinee_head : variable -> head_of_kind_value),
        Flambda2_types.add_relation join choices fuel tenv n scrutinee name_ty
          scrutinee_head
        = Some tenv' ->
        Flambda2_types.add_relation join choices fuel' tenv n scrutinee
          name_ty scrutinee_head
        = Some tenv').

(* ======================================================================== *)
(* A fuel that is enough                                                    *)
(* ======================================================================== *)

(* The meet of expanded types, with the meet [mh0] where the fuel runs
   out. *)
Fixpoint meet_expanded_head_over (join : join_scoped_envs)
    (choices : meet_choices) (mh0 : meet_expanded_head) (fuel : nat)
    : meet_expanded_head :=
  match fuel with
  | O => mh0
  | S fuel =>
    meet_expanded_head_step join choices
      (meet_expanded_head_over join choices mh0 fuel)
  end.

(* [Meet.meet_expanded_head] is [meet_expanded_head_over] with the meet
   that answers [None] on every input where the fuel runs out. *)
Definition meet_expanded_head_over_none_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat),
    meet_expanded_head_over join choices (fun _ _ _ => None) fuel
    = Meet.meet_expanded_head join choices fuel.

(* The fuel is enough for the meet of two expanded types: the answer
   is the same whatever is answered where the fuel runs out. *)
Definition fuel_enough (join : join_scoped_envs) (choices : meet_choices)
    (fuel : nat) (menv : Meet_env.t) (e1 e2 : Expanded_type.t) : Prop :=
  ∀ mh0 : meet_expanded_head,
    meet_expanded_head_over join choices mh0 fuel menv e1 e2
    = Meet.meet_expanded_head join choices fuel menv e1 e2.

(* The same for the meet of two types, through [Meet_env.meet_type] in
   [Meet_env.create tenv], as [Meet.meet] calls it. *)
Definition meet_fuel_enough (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (tenv : Typing_env.t)
    (t1 t2 : flambda_type) : Prop :=
  ∀ mh0 : meet_expanded_head,
    Meet_env.meet_type (Meet_env.create tenv) t1 t2
      (meet_expanded_head_over join choices mh0 fuel)
    = Meet_env.meet_type (Meet_env.create tenv) t1 t2
        (Meet.meet_expanded_head join choices fuel).

(* Where the fuel is enough, more fuel is enough, and the answer is the
   same, [None] included. *)
Definition fuel_enough_stable_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel fuel' : nat)
    (menv : Meet_env.t) (e1 e2 : Expanded_type.t),
    fuel_enough join choices fuel menv e1 e2 ->
    fuel <= fuel' ->
    fuel_enough join choices fuel' menv e1 e2
    ∧ Meet.meet_expanded_head join choices fuel' menv e1 e2
      = Meet.meet_expanded_head join choices fuel menv e1 e2.

(* The same for the meet of two types. *)
Definition meet_fuel_enough_stable_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel fuel' : nat)
    (tenv : Typing_env.t) (t1 t2 : flambda_type),
    meet_fuel_enough join choices fuel tenv t1 t2 ->
    fuel <= fuel' ->
    meet_fuel_enough join choices fuel' tenv t1 t2
    ∧ Meet.meet join choices fuel' tenv t1 t2
      = Meet.meet join choices fuel tenv t1 t2.

(* For a monotone join, a fuel at which the meet answers is enough. *)
Definition answer_fuel_enough_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (menv : Meet_env.t) (e1 e2 : Expanded_type.t)
    (result : Meet_result.t Expanded_type.t),
    join_monotone join ->
    Meet.meet_expanded_head join choices fuel menv e1 e2 = Some result ->
    fuel_enough join choices fuel menv e1 e2.

(* The same for the meet of two types. *)
Definition meet_answer_fuel_enough_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (t1 t2 : flambda_type)
    (result : Or_bottom.t (flambda_type * Typing_env.t)),
    join_monotone join ->
    (* CR-someday mshinwell: This premise leaves out typing environments that
       are bottom. There [Meet.meet] answers bottom at every fuel, without the
       meet of types that [meet_fuel_enough] is about. *)
    Typing_env.is_bottom tenv = false ->
    Meet.meet join choices fuel tenv t1 t2 = Some result ->
    meet_fuel_enough join choices fuel tenv t1 t2.

(* ======================================================================== *)
(* Inputs for which a fuel is known                                         *)
(* ======================================================================== *)

(* An expanded type is flat if it is unknown or bottom, or a head of naked
   numbers, of [Rec_info] or of a region, a head of naked immediates having
   no inverse relation. A flat type has no type and no name inside. *)
Definition flat_head (head : Expanded_type.head) : bool :=
  match head with
  | Expanded_type.Head_value _ => false
  | Expanded_type.Head_naked_immediate head =>
    Keyed.is_empty (inverse_relations head)
  | Expanded_type.Head_naked_number _ _ | Expanded_type.Head_rec_info _
  | Expanded_type.Head_region _ => true
  end.

Definition flat (expanded : Expanded_type.t) : bool :=
  match Expanded_type.descr expanded with
  | Unknown | Bottom => true
  | Ok head => flat_head head
  end.

(* CR-someday mshinwell: The statements from here on give a fuel that is
   enough only on few inputs. No bound on the fuel is stated here for the
   others, for example for two aliases of names, or for an alias met with
   a type that is not that of a constant. *)

(* The meet of two flat expanded types asks for no other meet: one unit of
   fuel is enough, whatever the environment, the join and the choices. *)
Definition flat_fuel_enough_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (menv : Meet_env.t)
    (e1 e2 : Expanded_type.t),
    flat e1 = true ->
    flat e2 = true ->
    fuel_enough join choices 1 menv e1 e2.

(* One unit is enough as well where one of the two is unknown or bottom,
   whatever the other is. *)
Definition unknown_or_bottom_fuel_enough_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (menv : Meet_env.t)
    (e1 e2 : Expanded_type.t),
    Expanded_type.is_unknown e1 || Expanded_type.is_bottom e1
    || Expanded_type.is_unknown e2 || Expanded_type.is_bottom e2
    = true ->
    fuel_enough join choices 1 menv e1 e2.

(* For two types that are not aliases, a fuel that is enough for the meet
   of their heads, in [Meet_env.create tenv], is enough for the meet of the
   types: the meet of types reads nothing of the environment before it asks
   that meet. *)
Definition non_alias_fuel_enough_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (t1 t2 : flambda_type) (e1 e2 : Expanded_type.t),
    Expanded_type.of_non_alias_type t1 = Some e1 ->
    Expanded_type.of_non_alias_type t2 = Some e2 ->
    fuel_enough join choices fuel (Meet_env.create tenv) e1 e2 ->
    meet_fuel_enough join choices fuel tenv t1 t2.

(* So one unit of fuel is enough for the meet of two types that are
   not aliases and are flat. *)
Definition flat_types_fuel_enough_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (tenv : Typing_env.t)
    (t1 t2 : flambda_type) (e1 e2 : Expanded_type.t),
    Expanded_type.of_non_alias_type t1 = Some e1 ->
    Expanded_type.of_non_alias_type t2 = Some e2 ->
    flat e1 = true ->
    flat e2 = true ->
    meet_fuel_enough join choices 1 tenv t1 t2.

(* For a type that is not an alias, met with the type of a constant on
   either side, a fuel that is enough for the meet of its head with the
   head of the constant is enough. *)
Definition const_fuel_enough_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (t : flambda_type) (e : Expanded_type.t)
    (c : const),
    Expanded_type.of_non_alias_type t = Some e ->
    fuel_enough join choices fuel (Meet_env.create tenv) e
      (Expanded_type.create_const c) ->
    meet_fuel_enough join choices fuel tenv t (this_const c)
    ∧ meet_fuel_enough join choices fuel tenv (this_const c) t.

(* An alias whose canonical element is the name [n], met with the type of a
   constant: if the aliases are consistent, a fuel that is enough in every
   meet environment for the meet of the head of the type of [n] with that
   of the constant is enough. *)
Definition alias_const_fuel_enough_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (t ty : flambda_type) (n : name)
    (e : Expanded_type.t) (c : const),
    aliases_consistent (Typing_env.aliases tenv) ->
    is_canonical (Typing_env.aliases tenv) (simple_of_name n) ->
    Typing_env.get_alias_then_canonical_simple_exn tenv
      (Some Name_mode.in_types) None t
    = Some (Some (simple_of_name n)) ->
    Typing_env.find tenv n (Some (kind t)) = Some ty ->
    Expanded_type.of_non_alias_type ty = Some e ->
    (∀ menv : Meet_env.t,
      fuel_enough join choices fuel menv e (Expanded_type.create_const c)) ->
    meet_fuel_enough join choices fuel tenv t (this_const c).

(* So one unit of fuel is enough where the type of [n] is flat and the
   constant is a naked number or poison. The heads of a tagged immediate and
   of null are heads of values, which are not flat. *)
Definition alias_flat_const_fuel_enough_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (tenv : Typing_env.t)
    (t ty : flambda_type) (n : name) (e : Expanded_type.t) (c : const),
    aliases_consistent (Typing_env.aliases tenv) ->
    is_canonical (Typing_env.aliases tenv) (simple_of_name n) ->
    Typing_env.get_alias_then_canonical_simple_exn tenv
      (Some Name_mode.in_types) None t
    = Some (Some (simple_of_name n)) ->
    Typing_env.find tenv n (Some (kind t)) = Some ty ->
    Expanded_type.of_non_alias_type ty = Some e ->
    flat e = true ->
    flat (Expanded_type.create_const c) = true ->
    meet_fuel_enough join choices 1 tenv t (this_const c).

(* An alias of a variable only known to be a naked immediate, met with the
   type of 0, as for an arm of a [Switch]. One unit of fuel is enough for
   every join and choice; [meet_to_prove] with the join that forgets answers
   with one unit, and answers [None] with none. *)
Definition example_fuel_env : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create 1%positive
    (Naked_number Kind_naked_immediate) Name_mode.normal.

Definition example_fuel_alias : flambda_type :=
  alias_type_of (Naked_number Kind_naked_immediate) (Var 1%positive).

Definition example_alias_const_fuel_statement : Prop :=
  (∀ (join : join_scoped_envs) (choices : meet_choices),
    meet_fuel_enough join choices 1 example_fuel_env example_fuel_alias
      (this_const (Naked_immediate 0%Z)))
  ∧ (∃ answer : flambda_type * Typing_env.t,
      meet_to_prove FlambdaMeetExamplesSpec.forgetful_join 1 example_fuel_env
        example_fuel_alias (this_const (Naked_immediate 0%Z))
      = Some (Or_bottom.Ok answer))
  ∧ meet_to_prove FlambdaMeetExamplesSpec.forgetful_join 0 example_fuel_env
      example_fuel_alias (this_const (Naked_immediate 0%Z))
    = None.
