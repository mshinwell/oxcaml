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

(* The fuel that is enough for the meet of types with no name inside.

   This file is to be reviewed: the definitions and the statements.
   They go on from FlambdaMeetTerminationSpec.v, which defines what it is
   for the fuel to be enough ([fuel_enough], [meet_fuel_enough]); the
   functions are those of FlambdaMeet.v. The proofs are in
   FlambdaMeetDepthProofs.v, which needs no review. The README.md of
   middle_end/flambda2/rocq/ explains the terms fuel, the transcribed meet
   and the join that forgets.

   A type has no name inside within a depth ([nameless_within]) when it is
   not an alias of a name and has no variable for the result of a relation
   and no extension, and its types inside are so within one less, except
   the immediates of a variant when they have no value; an alias of a
   constant counts as the type that the constant expands to. For two
   such types, that depth of fuel is enough whatever the environment and
   the choices of the meet, and the meet keeps the typing environment that
   it is given ([nameless_fuel_enough_statement] to
   [model_meet_nameless_statement]).

   A shape ([shape]) is a type that is not an alias, has no name inside,
   and whose types inside are unknown or have no value. For a shape and a
   type with no extension ([extension_free]), in either order, two units of
   fuel are enough, the meet keeps the typing environment, and a type that
   the meet makes has no extension; for a bare shape ([bare_shape]), a
   shape with no nested type except a variant's bottom immediates, one unit
   is enough.

   The statements for any join assume [join_of_nothing] of the join that
   the meet is given. The examples at the end show that one unit of fuel
   less is not enough in general. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetTerminationSpec.
From OxCamlFlambda2Types Require FlambdaMeetExamplesSpec FlambdaJoinEnv
  FlambdaJoinMeet.
Import ListNotations.

(* ======================================================================== *)
(* Types with no extension and no alias                                     *)
(* ======================================================================== *)

Section Plain.

(* Whether a head of values may have variables that stand for the
   result of a relation. *)
Variable relations : bool.

(* What is asked of the types inside. *)
Variable inside : flambda_type -> bool.

Definition relation_variable_allowed (var : option variable) : bool :=
  match var with
  | None => true
  | Some _ => relations
  end.

Definition extension_is_empty (extension : env_extension) : bool :=
  match extension with
  | Env_extension equations => Keyed.is_empty equations
  end.

Definition plain_block_case (case : row_like_block_case) : bool :=
  forallb inside (case_maps_to case)
  && extension_is_empty (case_env_extension case).

Definition plain_blocks (blocks : row_like_for_blocks) : bool :=
  match blocks with
  | Row_like_for_blocks known_tags other_tags _ =>
    forallb
      (fun known =>
         match snd known with
         | Or_unknown.Unknown => true
         | Or_unknown.Known case => plain_block_case case
         end)
      known_tags
    && match other_tags with
       | Or_bottom.Bottom => true
       | Or_bottom.Ok case => plain_block_case case
       end
  end.

Definition plain_closures_entry (entry : closures_entry) : bool :=
  match entry with
  | Closures_entry _ closure_types value_slot_types =>
    forallb (fun closure => inside (snd closure)) closure_types
    && forallb (fun slot => inside (snd slot)) value_slot_types
  end.

Definition plain_closures (closures : row_like_for_closures) : bool :=
  match closures with
  | Row_like_for_closures known_closures =>
    forallb
      (fun known =>
         plain_closures_entry (case_maps_to (snd known))
         && extension_is_empty (case_env_extension (snd known)))
      known_closures
  end.

Definition plain_non_null (head : head_of_kind_value_non_null) : bool :=
  match head with
  | Variant is_int immediates get_tag blocks extensions _ =>
    relation_variable_allowed is_int && relation_variable_allowed get_tag
    && match immediates with
       | Or_unknown.Unknown => true
       | Or_unknown.Known ty => inside ty || is_obviously_bottom ty
       end
    && match blocks with
       | Or_unknown.Unknown => true
       | Or_unknown.Known blocks => plain_blocks blocks
       end
    && match extensions with
       | No_extensions => true
       | Ext _ _ => false
       end
  | Mutable_block _ | String _ => true
  | Boxed_number _ contents _ => inside contents
  | Closures by_function_slot _ => plain_closures by_function_slot
  end.

Definition plain_value (head : head_of_kind_value) : bool :=
  match head with
  | Head_of_kind_value non_null is_null =>
    match non_null with
    | Unknown | Bottom => true
    | Ok non_null => plain_non_null non_null
    end
    && match is_null with
       | Not_null => true
       | Maybe_null is_null => relation_variable_allowed is_null
       end
  end.

(* A head of naked immediates has no inverse relation, whether or not
   variables for relations are allowed: an inverse relation can make the
   meet add an equation. *)
Definition plain_naked_immediate (head : head_of_kind_naked_immediate)
    : bool :=
  Keyed.is_empty (inverse_relations head).

Definition plain_descr {head : Type} (plain_head : head -> bool)
    (ty : type_descr head) : bool :=
  match ty with
  | Unknown | Bottom => true
  | Ok (No_alias head) => plain_head head
  | Ok (Equals _) => false
  end.

(* A type that is not an alias and has no extension, whose types inside
   pass [inside], except the immediates of a variant when they have no
   value. Its value head allows relation variables only if [relations] is
   true. *)
Definition plain_type (ty : flambda_type) : bool :=
  match ty with
  | Type_value ty => plain_descr plain_value ty
  | Type_naked_immediate ty => plain_descr plain_naked_immediate ty
  | Type_naked_number _ ty => plain_descr (fun _ => true) ty
  | Type_rec_info ty => plain_descr (fun _ => true) ty
  | Type_region ty => plain_descr (fun _ => true) ty
  end.

End Plain.

(* ======================================================================== *)
(* Types with no name inside                                                *)
(* ======================================================================== *)

(* A type that is not an alias and has no variable for a relation,
   given what is asked of the types inside it. *)
Definition nameless_type (inside : flambda_type -> bool)
    : flambda_type -> bool :=
  plain_type false inside.

(* An alias of a constant is taken as the type that the constant
   expands to, which is not an alias; an alias of a name is not
   allowed. *)
Definition nameless_or_const (inside : flambda_type -> bool)
    (ty : flambda_type) : bool :=
  match get_alias_opt ty with
  | None => nameless_type inside ty
  | Some (Const c) =>
    nameless_type inside
      (Expanded_type.to_type (Expanded_type.create_const c))
  | Some (Var _ | Symbol _) => false
  end.

(* A type with no name inside whose types inside, but for the immediates
   of a variant that have no value, are so within one less than [depth].
   No type is so within depth 0. *)
Fixpoint nameless_within (depth : nat) (ty : flambda_type) : bool :=
  match depth with
  | O => false
  | S depth => nameless_or_const (nameless_within depth) ty
  end.

(* The same of an expanded type. *)
Definition nameless_expanded_within (depth : nat) (expanded : Expanded_type.t)
    : bool :=
  nameless_within depth (Expanded_type.to_type expanded).

Definition nameless_within_more_statement : Prop :=
  ∀ (depth depth' : nat) (ty : flambda_type),
    depth <= depth' ->
    nameless_within depth ty = true ->
    nameless_within depth' ty = true.

(* The flat expanded types ([flat], FlambdaMeetTerminationSpec.v) have no
   name inside within depth 1. *)
Definition flat_nameless_statement : Prop :=
  ∀ expanded : Expanded_type.t,
    flat expanded = true -> nameless_expanded_within 1 expanded = true.

(* An alias of a constant has no name inside within depth 2, and within
   depth 1 unless the constant is a tagged immediate, which expands to a
   variant whose immediates are the alias of a naked immediate. *)
Definition const_nameless_statement : Prop :=
  ∀ (ty : flambda_type) (c : const),
    get_alias_opt ty = Some (Const c) ->
    nameless_within 2 ty = true
    ∧ nameless_within 1 ty
      = match c with
        | Tagged_immediate _ => false
        | _ => true
        end.

(* ======================================================================== *)
(* The join of environments to which nothing was added                      *)
(* ======================================================================== *)

(* Given one environment or more, each the typing environment of the meet
   one scope further with nothing added, the join answers one environment,
   the same whatever meet it is given, with the typing environment of the
   meet. No statement here gives it of a call of the compiler's join. *)
Definition join_of_nothing (join : join_scoped_envs) : Prop :=
  ∀ (env : Meet_env.t) (scoped_envs : list Typing_env.t),
    scoped_envs <> [] ->
    (∀ scoped : Typing_env.t,
      scoped ∈ scoped_envs ->
      scoped = Typing_env.increment_scope (Meet_env.typing_env env)) ->
    ∃ result : Meet_env.t,
      Meet_env.typing_env result = Meet_env.typing_env env
      ∧ ∀ mh : meet_expanded_head,
          join mh (Typing_env.current_scope (Meet_env.typing_env env)) env
            (Meet_env.typing_env env) scoped_envs
          = Some result.

Definition forgetful_join_of_nothing_statement : Prop :=
  join_of_nothing FlambdaMeetExamplesSpec.forgetful_join.

(* An example for the join of the model: one environment, that of one
   variable one scope further. The join is given the meet of expanded types
   with [repaired_choices] over the join that forgets. *)
Definition example_join_env : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create 1%positive Value
    Name_mode.normal.

Definition example_model_join_answer (fuel : FlambdaJoinMeet.fuels)
    : option Meet_env.t :=
  FlambdaJoinMeet.model_join_scoped_envs
    FlambdaJoinEnv.Join_env.compiler_choices 5 fuel
    (Meet.meet_expanded_head FlambdaMeetExamplesSpec.forgetful_join
       repaired_choices 3)
    (Typing_env.current_scope example_join_env)
    (Meet_env.create example_join_env) example_join_env
    [Typing_env.increment_scope example_join_env].

Definition example_join_fuel (fuel_of_env : nat) : FlambdaJoinMeet.fuels :=
  {| FlambdaJoinMeet.fuel_of_env := fuel_of_env;
     FlambdaJoinMeet.fuel_of_types := 8;
     FlambdaJoinMeet.fuel_of_meet := 3 |}.

(* At fuel 8 for environments, the join of the model answers an environment
   that has the typing environment of the one it was given but is not that
   one. At fuel 0 it answers nothing, and does not have [join_of_nothing]. *)
Definition example_model_join_statement : Prop :=
  option_map Meet_env.typing_env
    (example_model_join_answer (example_join_fuel 8))
  = Some example_join_env
  ∧ example_model_join_answer (example_join_fuel 8)
    <> Some (Meet_env.create example_join_env)
  ∧ example_model_join_answer (example_join_fuel 0) = None
  ∧ ¬ join_of_nothing
        (FlambdaJoinMeet.model_join_scoped_envs
           FlambdaJoinEnv.Join_env.compiler_choices 5 (example_join_fuel 0)).

(* The join of the model has [join_of_nothing] where its fuel for the join
   of environments is not zero, as FlambdaJoinNothingSpec.v states in its
   own terms ([model_join_scoped_envs_of_nothing_statement]). *)
Definition model_join_of_nothing_statement : Prop :=
  ∀ (join_choices : FlambdaJoinEnv.Join_env.choices) (join_depth : nat)
    (fuel : FlambdaJoinMeet.fuels),
    FlambdaJoinMeet.fuel_of_env fuel <> 0%nat ->
    join_of_nothing
      (FlambdaJoinMeet.model_join_scoped_envs join_choices join_depth fuel).

(* ======================================================================== *)
(* The depth is enough                                                      *)
(* ======================================================================== *)

(* For two expanded types with no name inside within [depth], [depth] units
   of fuel are enough. *)
Definition nameless_fuel_enough_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (depth : nat)
    (menv : Meet_env.t) (e1 e2 : Expanded_type.t),
    join_of_nothing join ->
    nameless_expanded_within depth e1 = true ->
    nameless_expanded_within depth e2 = true ->
    fuel_enough join choices depth menv e1 e2.

(* Where the meet of two such types answers an environment, its typing
   environment is the one that the meet was given. *)
Definition nameless_meet_adds_nothing_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (depth : nat)
    (menv menv' : Meet_env.t) (e1 e2 : Expanded_type.t)
    (r : meet_return_value Expanded_type.t),
    join_of_nothing join ->
    nameless_expanded_within depth e1 = true ->
    nameless_expanded_within depth e2 = true ->
    Meet.meet_expanded_head join choices depth menv e1 e2
    = Some (Meet_result.Ok r menv') ->
    Meet_env.typing_env menv' = Meet_env.typing_env menv.

(* The fuel is enough for the meet of two such types ([Meet.meet]) too. *)
Definition nameless_types_fuel_enough_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (depth : nat)
    (tenv : Typing_env.t) (t1 t2 : flambda_type),
    join_of_nothing join ->
    nameless_within depth t1 = true ->
    nameless_within depth t2 = true ->
    meet_fuel_enough join choices depth tenv t1 t2.

(* Where the meet of two such types ([Meet.meet]) answers a typing
   environment, it is the one that the meet was given. *)
Definition nameless_types_meet_adds_nothing_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (depth : nat)
    (tenv tenv' : Typing_env.t) (t1 t2 ty : flambda_type),
    join_of_nothing join ->
    nameless_within depth t1 = true ->
    nameless_within depth t2 = true ->
    Meet.meet join choices depth tenv t1 t2 = Some (Or_bottom.Ok (ty, tenv')) ->
    tenv' = tenv.

(* The same for the meet of the model ([model_meet], FlambdaJoinMeet.v),
   where its fuel for the join of environments is not zero and its fuel of
   the meet is at least the depth: that fuel of the meet is enough. *)
Definition model_meet_nameless_statement : Prop :=
  ∀ (join_choices : FlambdaJoinEnv.Join_env.choices) (choices : meet_choices)
    (join_depth depth : nat) (fuel : FlambdaJoinMeet.fuels)
    (tenv tenv' : Typing_env.t) (t1 t2 ty : flambda_type),
    FlambdaJoinMeet.fuel_of_env fuel <> 0%nat ->
    depth <= FlambdaJoinMeet.fuel_of_meet fuel ->
    nameless_within depth t1 = true ->
    nameless_within depth t2 = true ->
    meet_fuel_enough
      (FlambdaJoinMeet.model_join_scoped_envs join_choices join_depth fuel)
      choices (FlambdaJoinMeet.fuel_of_meet fuel) tenv t1 t2
    ∧ (FlambdaJoinMeet.model_meet join_choices choices join_depth fuel tenv
         t1 t2
       = Some (Or_bottom.Ok (ty, tenv')) ->
       tenv' = tenv).

(* ======================================================================== *)
(* The meet with a shape                                                    *)
(* ======================================================================== *)

(* A type that is unknown or has no value; it is not an alias. *)
Definition says_nothing_or_no_value (ty : flambda_type) : bool :=
  is_obviously_unknown ty || is_obviously_bottom ty.

(* A shape: a type that is not an alias, has no variable for a
   relation and no extension, and whose types inside are each unknown or
   have no value. *)
Definition shape (ty : flambda_type) : bool :=
  plain_type false says_nothing_or_no_value ty.

(* A type that is not an alias and has no extension, nor an inverse
   relation if it is one of naked immediates. It may have variables
   for relations, and nothing is asked of the types inside it. *)
Definition extension_free (ty : flambda_type) : bool :=
  plain_type true (fun _ => true) ty.

(* A bare shape: a shape with no type inside, except the immediates of a
   variant when they have no value. *)
Definition bare_shape (ty : flambda_type) : bool :=
  plain_type false (fun _ => false) ty.

Definition bare_shape_shape_statement : Prop :=
  ∀ ty : flambda_type, bare_shape ty = true -> shape ty = true.

(* Two units of fuel are enough for the meet of a shape with a type
   that has no extension, in either order. *)
Definition shape_fuel_enough_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (menv : Meet_env.t)
    (e1 e2 : Expanded_type.t),
    join_of_nothing join ->
    shape (Expanded_type.to_type e1) = true ->
    extension_free (Expanded_type.to_type e2) = true ->
    fuel_enough join choices 2 menv e1 e2
    ∧ fuel_enough join choices 2 menv e2 e1.

(* And that meet adds nothing to the typing environment. *)
Definition shape_meet_adds_nothing_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices)
    (menv menv' : Meet_env.t) (e1 e2 : Expanded_type.t)
    (r : meet_return_value Expanded_type.t),
    join_of_nothing join ->
    shape (Expanded_type.to_type e1) = true ->
    extension_free (Expanded_type.to_type e2) = true ->
    (Meet.meet_expanded_head join choices 2 menv e1 e2
     = Some (Meet_result.Ok r menv') ->
     Meet_env.typing_env menv' = Meet_env.typing_env menv)
    ∧ (Meet.meet_expanded_head join choices 2 menv e2 e1
       = Some (Meet_result.Ok r menv') ->
       Meet_env.typing_env menv' = Meet_env.typing_env menv).

(* Where that meet answers with [New_result], the constructor of a type
   that it builds, that type has no extension. *)
Definition shape_meet_extension_free_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices)
    (menv menv' : Meet_env.t) (e1 e2 e : Expanded_type.t),
    join_of_nothing join ->
    shape (Expanded_type.to_type e1) = true ->
    extension_free (Expanded_type.to_type e2) = true ->
    (Meet.meet_expanded_head join choices 2 menv e1 e2
     = Some (Meet_result.Ok (New_result e) menv') ->
     extension_free (Expanded_type.to_type e) = true)
    ∧ (Meet.meet_expanded_head join choices 2 menv e2 e1
       = Some (Meet_result.Ok (New_result e) menv') ->
       extension_free (Expanded_type.to_type e) = true).

(* One unit is enough where the shape is bare. *)
Definition bare_shape_fuel_enough_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (menv : Meet_env.t)
    (e1 e2 : Expanded_type.t),
    join_of_nothing join ->
    bare_shape (Expanded_type.to_type e1) = true ->
    extension_free (Expanded_type.to_type e2) = true ->
    fuel_enough join choices 1 menv e1 e2
    ∧ fuel_enough join choices 1 menv e2 e1.

Definition bare_shape_meet_adds_nothing_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices)
    (menv menv' : Meet_env.t) (e1 e2 : Expanded_type.t)
    (r : meet_return_value Expanded_type.t),
    join_of_nothing join ->
    bare_shape (Expanded_type.to_type e1) = true ->
    extension_free (Expanded_type.to_type e2) = true ->
    (Meet.meet_expanded_head join choices 1 menv e1 e2
     = Some (Meet_result.Ok r menv') ->
     Meet_env.typing_env menv' = Meet_env.typing_env menv)
    ∧ (Meet.meet_expanded_head join choices 1 menv e2 e1
       = Some (Meet_result.Ok r menv') ->
       Meet_env.typing_env menv' = Meet_env.typing_env menv).

(* And what it makes has no extension. *)
Definition bare_shape_meet_extension_free_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices)
    (menv menv' : Meet_env.t) (e1 e2 e : Expanded_type.t),
    join_of_nothing join ->
    bare_shape (Expanded_type.to_type e1) = true ->
    extension_free (Expanded_type.to_type e2) = true ->
    (Meet.meet_expanded_head join choices 1 menv e1 e2
     = Some (Meet_result.Ok (New_result e) menv') ->
     extension_free (Expanded_type.to_type e) = true)
    ∧ (Meet.meet_expanded_head join choices 1 menv e2 e1
       = Some (Meet_result.Ok (New_result e) menv') ->
       extension_free (Expanded_type.to_type e) = true).

(* The types that a relation gives the name it relates are bare shapes
   ([reduce_inverse_relations], FlambdaMeet.v); the last two are those that
   [compiler_choices] and [repaired_choices] give for [Get_tag]. *)
Definition relation_shapes_statement : Prop :=
  bare_shape any_non_null_value = true
  ∧ bare_shape null = true
  ∧ bare_shape any_block = true
  ∧ bare_shape any_tagged_immediate = true
  ∧ ∀ (tags : list Z) (alloc_mode : Alloc_mode.t),
      bare_shape (blocks_with_these_tags tags alloc_mode) = true
      ∧ bare_shape (immediate_or_blocks_with_these_tags tags alloc_mode)
        = true.

(* ======================================================================== *)
(* An example                                                               *)
(* ======================================================================== *)

(* A block with one unknown field, met with itself: it has no name inside
   within depth 2 but not 1, and [meet_to_prove] over the join that forgets
   answers at fuel 2 but not at 1, where the fields are met with no fuel. *)
Definition example_depth_block : flambda_type :=
  immutable_block false 0%Z (Scannable Value_only) Alloc_mode.Heap
    [unknown Value].

Definition example_depth_fuel_statement : Prop :=
  nameless_within 2 example_depth_block = true
  ∧ nameless_within 1 example_depth_block = false
  ∧ (∃ answer : flambda_type * Typing_env.t,
      meet_to_prove FlambdaMeetExamplesSpec.forgetful_join 2 Typing_env.create
        example_depth_block example_depth_block
      = Some (Or_bottom.Ok answer))
  ∧ meet_to_prove FlambdaMeetExamplesSpec.forgetful_join 1 Typing_env.create
      example_depth_block example_depth_block
    = None.

(* A block whose field is the alias of the tagged immediate 3, met with one
   whose field is the tagged immediate 3 or 4. Both have no name inside within
   depth 3, the first not within 2, and the meet answers at fuel 3, not 2. *)
Definition example_const_block (field : flambda_type) : flambda_type :=
  immutable_block false 0%Z (Scannable Value_only) Alloc_mode.Heap [field].

Definition example_const_fuel_statement : Prop :=
  let block1 := example_const_block (this_tagged_immediate 3) in
  let block2 := example_const_block (these_tagged_immediates [3%Z; 4%Z]) in
  nameless_within 3 block1 = true
  ∧ nameless_within 3 block2 = true
  ∧ nameless_within 2 block1 = false
  ∧ (∃ answer : flambda_type * Typing_env.t,
      meet_to_prove FlambdaMeetExamplesSpec.forgetful_join 3 Typing_env.create
        block1 block2
      = Some (Or_bottom.Ok answer))
  ∧ meet_to_prove FlambdaMeetExamplesSpec.forgetful_join 2 Typing_env.create
      block1 block2
    = None.

(* A boxed float of which nothing is known, a shape, met with the boxed
   float whose contents are the variable 1. The meet answers at fuel 2 and
   not at 1: the type of the variable is met with the contents of the shape. *)
Definition example_shape_env : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create 1%positive
    (Naked_number Kind_naked_float) Name_mode.normal.

Definition example_shape_fuel_statement : Prop :=
  let any_float := any_boxed_number Boxable_naked_float in
  let boxed_x :=
    boxed_number_alias_to Boxable_naked_float 1%positive Alloc_mode.Heap
  in
  shape any_float = true
  ∧ extension_free boxed_x = true
  ∧ (∃ answer : flambda_type * Typing_env.t,
      meet_to_prove FlambdaMeetExamplesSpec.forgetful_join 2 example_shape_env
        any_float boxed_x
      = Some (Or_bottom.Ok answer))
  ∧ meet_to_prove FlambdaMeetExamplesSpec.forgetful_join 1 example_shape_env
      any_float boxed_x
    = None.
