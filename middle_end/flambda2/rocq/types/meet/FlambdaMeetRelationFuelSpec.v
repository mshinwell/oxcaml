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

(* The fuel of the meet that Simplify makes on entry to an arm of a [Switch].
   Two units are enough, and the environment that the meet answers again
   has [values_extension_free] and consistent aliases.

   This file is to be reviewed: the definitions and the statements.
   The functions are those of FlambdaMeet.v and FlambdaMeetEnv.v. The
   proofs are in FlambdaMeetRelationFuelProofs.v, which needs no review.
   The README.md of middle_end/flambda2/rocq/ explains the terms fuel and
   the join that forgets.

   At an arm, Simplify meets the type of the scrutinee, an alias of a
   variable, with the type of the number of the arm. If the variable is
   the result of [Is_int], [Get_tag] or [Is_null] of a name, its type is
   a head of naked immediates with an inverse relation to that name, and
   narrowing the numbers can add an equation on that name
   ([reduce_inverse_relations]).

   Fuel is enough when the answer does not depend on what is answered
   where the fuel runs out ([meet_fuel_enough],
   FlambdaMeetTerminationSpec.v). The statements about a meet in any
   environment assume [join_of_nothing] of the join
   (FlambdaMeetDepthSpec.v), [get_tag_shapes] of the choices of the meet,
   and [values_extension_free] and consistent aliases of the environment.
   - [relation_const_fuel_enough_statement] and the two statements after
     it: an alias of a canonical name whose type is a head of naked
     immediates, met with the type of any constant;
   - [naked_immediate_fuel_enough_statement] and the statement after it:
     any type, met with the type of a naked immediate;
   - [choices_get_tag_shapes_statement], and two examples. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetTerminationSpec FlambdaMeetDepthSpec.
From OxCamlFlambda2Types Require FlambdaMeetExamplesSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is supposed of the environment and of the choices                   *)
(* ======================================================================== *)

(* Every type of kind value that the environment has for a name is an
   alias or has no extension ([extension_free], FlambdaMeetDepthSpec.v). *)
(* CR-someday mshinwell: The statements of this file leave out an
   environment in which a type of kind value is neither an alias nor
   [extension_free]. Meeting such a type can add equations from an
   extension. *)
Definition values_extension_free (tenv : Typing_env.t) : Prop :=
  ∀ (name : name) (ty : flambda_type),
    Typing_env.find tenv name (Some Value) = Some ty ->
    get_alias_opt ty <> None ∨ extension_free ty = true.

(* The types that the choices of the meet give for [Get_tag] are bare
   shapes ([bare_shape], FlambdaMeetDepthSpec.v) of kind value. *)
Definition get_tag_shapes (choices : meet_choices) : Prop :=
  ∀ (tags : list Z) (alloc_mode : Alloc_mode.t),
    bare_shape (type_of_get_tag_scrutinee choices tags alloc_mode) = true
    ∧ kind (type_of_get_tag_scrutinee choices tags alloc_mode) = Value.

(* The compiler's choices and the repaired choices have [get_tag_shapes]. *)
Definition choices_get_tag_shapes_statement : Prop :=
  get_tag_shapes compiler_choices ∧ get_tag_shapes repaired_choices.

(* ======================================================================== *)
(* The meet for an arm                                                      *)
(* ======================================================================== *)

(* Two units of fuel are enough for the meet of [t] with the type of a
   constant, where the canonical element of [t] is a canonical name [n]
   whose type in the environment is a head of naked immediates. *)
Definition relation_const_fuel_enough_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (tenv : Typing_env.t)
    (t : flambda_type) (n : name) (head : head_of_kind_naked_immediate)
    (c : const),
    join_of_nothing join ->
    get_tag_shapes choices ->
    values_extension_free tenv ->
    aliases_consistent (Typing_env.aliases tenv) ->
    is_canonical (Typing_env.aliases tenv) (simple_of_name n) ->
    Typing_env.get_alias_then_canonical_simple_exn tenv
      (Some Name_mode.in_types) None t
    = Some (Some (simple_of_name n)) ->
    Typing_env.find tenv n (Some (kind t))
    = Some (Type_naked_immediate (Ok (No_alias head))) ->
    meet_fuel_enough join choices 2 tenv t (this_const c).

(* Under the same premises, the environment that this meet answers with
   two units of fuel or more has [values_extension_free]. *)
Definition relation_const_meet_keeps_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv tenv' : Typing_env.t) (t ty : flambda_type) (n : name)
    (head : head_of_kind_naked_immediate) (c : const),
    join_of_nothing join ->
    get_tag_shapes choices ->
    values_extension_free tenv ->
    aliases_consistent (Typing_env.aliases tenv) ->
    is_canonical (Typing_env.aliases tenv) (simple_of_name n) ->
    Typing_env.get_alias_then_canonical_simple_exn tenv
      (Some Name_mode.in_types) None t
    = Some (Some (simple_of_name n)) ->
    Typing_env.find tenv n (Some (kind t))
    = Some (Type_naked_immediate (Ok (No_alias head))) ->
    2 <= fuel ->
    Meet.meet join choices fuel tenv t (this_const c)
    = Some (Or_bottom.Ok (ty, tenv')) ->
    values_extension_free tenv'.

(* Under the same premises, the aliases of that environment are
   consistent. *)
Definition relation_const_meet_keeps_aliases_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv tenv' : Typing_env.t) (t ty : flambda_type) (n : name)
    (head : head_of_kind_naked_immediate) (c : const),
    join_of_nothing join ->
    get_tag_shapes choices ->
    values_extension_free tenv ->
    aliases_consistent (Typing_env.aliases tenv) ->
    is_canonical (Typing_env.aliases tenv) (simple_of_name n) ->
    Typing_env.get_alias_then_canonical_simple_exn tenv
      (Some Name_mode.in_types) None t
    = Some (Some (simple_of_name n)) ->
    Typing_env.find tenv n (Some (kind t))
    = Some (Type_naked_immediate (Ok (No_alias head))) ->
    2 <= fuel ->
    Meet.meet join choices fuel tenv t (this_const c)
    = Some (Or_bottom.Ok (ty, tenv')) ->
    aliases_consistent (Typing_env.aliases tenv').

(* ======================================================================== *)
(* Any type                                                                 *)
(* ======================================================================== *)

(* Two units of fuel are enough for any type met with the naked immediate
   [i]. The meet answers [None], for a fatal error of the compiler, at a
   type of another kind and at a canonical name with no type or an alias. *)
Definition naked_immediate_fuel_enough_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (tenv : Typing_env.t)
    (t : flambda_type) (i : Z),
    join_of_nothing join ->
    get_tag_shapes choices ->
    values_extension_free tenv ->
    aliases_consistent (Typing_env.aliases tenv) ->
    meet_fuel_enough join choices 2 tenv t (this_naked_immediate i).

(* With two units of fuel or more, the environment that this meet
   answers has [values_extension_free] and consistent aliases. So the
   meet for one arm may be followed by the meet for another arm in the
   environment that it answers. *)
Definition naked_immediate_meet_keeps_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv tenv' : Typing_env.t) (t ty : flambda_type) (i : Z),
    join_of_nothing join ->
    get_tag_shapes choices ->
    values_extension_free tenv ->
    aliases_consistent (Typing_env.aliases tenv) ->
    2 <= fuel ->
    Meet.meet join choices fuel tenv t (this_naked_immediate i)
    = Some (Or_bottom.Ok (ty, tenv')) ->
    values_extension_free tenv'
    ∧ aliases_consistent (Typing_env.aliases tenv').

(* ======================================================================== *)
(* Two examples                                                             *)
(* ======================================================================== *)

(* The arm for 0 of a [Switch] on [tag] after [let tag = Get_tag p]
   (FlambdaMeetExamplesSpec.v): two units of fuel are enough under the
   premises; one is not with the join that forgets and [repaired_choices]. *)
Definition example_relation_fuel_statement : Prop :=
  (∀ (join : join_scoped_envs) (choices : meet_choices),
    join_of_nothing join ->
    get_tag_shapes choices ->
    meet_fuel_enough join choices 2 FlambdaMeetExamplesSpec.example_get_tag_env
      FlambdaMeetExamplesSpec.example_tag_type
      FlambdaMeetExamplesSpec.example_zero_type)
  ∧ ¬ meet_fuel_enough FlambdaMeetExamplesSpec.forgetful_join repaired_choices
        1 FlambdaMeetExamplesSpec.example_get_tag_env
        FlambdaMeetExamplesSpec.example_tag_type
        FlambdaMeetExamplesSpec.example_zero_type.

(* The same environment with two relations: [tag] is also the result of
   [Is_int] of a third variable [q], of which nothing else is known. *)
Definition example_q : variable := 3%positive.

Definition example_two_relations_env : Typing_env.t :=
  let tenv :=
    Typing_env.add_variable_definition
      FlambdaMeetExamplesSpec.example_get_tag_env example_q Value
      Name_mode.normal
  in
  Typing_env.replace_equation tenv
    (Name_var FlambdaMeetExamplesSpec.example_tag)
    (Type_naked_immediate
       (Ok
          (No_alias
             (Head_of_kind_naked_immediate Or_unknown.Unknown
                [(Relation.Get_tag,
                  Name_var FlambdaMeetExamplesSpec.example_p);
                 (Relation.Is_int, Name_var example_q)])))).

(* The types that the environment has for [p] and [q] once the arm for 1
   is entered, at two units of fuel, with [repaired_choices] and the join
   that forgets. *)
Definition example_two_relations_types
    : option (option flambda_type * option flambda_type) :=
  match
    Meet.meet FlambdaMeetExamplesSpec.forgetful_join repaired_choices 2
      example_two_relations_env FlambdaMeetExamplesSpec.example_tag_type
      (this_naked_immediate 1)
  with
  | Some (Or_bottom.Ok (_, tenv')) =>
    Some
      (Typing_env.find tenv' (Name_var FlambdaMeetExamplesSpec.example_p)
         (Some Value),
       Typing_env.find tenv' (Name_var example_q) (Some Value))
  | Some Or_bottom.Bottom | None => None
  end.

(* Two units of fuel are enough under the premises. With the join that
   forgets and [repaired_choices], [p] gets a variant with blocks of tag 1
   and tag variable [tag], and [q] gets [any_tagged_immediate]. *)
Definition example_two_relations_statement : Prop :=
  (∀ (join : join_scoped_envs) (choices : meet_choices),
    join_of_nothing join ->
    get_tag_shapes choices ->
    meet_fuel_enough join choices 2 example_two_relations_env
      FlambdaMeetExamplesSpec.example_tag_type (this_naked_immediate 1))
  ∧ example_two_relations_types
    = Some
        (Some
           (Type_value
              (Ok
                 (No_alias
                    (Head_of_kind_value
                       (Ok
                          (Variant None Or_unknown.Unknown
                             (Some FlambdaMeetExamplesSpec.example_tag)
                             (Or_unknown.Known
                                (Row_like_for_blocks
                                   [(1%Z, Or_unknown.Unknown)]
                                   Or_bottom.Bottom
                                   Alloc_mode.Heap_or_local))
                             No_extensions false))
                       Not_null)))),
         Some any_tagged_immediate).
