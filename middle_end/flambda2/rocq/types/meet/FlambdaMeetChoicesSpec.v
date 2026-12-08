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


(* Three choices of the meet; the first distinguishes the compiler's meet
   from the proved meet.

   This file is to be reviewed: three definitions, two examples and
   fourteen statements. The proofs are in FlambdaMeetChoicesProofs.v, which
   needs no review.

   The main theorem (FlambdaMeetClosuresSpec.v) is about the meet with
   [repaired_choices] (FlambdaMeet.v); the compiler's meet has
   [compiler_choices], which differ at the first of three places. At
   each of the two others the compiler's choice is the repaired one.
   For each place, the file states when the value that is not the
   repaired one does what the repaired one does, and gives an example
   on which the meet with that value alone fails a part of
   [meet_contract] (FlambdaMeetSpec.v).

   1. The type that the step for [Get_tag] gives the scrutinee (T1-1,
      R3-2) matters only where a name with a [Get_tag] relation, which
      unboxing records, may hold an immediate. [meet_sound] fails.
   2. Whether [define_in_types] defines again a variable that the
      environment binds (T4-1) matters only where a join brought the
      variable in. [meet_keeps_well_formed] fails.
   3. When [meet_row_like] sets [need_join] to [false], only the repaired
      choice cuts the case's environment at the meet's scope to record the
      variables defined since that scope. A failed cut stops the meet. With
      the other choice (T4-9), [meet_keeps_well_formed] fails.

   The examples of places 2 and 3 use the model's join as the compiler has
   it and assume nothing of it. The meets also differ, not by a choice,
   where the model stops and the compiler goes on (T4-10, FlambdaMeetEnv.v).
   The README.md of middle_end/flambda2/rocq/ explains contracts. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaJoinEnv
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetExamplesSpec FlambdaJoinMeet.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* One choice not repaired, the two others repaired                         *)
(* ======================================================================== *)

Definition only_get_tag_of_blocks : meet_choices :=
  {| type_of_get_tag_scrutinee := blocks_with_these_tags;
     define_again := false;
     lift_variables_of_single_case := true |}.

Definition only_defining_again : meet_choices :=
  {| type_of_get_tag_scrutinee := immediate_or_blocks_with_these_tags;
     define_again := true;
     lift_variables_of_single_case := true |}.

Definition only_not_lifting : meet_choices :=
  {| type_of_get_tag_scrutinee := immediate_or_blocks_with_these_tags;
     define_again := false;
     lift_variables_of_single_case := false |}.

(* ======================================================================== *)
(* 1. The type of the scrutinee of [Get_tag]                                *)
(* ======================================================================== *)

(* If the [Get_tag] relation holds of [w] and one of [numbers], the
   compiler's type holds of [w] exactly when [w] is a block. The tags are
   computed as in [get_tag_reduction_repaired_statement] (FlambdaMeetSpec.v),
   where the repaired type holds of every such [w]. *)
Definition get_tag_reduction_of_block_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (w : value) (n : Z) (numbers : list Z)
    (alloc_mode : Alloc_mode.t),
    relation_holds statics Relation.Get_tag w n ->
    n ∈ numbers ->
    (type_satisfied statics vars w
       (blocks_with_these_tags (Keyed.dedup Z.eqb (filter is_tag numbers))
          alloc_mode)
     <-> is_block statics w).

(* The input of the example of FlambdaMeetExamplesSpec.v satisfies
   [meet_inputs_well_formed], which [compiler_meet_not_sound_statement]
   there assumes. *)
Definition example_get_tag_inputs_statement : Prop :=
  meet_inputs_well_formed example_get_tag_env example_tag_type
    example_zero_type.

(* Hence, whatever the join, the meet at fuel 3 with this choice alone does
   not have [meet_sound]. *)
Definition only_get_tag_not_sound_statement : Prop :=
  ∀ join : join_scoped_envs,
    ~ meet_sound (Meet.meet join only_get_tag_of_blocks 3).

(* The compiler's meet, with its three choices, does not have [meet_sound]
   either. *)
Definition compiler_meet_not_sound_outright_statement : Prop :=
  ∀ join : join_scoped_envs, ~ meet_sound (compiler_meet join 3).

(* ======================================================================== *)
(* 2. Defining again                                                        *)
(* ======================================================================== *)

(* [define_in_types] does the same with both choices on a variable that
   the environment does not bind. On one that it binds, the repaired choice
   leaves the environment as it is and the other defines the variable
   again. *)
Definition define_in_types_choice_statement : Prop :=
  ∀ (choices choices' : meet_choices) (env : Meet_env.t) (var : variable)
    (kind : flambda_kind),
    define_again choices = true ->
    define_again choices' = false ->
    if Typing_env.mem None (Meet_env.typing_env env) (Name_var var)
    then
      define_in_types choices' env var kind = Some env
      ∧ define_in_types choices env var kind
        = Meet_env.add_definition env (Name_var var) Name_mode.in_types kind
    else
      define_in_types choices env var kind
      = define_in_types choices' env var kind.

(* The variant type whose immediates are [immediates] and whose blocks
   have the tags of [cases], each with fields of exactly the types given. *)
Definition example_variant (immediates : Or_unknown.t flambda_type)
    (cases : list (Z * list flambda_type)) : flambda_type :=
  create_variant false immediates
    (Or_unknown.Known
       (Row_like_for_blocks
          (map
             (fun case : Z * list flambda_type =>
                (fst case,
                 Or_unknown.Known
                   (Row_like_case (snd case)
                      (Row_like_index
                         (Row_like_index_domain.Known (length (snd case)))
                         (Scannable Value_only))
                      empty_env_extension)))
             cases)
          Or_bottom.Bottom Alloc_mode.Heap))
    No_extensions.

(* A variant of blocks only: its immediates are bottom. *)
Definition example_blocks (cases : list (Z * list flambda_type))
    : flambda_type :=
  example_variant
    (Or_unknown.Known (bottom (Naked_number Kind_naked_immediate))) cases.

Definition example_alias (x : variable) : flambda_type :=
  alias_type_of Value (Var x).

Definition example_v1 : variable := 1%positive.
Definition example_v2 : variable := 2%positive.
Definition example_v3 : variable := 3%positive.

(* An environment that defines three variables of kind value. *)
Definition example_three_values : Typing_env.t :=
  Typing_env.add_variable_definition
    (Typing_env.add_variable_definition
       (Typing_env.add_variable_definition Typing_env.create example_v1 Value
          Name_mode.normal)
       example_v2 Value Name_mode.normal)
    example_v3 Value Name_mode.normal.

Definition example_choices_fuel : fuels :=
  {| fuel_of_env := 20; fuel_of_types := 20; fuel_of_meet := 20 |}.

(* The model's meet with the given choices and the model's join as the
   compiler has it. *)
Definition example_choices_meet (choices : meet_choices) : meet_function :=
  model_meet Join_env.compiler_choices choices 5 example_choices_fuel.

(* [example_three_values] with the second and the third variables of
   the type of any tagged immediate. *)
Definition example_rebind_env : Typing_env.t :=
  Typing_env.replace_equation
    (Typing_env.replace_equation example_three_values (Name_var example_v2)
       any_tagged_immediate)
    (Name_var example_v3) any_tagged_immediate.

Definition example_pair (a b : flambda_type) : flambda_type :=
  immutable_block false 0 (Scannable Value_only) Alloc_mode.Heap [a; b].

(* The two types met. Under tag 0, the first has a block of tag 0 or 1
   whose field is the first variable, and the second a block whose field is
   a pair of the second variable twice (tag 0) or of the third twice
   (tag 1). The inner meet joins its two cases, and the join makes a
   variable for the component of the pair. The outer meet keeps tag 0
   alone; the join of that case's environment brings the variable in, and
   the meet then defines the variables of the case. *)
Definition example_rebind_left : flambda_type :=
  example_blocks
    [(0,
      [example_blocks
         [(0, [example_alias example_v1]); (1, [example_alias example_v1])]]);
     (1, [])].

Definition example_rebind_right : flambda_type :=
  example_blocks
    [(0,
      [example_blocks
         [(0,
           [example_pair (example_alias example_v2)
              (example_alias example_v2)]);
          (1,
           [example_pair (example_alias example_v3)
              (example_alias example_v3)])]]);
     (2, [])].

(* The input satisfies [meet_inputs_well_formed]. *)
Definition example_rebind_inputs_statement : Prop :=
  meet_inputs_well_formed example_rebind_env example_rebind_left
    example_rebind_right.

(* With [only_defining_again], the environment answered has a variable at
   two binding times and is not well formed. *)
Definition example_rebind_statement : Prop :=
  ∃ (t : flambda_type) (tenv' : Typing_env.t),
    example_choices_meet only_defining_again example_rebind_env
      example_rebind_left example_rebind_right
    = Some (Or_bottom.Ok (t, tenv'))
    ∧ typing_env_well_formed tenv' = false.

(* Hence that meet does not have [meet_keeps_well_formed]. *)
Definition defining_again_not_keeps_statement : Prop :=
  ~ meet_keeps_well_formed (example_choices_meet only_defining_again).

(* With [repaired_choices], the environment answered is well formed. *)
Definition example_rebind_repaired_statement : Prop :=
  ∃ (t : flambda_type) (tenv' : Typing_env.t),
    example_choices_meet repaired_choices example_rebind_env
      example_rebind_left example_rebind_right
    = Some (Or_bottom.Ok (t, tenv'))
    ∧ typing_env_well_formed tenv' = true.

(* ======================================================================== *)
(* 3. Lifting the variables of a case that is alone                         *)
(* ======================================================================== *)

(* [union_extra_variables] returns [Some extra] exactly when, for each
   variable and kind in [vars], lookup in [extra] returns that kind. *)
Definition union_extra_variables_same_statement : Prop :=
  ∀ extra vars : list (variable * flambda_kind),
    union_extra_variables extra vars = Some extra
    <-> ∀ (var : variable) (kind : flambda_kind),
          (var, kind) ∈ vars -> lookup var extra = Some kind.

(* Both outer blocks have tag 0. Their field is an immediate or a block of
   tag 0 or 1. That block's only field is [example_v1] on the left and a pair
   on the right, repeating [example_v2] at tag 0 or [example_v3] at tag 1. *)
Definition example_unbound_left : flambda_type :=
  example_blocks
    [(0,
      [example_variant Or_unknown.Unknown
         [(0, [example_alias example_v1]); (1, [example_alias example_v1])]])].

Definition example_unbound_right : flambda_type :=
  example_blocks
    [(0,
      [example_variant Or_unknown.Unknown
         [(0,
           [example_blocks
              [(0, [example_alias example_v2; example_alias example_v2])]]);
          (1,
           [example_blocks
              [(0, [example_alias example_v3; example_alias example_v3])]])]])].

(* The input satisfies [meet_inputs_well_formed]. *)
Definition example_unbound_inputs_statement : Prop :=
  meet_inputs_well_formed example_three_values example_unbound_left
    example_unbound_right.

(* With [only_not_lifting], the type answered has a free variable that
   the environment answered does not bind. *)
Definition example_unbound_statement : Prop :=
  ∃ (t : flambda_type) (tenv' : Typing_env.t) (x : variable),
    example_choices_meet only_not_lifting example_three_values
      example_unbound_left example_unbound_right
    = Some (Or_bottom.Ok (t, tenv'))
    ∧ x ∈ free_variables t
    ∧ Typing_env.mem None tenv' (Name_var x) = false.

(* Hence that meet does not have [meet_keeps_well_formed]. *)
Definition not_lifting_not_keeps_statement : Prop :=
  ~ meet_keeps_well_formed (example_choices_meet only_not_lifting).

(* With [repaired_choices], the environment answered binds every free
   variable of the type answered. *)
Definition example_unbound_repaired_statement : Prop :=
  ∃ (t : flambda_type) (tenv' : Typing_env.t),
    example_choices_meet repaired_choices example_three_values
      example_unbound_left example_unbound_right
    = Some (Or_bottom.Ok (t, tenv'))
    ∧ ∀ x : variable,
        x ∈ free_variables t ->
        Typing_env.mem None tenv' (Name_var x) = true.
