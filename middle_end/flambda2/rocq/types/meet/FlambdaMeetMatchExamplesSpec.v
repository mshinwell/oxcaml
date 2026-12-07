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


(* Examples of meets: the steps of a match.

   This file is to be reviewed. Its statements say what the transcribed meet
   answers at the calls of the types library that Simplify makes for

     type t = A | B | C of int
     let f x = match x with A -> 10 | B -> 20 | C n -> n

   The inputs are made by hand from a reading of Simplify. [Is_int] of [x]
   ([simplify_relational_primitive], simplify_unary_primitive.ml) calls
   [Typing_env.add_is_int_relation], and a [Switch] on the result removes an arm
   whose meet answers bottom. [Untag_immediate] of [x] and the load of its field
   ([simplify_untag_immediate] and [simplify_immutable_block_load0] of
   simplify_unary_primitive.ml, which call [simplify_projection] of
   simplify_common.ml) meet the type of [x] with a shape that names the result,
   by [Meet.meet_shape], which is [Meet.meet] without the type answered, and are
   invalid if the answer is bottom.

   Each environment that a meet answers is what [meet_to_prove] answers with
   [forgetful_join] at fuel 6. A statement says that [meet_to_prove] and
   [compiler_meet] answer the same type and environment or both answer bottom,
   whatever the join, and what the environment says of the variables. The
   README.md of middle_end/flambda2/rocq/ explains the transcribed meet, the
   join that forgets and fuel. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetExamplesSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* What is observed                                                         *)
(* ======================================================================== *)

Local Abbreviation naked_immediate := (Naked_number Kind_naked_immediate).

(* The type that an environment has for a variable, and the canonical
   element of the variable. *)
Definition type_of_variable (tenv : Typing_env.t) (x : variable)
    (kind : flambda_kind) : option flambda_type :=
  Typing_env.find tenv (Name_var x) (Some kind).

Definition canonical_of_variable (tenv : Typing_env.t) (x : variable)
    : option (option simple) :=
  Typing_env.get_canonical_simple_exn tenv (Some Name_mode.in_types) None
    (Var x).

(* The environment that a function or a meet answers, or the empty one if it
   answers none. *)
Definition env_answered (result : option Typing_env.t) : Typing_env.t :=
  match result with
  | Some tenv => tenv
  | None => Typing_env.create
  end.

Definition env_of_meet
    (result : option (Or_bottom.t (flambda_type * Typing_env.t)))
    : Typing_env.t :=
  match result with
  | Some (Or_bottom.Ok (_, tenv)) => tenv
  | Some Or_bottom.Bottom | None => Typing_env.create
  end.

(* [meet_to_prove] and [compiler_meet] both answer the type [t] and the
   environment [tenv'], whatever the join. *)
Definition meets_answer (tenv : Typing_env.t) (t1 t2 t : flambda_type)
    (tenv' : Typing_env.t) : Prop :=
  ∀ join : join_scoped_envs,
    meet_to_prove join 6 tenv t1 t2 = Some (Or_bottom.Ok (t, tenv'))
    ∧ compiler_meet join 6 tenv t1 t2 = Some (Or_bottom.Ok (t, tenv')).

(* [meet_to_prove] and [compiler_meet] both answer bottom, whatever the
   join. *)
Definition meets_answer_bottom (tenv : Typing_env.t) (t1 t2 : flambda_type)
    : Prop :=
  ∀ join : join_scoped_envs,
    meet_to_prove join 6 tenv t1 t2 = Some Or_bottom.Bottom
    ∧ compiler_meet join 6 tenv t1 t2 = Some Or_bottom.Bottom.

(* ======================================================================== *)
(* The variables                                                            *)
(* ======================================================================== *)

(* The parameter [x], the result of [Is_int], the result of
   [Untag_immediate] and the result of the load. *)
Definition match_x : variable := 1%positive.
Definition match_is_int : variable := 2%positive.
Definition match_untagged : variable := 3%positive.
Definition match_n : variable := 4%positive.

(* The types of [x] as a variant answered below: they record [match_is_int]
   as the variable of the [Is_int] of [x], and give the immediates and the
   blocks. *)
Definition match_variant (immediates : Or_unknown.t flambda_type)
    (blocks : Or_unknown.t row_like_for_blocks) : flambda_type :=
  Type_value
    (Ok
       (No_alias
          (Head_of_kind_value
             (Ok
                (Variant (Some match_is_int) immediates None blocks
                   No_extensions false))
             Not_null))).

(* ======================================================================== *)
(* [Is_int]                                                                 *)
(* ======================================================================== *)

(* The environment where [x] and then the result of [Is_int] are defined.
   The environment after [Is_int] is what
   [Flambda2_types.add_is_int_relation] answers there. *)
Definition match_env_start : Typing_env.t :=
  let tenv :=
    Typing_env.add_variable_definition Typing_env.create match_x Value
      Name_mode.normal
  in
  Typing_env.add_variable_definition tenv match_is_int naked_immediate
    Name_mode.normal.

Definition match_env_is_int : Typing_env.t :=
  env_answered
    (Flambda2_types.add_is_int_relation forgetful_join repaired_choices 6
       match_env_start (Name_var match_is_int) (Var match_x)).

(* The relation is added whatever the join and the record of choices. The
   result is then 0 or 1 and in the [Is_int] relation to [x]
   ([is_int_for_scrutinee]), and [x] is a variant whose [Is_int] is it. *)
Definition match_is_int_statement : Prop :=
  (∀ (join : join_scoped_envs) (choices : meet_choices),
    Flambda2_types.add_is_int_relation join choices 6 match_env_start
      (Name_var match_is_int) (Var match_x)
    = Some match_env_is_int)
  ∧ type_of_variable match_env_is_int match_is_int naked_immediate
    = Some (is_int_for_scrutinee (Name_var match_x))
  ∧ type_of_variable match_env_is_int match_x Value
    = Some (match_variant Or_unknown.Unknown Or_unknown.Unknown).

(* ======================================================================== *)
(* The switch on the result of [Is_int]                                     *)
(* ======================================================================== *)

(* An arm of a [Switch] ([simplify_switch], simplify_switch_expr.ml) meets
   the alias type of the scrutinee with the type of the number of the arm,
   and is removed if the answer is bottom. *)
Definition match_is_int_type : flambda_type :=
  alias_type_of naked_immediate (Var match_is_int).

(* The arm for 1: [x] is an immediate. *)
Definition match_env_immediate : Typing_env.t :=
  env_of_meet
    (meet_to_prove forgetful_join 6 match_env_is_int match_is_int_type
       (this_naked_immediate 1)).

(* In the arm for 1, the result is the number 1 and [x] has no blocks. *)
Definition match_arm_immediate_statement : Prop :=
  meets_answer match_env_is_int match_is_int_type (this_naked_immediate 1)
    match_is_int_type match_env_immediate
  ∧ canonical_of_variable match_env_immediate match_is_int
    = Some (Some (Const (Naked_immediate 1)))
  ∧ type_of_variable match_env_immediate match_x Value
    = Some
        (match_variant Or_unknown.Unknown
           (Or_unknown.Known row_like_for_blocks_bottom)).

(* The arm for 0: [x] is a block. *)
Definition match_env_block : Typing_env.t :=
  env_of_meet
    (meet_to_prove forgetful_join 6 match_env_is_int match_is_int_type
       (this_naked_immediate 0)).

(* In the arm for 0, the result is the number 0 and [x] has no
   immediates. *)
Definition match_arm_block_statement : Prop :=
  meets_answer match_env_is_int match_is_int_type (this_naked_immediate 0)
    match_is_int_type match_env_block
  ∧ canonical_of_variable match_env_block match_is_int
    = Some (Some (Const (Naked_immediate 0)))
  ∧ type_of_variable match_env_block match_x Value
    = Some
        (match_variant (Or_unknown.Known (bottom naked_immediate))
           Or_unknown.Unknown).

(* An arm for 2 is removed: both meets answer bottom. *)
Definition match_no_other_arm_statement : Prop :=
  meets_answer_bottom match_env_is_int match_is_int_type
    (this_naked_immediate 2).

(* ======================================================================== *)
(* The immediates                                                           *)
(* ======================================================================== *)

(* [Untag_immediate] of [x] in the arm of the immediates: the result is
   defined, and the type of [x] is met with the tagged immediates whose
   number is the result. *)
Definition match_env_untag_start : Typing_env.t :=
  Typing_env.add_variable_definition match_env_immediate match_untagged
    naked_immediate Name_mode.normal.

Definition match_x_type : flambda_type := alias_type_of Value (Var match_x).

Definition match_env_untag : Typing_env.t :=
  env_of_meet
    (meet_to_prove forgetful_join 6 match_env_untag_start match_x_type
       (tagged_immediate_alias_to match_untagged)).

(* After [Untag_immediate], the immediates of [x] are the result. *)
Definition match_untag_statement : Prop :=
  meets_answer match_env_untag_start match_x_type
    (tagged_immediate_alias_to match_untagged) match_x_type match_env_untag
  ∧ type_of_variable match_env_untag match_x Value
    = Some
        (match_variant
           (Or_unknown.Known
              (alias_type_of naked_immediate (Var match_untagged)))
           (Or_unknown.Known row_like_for_blocks_bottom))
  ∧ type_of_variable match_env_untag match_untagged naked_immediate
    = Some (unknown naked_immediate).

(* The arm for 0 of the switch on the result, which is the constructor
   [A]. *)
Definition match_untagged_type : flambda_type :=
  alias_type_of naked_immediate (Var match_untagged).

Definition match_env_constructor : Typing_env.t :=
  env_of_meet
    (meet_to_prove forgetful_join 6 match_env_untag match_untagged_type
       (this_naked_immediate 0)).

(* In that arm, the result is the number 0, and the type of [x] does not
   change: it names the result. *)
Definition match_arm_constructor_statement : Prop :=
  meets_answer match_env_untag match_untagged_type (this_naked_immediate 0)
    match_untagged_type match_env_constructor
  ∧ canonical_of_variable match_env_constructor match_untagged
    = Some (Some (Const (Naked_immediate 0)))
  ∧ type_of_variable match_env_constructor match_x Value
    = type_of_variable match_env_untag match_x Value.

(* In that arm, which is for [A], a second match on [x] removes its arm for
   [B]: the meet with 1 answers bottom. *)
Definition match_inner_arm_statement : Prop :=
  meets_answer_bottom match_env_constructor match_untagged_type
    (this_naked_immediate 1).

(* ======================================================================== *)
(* The block                                                                *)
(* ======================================================================== *)

(* The load of the field of [x] in the arm of the blocks, which comes to the
   meet where [meet_block_field_simple] has neither found the field nor shown
   it invalid: the type of [x] is met with blocks of tag 0 whose field 0 is
   the result. *)
Definition match_env_load_start : Typing_env.t :=
  Typing_env.add_variable_definition match_env_block match_n Value
    Name_mode.normal.

Definition match_load_shape : flambda_type :=
  match
    immutable_block_with_size_at_least (Or_unknown.Known 0) 1
      (Scannable Value_only) match_n
  with
  | Some shape => shape
  | None => bottom Value
  end.

(* The blocks of tag 0 that have at least one field, whose field 0 is the
   result of the load. *)
Definition match_blocks_loaded : row_like_for_blocks :=
  Row_like_for_blocks
    [(0,
      Or_unknown.Known
        {| case_maps_to := [alias_type_of Value (Var match_n)];
           case_index :=
             {| index_domain := Row_like_index_domain.At_least 1%nat;
                index_shape := Scannable Value_only |};
           case_env_extension := empty_env_extension |})]
    Or_bottom.Bottom Alloc_mode.Heap_or_local.

Definition match_env_load : Typing_env.t :=
  env_of_meet
    (meet_to_prove forgetful_join 6 match_env_load_start match_x_type
       match_load_shape).

(* After the load, [x] is a block of tag 0 whose field 0 is the result, and
   [x] has no immediates. *)
Definition match_load_statement : Prop :=
  meets_answer match_env_load_start match_x_type match_load_shape
    match_x_type match_env_load
  ∧ type_of_variable match_env_load match_x Value
    = Some
        (match_variant (Or_unknown.Known (bottom naked_immediate))
           (Or_unknown.Known match_blocks_loaded))
  ∧ type_of_variable match_env_load match_n Value = Some (unknown Value).

(* The same load in the arm of the immediates is invalid: both meets answer
   bottom. *)
Definition match_load_of_immediate_statement : Prop :=
  meets_answer_bottom
    (Typing_env.add_variable_definition match_env_immediate match_n Value
       Name_mode.normal)
    match_x_type match_load_shape.
