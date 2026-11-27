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


(* WITNESSES, NOT RESULTS ABOUT SIMPLIFY. The property [tags_read]
   on three instances, and one closed instance of the premises of
   each of the two definitions [tags_read_kept_by_join_not_proved]
   and [tags_read_kept_by_meet_not_proved] of
   FlambdaModelTagsReadSpec.v, which are STATED, NOT PROVED.

   THIS FILE NAMES THE MODEL, FlambdaModelTagsSpec.v, the file of
   the first instance (FlambdaModelTagsJoinInstanceSpec.v) and the
   file of the property (FlambdaModelTagsReadSpec.v). The proofs are
   in FlambdaModelTagsReadInstancesProofs.v, by computation. Each
   valuation is written here: no term is stepped, and no run is
   observed.

   This file is to be reviewed: the definitions of the second and of
   the third instance, and three statements.

   WHAT THE THREE STATE.
   - [tags_read_join_witness_statement]: THE PREMISES OF
     [tags_read_kept_by_join_not_proved] HOLD TOGETHER, each as it
     is written there and in that order, AND ITS CONCLUSION WITH
     THEM, on the join of the first instance
     (FlambdaModelTagsJoinInstanceSpec.v), at its first use, of the
     valuation in which the parameter [p] holds an immediate. That join
     LEARNS a [Get_tag] relation: the target has "6 is the tag of
     [p]" in the extension for blocks of the type of [p], and no
     use has it. The old property [tags_of_blocks] fails of that
     valuation at the target (the statement says that too), and
     [tags_read] holds at the use, at the source and at the target.
     So the premises of that definition are not empty, and it is
     true on the instance for which the property was made. It is one
     instance: it does not show the definition in general.
   - [tags_read_at_lost_instance_statement]: the join of the second
     instance (defined below), where a use has lost a relation of
     the source: the source has "[t] is the tag of [y]", and the
     first use has replaced the type of [t]. The valuation of that
     instance, in which [y] holds an immediate,
     has not [tags_read] at the source: the premise at the source
     leaves it out. A valuation in which [y] is a block, of which
     [t] is the tag, satisfies the use, the source and the target,
     and has [tags_read] at the three.
   - [tags_read_meet_witness_statement]: THE PREMISES OF
     [tags_read_kept_by_meet_not_proved] HOLD TOGETHER, each as it
     is written there and in that order, AND ITS CONCLUSION WITH THEM,
     on the meet of the third instance (defined below): that meet
     copies the type of [p], with its extension, into the extension
     of a case of the type of [q]. (A first candidate for the
     property, which asked the relations of an extension only at the
     top of the type of a name, fails after this meet.)

   The functions named are the model's: [model_join] and
   [model_add_equation] (FlambdaJoinMeet.v) are the model's
   counterparts of the compiler's n-way join and of its meet, here
   with the compiler's choices. A call of one of them is not a run
   of Simplify.

   Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinTypesExamplesSpec FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetExamplesSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelTagsJoinInstanceSpec FlambdaModelTagsReadSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The second instance: a use has lost a relation of the source             *)
(* ======================================================================== *)

(* The naked immediate [t]. *)
Definition lost_t : variable := 4%positive.

(* The source: [y], [z], [p], and [t], the tag of [y]. It is the
   environment that knows nothing if [t] cannot be defined. That [t]
   is defined with that type is BY CONSTRUCTION: no part of the
   statement says that the source has the type of [t]. (Its third
   part, that a valuation has not [tags_read] at the source, could
   not hold of the environment that knows nothing.) *)
Definition lost_source : Typing_env.t :=
  match
    example_with_variables example_source_env
      [(lost_t, Name_mode.normal, get_tag_for_block (Name_var example_y))]
  with
  | Some tenv => tenv
  | None => Typing_env.create
  end.

(* The first use: the type of [t] is replaced by "0 or 1", and [p] is
   1 or 2. *)
Definition lost_first_use : option Typing_env.t :=
  example_add_equation
    (Typing_env.replace_equation (Typing_env.increment_scope lost_source)
       (Name_var lost_t) (these_naked_immediates [0; 1]))
    (Name_var example_p) (these_tagged_immediates [1; 2]).

(* The second use: [p] is 3 or 4. *)
Definition lost_second_use : option Typing_env.t :=
  example_add_equation (Typing_env.increment_scope lost_source)
    (Name_var example_p) (these_tagged_immediates [3; 4]).

(* The two uses. The list is empty if a use cannot be made; the
   statement says that there is a first. *)
Definition lost_uses : list Typing_env.t :=
  match example_all [lost_first_use; lost_second_use] with
  | Some uses => uses
  | None => []
  end.

Definition lost_inputs : join_inputs unit :=
  {| source := lost_source;
     cut_after := Typing_env.current_scope lost_source;
     uses := map (fun use => (tt, use)) lost_uses |}.

(* The model's counterpart of the compiler's n-way join, with
   [compiler_choices]. *)
Definition lost_joined : option (Typing_env.t * Analysis.t unit) :=
  model_join Join_env.compiler_choices compiler_choices 5 example_fuel
    [example_y; example_z; example_p; lost_t] lost_inputs.

(* A valuation of the first use: [y] holds the immediate 7, [t] holds 0
   and [p] holds 1. It is also the valuation of the target. *)
Definition lost_valuation : env :=
  [(example_y, Value_const (Tagged_immediate 7));
   (example_z, Value_const (Tagged_immediate 0));
   (example_p, Value_const (Tagged_immediate 1));
   (lost_t, Value_const (Naked_immediate 0))].

(* The same with [y] a block of tag 0 and no field; [t], which
   holds 0, is its tag. *)
Definition lost_valuation_of_block : env :=
  [(example_y, Value_block 0 []);
   (example_z, Value_const (Tagged_immediate 0));
   (example_p, Value_const (Tagged_immediate 1));
   (lost_t, Value_const (Naked_immediate 0))].

(* ======================================================================== *)
(* The third instance: a meet copies a type into an extension               *)
(* ======================================================================== *)

Definition meet_q : variable := 4%positive.

(* A block of tag 0 with the first field, or of tag 1 with the
   second. *)
Definition meet_two_cases (field0 field1 : flambda_type) : flambda_type :=
  non_null_value
    (Variant None
       (Or_unknown.Known (bottom (Naked_number Kind_naked_immediate))) None
       (Or_unknown.Known
          (Row_like_for_blocks
             [(0, tags_instance_case field0); (1, tags_instance_case field1)]
             Or_bottom.Bottom Alloc_mode.Heap))
       No_extensions false).

(* The first environment: the target of the join of the first
   instance, and [q]. It is the environment that knows nothing if
   that cannot be made. That it is made is BY CONSTRUCTION. The
   statement does not say that the valuation satisfies THIS
   environment: it has strict satisfaction of the environment AFTER
   the meet, and [tags_read] of this one. *)
Definition meet_env_before : Typing_env.t :=
  match
    let* '(target, _) := tags_instance_joined in
    example_with_variables target
      [(meet_q, Name_mode.normal,
        meet_two_cases (alias_type_of Value (Var example_p))
          (alias_type_of Value (Var example_z)))]
  with
  | Some tenv => tenv
  | None => Typing_env.create
  end.

(* The type that is added for [q]. *)
Definition meet_added_type : flambda_type :=
  meet_two_cases
    (example_join_variant None (this_naked_immediate 0) None
       [(0, [this_tagged_immediate 1])])
    (unknown Value).

(* The second environment: the equation added by the model's meet. *)
Definition meet_env_after : option Typing_env.t :=
  example_add_equation meet_env_before (Name_var meet_q) meet_added_type.

(* The valuation: [p] holds the immediate 0; [q] holds a block of tag 0
   whose field is that immediate; 5, the result of [Is_int] on [p],
   is 1; 6 is 0. *)
Definition meet_valuation : env :=
  [(meet_q, Value_block 0 [Value_const (Tagged_immediate 0)]);
   (5%positive, Value_const (Naked_immediate 1));
   (6%positive, Value_const (Naked_immediate 0));
   (example_y, Value_const (Tagged_immediate 0));
   (example_z, Value_const (Tagged_immediate 0));
   (example_p, Value_const (Tagged_immediate 0))].

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* The premises of [tags_read_kept_by_join_not_proved], in its order,
   then that the old property fails at the target, then the
   conclusion. *)
Definition tags_read_join_witness_statement : Prop :=
  ∀ statics : static_env,
  ∃ (use target : Typing_env.t) (analysis : Analysis.t unit),
    typing_env_fits (source tags_instance_inputs)
    ∧ model_join Join_env.compiler_choices compiler_choices 5 example_fuel
        [example_y; example_z; example_p; example_a] tags_instance_inputs
      = Some (target, analysis)
    ∧ use_at tags_instance_inputs 0%nat use
    ∧ typing_env_satisfied_strictly statics tags_instance_valuation_of_use
        use
    ∧ typing_env_satisfied_strictly statics tags_instance_valuation_of_use
        (source tags_instance_inputs)
    ∧ tags_read statics tags_instance_valuation_of_use use
    ∧ tags_read statics tags_instance_valuation_of_use
        (source tags_instance_inputs)
    ∧ typing_env_satisfied_strictly statics
        tags_instance_valuation_of_target target
    ∧ agrees_on_known use tags_instance_valuation_of_use
        tags_instance_valuation_of_target
    ∧ agrees_on_known (source tags_instance_inputs)
        tags_instance_valuation_of_use tags_instance_valuation_of_target
    ∧ definitions_hold (Analysis.definitions_in_joined_envs analysis) 0%nat
        tags_instance_valuation_of_use tags_instance_valuation_of_target
    ∧ definitions_hold
        (Analysis.canonical_definitions_at_normal_mode analysis) 0%nat
        tags_instance_valuation_of_use tags_instance_valuation_of_target
    ∧ ~ tags_of_blocks tags_instance_valuation_of_target target
    ∧ tags_read statics tags_instance_valuation_of_target target.

Definition tags_read_at_lost_instance_statement : Prop :=
  ∀ statics : static_env,
  ∃ (use target : Typing_env.t) (analysis : Analysis.t unit),
    use_at lost_inputs 0%nat use
    ∧ lost_joined = Some (target, analysis)
    ∧ ~ tags_read statics lost_valuation (source lost_inputs)
    ∧ typing_env_satisfied_strictly statics lost_valuation_of_block use
    ∧ typing_env_satisfied_strictly statics lost_valuation_of_block
        (source lost_inputs)
    ∧ tags_read statics lost_valuation_of_block use
    ∧ tags_read statics lost_valuation_of_block (source lost_inputs)
    ∧ typing_env_satisfied_strictly statics lost_valuation_of_block target
    ∧ tags_read statics lost_valuation_of_block target.

(* The premises of [tags_read_kept_by_meet_not_proved], in its order,
   then the conclusion. *)
Definition tags_read_meet_witness_statement : Prop :=
  ∀ statics : static_env,
  ∃ after : Typing_env.t,
    typing_env_fits meet_env_before
    ∧ model_add_equation Join_env.compiler_choices compiler_choices 5
        example_fuel meet_env_before (Name_var meet_q) meet_added_type
      = Some after
    ∧ typing_env_satisfied_strictly statics meet_valuation after
    ∧ tags_read statics meet_valuation meet_env_before
    ∧ (∀ v : value,
         value_of_name meet_valuation (Name_var meet_q) = Some v ->
         type_tags_read statics meet_valuation v meet_added_type)
    ∧ tags_read statics meet_valuation after.
