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


(* Witnesses of the property [tags_read] (FlambdaModelTagsReadSpec.v) on
   two joins and one meet that the model's functions compute; they are not
   results about Simplify. Unlike [tags_of_blocks], [tags_read] requires a
   [Get_tag] relation only where the value is in the part of the type that
   has the relation. FlambdaModelTagsReadInstancesProofs.v has the proofs.

   FlambdaModelTagsReadSpec.v states, without proof, that the model's join
   and meet keep [tags_read] ([tags_read_kept_by_join_not_proved] and
   [tags_read_kept_by_meet_not_proved]). The three statements are:
   - [tags_read_join_witness_statement]: on the join of
     FlambdaModelTagsJoinInstanceSpec.v, at its first use, where [p] holds
     an immediate, the premises of [tags_read_kept_by_join_not_proved] hold
     together with its conclusion, and [tags_of_blocks] fails at the target.
   - [tags_read_at_lost_instance_statement]: on a join whose first use has
     lost the relation "[t] is the tag of [y]" of the source, a valuation in
     which [y] holds an immediate does not have [tags_read] at the source;
     one in which [y] is a block and [t] holds its tag satisfies the first
     use, the source and the target, and has [tags_read] at the three.
   - [tags_read_meet_witness_statement]: on a meet that copies the type of
     [p], with its extension, into the extension of a case of the type of
     [q], the premises of [tags_read_kept_by_meet_not_proved] hold together
     with its conclusion.
   [model_join] and [model_add_equation] (FlambdaJoinMeet.v) are the model's
   counterparts of the compiler's n-way join and meet, with the compiler's
   choices. The statements use explicit valuations and assume nothing. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinTypesExamplesSpec FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetExamplesSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelTagsJoinInstanceSpec FlambdaModelTagsReadSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The second instance: a use has lost a relation of the source             *)
(* ======================================================================== *)

(* The variable [t], a naked immediate. *)
Definition lost_t : variable := 4%positive.

(* The source adds [t], the tag of [y], to the bindings for [y], [z] and
   [p]. If the addition fails, it is the empty environment. *)
Definition lost_source : Typing_env.t :=
  match
    example_with_variables example_source_env
      [(lost_t, Name_mode.normal, get_tag_for_block (Name_var example_y))]
  with
  | Some tenv => tenv
  | None => Typing_env.create
  end.

(* The first use: the type of [t] becomes "0 or 1", and [p] is 1 or 2. *)
Definition lost_first_use : option Typing_env.t :=
  example_add_equation
    (Typing_env.replace_equation (Typing_env.increment_scope lost_source)
       (Name_var lost_t) (these_naked_immediates [0; 1]))
    (Name_var example_p) (these_tagged_immediates [1; 2]).

(* The second use: [p] is 3 or 4. *)
Definition lost_second_use : option Typing_env.t :=
  example_add_equation (Typing_env.increment_scope lost_source)
    (Name_var example_p) (these_tagged_immediates [3; 4]).

(* The two uses, or the empty list if a use cannot be made. The statement
   says that there is a first use. *)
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

(* A valuation of the first use, and also of the target: [y] holds the
   immediate 7, [t] holds 0 and [p] holds 1. *)
Definition lost_valuation : env :=
  [(example_y, Value_const (Tagged_immediate 7));
   (example_z, Value_const (Tagged_immediate 0));
   (example_p, Value_const (Tagged_immediate 1));
   (lost_t, Value_const (Naked_immediate 0))].

(* The same, except that [y] is a block of tag 0 with no field; [t], which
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

(* A block of tag 0 whose field has the type [field0], or of tag 1 whose
   field has the type [field1]. *)
Definition meet_two_cases (field0 field1 : flambda_type) : flambda_type :=
  non_null_value
    (Variant None
       (Or_unknown.Known (bottom (Naked_number Kind_naked_immediate))) None
       (Or_unknown.Known
          (Row_like_for_blocks
             [(0, tags_instance_case field0); (1, tags_instance_case field1)]
             Or_bottom.Bottom Alloc_mode.Heap))
       No_extensions false).

(* The target of the join of the first instance with [q] added, or the
   empty environment if either operation fails. The witness establishes
   [tags_read] here and strict satisfaction after the meet. *)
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

(* The environment after the meet: the equation for [q] added by the
   model's meet. *)
Definition meet_env_after : option Typing_env.t :=
  example_add_equation meet_env_before (Name_var meet_q) meet_added_type.

(* The valuation: [p] holds the immediate 0 and [q] a block of tag 0 whose
   field is that immediate. The variable 5, the result of [Is_int] on [p],
   holds 1, and the variable 6 holds 0. *)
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

(* The premises of [tags_read_kept_by_join_not_proved], in its order, then
   that [tags_of_blocks] fails at the target, then the conclusion. *)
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
