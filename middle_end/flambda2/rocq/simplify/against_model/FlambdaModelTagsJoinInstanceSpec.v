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



(* This file states two theorems about one join that the model's functions
   compute, proved by computation in FlambdaModelTagsJoinInstanceProofs.v. They
   show that the property [tags_of_blocks] (FlambdaModelTagsSpec.v) does
   not pass this join. They are not about Simplify, and they assume
   nothing. README.md explains the term model.

   A valuation has [tags_of_blocks] at an environment if no name under a
   [Get_tag] relation, at any depth of a type of the environment, holds an
   immediate. The claims about the compiler's meet are stated of such
   valuations. A theorem about the handler of a continuation needs the
   valuation of the target of a join to have the property wherever the
   valuation of a use has it.

   The join is [model_join] (FlambdaJoinMeet.v), the model's counterpart
   of the compiler's n-way join of environments, with [compiler_choices].
   It takes a source environment, which knows [y], [z] and the parameter
   [p] (FlambdaJoinMeetExamplesSpec.v), and the environments of three
   uses, and answers a target environment and an analysis. [p] is one of
   the immediates 0 and 1 at the first use, a block of tag 0 at the second
   and a block of tag 1 at the third. In the target, [p] is under a
   [Get_tag] relation in its own type ([tags_instance_target_statement]).
   At the first use, a valuation in which [p] holds 0 has [tags_of_blocks],
   but no valuation of the target that agrees with it on what the use knows
   has the property ([tags_do_not_pass_join_statement]). *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinEnvSpec
  FlambdaJoinTypesExamplesSpec FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetExamplesSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The inputs                                                               *)
(* ======================================================================== *)

(* [p] is one of the immediates 0 and 1 at the first use, a block of tag 0
   at the second and a block of tag 1 at the third. The list is empty if a
   use cannot be made. *)
Definition tags_instance_uses : list Typing_env.t :=
  match
    example_all
      [example_use [] (these_tagged_immediates [0; 1]);
       example_use [] (example_join_block 0 [this_tagged_immediate 1]);
       example_use [] (example_join_block 1 [this_tagged_immediate 2])]
  with
  | Some uses => uses
  | None => []
  end.

Definition tags_instance_inputs : join_inputs unit :=
  {| source := example_source_env;
     cut_after := Typing_env.current_scope example_source_env;
     uses := map (fun use => (tt, use)) tags_instance_uses |}.

(* The join, by [model_join] with [compiler_choices]. *)
Definition tags_instance_joined : option (Typing_env.t * Analysis.t unit) :=
  model_join Join_env.compiler_choices compiler_choices 5 example_fuel
    [example_y; example_z; example_p; example_a] tags_instance_inputs.

(* A case of a row of blocks: one field of the given type. *)
Definition tags_instance_case (field : flambda_type)
    : Or_unknown.t row_like_block_case :=
  Or_unknown.Known
    (Row_like_case [field]
       (Row_like_index (Row_like_index_domain.Known 1%nat)
          (Scannable Value_only))
       empty_env_extension).

(* In the target, the type of [p] allows the immediates 0 and 1 and blocks of
   tag 0 and 1, with 5 as the result of [Is_int] on [p]. The relation that 6
   is the tag of [p] stands only in the extension for blocks
   ([recover_inverse_relations], FlambdaJoinEnv.v). *)
Definition tags_instance_type_of_p : flambda_type :=
  non_null_value
    (Variant (Some 5%positive)
       (Or_unknown.Known (these_naked_immediates [0; 1]))
       (Some 6%positive)
       (Or_unknown.Known
          (Row_like_for_blocks
             [(0, tags_instance_case (this_tagged_immediate 1));
              (1, tags_instance_case (this_tagged_immediate 2))]
             Or_bottom.Bottom Alloc_mode.Heap))
       (Ext empty_env_extension
          (Env_extension
             [(Name_var 6%positive, get_tag_for_block (Name_var example_p))]))
       false).

(* ======================================================================== *)
(* The two valuations                                                       *)
(* ======================================================================== *)

(* In the valuation of the first use, [p] holds the immediate 0. The
   valuations are written here; no term is run. *)
Definition tags_instance_valuation_of_use : env :=
  [(example_y, Value_const (Tagged_immediate 0));
   (example_z, Value_const (Tagged_immediate 0));
   (example_p, Value_const (Tagged_immediate 0))].

(* The valuation of the target gives 1 to the variable 5, the result
   of [Is_int] on [p], and 0 to the variable 6, which has no definition at
   the first use. *)
Definition tags_instance_valuation_of_target : env :=
  (5%positive, Value_const (Naked_immediate 1))
  :: (6%positive, Value_const (Naked_immediate 0))
  :: tags_instance_valuation_of_use.

(* The valuation gives a value in range to every variable that the
   environment knows. *)
Definition tags_instance_valued (tenv : Typing_env.t) (valuation : env)
    : Prop :=
  ∀ x : variable,
    knows tenv x ->
    ∃ v : value, lookup x valuation = Some v ∧ value_in_range v = true.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* What the join answers: there are three uses, the target is not bottom,
   [p] has the type [tags_instance_type_of_p] in the target, and [p] is in
   [tag_names] of that type. *)
Definition tags_instance_target_statement : Prop :=
  ∃ (target : Typing_env.t) (analysis : Analysis.t unit)
    (mode : Binding_time.With_name_mode.t),
    length tags_instance_uses = 3%nat
    ∧ tags_instance_joined = Some (target, analysis)
    ∧ Typing_env.is_bottom target = false
    ∧ Keyed.lookup name_eqb (Name_var example_p)
        (Typing_env.names_to_types target)
      = Some (tags_instance_type_of_p, mode)
    ∧ Name_var example_p ∈ tag_names tags_instance_type_of_p.

(* The valuation of the first use has [tags_of_blocks] at the use. The two
   valuations meet [join_admits_use] (FlambdaJoinSpec.v), and each gives a
   value in range to every variable that its environment knows. No valuation
   that agrees with the first on what the use knows has [tags_of_blocks] at
   the target. *)
Definition tags_do_not_pass_join_statement : Prop :=
  ∀ statics : static_env,
  ∃ (use target : Typing_env.t) (analysis : Analysis.t unit),
    use_at tags_instance_inputs 0%nat use
    ∧ tags_instance_joined = Some (target, analysis)
    ∧ typing_env_satisfied_strictly statics tags_instance_valuation_of_use
        use
    ∧ typing_env_satisfied_strictly statics tags_instance_valuation_of_use
        (source tags_instance_inputs)
    ∧ tags_of_blocks tags_instance_valuation_of_use use
    ∧ tags_instance_valued use tags_instance_valuation_of_use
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
    ∧ tags_instance_valued target tags_instance_valuation_of_target
    ∧ (∀ valuation'' : env,
         agrees_on_known use tags_instance_valuation_of_use valuation'' ->
         ~ tags_of_blocks valuation'' target).
