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



(* A WITNESS, NOT A RESULT ABOUT SIMPLIFY. An instance, computed by
   the model's functions: the property of the tags does not pass a
   join of the model.

   THIS FILE NAMES THE MODEL, and one file beside it:
   FlambdaModelTagsSpec.v, for [tag_names] and [tags_of_blocks]. That
   file is not mine and is not changed.

   This file is to be reviewed: how the inputs are made, the two
   valuations and the two statements. The proofs are by computation,
   in FlambdaModelTagsJoinInstanceProofs.v, which needs no review.

   What it is for. A valuation has [tags_of_blocks] at an environment
   if no name under a [Get_tag] relation, at any depth of a type of
   the environment, holds an immediate. The claims about the
   compiler's meet are made of such valuations. For a theorem about
   the handler of a continuation, the valuation of the target of the
   join must have the property where the valuation of the use has it.
   Here is a join, computed by the model's functions, and a
   valuation of one of its uses, at which this fails. The valuation
   is written here: no term is stepped, and no run is observed.

   The join. The source knows [y], [z] and the parameter [p]
   (FlambdaJoinMeetExamplesSpec.v). There are three uses: [p] is one
   of the immediates 0 and 1 at the first, a block of tag 0 at the
   second and a block of tag 1 at the third. This is a parameter that
   holds a value of a type with two constant constructors and two
   constructors with an argument. The join is [model_join]
   (FlambdaJoinMeet.v), the model's counterpart of the compiler's
   n-way join of environments, with [compiler_choices]. A call of it
   is not a run of Simplify.

   What the join answers ([tags_instance_target_statement]). The type
   of [p] in the target is a variant that may be an immediate, with
   the variable 5 for the result of [Is_int] and the variable 6 for
   the result of [Get_tag]. The relation "6 is the tag of [p]" is in
   the extension for blocks of that type: [recover_inverse_relations]
   (FlambdaJoinEnv.v) puts it there, and not at the top of the type
   of 6, because the variant may be an immediate. So [p] is in
   [tag_names] of its own type.

   The valuation of the first use
   ([tags_do_not_pass_join_statement]). In it [p] holds the
   immediate 0. It satisfies the use and the
   source, has [tags_of_blocks] at the use (the use has no [Get_tag]
   relation), and gives a value in range to every variable that the
   use knows. The valuation of the target gives 1 to the variable 5,
   as its definition says, and 0 to the variable 6, which has no
   definition at this use. It satisfies the target, agrees with the
   valuation of the use on what the use and the source know, has the
   definitions of the two maps of the analysis hold, and gives a
   value in range to every variable that the target knows: all that
   the contract of a join says of the valuation of the target
   ([join_admits_use], FlambdaJoinSpec.v), and the range. It has not
   [tags_of_blocks] at the target. No other choice helps: no
   valuation that agrees with the valuation of the use on what the
   use knows has [tags_of_blocks] at the target.

   What this does not show.
   - Nothing about the compiler: the join is the model's. The model's
     join was compared with the compiler's on inputs of this shape
     (FlambdaJoinMeetExamplesSpec.v says which), not on this one.
   - Nothing about a join other than this one.
   - That a claim about a meet is false of this valuation: only that
     the premise [tags_of_blocks] is.

   Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinEnvSpec
  FlambdaJoinTypesExamplesSpec FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetExamplesSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The inputs                                                               *)
(* ======================================================================== *)

(* The three uses: [p] is one of the immediates 0 and 1 at the first,
   a block of tag 0 at the second, a block of tag 1 at the third. The
   list is empty if a use cannot be made; the first statement says
   that there are three. *)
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

(* The model's counterpart of the compiler's n-way join, with
   [compiler_choices]. *)
Definition tags_instance_joined : option (Typing_env.t * Analysis.t unit) :=
  model_join Join_env.compiler_choices compiler_choices 5 example_fuel
    [example_y; example_z; example_p; example_a] tags_instance_inputs.

(* A case of a row of blocks: one field of the type given. *)
Definition tags_instance_case (field : flambda_type)
    : Or_unknown.t row_like_block_case :=
  Or_unknown.Known
    (Row_like_case [field]
       (Row_like_index (Row_like_index_domain.Known 1%nat)
          (Scannable Value_only))
       empty_env_extension).

(* The type that the target has for [p]: one of the immediates 0 and
   1, or a block of tag 0 or of tag 1; 5 holds the result of [Is_int]
   and 6 the result of [Get_tag]; and, in the extension for blocks, 6
   is the tag of [p]. *)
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

(* The valuation of the first use: [p] holds the immediate 0. *)
Definition tags_instance_valuation_of_use : env :=
  [(example_y, Value_const (Tagged_immediate 0));
   (example_z, Value_const (Tagged_immediate 0));
   (example_p, Value_const (Tagged_immediate 0))].

(* The valuation of the target: 5, the result of [Is_int] on [p], is
   1; 6 has no definition at the first use, and is given 0. *)
Definition tags_instance_valuation_of_target : env :=
  (5%positive, Value_const (Naked_immediate 1))
  :: (6%positive, Value_const (Naked_immediate 0))
  :: tags_instance_valuation_of_use.

(* A valuation gives a value in range to every variable that an
   environment knows. *)
Definition tags_instance_valued (tenv : Typing_env.t) (valuation : env)
    : Prop :=
  ∀ x : variable,
    knows tenv x ->
    ∃ v : value, lookup x valuation = Some v ∧ value_in_range v = true.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* What the join answers: there are three uses; the target is not
   bottom; the type of [p] in the target is the variant above; and
   [p] is under a [Get_tag] relation in it. *)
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

(* Of the valuation of the first use: it has
   [tags_of_blocks] at the use; the valuation of the target has all
   that the contract of a join says, and the range; and no valuation
   that agrees with the valuation of the use on what the use knows
   has [tags_of_blocks] at the target. *)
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
