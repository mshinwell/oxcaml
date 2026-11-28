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


(* The model's own meet, with the model's own join inside it, is not
   right on values where a block has a tag that is out of range.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaJoinMeetTagRangeProofs.v, which needs no
   review.

   What it is for. FlambdaJoinMeetSpec.v says what the join that
   Simplify calls does on values ([model_join_admits_use_statement])
   under a premise: that the meet of expanded types of the model has
   the half of the meet's contract that is about values
   ([meet_expanded_head_sound], FlambdaMeetSpec.v). It says that the
   premise is not shown and may not hold. Here it is shown not to
   hold, for the repaired choices of the meet and of the join and for
   the compiler's ([model_meet_not_sound_statement]), at the depth
   and the fuel of the examples.

   The input ([range_inputs_statement] says that it is one that the
   contract speaks of). The environment has two variables: [p], of
   kind value, and [t], a naked immediate. Two types are met, each a
   block of tag 0 or 1 with one field. In the first the field is [p]
   in both cases. In the second the field is, in the case of tag 0,
   "a block, and [t] holds its tag", and in the case of tag 1 "a
   block of tag 1, and [t] holds its tag". In the valuation [p] holds
   a block whose tag is 300 and [t] holds 300; the value is a block
   of tag 0 whose field is that block.

   What the meet answers ([range_meet_statement]): an environment
   that no valuation that keeps the values of [p] and [t] satisfies.
   Why, which the statement does not say and the proof computes: in
   the environment answered a variable that is new has the type
   "[Get_tag] of [p]", and [p] has the type "a block, and the new
   variable holds its tag". The new variable would hold 300, and the
   relation [Get_tag] holds of a block and a number only if the
   number is a tag, from 0 to 255 (FlambdaTypeMeaningSpec.v; decision
   D23, discrepancy T4-6), where a block of the model may have any
   number for its tag.

   What this does not say. Nothing against the compiler: its blocks
   have tags in range, and so have the blocks of a run of a
   well-formed term (decision D23). The contract of a meet is about
   every valuation that satisfies its premises on the inputs, and it
   is that contract which the model's meet has not. This example
   rules out the contract with no restriction. A condition on the
   tags of the blocks that the valuation gives is one way to shut the
   example out. This file does not establish a condition that is
   enough, nor the weakest one; FlambdaJoinMeetCarriedSpec.v shows
   that this one is not enough. For the valuations of a small set
   whose blocks have tags in range a test found no failure on this
   input, and a test is not a proof.

   The path. The model transcribes the compiler's n-way join and the
   meet that calls it, and the choices called the compiler's are
   those of that path. It does not transcribe the join that the
   compiler runs by default (FlambdaMeet.v, FlambdaJoinSpec.v).
   Nothing here is about the default path, nor about whether a term
   brings the compiler to this input. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaJoinEnv FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaJoinMeet
  FlambdaJoinMeetExamplesSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The input                                                                *)
(* ======================================================================== *)

Definition range_p : variable := 1%positive.
Definition range_t : variable := 2%positive.

(* Two variables: [p] of kind value and [t], a naked immediate. *)
Definition range_env : Typing_env.t :=
  Typing_env.add_variable_definition
    (Typing_env.add_variable_definition Typing_env.create range_p Value
       Name_mode.normal)
    range_t (Naked_number Kind_naked_immediate) Name_mode.normal.

(* A case of a row of blocks: one field of the type given, and no
   extension. *)
Definition range_case (field : flambda_type)
    : Or_unknown.t row_like_block_case :=
  Or_unknown.Known
    (Row_like_case [field]
       (Row_like_index (Row_like_index_domain.Known 1%nat)
          (Scannable Value_only))
       empty_env_extension).

Definition range_no_immediates : Or_unknown.t flambda_type :=
  Or_unknown.Known (bottom (Naked_number Kind_naked_immediate)).

(* A block of one of the cases given: no immediate, and no variable
   for [Is_int] or for the tag. *)
Definition range_blocks (cases : list (Z * Or_unknown.t row_like_block_case))
    : head_of_kind_value :=
  Head_of_kind_value
    (Ok
       (Variant None range_no_immediates None
          (Or_unknown.Known
             (Row_like_for_blocks cases Or_bottom.Bottom Alloc_mode.Heap))
          No_extensions false))
    Not_null.

(* A block, of the cases given if they are given, and [t] holds its
   tag. *)
Definition range_tagged (blocks : Or_unknown.t row_like_for_blocks)
    : flambda_type :=
  non_null_value
    (Variant None range_no_immediates (Some range_t) blocks No_extensions
       false).

(* The first type met: a block of tag 0 or 1 whose field is [p]. *)
Definition range_left : Expanded_type.t :=
  Expanded_type.create_value
    (range_blocks
       [(0, range_case (alias_type_of Value (Var range_p)));
        (1, range_case (alias_type_of Value (Var range_p)))]).

(* The second: a block of tag 0 whose field is a block of which [t]
   holds the tag, or a block of tag 1 whose field is a block of tag 1
   of which [t] holds the tag. *)
Definition range_right : Expanded_type.t :=
  Expanded_type.create_value
    (range_blocks
       [(0, range_case (range_tagged Or_unknown.Unknown));
        (1,
         range_case
           (range_tagged
              (Or_unknown.Known
                 (Row_like_for_blocks [(1, range_case (unknown Value))]
                    Or_bottom.Bottom Alloc_mode.Heap))))]).

(* [p] holds a block whose tag is 300, and [t] holds 300. *)
Definition range_block : value :=
  Value_block 300 [Value_const (Tagged_immediate 1)].

Definition range_valuation : env :=
  [(range_p, range_block); (range_t, Value_const (Naked_immediate 300))].

(* The value: a block of tag 0 whose field is the value of [p]. *)
Definition range_value : value := Value_block 0 [range_block].

(* The premises of [meet_expanded_head_sound] hold of the input. *)
Definition range_inputs_statement : Prop :=
  meet_inputs_well_formed range_env (Expanded_type.to_type range_left)
    (Expanded_type.to_type range_right)
  ∧ statics_valid empty_static_env
  ∧ typing_env_satisfied_strictly empty_static_env range_valuation range_env
  ∧ type_satisfied empty_static_env range_valuation range_value
      (Expanded_type.to_type range_left)
  ∧ type_satisfied empty_static_env range_valuation range_value
      (Expanded_type.to_type range_right).

(* ======================================================================== *)
(* What the meet answers                                                    *)
(* ======================================================================== *)

(* A meet of expanded types answers, on the input, an environment that
   no valuation that keeps the values of [p] and [t] satisfies. *)
Definition range_meet_fails (meet_head : meet_expanded_head) : Prop :=
  ∃ (r : meet_return_value Expanded_type.t) (menv' : Meet_env.t),
    meet_head (Meet_env.create range_env) range_left range_right
    = Some (Meet_result.Ok r menv')
    ∧ ∀ valuation' : env,
        extended_from range_env range_valuation valuation' ->
        ~ typing_env_satisfied_strictly empty_static_env valuation'
            (Meet_env.typing_env menv').

(* The meet of the model, with the repaired choices of the meet and of
   the join, and with the compiler's. *)
Definition range_repaired_meet : meet_expanded_head :=
  model_meet_expanded_head Join_env.repaired_choices repaired_choices 5
    example_fuel.

Definition range_compiler_meet : meet_expanded_head :=
  model_meet_expanded_head Join_env.compiler_choices compiler_choices 5
    example_fuel.

Definition range_meet_statement : Prop :=
  range_meet_fails range_repaired_meet ∧ range_meet_fails range_compiler_meet.

(* So neither has the half of the meet's contract that is about
   values. *)
Definition model_meet_not_sound_statement : Prop :=
  ~ meet_expanded_head_sound range_repaired_meet
  ∧ ~ meet_expanded_head_sound range_compiler_meet.
