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


(* The model's meet with its own join fails the value half of its contract.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaJoinMeetTagRangeProofs.v, which needs no
   review.

   The value half is [meet_expanded_head_sound] (FlambdaMeetSpec.v), which
   [model_join_admits_use_statement] (FlambdaJoinMeetSpec.v) assumes of
   the model's meet. It fails here ([model_meet_not_sound_statement]),
   with the repaired choices of the meet and of the join and with the
   compiler's, at the depth and the fuel of the examples.

   In the input, [p] holds a block whose tag is 300, and [t] holds 300.
   The meet answers an environment that no valuation that keeps the values
   of [p] and [t] strictly satisfies ([range_meet_statement]). The proof
   computes why: in that environment a new variable has the type
   "[Get_tag] of [p]", and [p] the type "a block, and the new variable
   holds its tag". The new variable would hold 300, but [Get_tag] relates
   a block only to a tag, from 0 to 255 (FlambdaTypeMeaningSpec.v;
   decision D23, discrepancy T4-6). A block of the model may have any
   integer as its tag; the compiler's blocks, and those that well-formed
   terms make, have tags in range. FlambdaJoinMeetCarriedSpec.v gives
   another counterexample, with tags in range.

   The meet is [model_meet_expanded_head] (FlambdaJoinMeet.v), which
   transcribes the compiler's n-way join and the meet that calls it; the
   compiler's choices are those of that path. The compiler's default join
   is not transcribed (FlambdaMeet.v, FlambdaJoinSpec.v). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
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

(* A block, of the cases given if they are known, whose tag [t]
   holds. *)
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

(* The second: a block of tag 0 or 1. Its field is a block, and [t]
   holds the tag of that block; in the case of tag 1, that block has
   tag 1. *)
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

(* The input satisfies the premises of [meet_expanded_head_sound] on the
   inputs of the meet, in the empty static environment. *)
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

(* On the input, the meet answers an environment that no valuation that
   keeps the values of [p] and [t] strictly satisfies. *)
Definition range_meet_fails (meet_head : meet_expanded_head) : Prop :=
  ∃ (r : meet_return_value Expanded_type.t) (menv' : Meet_env.t),
    meet_head (Meet_env.create range_env) range_left range_right
    = Some (Meet_result.Ok r menv')
    ∧ ∀ valuation' : env,
        extended_from range_env range_valuation valuation' ->
        ~ typing_env_satisfied_strictly empty_static_env valuation'
            (Meet_env.typing_env menv').

(* The model's meet with the repaired choices of the meet and of the
   join, and with the compiler's. *)
Definition range_repaired_meet : meet_expanded_head :=
  model_meet_expanded_head Join_env.repaired_choices repaired_choices 5
    example_fuel.

Definition range_compiler_meet : meet_expanded_head :=
  model_meet_expanded_head Join_env.compiler_choices compiler_choices 5
    example_fuel.

Definition range_meet_statement : Prop :=
  range_meet_fails range_repaired_meet ∧ range_meet_fails range_compiler_meet.

(* So neither meet has [meet_expanded_head_sound]. *)
Definition model_meet_not_sound_statement : Prop :=
  ~ meet_expanded_head_sound range_repaired_meet
  ∧ ~ meet_expanded_head_sound range_compiler_meet.
