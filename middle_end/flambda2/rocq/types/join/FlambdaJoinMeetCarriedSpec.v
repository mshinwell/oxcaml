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

(* Even on runs with tags in range, the model's meet is not sound on values.

   This file is to be reviewed: the definitions of the instances
   ([Carried]) and the statements. The proofs are in
   FlambdaJoinMeetCarriedProofs.v, which needs no review.

   The meets are [model_meet_expanded_head] (FlambdaJoinMeet.v), which calls
   the model's join, at the depth and fuel of the examples, with the repaired
   choices and with the compiler's. The model transcribes the compiler's n-way
   join and the meet that calls it, not the join run by default.

   FlambdaJoinMeetTagRangeSpec.v shows, with a block whose tag is out of
   range, that these meets do not have [meet_expanded_head_sound]
   (FlambdaMeetSpec.v), the half of the meet's contract about values.
   This file shows it on two inputs, where the value met is a block of tag
   0 whose field is a block of tag 1:
   - [carried_inputs_statement]: both inputs satisfy the input premises of
     [meet_expanded_head_sound];
   - [carried_run_statement]: in their runs every variable that the
     environment knows has a value, and every block that a [Simple]
     evaluates to has a tag in range;
   - [carried_meet_statement]: on each input, both meets answer a type that
     the value does not have under any valuation that extends the input's;
   - [model_meet_not_sound_in_range_statement]: so neither meet has
     [meet_expanded_head_sound].

   The cause appears to be the one of [Brought_in] (FlambdaJoinRepairSpec.v):
   the join brings a variable and its equation from one joined environment
   into its result, and on a run through another no value has that type. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaJoinEnv FlambdaJoinSpec FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaJoinMeet FlambdaJoinMeetExamplesSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The inputs                                                               *)
(* ======================================================================== *)

Module Carried.

  Definition y : variable := 1%positive.
  Definition a : variable := 2%positive.
  Definition b : variable := 3%positive.
  Definition t : variable := 4%positive.
  Definition z : variable := 5%positive.

  (* The environment binds five variables and has no equation on them:
     [y], [a], [b] and [z] of kind value, and [t] a naked immediate. Each
     may occur in terms. *)
  Definition tenv : Typing_env.t :=
    let tenv :=
      Typing_env.add_variable_definition Typing_env.create y Value
        Name_mode.normal
    in
    let tenv :=
      Typing_env.add_variable_definition tenv a Value Name_mode.normal
    in
    let tenv :=
      Typing_env.add_variable_definition tenv b Value Name_mode.normal
    in
    let tenv :=
      Typing_env.add_variable_definition tenv t
        (Naked_number Kind_naked_immediate) Name_mode.normal
    in
    Typing_env.add_variable_definition tenv z Value Name_mode.normal.

  (* A case of a row of blocks: one field of the type given, and the
     extension given. *)
  Definition case (field : flambda_type) (extension : env_extension)
      : Or_unknown.t row_like_block_case :=
    Or_unknown.Known
      (Row_like_case [field]
         (Row_like_index (Row_like_index_domain.Known 1%nat)
            (Scannable Value_only))
         extension).

  Definition plain (field : flambda_type)
      : Or_unknown.t row_like_block_case :=
    case field empty_env_extension.

  Definition no_immediates : Or_unknown.t flambda_type :=
    Or_unknown.Known (bottom (Naked_number Kind_naked_immediate)).

  (* A block of one of the cases given: no immediate, and no variable
     for [Is_int] or for the tag. *)
  Definition head (cases : list (Z * Or_unknown.t row_like_block_case))
      : head_of_kind_value :=
    Head_of_kind_value
      (Ok
         (Variant None no_immediates None
            (Or_unknown.Known
               (Row_like_for_blocks cases Or_bottom.Bottom Alloc_mode.Heap))
            No_extensions false))
      Not_null.

  Definition blocks (cases : list (Z * Or_unknown.t row_like_block_case))
      : flambda_type :=
    Type_value (Ok (No_alias (head cases))).

  (* A block of tag 0 or 1 whose field has the type given. *)
  Definition two (field : flambda_type) : flambda_type :=
    blocks [(0, plain field); (1, plain field)].

  (* The immediate 0 or 1, or any block; and [t] holds whether the
     value is an immediate. *)
  Definition flagged : flambda_type :=
    non_null_value
      (Variant (Some t) (Or_unknown.Known (these_naked_immediates [0; 1]))
         None Or_unknown.Unknown No_extensions false).

  (* A block of tag 0 or 1 with one field, of kind value and of
     unknown type; and [t] holds its tag. *)
  Definition tagged : flambda_type :=
    non_null_value
      (Variant None no_immediates (Some t)
         (Or_unknown.Known
            (Row_like_for_blocks
               [(0, plain (unknown Value)); (1, plain (unknown Value))]
               Or_bottom.Bottom Alloc_mode.Heap))
         No_extensions false).

  (* A block of tag 0 whose field is the variable. *)
  Definition block_of (x : variable) : flambda_type :=
    blocks [(0, plain (alias_type_of Value (Var x)))].

  (* A block of tag 0 or 1. In the case of tag 0, [y] and [z] are blocks
     of tag 0 whose field is [a], and [a] has the type given; the case of
     tag 1 gives the same equations with [b] in place of [a]. *)
  Definition innermost (ty : flambda_type) : flambda_type :=
    blocks
      [(0,
        case (unknown Value)
          (Env_extension
             [(Name_var y, block_of a); (Name_var z, block_of a);
              (Name_var a, ty)]));
       (1,
        case (unknown Value)
          (Env_extension
             [(Name_var y, block_of b); (Name_var z, block_of b);
              (Name_var b, ty)]))].

  (* A block of tag 0 or 1. In the case of tag 0 the field has
     [innermost]. The extension of the case of tag 1: [y] and [z] are
     the immediate 3 or 4. *)
  Definition middle (ty : flambda_type) : flambda_type :=
    blocks
      [(0, plain (innermost ty));
       (1,
        case (unknown Value)
          (Env_extension
             [(Name_var y, these_tagged_immediates [3; 4]);
              (Name_var z, these_tagged_immediates [3; 4])]))].

  (* The first type met: a block of tag 0 or 1. In the case of tag 0
     the field is a block of tag 0 or 1, whose field in the case of
     tag 0 is a block of tag 0 or 1. *)
  Definition left : Expanded_type.t :=
    Expanded_type.create_value
      (head
         [(0,
           plain
             (blocks [(0, plain (two (unknown Value)));
                      (1, plain (unknown Value))]));
          (1, plain (unknown Value))]).

  (* The second: a block of tag 0 or 1; in the case of tag 0 the field
     has [middle]. *)
  Definition right (ty : flambda_type) : Expanded_type.t :=
    Expanded_type.create_value
      (head [(0, plain (middle ty)); (1, plain (unknown Value))]).

  (* The run: [y] and [z] hold the immediate 3, [a] and [b] the
     immediate 0, and [t] the number given. *)
  Definition valuation (n : Z) : env :=
    [(y, Value_const (Tagged_immediate 3));
     (a, Value_const (Tagged_immediate 0));
     (b, Value_const (Tagged_immediate 0));
     (t, Value_const (Naked_immediate n));
     (z, Value_const (Tagged_immediate 3))].

  (* The value: a block of tag 0 whose field is a block of tag 1. *)
  Definition value : value :=
    Value_block 0 [Value_block 1 [Value_const (Tagged_immediate 0)]].

  (* The meet of the model, with the repaired choices of the meet and
     of the join, and with the compiler's. *)
  Definition repaired_meet : meet_expanded_head :=
    model_meet_expanded_head Join_env.repaired_choices repaired_choices 5
      example_fuel.

  Definition compiler_meet : meet_expanded_head :=
    model_meet_expanded_head Join_env.compiler_choices compiler_choices 5
      example_fuel.

End Carried.

(* The input premises of [meet_expanded_head_sound], for [Carried.left] and
   [Carried.right ty] under [Carried.valuation n]. Only the innermost cases
   of [Carried.right ty], which the value is not in, give [a] and [b] [ty]. *)
Definition carried_premises (ty : flambda_type) (n : Z) : Prop :=
  meet_inputs_well_formed Carried.tenv
    (Expanded_type.to_type Carried.left)
    (Expanded_type.to_type (Carried.right ty))
  ∧ statics_valid empty_static_env
  ∧ typing_env_satisfied_strictly empty_static_env (Carried.valuation n)
      Carried.tenv
  ∧ type_satisfied empty_static_env (Carried.valuation n) Carried.value
      (Expanded_type.to_type Carried.left)
  ∧ type_satisfied empty_static_env (Carried.valuation n) Carried.value
      (Expanded_type.to_type (Carried.right ty)).

(* They hold of both inputs. In the first [t] holds 7, which answers
   [Is_int] of no value; in the second it holds 2, a tag, but not that of a
   block of tag 0 or 1. *)
Definition carried_inputs_statement : Prop :=
  carried_premises Carried.flagged 7 ∧ carried_premises Carried.tagged 2.

(* Whatever [t] holds, every variable that the environment knows has a
   value, as has every variable that may occur in terms ([bound_in_terms]),
   and every block that a [Simple] evaluates to has a tag from 0 to 255. *)
Definition carried_run_statement : Prop :=
  ∀ n : Z,
    (∀ x : variable,
       Typing_env.mem None Carried.tenv (Name_var x) = true ->
       ∃ v : value, lookup x (Carried.valuation n) = Some v)
    ∧ bound_in_terms Carried.tenv (Carried.valuation n)
    ∧ blocks_have_tags (fun _ => True) empty_static_env
        (Carried.valuation n).

(* ======================================================================== *)
(* What the meet answers                                                    *)
(* ======================================================================== *)

(* The meet answers, on the input, a type that the value does not have
   under any valuation that agrees with [Carried.valuation n] on the
   variables that the environment knows. *)
Definition carried_meet_fails (ty : flambda_type) (n : Z)
    (meet_head : meet_expanded_head) : Prop :=
  ∃ (r : meet_return_value Expanded_type.t) (menv' : Meet_env.t),
    meet_head (Meet_env.create Carried.tenv) Carried.left (Carried.right ty)
    = Some (Meet_result.Ok r menv')
    ∧ ∀ valuation' : env,
        extended_from Carried.tenv (Carried.valuation n) valuation' ->
        ~ type_satisfied empty_static_env valuation' Carried.value
            (Expanded_type.to_type
               (extract_value r Carried.left (Carried.right ty))).

(* The proof computes that in the type answered the extension of the case
   of tag 0, which holds the value, gives a new variable the type
   [Carried.flagged] or [Carried.tagged], which no value has in the run. *)
Definition carried_meet_statement : Prop :=
  carried_meet_fails Carried.flagged 7 Carried.repaired_meet
  ∧ carried_meet_fails Carried.flagged 7 Carried.compiler_meet
  ∧ carried_meet_fails Carried.tagged 2 Carried.repaired_meet
  ∧ carried_meet_fails Carried.tagged 2 Carried.compiler_meet.

(* So neither meet has [meet_expanded_head_sound]. The runs are those of
   [carried_run_statement], with the value [Carried.value]. *)
Definition model_meet_not_sound_in_range_statement : Prop :=
  ~ meet_expanded_head_sound Carried.repaired_meet
  ∧ ~ meet_expanded_head_sound Carried.compiler_meet.
