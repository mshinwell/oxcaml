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
   right on values on a run in which every variable that the
   environment of the input knows has a value, and whose blocks have
   tags in range.

   This file is to be reviewed: the definitions of the instances
   ([Carried]) and the statements. The proofs are in
   FlambdaJoinMeetCarriedProofs.v, which needs no review.

   What it is for. FlambdaJoinMeetTagRangeSpec.v shows that the meet
   of expanded types of the model does not have the half of the meet's
   contract that is about values ([meet_expanded_head_sound],
   FlambdaMeetSpec.v), by a block whose tag is out of range. Here
   the same is shown on runs that have no such block, and in which
   every variable that the environment of the input knows has a value
   ([model_meet_not_sound_in_range_statement]), for the repaired
   choices of the meet and of the join and for the compiler's, at the
   depth and the fuel of the examples. The cause, as it is read below
   and which no statement here says, is the one that
   FlambdaJoinRepairSpec.v shows of the join that the meet calls
   ([Brought_in], where the type is another): the join brings a
   variable from one of the environments joined into its result,
   with its equation, and on a run through another of them no value
   has the type of that equation.

   What is said of the runs, and where. [carried_run_statement]:
   every variable that the environment of the input knows has a
   value, and every block that a [Simple] evaluates to has its tag
   in range ([blocks_have_tags], FlambdaJoinSpec.v, with no
   restriction on the variables). The second is vacuous here: no
   variable holds a block, and the static environment is empty. The
   value that is met is not the value of a [Simple], and no statement
   speaks of its blocks: its definition ([Carried.value]) has two, of
   the tags 0 and 1.

   The inputs ([carried_inputs_statement] says that each is one that
   the contract speaks of). There are two, which differ in one type
   and in one number of the run. The environment has five variables
   and says nothing of them: [y], [z], [a] and [b], of kind value,
   and [t], a naked immediate. Two types are met, each a block of tag
   0 or 1 with one field. In the second, in the case of tag 0, the
   field is a block of tag 0 or 1 of which:
   - in the case of tag 0, the field is a block of tag 0 or 1 again,
     and the extension of its case of tag 0 says that [y] and [z] are
     blocks of tag 0 whose field is [a], and gives [a] a type that
     names [t]; the extension of its case of tag 1 says the same with
     [b] for [a];
   - in the case of tag 1, the extension says that [y] and [z] are
     the immediate 3 or 4.
   In the run [y] and [z] hold the immediate 3, and [a] and [b] the
   immediate 0. The value is a block of tag 0 whose field is a block
   of tag 1. The type that names [t], and what [t] holds:
   - first input ([Carried.flagged]): "the immediate 0 or 1, or a
     block; and [t] holds whether it is an immediate"; [t] holds 7.
     No number but 0 and 1 says whether a value is an immediate, so
     this is a run in which [t] holds what no such answer is.
   - second input ([Carried.tagged]): "a block of tag 0 or 1; and [t]
     holds its tag"; [t] holds 2. The number 2 is a tag in range
     ([is_tag], FlambdaTypeMeaningSpec.v): [t] holds a number that is
     the tag of some block, and not of a block of tag 0 or 1.

   What the meet answers ([carried_meet_statement]), on each input: a
   type that the value has under no valuation that keeps the values
   of the variables of the environment. Why, which the statement
   does not say. The proof computes this much: in the type answered,
   the extension of the case of tag 0 gives a variable that is new
   the type that names [t]. The value is in that case, and an
   extension is true only if each of its names has a value of its
   type (FlambdaTypeMeaningSpec.v). No value has that type in the
   run: [t] holds 7, which is not 0 or 1; or [t] holds 2, and the
   value would be a block of tag 0 or 1 whose tag is 2. How the
   variable comes there, as the owner of this file reads the meet,
   and which nothing here checks: the meet makes an environment for
   each of the two innermost cases and joins the two, and the join
   makes a variable for the field of [y] and of [z], which is [a] in
   one and [b] in the other, with the type that both have. The meet
   then joins the result with the environment of the case in which
   [y] and [z] are immediates: [y] and [z] may be blocks whose field
   is the variable made, so the join brings that variable into its
   result, with its type. The equations of that result are the
   extension of the case of tag 0.

   What this does not say. Nothing of what the compiler does on a
   term: the statements are about the contract, which is for every
   valuation that satisfies the environment, and about the functions
   of the model. Whether a term can bring the compiler's meet to
   such types, with such a run, is not known here. It is not said
   that [t] is the result of a primitive in the run: the environment
   of the input says only that [t] is a naked immediate. Nothing of
   the first input on a run in which [t] holds 0 or 1, nor of the
   second on a run in which [t] holds 0 or 1. What it shows is that
   the contract cannot be had of the model's own meet by supposing,
   of the run, that every variable that the environment of the input
   knows has a value and that the blocks that its variables hold
   have tags in range.

   The path. The model transcribes the compiler's n-way join and the
   meet that calls it, and the choices called the compiler's are
   those of that path. It does not transcribe the join that the
   compiler runs by default (FlambdaMeet.v, FlambdaJoinSpec.v).
   Nothing here is about the default path. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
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

  (* Five variables, of which the environment says nothing: [y], [a],
     [b] and [z] of kind value and [t], a naked immediate. Each may
     occur in terms. *)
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

  (* A block of tag 0 or 1. The extension of the case of tag 0: [y]
     and [z] are blocks of tag 0 whose field is [a], and [a] has the
     type given. That of the case of tag 1: the same with [b] for
     [a]. *)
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

(* The premises of [meet_expanded_head_sound], for [Carried.left] and
   [Carried.right ty] under [Carried.valuation n]. (The environment
   says nothing of [a] and of [b]: the type [ty] is given to them by
   the extensions of two innermost cases of [Carried.right ty], and
   the value is in neither of those cases.) *)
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

(* They hold of the two inputs. *)
Definition carried_inputs_statement : Prop :=
  carried_premises Carried.flagged 7 ∧ carried_premises Carried.tagged 2.

(* The run has more than the contract asks, whatever [t] holds: every
   variable that the environment of the input knows has a value; so
   has every variable that may occur in terms ([bound_in_terms],
   FlambdaTypingEnvSpec.v); and every block that a [Simple] evaluates
   to has its tag in range ([blocks_have_tags], FlambdaJoinSpec.v,
   with no restriction on the variables of the [Simple]). The last is
   vacuous: no variable holds a block, and the static environment is
   empty. Nothing is said here of the value that is met
   ([Carried.value]), which is not the value of a [Simple], nor of
   the variables that the answer of the meet adds. *)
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

(* A meet of expanded types answers, on the input, a type that the
   value has under no valuation that keeps the values of the
   variables of the environment. *)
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

Definition carried_meet_statement : Prop :=
  carried_meet_fails Carried.flagged 7 Carried.repaired_meet
  ∧ carried_meet_fails Carried.flagged 7 Carried.compiler_meet
  ∧ carried_meet_fails Carried.tagged 2 Carried.repaired_meet
  ∧ carried_meet_fails Carried.tagged 2 Carried.compiler_meet.

(* So neither has the half of the meet's contract that is about
   values. What the runs are is not repeated in this statement: it is
   [carried_run_statement], and the definition of the value. *)
Definition model_meet_not_sound_in_range_statement : Prop :=
  ~ meet_expanded_head_sound Carried.repaired_meet
  ∧ ~ meet_expanded_head_sound Carried.compiler_meet.
