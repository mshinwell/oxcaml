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



(* What expanding the head of a type keeps.

   This file is to be reviewed: the statements, which are about
   [expand_head] of FlambdaExpandHead.v
   ([Expand_head.expand_head], types/expand_head.ml). It converts a
   non-alias directly to an expanded type. For an alias it looks up the
   canonical element of the target, the representative of the names and
   constants known to be equal to it. When expansion succeeds, the result
   is the type of that constant, or the type that the environment has for
   that name, or the unknown type if there is no canonical element. The
   meet and the join work on what it answers. The proofs are in
   FlambdaExpandHeadProofs.v, which needs no review.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   valuation and satisfies. Each statement but the last assumes
   [expand_head tenv ty = Some expanded]:
   - [expand_head_sound_statement]: a value that has the type, under a
     valuation that satisfies the environment strictly, has the
     expanded type;
   - [expand_head_closed_statement]: if the types of the environment
     and the type mention only variables that the environment knows,
     so does the expanded type;
   - [expand_head_kinded_statement]: if the types of the environment
     and the type are kinded ([type_kinded]), so is the expanded type;
     [expand_head_equations_kinded_statement] says the same of
     [type_equations_kinded], and [expand_head_well_formed_statement]
     of [type_well_formed];
   - [expand_head_kind_statement]: the expanded type is of the kind of
     the type, if the type is kinded and the environment has
     [constants_of_kind];
   - [expand_head_head_of_kind_statement]: a head answered is of the
     kind answered;
   - [expand_head_other_kind_statement]: an example in which the
     expanded type is not of the kind of the type. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec.
Import ListNotations.

(* The kind of a head of an expanded type. *)
Definition head_kind (head : Expanded_type.head) : flambda_kind :=
  match head with
  | Expanded_type.Head_value _ => Value
  | Expanded_type.Head_naked_immediate _ => Naked_number Kind_naked_immediate
  | Expanded_type.Head_naked_number k _ => Naked_number k
  | Expanded_type.Head_rec_info _ => Rec_info
  | Expanded_type.Head_region _ => Region
  end.

(* [constants_of_kind] (FlambdaTypingEnvKindedSpec.v) asks that a
   constant that is the canonical element of a [Simple] of some kind be
   of that kind. It follows from [aliases_kinded] and
   [aliases_consistent] ([aliases_kinded_constants_of_kind_statement]). *)

(* A value that has the type has the expanded type. *)
Definition expand_head_sound_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (ty : flambda_type) (expanded : Expanded_type.t) (v : value),
    (* CR-someday mshinwell: This premise leaves out valuations in which a
       name holds poison that does not have the type of the name. The
       poison can have the alias type of the name without having the
       expanded type (FlambdaTypingEnvExamplesSpec.v). *)
    typing_env_satisfied_strictly statics valuation tenv ->
    type_satisfied statics valuation v ty ->
    expand_head tenv ty = Some expanded ->
    type_satisfied statics valuation v (Expanded_type.to_type expanded).

(* The variables of the expanded type are known to the environment. *)
Definition expand_head_closed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (ty : flambda_type) (expanded : Expanded_type.t),
    types_closed tenv ->
    (∀ x : variable,
      x ∈ free_variables ty ->
      Typing_env.mem None tenv (Name_var x) = true) ->
    expand_head tenv ty = Some expanded ->
    ∀ x : variable,
      x ∈ free_variables (Expanded_type.to_type expanded) ->
      Typing_env.mem None tenv (Name_var x) = true.

(* The expanded type is kinded. *)
Definition expand_head_kinded_statement : Prop :=
  ∀ (tenv : Typing_env.t) (ty : flambda_type) (expanded : Expanded_type.t),
    types_kinded tenv ->
    type_kinded tenv ty ->
    expand_head tenv ty = Some expanded ->
    type_kinded tenv (Expanded_type.to_type expanded).

(* The equations inside the expanded type are kinded. *)
Definition expand_head_equations_kinded_statement : Prop :=
  ∀ (tenv : Typing_env.t) (ty : flambda_type) (expanded : Expanded_type.t),
    types_equations_kinded tenv ->
    type_equations_kinded tenv ty ->
    expand_head tenv ty = Some expanded ->
    type_equations_kinded tenv (Expanded_type.to_type expanded).

(* The expanded type is well formed. *)
Definition expand_head_well_formed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (ty : flambda_type) (expanded : Expanded_type.t),
    expand_head tenv ty = Some expanded ->
    types_well_formed tenv ->
    type_well_formed ty = true ->
    type_well_formed (Expanded_type.to_type expanded) = true.

(* The expanded type is of the kind of the type. *)
Definition expand_head_kind_statement : Prop :=
  ∀ (tenv : Typing_env.t) (ty : flambda_type) (expanded : Expanded_type.t),
    (* CR-someday mshinwell: These two premises leave out a [Simple] whose
       canonical element is a constant of another kind than the [Simple],
       and an alias type of another kind than its target. The example
       [expand_head_other_kind_statement] is of the second case. *)
    constants_of_kind tenv ->
    type_kinded tenv ty ->
    expand_head tenv ty = Some expanded ->
    Expanded_type.kind expanded = kind ty
    ∧ kind (Expanded_type.to_type expanded) = kind ty.

(* A head answered is of the kind answered. A type
   [Type_naked_number Kind_naked_immediate (Ok (No_alias _))], which
   [type_well_formed] rejects, expands to a [Head_naked_number] head. *)
Definition expand_head_head_of_kind_statement : Prop :=
  ∀ (tenv : Typing_env.t) (ty : flambda_type) (expanded : Expanded_type.t)
    (head : Expanded_type.head),
    expand_head tenv ty = Some expanded ->
    Expanded_type.descr expanded = Ok head ->
    head_kind head = Expanded_type.kind expanded.

(* Where the canonical element of an alias is a constant,
   [expand_head_of_alias_type] answers the type of the constant, whatever
   the kind of the alias; for a name, [Typing_env.find] checks the kind.
   So in the empty environment an alias of kind value to the naked
   immediate 3 expands to a type of naked immediates (discrepancy T4-7). *)
Definition expand_head_other_kind_statement : Prop :=
  ∃ expanded : Expanded_type.t,
    expand_head Typing_env.create
      (alias_type_of Value (Const (Naked_immediate 3)))
    = Some expanded
    ∧ Expanded_type.kind expanded = Naked_number Kind_naked_immediate.
