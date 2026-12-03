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

(* AN EXTENSION WHOSE NAMES MAY HAVE NO VALUE: WHAT THE MEET'S
   CONTRACTS DO NOT GIVE, A CONTRACT THAT WOULD, AND THE LAST PHASE OF
   THE TRANSCRIBED JOIN UNDER IT. The two counterexamples are proved
   in FlambdaMeetWhereValuedProofs.v. The last phase under that
   contract is not stated here: what its statement would be is said
   below in words.

   THIS FILE NAMES THE MODEL ONLY.

   WHERE A VALUE IS ASKED. Neither contract of the meet of expanded
   types speaks of an extension: [meet_expanded_head_keeps] asks no
   value, and [meet_expanded_head_sound] (FlambdaMeetSpec.v) is of a
   value [v] that has both types. What asks every name of an extension
   to have a value is a theorem proved from the two:
   [meet_env_add_env_extension_sound_statement] (FlambdaMeetEnvSpec.v),
   whose premise [env_extension_satisfied] (FlambdaTypeMeaningSpec.v)
   holds only where each name of the extension has a value of its type.
   The last phase of the join adds its two extensions with it.

   WHY THE WEAKER FORM IS NOT A THEOREM OF THE TWO CONTRACTS. The
   environment of the meet meets the type that an equation gives a name
   with the type that the name has ([Meet_env], FlambdaMeetEnv.v,
   [add_concrete_equation_on_canonical_name]), and a bottom answer
   there makes the environment bottom ([bottom_on_exception]). A meet
   that has the two contracts may answer bottom where one of the two
   types has no value: [meet_expanded_head_sound] then asks nothing.
   [Empty_block.meet_head] is such a meet: it answers bottom where a
   type is a block of one case and one field of the type bottom, and
   is [Brought_in.meet_head] (FlambdaJoinRepairSpec.v) elsewhere. So
   ([where_valued_not_from_contracts_statement]) the contract below is
   not had of every meet that has the two; and at that meet the join
   that Simplify calls answers a bottom target on the instance of
   FlambdaJoinBroughtInEmptySpec.v whose variable brought in has such
   a type ([empty_block_join_bottom_statement]), so that the contract
   of the join fails at the second use there, though the inputs have
   the premises of that file.

   THE CONTRACT ([meet_env_where_valued_sound]): A NEW CONTRACT ON THE
   MEET, NOT A THEOREM OF THE MODEL. It is
   [meet_env_add_env_extension_sound_statement] at one meet, with
   [env_extension_satisfied] replaced by: each equation is true of the
   value of its name where it has one ([equations_true_at],
   FlambdaJoinDefineSpec.v); and each name without a value has an
   unknown type in the environment. Its
   conclusion: a valuation that has each value that the given one has
   for a variable that the environment knows, and satisfies the
   environment answered strictly. It may give a value to a variable
   that the environment knows and that had none. It asks less than
   [meet_env_added] (FlambdaMeetEnvSpec.v) in two ways. First,
   [extended_from] keeps a known variable without a value without one,
   while this asks only that the values be kept: the environment of
   the meet makes a name whose type is a singleton an alias of its
   constant ([replace_concrete_equation], FlambdaMeetEnv.v), which a
   valuation that gives the name no value does not respect. Second,
   [keeps_equations_valued], which asks a value for each name of an
   equation added after a scope, is left out. The last phase uses
   neither. Where every name has a value the conclusion follows from
   the theorem.
   Whether the model's meet, or another meet with the two contracts,
   has it is not shown.

   The condition on the names without a value (an unknown type) is
   assumed, not shown to be needed. It is what the last phase gives
   each variable that it defines before it adds the equations. No
   condition on how many equations such a name has is asked: the
   environment of the meet adds the equations of one extension after
   compacting them (one for each name, [add_env_extension0]), and the
   last phase asks the names of its second extension to have values.

   THE LAST PHASE UNDER IT: NOT STATED HERE. Its statement would be
   [last_phase_satisfied_completed_statement]
   (FlambdaJoinLastPhaseCompletedSpec.v) with its premise on a
   completed valuation replaced by three: the meet has the contract;
   the valuation gives a value to each variable that the use knows and
   to each that the source knows ([known_have_values],
   FlambdaJoinInTermsSpec.v), so that a name without a value in the
   valuation of the target is one that the last phase defines; and
   each name of the second
   extension (the relations) has a value there. The other premises and
   the conclusion would be the same words. Nothing in this file or in
   FlambdaMeetWhereValuedProofs.v needs it. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinStateSpec
  FlambdaJoinDefineSpec FlambdaJoinFitsSpec FlambdaJoinAddsSpec
  FlambdaJoinKindsSpec FlambdaJoinNamesSpec FlambdaTypeAliasKindsSpec
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec
  FlambdaMeetEnvSpec FlambdaJoinMeet FlambdaJoinMeetSpec
  FlambdaJoinInTermsSpec FlambdaJoinRepairSpec.
From OxCamlFlambda2Types Require Import FlambdaJoinBroughtInEmptySpec.
Import ListNotations.

(* ======================================================================== *)
(* The contract                                                             *)
(* ======================================================================== *)

(* A NEW CONTRACT ON THE MEET: [meet_env_add_env_extension_sound_statement]
   (FlambdaMeetEnvSpec.v) at the meet [mh], with the equations true
   where their names have values, and the names without one of
   unknown type, in the place of [env_extension_satisfied]; and
   with a conclusion that keeps the values that the valuation has for
   the variables that the environment knows, and may give values to
   those without one. *)
Definition meet_env_where_valued_sound (mh : meet_expanded_head) : Prop :=
  ∀ (statics : static_env) (valuation : env) (menv menv' : Meet_env.t)
    (equations : list (name * flambda_type)),
    let tenv := Meet_env.typing_env menv in
    typing_env_fits tenv ->
    env_extension_fits tenv (Env_extension equations) ->
    env_extension_kinded tenv (Env_extension equations) ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation tenv ->
    equations_true_at statics valuation equations ->
    (∀ (n : name) (ty : flambda_type),
       (n, ty) ∈ equations ->
       value_of_name valuation n = None ->
       ∃ ty0 : flambda_type,
         Typing_env.find tenv n None = Some ty0
         ∧ is_obviously_unknown ty0 = true) ->
    Meet_env.add_env_extension menv (Env_extension equations) mh
    = Some menv' ->
    ∃ valuation' : env,
      (∀ (x : variable) (v : value),
         Typing_env.mem None tenv (Name_var x) = true ->
         lookup x valuation = Some v -> lookup x valuation' = Some v)
      ∧ typing_env_satisfied_strictly statics valuation'
          (Meet_env.typing_env menv').

(* ======================================================================== *)
(* A meet with the two contracts that has not it                            *)
(* ======================================================================== *)

Module Empty_block.

  (* A type that no value has: a block that is not null, of no
     immediate, of one case, of one field, whose field has the type
     bottom. ([Brought_in_empty.bottom_field] is one.) *)
  Definition empty_block_b (t : flambda_type) : bool :=
    match t with
    | Type_value
        (Ok (No_alias
               (Head_of_kind_value
                  (Ok (Variant _
                         (Or_unknown.Known (Type_naked_immediate Bottom)) _
                         (Or_unknown.Known
                            (Row_like_for_blocks
                               [(_, Or_unknown.Known
                                      (Row_like_case [Type_value Bottom]
                                         (Row_like_index
                                            (Row_like_index_domain.Known 1)
                                            _)
                                         _))]
                               Or_bottom.Bottom _))
                         _ _))
                  Not_null))) => true
    | _ => false
    end.

  (* Bottom where either type is such a block; the meet of
     [Brought_in] elsewhere. *)
  Definition meet_head : meet_expanded_head :=
    fun menv expanded1 expanded2 =>
      if empty_block_b (Expanded_type.to_type expanded1)
         || empty_block_b (Expanded_type.to_type expanded2)
      then Some (Meet_result.Bottom Left_input)
      else Brought_in.meet_head menv expanded1 expanded2.

End Empty_block.

(* It has the two contracts and not the new one. *)
Definition where_valued_not_from_contracts_statement : Prop :=
  meet_expanded_head_keeps Empty_block.meet_head
  ∧ meet_expanded_head_sound Empty_block.meet_head
  ∧ ~ meet_env_where_valued_sound Empty_block.meet_head.

(* At that meet, the join that Simplify calls answers a bottom target
   on the instance of FlambdaJoinBroughtInEmptySpec.v at
   [Brought_in_empty.bottom_field], with either test: no valuation
   satisfies it. *)
Definition empty_block_join_bottom_statement : Prop :=
  ∀ choices : Join_env.choices,
    either_test choices ->
    ∃ (target : Typing_env.t) (analysis : Analysis.t unit),
      model_join_with choices 5 Brought_in.fuel Empty_block.meet_head
        Brought_in_empty.avoid
        (Brought_in_empty.inputs Brought_in_empty.bottom_field)
      = Some (target, analysis)
      ∧ Typing_env.is_bottom target = true
      ∧ ∀ (statics : static_env) (valuation : env),
          ~ typing_env_satisfied_strictly statics valuation target.
