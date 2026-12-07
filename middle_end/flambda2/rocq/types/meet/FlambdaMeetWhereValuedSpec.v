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

(* A contract on the meet for an extension whose names may have no value.
   This file names the model only. The proofs are in
   FlambdaMeetWhereValuedProofs.v.

   [meet_env_add_env_extension_sound_statement] (FlambdaMeetEnvSpec.v) assumes
   the two contracts of the meet of expanded types, [meet_expanded_head_keeps]
   and [meet_expanded_head_sound] (FlambdaMeetSpec.v), and that each name of
   the extension has a value of its type ([env_extension_satisfied]).

   [meet_env_where_valued_sound], a contract on the meet not proved of the
   model's meet, has these premises on the equations at a fixed meet: each
   equation is true where its name has a value, and a name without a value
   has an unknown type, as each variable that the last phase of the join
   defines has before it adds the equations. Its conclusion asks less than
   [meet_env_added]: a known variable without a value may get one, since
   [Meet_env] makes a name whose type is a singleton an alias of its
   constant ([replace_concrete_equation], FlambdaMeetEnv.v), and
   [keeps_equations_valued] is left out. The last phase needs neither.

   If no value has both types, [meet_expanded_head_sound] permits bottom, and
   a bottom answer makes the environment bottom. [Empty_block.meet_head]
   answers bottom when either input passes [empty_block_b], and has the two
   contracts but not the new one. At this meet, the join of the model that
   Simplify calls returns a bottom target on the instance of
   FlambdaJoinBroughtInEmptySpec.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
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

(* The contract at the meet [mh]; [equations_true_at] is in
   FlambdaJoinDefineSpec.v. Some valuation strictly satisfies the resulting
   environment and keeps each value that [valuation] gives a variable that
   [tenv] knows. No meet is shown here to have this contract together with
   [meet_expanded_head_keeps] and [meet_expanded_head_sound]
   (FlambdaMeetSpec.v). *)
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
(* A meet that has the two contracts and not this one                       *)
(* ======================================================================== *)

Module Empty_block.

  (* [empty_block_b t] holds when [t] is a block that is not null and not an
     immediate, with one case of one field, whose field has the type bottom.
     No value has such a type; [Brought_in_empty.bottom_field] is one. *)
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

  (* This meet answers bottom where either type is such a block, and is
     [Brought_in.meet_head] (FlambdaJoinRepairSpec.v) elsewhere. *)
  Definition meet_head : meet_expanded_head :=
    fun menv expanded1 expanded2 =>
      if empty_block_b (Expanded_type.to_type expanded1)
         || empty_block_b (Expanded_type.to_type expanded2)
      then Some (Meet_result.Bottom Left_input)
      else Brought_in.meet_head menv expanded1 expanded2.

End Empty_block.

(* [Empty_block.meet_head] has the two contracts of the meet of expanded
   types and not [meet_env_where_valued_sound]. *)
Definition where_valued_not_from_contracts_statement : Prop :=
  meet_expanded_head_keeps Empty_block.meet_head
  ∧ meet_expanded_head_sound Empty_block.meet_head
  ∧ ~ meet_env_where_valued_sound Empty_block.meet_head.

(* At that meet, with either test for recovering relations, the join that
   Simplify calls answers a bottom target, which no valuation satisfies, on
   the instance of FlambdaJoinBroughtInEmptySpec.v at [bottom_field]. *)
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
