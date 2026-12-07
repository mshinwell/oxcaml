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

(* The two statements here are about one call of [T.cut_and_n_way_join],
   the n-way join of typing environments at a join point, on the typing
   environments of [denv], the environment at the fork point, and of the
   uses of the continuation. Flambda_features.join_algorithm () selects the
   n-way join and the meet of types/meet_and_n_way_join.ml at N_way. The
   default is Binary (driver/oxcaml_flags.ml 212); that branch uses
   types/join_levels_old.ml and the meet of types/meet_and_join.ml
   (types/join_levels.ml 60 to 66). README.md explains the terms reading,
   contract, model and Rocq text of Simplify.

   Wherever the call returns, both statements conclude that the environment
   it answers has a reading [target] of which [join_contract_shown] holds:
   the conclusion of SimplifyTypesJoinGuaranteesOnSpec.v in the form of the
   contract of a join, [join_result_admits_uses], which a statement about a
   kept [Let_cont] takes as a premise. [types_join_contract_sound] also
   concludes that the call answers an analysis with a reading.

   Both assume the contracts [meet_expanded_head_keeps] and
   [meet_expanded_head_sound] of a meet of expanded types [mh];
   [uses_symbols_known_at_fork], that a use knows no symbol that the fork
   does not; [uses_know_the_fork], that a use knows exactly the variables
   that the fork knows; and [join_agrees_with_model_on_inputs], that the
   call answers as the model's join at [mh] on inputs that have what the
   model's theorem asks except on the symbols and the shape of the uses,
   and that the answer passes the test [kept_defined_at_uses_b]. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From Simplify Require Import Port_monad.
From Simplify.decl Require Flambda2_types Bound_parameters Scope
  Symbol Name_occurrences Apply_cont_rewrite_id.
From SimplifyAgainstModel Require Import SimplifyJoinPointsJoinSpec
  SimplifyJoinHandlerJoinSpec SimplifyTypesJoinAnalysisSoundSpec
  SimplifyTypesJoinGuaranteesOnSpec FlambdaModelJoinOnRunsSpec
  FlambdaModelJoinContractSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaMeetEnv FlambdaMeetSpec
  FlambdaJoinMeet FlambdaJoinMeetSpec FlambdaJoinMeetFitsSpec
  FlambdaJoinInTermsSpec.
Import ListNotations.

Abbreviation rewrite_id := Simplify.decl.Apply_cont_rewrite_id.t.

(* For every reading of the fork and of the uses, there are a list [avoid]
   of variables and inputs of the model with that source and those uses,
   reversed, for which [join_result_admits_uses] holds for [run_with_values]. *)
Definition join_contract_shown (R : readings) (X : expr_readings)
    (denv : Simplify.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t rewrite_id
            Simplify.decl.Continuation_use_kind.t))
    (target : Typing_env.t) : Prop :=
  forall (source_m : Typing_env.t) (use_ms : list Typing_env.t),
    env_reads R (denv_typing_env X denv) source_m ->
    use_envs_read R X use_envs use_ms ->
    exists (avoid : list variable) (inputs : join_inputs rewrite_id),
      source inputs = source_m
      /\ uses inputs = rev (combine (use_ids use_envs) use_ms)
      /\ join_result_admits_uses
           (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
           typing_env_invariant avoid inputs target.

(* Wherever the call returns, the environment it answers has a reading of
   which [shown] holds. Unlike [join_call_answers_with_analysis], this
   names no analysis. *)
Definition join_call_answers_target (R : readings) (X : expr_readings)
    (denv : Simplify.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t rewrite_id
            Simplify.decl.Continuation_use_kind.t))
    (shown : Typing_env.t -> Prop)
    (params2 : Simplify.decl.Bound_parameters.t)
    (cut : Simplify.decl.Scope.t)
    (consts : Simplify.decl.Symbol.Set_.t) : Prop :=
  if_returns
    (Simplify.decl.Flambda2_types.cut_and_n_way_join
       (denv_typing_env X denv) (use_tes X use_envs) params2 cut consts
       Simplify.decl.Name_occurrences.empty)
    (fun answer =>
       exists target : Typing_env.t,
         env_reads R (fst answer) target /\ shown target).

Definition types_join_contract_sound_statement : Prop :=
  forall (an_reads :
            Simplify.decl.Flambda2_types.Join_analysis.t rewrite_id ->
            Analysis.t rewrite_id -> Prop)
    (R : readings) (X : expr_readings)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (mh : meet_expanded_head) (denv : Simplify.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t rewrite_id
            Simplify.decl.Continuation_use_kind.t))
    (params2 : Simplify.decl.Bound_parameters.t)
    (cut : Simplify.decl.Scope.t)
    (consts : Simplify.decl.Symbol.Set_.t),
    meet_expanded_head_keeps mh ->
    (* CR-someday mshinwell: The model's text of the compiler's meet fails
       this premise ([model_meet_not_sound_in_range],
       FlambdaJoinMeetCarriedSpec.v), so where [mh] is that meet this theorem
       and [types_join_contract_without_analysis_sound_statement] below give
       nothing about the call. *)
    meet_expanded_head_sound mh ->
    uses_symbols_known_at_fork R X denv use_envs ->
    uses_know_the_fork R X denv use_envs ->
    join_agrees_with_model_on_inputs an_reads R X join_choices join_depth
      fuel mh denv use_envs params2 cut consts ->
    join_call_answers_with_analysis an_reads R X denv use_envs
      (fun target _ => join_contract_shown R X denv use_envs target)
      params2 cut consts.

Definition types_join_contract_without_analysis_sound_statement : Prop :=
  forall (an_reads :
            Simplify.decl.Flambda2_types.Join_analysis.t rewrite_id ->
            Analysis.t rewrite_id -> Prop)
    (R : readings) (X : expr_readings)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (mh : meet_expanded_head) (denv : Simplify.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t rewrite_id
            Simplify.decl.Continuation_use_kind.t))
    (params2 : Simplify.decl.Bound_parameters.t)
    (cut : Simplify.decl.Scope.t)
    (consts : Simplify.decl.Symbol.Set_.t),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    uses_symbols_known_at_fork R X denv use_envs ->
    uses_know_the_fork R X denv use_envs ->
    join_agrees_with_model_on_inputs an_reads R X join_choices join_depth
      fuel mh denv use_envs params2 cut consts ->
    join_call_answers_target R X denv use_envs
      (join_contract_shown R X denv use_envs) params2 cut consts.
