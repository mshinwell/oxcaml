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

(* The theorem here, proved in SimplifyTypesJoinGuaranteesOnProofs.v, is
   about one call of [T.cut_and_n_way_join] on the typing environment of the
   fork and those of the uses of a join point. README.md explains the terms
   reading, contract, model and Rocq text of Simplify.

   Wherever the call returns, it answers an analysis [a] and an environment
   with a reading [target], [a] has a reading [analysis_m] of the model, and
   [join_guarantees_shown] holds: the contract of a join [join_guarantees_on]
   (FlambdaModelJoinOnRunsSpec.v) holds of [target] and [analysis_m] for the
   runs [run_with_values] (FlambdaJoinInTermsSpec.v), which have valid
   statics, a value for each variable known at the use, and tags in range for
   blocks obtained from simples using only those variables. The exit theorem
   [joined_exits_admit_statement] takes this join contract as a premise. The
   theorem carries [model_join_with_guarantees_on_statement] to the call.

   In the N_way branch of types/join_levels.ml, the environment join uses the
   meet and type join of types/meet_and_n_way_join.ml. The default flags
   select the binary join of types/join_levels_old.ml.

   The theorem assumes that the call answers as the model's join
   ([join_agrees_with_model_on_inputs]), that a use knows no symbol that the
   fork does not know ([uses_symbols_known_at_fork]), that the uses know the
   same variables as the fork ([uses_know_the_fork]), and the two contracts
   of the meet of expanded types [mh] that the join calls
   ([meet_expanded_head_keeps], [meet_expanded_head_sound]). *)

From Stdlib Require Import ZArith Bool List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From Simplify Require Import Port_monad.
From Simplify.decl Require Flambda2_types Bound_parameters Scope
  Symbol Name_occurrences Apply_cont_rewrite_id.
From SimplifyAgainstModel Require Import SimplifyJoinPointsJoinSpec
  SimplifyJoinHandlerJoinSpec SimplifyTypesJoinAnalysisSoundSpec
  FlambdaModelJoinOnRunsSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaMeetEnv FlambdaMeetSpec
  FlambdaJoinMeet FlambdaJoinMeetSpec FlambdaJoinMeetFitsSpec
  FlambdaJoinInTermsSpec.
Import ListNotations.

Abbreviation rewrite_id := Simplify.decl.Apply_cont_rewrite_id.t.

(* For every reading of the fork and of the uses, there are inputs of the
   model with that source and those uses, reversed as types/join_levels.ml 51
   reverses them, at which [join_guarantees_on] holds for [run_with_values]. *)
Definition join_guarantees_shown (R : readings) (X : expr_readings)
    (denv : Simplify.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t rewrite_id
            Simplify.decl.Continuation_use_kind.t))
    (target : Typing_env.t) (analysis_m : Analysis.t rewrite_id) : Prop :=
  forall (source_m : Typing_env.t) (use_ms : list Typing_env.t),
    env_reads R (denv_typing_env X denv) source_m ->
    use_envs_read R X use_envs use_ms ->
    exists (avoid : list variable) (inputs : join_inputs rewrite_id),
      source inputs = source_m
      /\ uses inputs = rev (combine (use_ids use_envs) use_ms)
      /\ join_guarantees_on
           (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
           typing_env_invariant avoid inputs target analysis_m.

(* For every reading of the fork and of the uses, each use knows the same
   variables as the fork ([knows]). *)
Definition uses_know_the_fork (R : readings) (X : expr_readings)
    (denv : Simplify.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t rewrite_id
            Simplify.decl.Continuation_use_kind.t))
    : Prop :=
  forall (source_m : Typing_env.t) (use_ms : list Typing_env.t)
    (use : Typing_env.t) (x : variable),
    env_reads R (denv_typing_env X denv) source_m ->
    use_envs_read R X use_envs use_ms ->
    In use use_ms ->
    (knows use x <-> knows source_m x).

(* Wherever the call returns, its answer has readings. For every reading of
   the fork and of the uses, the model's join gives those readings on inputs
   that meet the premises of the model's theorem except
   [symbols_of_uses_in_source] and [uses_know_the_source], and the answer
   passes [kept_defined_at_uses_b]. *)
(* CR mshinwell: In stdlib/list.ml the n-way join defines a variable unknown
   at the fork but records no simple for it at one non-bottom use. *)
Definition join_agrees_with_model_on_inputs
    (an_reads :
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
    (consts : Simplify.decl.Symbol.Set_.t) : Prop :=
  if_returns
    (Simplify.decl.Flambda2_types.cut_and_n_way_join
       (denv_typing_env X denv) (use_tes X use_envs) params2 cut consts
       Simplify.decl.Name_occurrences.empty)
    (fun answer =>
       exists (a : Simplify.decl.Flambda2_types.Join_analysis.t
                     rewrite_id)
         (analysis_m : Analysis.t rewrite_id) (target : Typing_env.t),
         (* CR-someday mshinwell: [join_agrees_with_model_on_inputs] asks here
            that the join answer an analysis, and so leaves out the calls at
            which it answers none (the n-way and the checked joins answer one:
            the CR at [join_answers], SimplifyJoinPointsJoinSpec.v). *)
         snd answer = Some a
         /\ env_reads R (fst answer) target
         /\ an_reads a analysis_m
         /\ forall (source_m : Typing_env.t) (use_ms : list Typing_env.t),
              env_reads R (denv_typing_env X denv) source_m ->
              use_envs_read R X use_envs use_ms ->
              exists (avoid : list variable)
                (inputs : join_inputs rewrite_id),
                source inputs = source_m
                /\ uses inputs = rev (combine (use_ids use_envs) use_ms)
                /\ model_join_with join_choices join_depth fuel mh avoid
                     inputs
                   = Some (target, analysis_m)
                /\ environments_well_formed typing_env_invariant inputs
                /\ environments_without_bottom_types inputs
                /\ cuts_defined inputs
                /\ avoids_known avoid inputs
                /\ uses_kinded inputs
                /\ uses_agree_with_source_on_kinds inputs
                /\ typing_env_fits source_m
                /\ uses_fit_otherwise inputs
                /\ kept_defined_at_uses_b inputs analysis_m = true).

Definition types_join_guarantees_on_sound_statement : Prop :=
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
       gives nothing about the call. *)
    meet_expanded_head_sound mh ->
    uses_symbols_known_at_fork R X denv use_envs ->
    (* CR-someday mshinwell: This premise leaves out the uses that know a
       variable that the fork does not know, for example one that the body
       binds between the fork and the application. *)
    uses_know_the_fork R X denv use_envs ->
    join_agrees_with_model_on_inputs an_reads R X join_choices join_depth
      fuel mh denv use_envs params2 cut consts ->
    join_call_answers_with_analysis an_reads R X denv use_envs
      (join_guarantees_shown R X denv use_envs) params2 cut consts.
