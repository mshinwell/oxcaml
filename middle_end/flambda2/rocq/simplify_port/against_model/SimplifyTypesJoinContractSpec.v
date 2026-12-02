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

(* THE JOIN AT A JOIN POINT HAS THE CONTRACT OF A JOIN
   ([join_result_admits_uses], FlambdaModelJoinContractSpec.v), FOR
   THE RUNS WITH VALUES.

   WHICH JOIN AND WHICH MEET. The statements of this file are of
   Simplify run with the n-way join and the meet of
   types/meet_and_n_way_join.ml, which run together where
   Flambda_features.join_algorithm () answers N_way (for example with
   -flambda2-join-algorithm n-way, or with -flambda2-match-in-match).
   The default flags, at every optimisation level, run instead the
   binary join (types/join_levels_old.ml) and the meet of
   types/meet_and_join.ml; the model has neither, and these statements
   are not about the compiler run that way. There the join answers no
   analysis (driver/oxcaml_flags.ml 212; types/join_levels.ml 60 to
   64), the premise [join_agrees_with_model_on_inputs] fails wherever
   the call returns, and these statements say nothing. Under the n-way
   join it is the statement of SimplifyTypesJoinGuaranteesOnSpec.v
   with its conclusion in the contract's form, which a statement about
   a kept [Let_cont] takes as its one named premise.

   WHAT THE CALL ANSWERS: an environment that reads as [target], such
   that, for every reading of the fork and of the uses, there are an
   [avoid] and inputs of the model, of that source and of those uses
   (in the reverse order, with their identifiers), for which the
   contract holds of [target] ([join_contract_shown]). Two forms: with
   the analysis of the n-way join ([types_join_contract_sound]), and
   without it ([types_join_contract_without_analysis_sound]), which
   does not name the analysis.

   FROM THE PREMISES OF THAT FILE, which stay assumed: the call
   answers as the model's on inputs that have what the model's theorem
   asks but the symbols and the shape of the uses (the two premises
   after this one), and the answer passes the test
   [kept_defined_at_uses_b]
   ([join_agrees_with_model_on_inputs]); a use knows no symbol that the
   fork does not ([uses_symbols_known_at_fork]); and a use knows
   exactly the variables that the fork knows ([uses_know_the_fork]).
   And, of the meet of expanded types [mh] at which the call answers as
   the model's: its two contracts ([meet_expanded_head_keeps],
   [meet_expanded_head_sound]).
   WHERE THEY HOLD (by a count on the standard
   library at the flags of the tree, read under the n-way join):
   [uses_know_the_fork] holds at 18248 of 34691 calls with one use and
   at 51 of 3763 calls with two uses or more (every failure is a use
   that knows a variable that the fork does not); the test
   [kept_defined_at_uses_b] fails at 75 of 38454 calls. The model's
   statement without those two premises is a conjecture, not in this
   tree and not proved.

   THE MEET IS ASSUMED. The theorems take the meet of expanded types
   that the join calls as given, with its two contracts
   ([meet_expanded_head_keeps], [meet_expanded_head_sound]). The model's
   own text of the compiler's meet (the compiler's choices, join depth
   5, fuel 20 of each kind) has not the second
   ([model_meet_not_sound_in_range_statement],
   FlambdaJoinMeetCarriedSpec.v 373 to 375), so at that meet the premise
   is false and the theorems say nothing of its calls; that does not
   refute them. It is not shown that a compiler term can give the meet
   the counterexample's inputs and valuation.

   NOT SAID: that the call returns; anything of the binary join. The
   proofs are in SimplifyTypesJoinContractProofs.v. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Flambda2_types Bound_parameters Scope
  Symbol Name_occurrences Apply_cont_rewrite_id.
From SimplifyPortAgainstModel Require Import SimplifyJoinPointsJoinSpec
  SimplifyJoinHandlerJoinSpec SimplifyTypesJoinAnalysisSoundSpec
  SimplifyTypesJoinGuaranteesOnSpec FlambdaModelJoinOnRunsSpec
  FlambdaModelJoinContractSpec.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaMeetEnv FlambdaMeetSpec
  FlambdaJoinMeet FlambdaJoinMeetSpec FlambdaJoinMeetFitsSpec
  FlambdaJoinInTermsSpec.
Import ListNotations.

Abbreviation rewrite_id := SimplifyPort.decl.Apply_cont_rewrite_id.t.

(* The property of the reading of the answer that the theorems give:
   for every reading of the fork and of the uses, inputs of the model
   of that source and those uses, and the contract on the runs with
   values. *)
Definition join_contract_shown (R : readings) (X : expr_readings)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t rewrite_id
            SimplifyPort.decl.Continuation_use_kind.t))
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

(* WHAT A CALL ANSWERS, WITH NO ANALYSIS NAMED: wherever the join of
   typing environments returns, its environment reads as one of the
   model that has [shown]. *)
Definition join_call_answers_target (R : readings) (X : expr_readings)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t rewrite_id
            SimplifyPort.decl.Continuation_use_kind.t))
    (shown : Typing_env.t -> Prop)
    (params2 : SimplifyPort.decl.Bound_parameters.t)
    (cut : SimplifyPort.decl.Scope.t)
    (consts : SimplifyPort.decl.Symbol.Set_.t) : Prop :=
  if_returns
    (SimplifyPort.decl.Flambda2_types.cut_and_n_way_join
       (denv_typing_env X denv) (use_tes X use_envs) params2 cut consts
       SimplifyPort.decl.Name_occurrences.empty)
    (fun answer =>
       exists target : Typing_env.t,
         env_reads R (fst answer) target /\ shown target).

Definition types_join_contract_sound_statement : Prop :=
  forall (an_reads :
            SimplifyPort.decl.Flambda2_types.Join_analysis.t rewrite_id ->
            Analysis.t rewrite_id -> Prop)
    (R : readings) (X : expr_readings)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (mh : meet_expanded_head) (denv : SimplifyPort.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t rewrite_id
            SimplifyPort.decl.Continuation_use_kind.t))
    (params2 : SimplifyPort.decl.Bound_parameters.t)
    (cut : SimplifyPort.decl.Scope.t)
    (consts : SimplifyPort.decl.Symbol.Set_.t),
    meet_expanded_head_keeps mh ->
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
            SimplifyPort.decl.Flambda2_types.Join_analysis.t rewrite_id ->
            Analysis.t rewrite_id -> Prop)
    (R : readings) (X : expr_readings)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (mh : meet_expanded_head) (denv : SimplifyPort.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t rewrite_id
            SimplifyPort.decl.Continuation_use_kind.t))
    (params2 : SimplifyPort.decl.Bound_parameters.t)
    (cut : SimplifyPort.decl.Scope.t)
    (consts : SimplifyPort.decl.Symbol.Set_.t),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    uses_symbols_known_at_fork R X denv use_envs ->
    uses_know_the_fork R X denv use_envs ->
    join_agrees_with_model_on_inputs an_reads R X join_choices join_depth
      fuel mh denv use_envs params2 cut consts ->
    join_call_answers_target R X denv use_envs
      (join_contract_shown R X denv use_envs) params2 cut consts.
