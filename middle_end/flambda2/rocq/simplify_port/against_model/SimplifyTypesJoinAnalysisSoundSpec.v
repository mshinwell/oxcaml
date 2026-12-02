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

(* THE JOIN AT A JOIN POINT, WITH ITS ANALYSIS, OF A JOIN THAT ANSWERS
   AS THE MODEL'S.

   WHICH JOIN AND WHICH MEET. The statements of this file are of
   Simplify run with the n-way join and the meet of
   types/meet_and_n_way_join.ml, which run together where
   Flambda_features.join_algorithm () answers N_way (for example with
   -flambda2-join-algorithm n-way, or with -flambda2-match-in-match).
   The default flags, at every optimisation level, run instead the
   binary join (types/join_levels_old.ml) and the meet of
   types/meet_and_join.ml; the model has neither, and these statements
   are not about the compiler run that way. Under the n-way join
   [T.cut_and_n_way_join] always answers an analysis
   (types/join_levels.ml 46 to 58), which [Join_points.join] uses to add
   extra parameters (simplify/join_points.ml 242 to 252).

   OF ONE CALL of [T.cut_and_n_way_join] on the typing environment of
   the fork and those of the uses: wherever it returns, it answers an
   analysis [a] and an environment that reads as [target], [a] reads
   as an analysis [analysis_m] of the model ([an_reads], a reading
   given, as the readings are), and a property of [target] and
   [analysis_m] holds
   ([join_call_answers_with_analysis]): for every reading of the fork
   and of the uses, the model's n-way join, on the inputs that they read
   as (the uses in the reverse order, with their identifiers, as
   types/join_levels.ml 52 gives them), answers [target] and
   [analysis_m], and at each use that is not bottom, at a valid static
   environment, a valuation that satisfies the use and the source
   strictly, on the run's four conditions ([tags_at],
   [aliases_have_values], [relation_scrutinees_have_values], and that
   every name of an equation that the last phase adds has a value in
   the valuation of the target, [target_valuation]), extends to one
   that satisfies the target, agrees with it on what the use and the
   source know, and makes the definitions of the two maps of
   [analysis_m] hold ([join_admits_uses_analysis]). That is
   [model_join_with_admits_use_statement]
   (rocq/types/join/FlambdaJoinMeetSpec.v), of the model's join with a
   meet of expanded types [mh] that has its two contracts. Beside
   [join_call_answers] (SimplifyJoinPointsJoinSpec.v), which asks no
   analysis, as the binary join answers.

   FROM TWO PREMISES THAT STAY ASSUMED: THE CALL ANSWERS AS THE MODEL'S
   ([join_analysis_agrees_with_model]; its inputs have what the model's
   theorem asks, but the symbols); and A USE KNOWS NO SYMBOL THAT THE
   FORK DOES NOT ([uses_symbols_known_at_fork]; the model's
   [symbols_of_uses_in_source], FlambdaJoinSpec.v 511 to 517, of the
   readings): the compiler gives the fork the lifted constants first
   (simplify/join_points.ml 393 to 398) and stops where the fork does not
   know one (types/join_levels.ml 20 to 44). And, of the meet of
   expanded types [mh] at which the call answers as the model's: its
   two contracts ([meet_expanded_head_keeps],
   [meet_expanded_head_sound]).

   THE MEET IS ASSUMED. The theorems take the meet of expanded types
   that the join calls as given, with its two contracts
   ([meet_expanded_head_keeps], [meet_expanded_head_sound]). The model's
   own text of the compiler's meet (the compiler's choices, join depth
   5, fuel 20 of each kind) has not the second
   ([model_meet_not_sound_in_range_statement],
   FlambdaJoinMeetCarriedSpec.v 373 to 375), so at that meet the premise
   is false and the theorems say nothing of its calls; that does not
   refute them. It is not shown that a compiler term can give the meet
   the counterexample's inputs and valuation. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Flambda2_types Bound_parameters Scope
  Symbol Name_occurrences Apply_cont_rewrite_id.
From SimplifyPortAgainstModel Require Import SimplifyJoinPointsJoinSpec
  SimplifyJoinHandlerJoinSpec.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinStateSpec FlambdaJoinDefineSpec
  FlambdaMeetEnv FlambdaMeetSpec FlambdaMeetEnvSpec FlambdaJoinMeet
  FlambdaJoinMeetSpec.
Import ListNotations.

Abbreviation rewrite_id := SimplifyPort.decl.Apply_cont_rewrite_id.t.

(* The identifiers of the uses, in their order. *)
Definition use_ids
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t rewrite_id
            SimplifyPort.decl.Continuation_use_kind.t))
    : list rewrite_id :=
  map (fun u => match u with T3 _ id _ => id end) use_envs.

(* WHAT THE CALL ANSWERS, wherever it returns: an analysis, an
   environment that reads, a reading of the analysis, and [shown] of
   the two readings. *)
Definition join_call_answers_with_analysis
    (an_reads :
       SimplifyPort.decl.Flambda2_types.Join_analysis.t rewrite_id ->
       Analysis.t rewrite_id -> Prop)
    (R : readings) (X : expr_readings)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t rewrite_id
            SimplifyPort.decl.Continuation_use_kind.t))
    (shown : Typing_env.t -> Analysis.t rewrite_id -> Prop)
    (params2 : SimplifyPort.decl.Bound_parameters.t)
    (cut : SimplifyPort.decl.Scope.t)
    (consts : SimplifyPort.decl.Symbol.Set_.t) : Prop :=
  if_returns
    (SimplifyPort.decl.Flambda2_types.cut_and_n_way_join
       (denv_typing_env X denv) (use_tes X use_envs) params2 cut consts
       SimplifyPort.decl.Name_occurrences.empty)
    (fun answer =>
       exists (a : SimplifyPort.decl.Flambda2_types.Join_analysis.t
                     rewrite_id)
         (analysis_m : Analysis.t rewrite_id) (target : Typing_env.t),
         snd answer = Some a
         /\ env_reads R (fst answer) target
         /\ an_reads a analysis_m
         /\ shown target analysis_m).

(* WHAT THE MODEL PROVES OF ITS JOIN, of the target and of an analysis
   of the model. *)
Definition join_admits_uses_analysis (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) (mh : meet_expanded_head)
    (source_m : Typing_env.t) (ids : list rewrite_id)
    (use_ms : list Typing_env.t) (target : Typing_env.t)
    (analysis_m : Analysis.t rewrite_id) : Prop :=
  exists (avoid : list variable) (inputs : join_inputs rewrite_id)
    (envs : Joined_envs.t) (s3 : Join_env.t)
    (relations3 : Join_env.inverse_relations)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)),
    source inputs = source_m
    /\ uses inputs = rev (combine ids use_ms)
    /\ model_join_with join_choices join_depth fuel mh avoid inputs
       = Some (target, analysis_m)
    /\ model_join_run join_choices join_depth fuel avoid inputs envs s3
         relations3 kept equations relation_equations definitions
    /\ forall (index : Index.t) (use : Typing_env.t)
         (statics : static_env) (valuation : env),
         use_at inputs index use ->
         Typing_env.is_bottom use = false ->
         statics_valid statics ->
         typing_env_satisfied_strictly statics valuation use ->
         typing_env_satisfied_strictly statics valuation source_m ->
         tags_at s3 use statics valuation ->
         aliases_have_values s3 index use valuation ->
         relation_scrutinees_have_values s3 relations3 index use valuation ->
         (forall (n : name) (ty : flambda_type),
            (n, ty) ∈ equations ++ relation_equations ->
            exists v : value,
              value_of_name (target_valuation s3 index use valuation) n
              = Some v) ->
         exists valuation' : env,
           typing_env_satisfied_strictly statics valuation' target
           /\ agrees_on_known use valuation valuation'
           /\ agrees_on_known source_m valuation valuation'
           /\ definitions_hold
                (Analysis.definitions_in_joined_envs analysis_m) index
                valuation valuation'
           /\ definitions_hold
                (Analysis.canonical_definitions_at_normal_mode analysis_m)
                index valuation valuation'.

(* The property of the two readings that the theorem gives: for every
   reading of the fork and of the uses, the model's theorem holds of
   them. *)
Definition join_shown_with_analysis (R : readings) (X : expr_readings)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (mh : meet_expanded_head) (denv : SimplifyPort.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t rewrite_id
            SimplifyPort.decl.Continuation_use_kind.t))
    (target : Typing_env.t) (analysis_m : Analysis.t rewrite_id) : Prop :=
  forall (source_m : Typing_env.t) (use_ms : list Typing_env.t),
    env_reads R (denv_typing_env X denv) source_m ->
    use_envs_read R X use_envs use_ms ->
    join_admits_uses_analysis join_choices join_depth fuel mh source_m
      (use_ids use_envs) use_ms target analysis_m.

(* A PREMISE THAT STAYS ASSUMED, tested outside this tree: every
   symbol that a reading of a use knows, the reading of the fork knows. *)
Definition uses_symbols_known_at_fork (R : readings) (X : expr_readings)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t rewrite_id
            SimplifyPort.decl.Continuation_use_kind.t))
    : Prop :=
  forall (source_m : Typing_env.t) (use_ms : list Typing_env.t)
    (use : Typing_env.t) (s : symbol),
    env_reads R (denv_typing_env X denv) source_m ->
    use_envs_read R X use_envs use_ms ->
    In use use_ms ->
    Typing_env.mem None use (Name_symbol s) = true ->
    Typing_env.mem None source_m (Name_symbol s) = true.

(* THE PREMISE THAT STAYS ASSUMED, of one call: wherever it returns, it
   answers an analysis and an environment that reads, the analysis
   reads as one of the model; and for every reading of the fork and of
   the uses there are inputs of the model, of that source and those
   uses (with their identifiers, in the reverse order), that have what
   the model's theorem asks but the symbols, on which the model's join
   answers those two readings, on a run. *)
Definition join_analysis_agrees_with_model
    (an_reads :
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
    (consts : SimplifyPort.decl.Symbol.Set_.t) : Prop :=
  if_returns
    (SimplifyPort.decl.Flambda2_types.cut_and_n_way_join
       (denv_typing_env X denv) (use_tes X use_envs) params2 cut consts
       SimplifyPort.decl.Name_occurrences.empty)
    (fun answer =>
       exists (a : SimplifyPort.decl.Flambda2_types.Join_analysis.t
                     rewrite_id)
         (analysis_m : Analysis.t rewrite_id) (target : Typing_env.t),
         snd answer = Some a
         /\ env_reads R (fst answer) target
         /\ an_reads a analysis_m
         /\ forall (source_m : Typing_env.t) (use_ms : list Typing_env.t),
              env_reads R (denv_typing_env X denv) source_m ->
              use_envs_read R X use_envs use_ms ->
              exists (avoid : list variable)
                (inputs : join_inputs rewrite_id) (envs : Joined_envs.t)
                (s3 : Join_env.t) (relations3 : Join_env.inverse_relations)
                (kept : list (variable * flambda_kind))
                (equations relation_equations : list (name * flambda_type))
                (definitions :
                   finite_map (Simples_in_joined_envs.t * flambda_kind)),
                source inputs = source_m
                /\ uses inputs = rev (combine (use_ids use_envs) use_ms)
                /\ model_join_with join_choices join_depth fuel mh avoid
                     inputs
                   = Some (target, analysis_m)
                /\ model_join_run join_choices join_depth fuel avoid inputs
                     envs s3 relations3 kept equations relation_equations
                     definitions
                /\ environments_well_formed typing_env_invariant inputs
                /\ environments_without_bottom_types inputs
                /\ cuts_defined inputs
                /\ avoids_known avoid inputs
                /\ uses_kinded inputs
                /\ uses_agree_with_source_on_kinds inputs
                /\ typing_env_fits source_m
                /\ types_fit_otherwise
                     (Meet_env.typing_env
                        (model_join_defined inputs s3 kept))
                     (equations ++ relation_equations)).

Definition types_join_analysis_sound_statement : Prop :=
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
    join_analysis_agrees_with_model an_reads R X join_choices join_depth fuel
      mh denv use_envs params2 cut consts ->
    join_call_answers_with_analysis an_reads R X denv use_envs
      (join_shown_with_analysis R X join_choices join_depth fuel mh denv
         use_envs)
      params2 cut consts.
