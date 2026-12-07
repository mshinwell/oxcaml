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

(* The theorem stated here, [types_join_analysis_sound_statement], is
   about one call of [T.cut_and_n_way_join], the join of typing
   environments at a join point, on the typing environment of the fork
   and those of the uses. README.md explains the terms reading,
   contract, model and Rocq text of Simplify.

   The compiler runs this n-way join, with the meet of
   types/meet_and_n_way_join.ml, where Flambda_features.join_algorithm ()
   answers N_way (for example with -flambda2-join-algorithm n-way or
   -flambda2-match-in-match); the default flags run the binary join of
   types/join_levels_old.ml. The n-way join always answers an analysis
   (types/join_levels.ml 46 to 58), which [Join_points.join] uses to add
   extra parameters (simplify/join_points.ml 242 to 252).

   Wherever the call returns, the theorem concludes that the environment
   and analysis it answers have readings [target] and [analysis_m] such
   that [join_admits_uses_analysis] holds for every reading of the fork
   and of the uses. It
   assumes that the call answers as the model's join
   ([join_analysis_agrees_with_model]), that a use knows no symbol that
   the fork does not ([uses_symbols_known_at_fork]), and the two
   contracts [meet_expanded_head_keeps] and [meet_expanded_head_sound]
   (FlambdaMeetSpec.v) of the meet of expanded types [mh] that the join
   calls. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From Simplify Require Import Port_monad.
From Simplify.decl Require Flambda2_types Bound_parameters Scope
  Symbol Name_occurrences Apply_cont_rewrite_id.
From SimplifyAgainstModel Require Import SimplifyJoinPointsJoinSpec
  SimplifyJoinHandlerJoinSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinStateSpec FlambdaJoinDefineSpec
  FlambdaMeetEnv FlambdaMeetSpec FlambdaMeetEnvSpec FlambdaJoinMeet
  FlambdaJoinMeetSpec.
Import ListNotations.

Abbreviation rewrite_id := Simplify.decl.Apply_cont_rewrite_id.t.

(* The identifiers of the uses, in their order. *)
Definition use_ids
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t rewrite_id
            Simplify.decl.Continuation_use_kind.t))
    : list rewrite_id :=
  map (fun u => match u with T3 _ id _ => id end) use_envs.

(* Wherever the call of [T.cut_and_n_way_join] returns, it answers an
   analysis, and the environment and the analysis that it answers have
   readings of which [shown] holds. [an_reads] relates an analysis of the
   compiler to one of the model. *)
Definition join_call_answers_with_analysis
    (an_reads :
       Simplify.decl.Flambda2_types.Join_analysis.t rewrite_id ->
       Analysis.t rewrite_id -> Prop)
    (R : readings) (X : expr_readings)
    (denv : Simplify.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t rewrite_id
            Simplify.decl.Continuation_use_kind.t))
    (shown : Typing_env.t -> Analysis.t rewrite_id -> Prop)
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
         snd answer = Some a
         /\ env_reads R (fst answer) target
         /\ an_reads a analysis_m
         /\ shown target analysis_m).

(* There are inputs with the source [source_m] and the uses [use_ms], with
   their identifiers in the reverse order (types/join_levels.ml 51), on
   which a run of the model's join at [mh] answers [target] and
   [analysis_m]; and at each use, a valuation under the premises below
   extends to one that satisfies [target], agrees with the first on what
   the use and the source know, and makes the two maps of [analysis_m]
   hold. *)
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
         (* CR-someday mshinwell: These premises restrict the conclusion to
            a use that is not bottom, valid statics, and a valuation that
            satisfies the use and the source strictly and meets the four
            conditions on the run that follow ([tags_at] and the three
            after it). *)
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

(* For every reading [source_m] of the fork's typing environment and
   readings [use_ms] of those of the uses, [join_admits_uses_analysis]
   holds. *)
Definition join_shown_with_analysis (R : readings) (X : expr_readings)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (mh : meet_expanded_head) (denv : Simplify.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t rewrite_id
            Simplify.decl.Continuation_use_kind.t))
    (target : Typing_env.t) (analysis_m : Analysis.t rewrite_id) : Prop :=
  forall (source_m : Typing_env.t) (use_ms : list Typing_env.t),
    env_reads R (denv_typing_env X denv) source_m ->
    use_envs_read R X use_envs use_ms ->
    join_admits_uses_analysis join_choices join_depth fuel mh source_m
      (use_ids use_envs) use_ms target analysis_m.

(* For every reading of the fork and of the uses, a symbol that the
   reading of a use knows ([Typing_env.mem]) is known to the reading of
   the fork: [symbols_of_uses_in_source] (FlambdaJoinSpec.v)
   for the readings. The compiler adds the lifted constants to the fork
   before the join (simplify/join_points.ml 393 to 398), and stops if the
   fork does not know one of the extra lifted constant symbols given to
   the join (types/join_levels.ml 20 to 44). *)
Definition uses_symbols_known_at_fork (R : readings) (X : expr_readings)
    (denv : Simplify.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t rewrite_id
            Simplify.decl.Continuation_use_kind.t))
    : Prop :=
  forall (source_m : Typing_env.t) (use_ms : list Typing_env.t)
    (use : Typing_env.t) (s : symbol),
    env_reads R (denv_typing_env X denv) source_m ->
    use_envs_read R X use_envs use_ms ->
    In use use_ms ->
    Typing_env.mem None use (Name_symbol s) = true ->
    Typing_env.mem None source_m (Name_symbol s) = true.

(* Wherever the call returns, it answers an analysis, and what it answers
   has readings [target] and [analysis_m]. For every reading of the fork
   and of the uses, a run of the model's join at [mh] answers them on
   inputs with that source and those uses, with their identifiers in the
   reverse order. The inputs have what
   [model_join_with_admits_use_statement] asks of inputs, except
   [symbols_of_uses_in_source]. *)
Definition join_analysis_agrees_with_model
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
         (* CR-someday mshinwell: This conjunct leaves out the runs of the
            binary join, which the default flags select and which answers
            no analysis (types/join_levels.ml 62 to 66). *)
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
    join_analysis_agrees_with_model an_reads R X join_choices join_depth fuel
      mh denv use_envs params2 cut consts ->
    join_call_answers_with_analysis an_reads R X denv use_envs
      (join_shown_with_analysis R X join_choices join_depth fuel mh denv
         use_envs)
      params2 cut consts.
