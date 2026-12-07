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

(* The join of uses, at a use that does not know a variable brought in.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaJoinFreshProofs.v, which needs no review.

   Four statements are of the sixth part, [join_admits_use], of the contract
   of the join (FlambdaJoinSpec.v), on the runs with values
   ([run_with_values], FlambdaJoinInTermsSpec.v). They replace the premise
   [brought_in_known_at] of FlambdaJoinOwnSpec.v, that the use knows every
   variable that the join brings in, by [brought_in_added_fresh]: on every
   run of the join, each equation that the last phase adds on such a
   variable that the use does not know passes [fresh_and_plain], and no such
   variable is the scrutinee of a relation that the join keeps or among the
   aliases that the join lists for that scrutinee. The statements:
   - [meet_answers_left_of_unknown_statement] and
     [guarded_meet_answers_left_of_unknown_statement]: the model's meet and
     the guarded meet have the law [answers_left_of_unknown];
   - [brought_in_known_gives_fresh_statement]: under the premises on the
     inputs, where the join answers, [brought_in_known_at] gives the test;
   - [join_on_runs_admits_fresh_statement] and
     [join_on_runs_admits_fresh_on_statement]: a meet given, with the law;
   - [own_join_admits_fresh_statement] and
     [own_join_admits_fresh_on_statement]: the model's own join with the
     repaired choices, four repairs that the compiler does not make, where
     it answers with the guarded meet (both in FlambdaJoinOwnSpec.v).
   The README.md of middle_end/flambda2/rocq/ explains the term contract.
   Nothing is assumed beyond the premises of each statement. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinEnvSpec FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaMeetTerminationSpec FlambdaMeetRunsSpec
  FlambdaJoinMeet FlambdaJoinMeetSpec FlambdaJoinMeetFitsSpec
  FlambdaJoinInTermsSpec FlambdaJoinBroughtInSpec FlambdaJoinMeetChecked
  FlambdaJoinMeetCheckedSpec FlambdaJoinMeetOwnSpec FlambdaJoinOwnSpec.
Import ListNotations.

(* ======================================================================== *)
(* The meet with the unknown type                                           *)
(* ======================================================================== *)

(* The law: a meet of a type that is not bottom with the unknown type,
   where it answers, answers [Ok Left_input] or [Ok Both_inputs], with the
   environment that it was given. *)
Definition answers_left_of_unknown (mh : meet_expanded_head) : Prop :=
  ∀ (menv : Meet_env.t) (expanded1 expanded2 : Expanded_type.t)
    (result : Meet_result.t Expanded_type.t),
    Expanded_type.is_bottom expanded1 = false ->
    Expanded_type.is_unknown expanded2 = true ->
    mh menv expanded1 expanded2 = Some result ->
    result = Meet_result.Ok Left_input menv
    ∨ result = Meet_result.Ok Both_inputs menv.

(* The meet of expanded types of the model has the law, whatever the join,
   the choices and the fuel. *)
Definition meet_answers_left_of_unknown_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat),
    answers_left_of_unknown (Meet.meet_expanded_head join choices fuel).

(* So has the guarded meet (FlambdaJoinOwnSpec.v). *)
Definition guarded_meet_answers_left_of_unknown_statement : Prop :=
  ∀ (join_depth : nat) (fuel : fuels),
    answers_left_of_unknown (guarded_meet join_depth fuel).

(* ======================================================================== *)
(* The test on the run of the join                                          *)
(* ======================================================================== *)

(* The variables that the test is about: those that the source does not
   know, that the use does not know, and that some use that is not bottom
   knows. *)
Definition brought_in_unknown {A : Type} (inputs : join_inputs A)
    (use : Typing_env.t) (x : variable) : bool :=
  negb (Typing_env.mem None (source inputs) (Name_var x))
  && negb (Typing_env.mem None use (Name_var x))
  && existsb
       (fun other : A * Typing_env.t =>
          negb (Typing_env.is_bottom (snd other))
          && Typing_env.mem None (snd other) (Name_var x))
       (uses inputs).

(* [x] is fresh and [ty] plain in the environment [menv] of a meet: [ty] is
   no alias, its expansion is not bottom, [must_be_singleton] answers that
   the expansion is not the type of one constant, the canonical element of
   [x] is [x], and [Typing_env.find] gives [x], at the kind of the
   expansion, a type that expands to the unknown type. *)
Definition fresh_and_plain (menv : Meet_env.t) (x : variable)
    (ty : flambda_type) : bool :=
  let tenv := Meet_env.typing_env menv in
  match get_alias_opt ty, Expanded_type.of_non_alias_type ty with
  | None, Some expanded =>
    negb (Expanded_type.is_bottom expanded)
    && simple_equal
         (Typing_env.get_canonical_simple_ignoring_name_mode tenv (Var x))
         (Var x)
    && match
         Typing_env.find tenv (Name_var x) (Some (Expanded_type.kind expanded))
       with
       | Some existing =>
         match Expanded_type.of_non_alias_type existing with
         | Some existing => Expanded_type.is_unknown existing
         | None => false
         end
       | None => false
       end
    && match must_be_singleton (Expanded_type.to_type expanded) with
       | Some None =>
         match get_alias_opt (Expanded_type.to_type expanded) with
         | None => true
         | Some _ => false
         end
       | Some (Some _) | None => false
       end
  | _, _ => false
  end.

(* The test on a list of equations, added one after the other as
   [Meet_env.add_equations0] adds them with [raise_on_bottom] set
   (FlambdaMeetEnv.v): before each equation on a variable that [unknown]
   names, the variable is fresh and the type plain. After an equation at
   which the function answers nothing or bottom, the test asks nothing. *)
Fixpoint added_fresh (mh : meet_expanded_head) (unknown : variable -> bool)
    (menv : Meet_env.t) (equations : list (name * flambda_type)) : bool :=
  match equations with
  | [] => true
  | (n, ty) :: equations =>
    match n with
    | Name_var x => if unknown x then fresh_and_plain menv x ty else true
    | Name_symbol _ => true
    end
    && match Meet_env.add_equation0 true menv n ty mh with
       | Some (Or_bottom.Ok menv) => added_fresh mh unknown menv equations
       | Some Or_bottom.Bottom | None => true
       end
  end.

(* The same test on the two extensions that the last phase of the join
   adds, the second in the environment that [Meet_env.add_env_extension]
   answers for the first, which is bottom where an equation of the first
   answers bottom. Where that function answers nothing, the test asks
   nothing of the second. *)
Definition last_phase_added_fresh (mh : meet_expanded_head)
    (unknown : variable -> bool) (menv : Meet_env.t)
    (equations relation_equations : list (name * flambda_type)) : bool :=
  added_fresh mh unknown menv (Keyed.compact name_eqb equations)
  && match Meet_env.add_env_extension menv (Env_extension equations) mh with
     | Some menv1 =>
       added_fresh mh unknown menv1
         (Keyed.compact name_eqb relation_equations)
     | None => true
     end.

(* The test on the relations that the join keeps, read from the compacted
   map as [relation_recorded] (FlambdaJoinEnvSpec.v) reads them: the
   scrutinee of each, the name that the relation is of, is a symbol, or a
   variable such that [unknown] names neither it nor any alias that the
   state lists for it
   ([Aliases_of_existentials.aliases_of_existential_var]). *)
Definition relations_on_known (unknown : variable -> bool) (s : Join_env.t)
    (relations : Join_env.inverse_relations) : bool :=
  forallb
    (fun binding : variable * list (Relation.t * name) =>
       forallb
         (fun recorded : Relation.t * name =>
            match snd recorded with
            | Name_var x =>
              negb (unknown x)
              && forallb (fun alias : variable => negb (unknown alias))
                   (Aliases_of_existentials.aliases_of_existential_var
                      (Join_env.aliases_of_existentials s) x)
            | Name_symbol _ => true
            end)
         (snd binding))
    (compact relations).

(* The test on a run of the join ([model_join_run], FlambdaJoinMeetSpec.v),
   for the variables of [brought_in_unknown] at the use: the test on the
   two extensions, in the environment in which the last phase has defined
   its variables ([model_join_defined]), and the test on the relations of
   the state that the first phases answer. *)
Definition run_adds_fresh {A : Type} (mh : meet_expanded_head)
    (inputs : join_inputs A) (use : Typing_env.t) (s3 : Join_env.t)
    (relations3 : Join_env.inverse_relations)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type)) : bool :=
  last_phase_added_fresh mh (brought_in_unknown inputs use)
    (model_join_defined inputs s3 kept) equations relation_equations
  && relations_on_known (brought_in_unknown inputs use) s3 relations3.

(* The premise of the four statements of the sixth part: the test holds of
   every run of the join on the inputs. *)
Definition brought_in_added_fresh {A : Type} (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) (mh : meet_expanded_head)
    (avoid : list variable) (inputs : join_inputs A) (use : Typing_env.t)
    : Prop :=
  ∀ (envs : Joined_envs.t) (s3 : Join_env.t)
    (relations3 : Join_env.inverse_relations)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)),
    model_join_run join_choices join_depth fuel avoid inputs envs s3
      relations3 kept equations relation_equations definitions ->
    (* CR-someday mshinwell: The four statements that take this premise
       leave out the uses at which the test is false: where an equation that
       the last phase adds on a variable of [brought_in_unknown] fails
       [fresh_and_plain], or where such a variable is the scrutinee of a
       relation that the join keeps or an alias that the join lists for
       that scrutinee. *)
    run_adds_fresh mh inputs use s3 relations3 kept equations
      relation_equations
    = true.

(* Under the premises on the inputs below and [meet_expanded_head_keeps]
   of the meet, where the join answers and the use knows every variable that
   it has brought in ([brought_in_known_at], FlambdaJoinBroughtInSpec.v),
   the test holds. *)
Definition brought_in_known_gives_fresh_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (use : Typing_env.t),
    meet_expanded_head_keeps mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    brought_in_known_at inputs target use ->
    brought_in_added_fresh join_choices join_depth fuel mh avoid inputs use.

(* ======================================================================== *)
(* The join with a meet that is given                                       *)
(* ======================================================================== *)

(* [join_on_runs_admits_statement] (FlambdaJoinOwnSpec.v) without the
   premise [brought_in_known_at], with the law [answers_left_of_unknown]
   of the meet and the test on the run as premises. *)
Definition join_on_runs_admits_fresh_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (statics : static_env) (valuation : env),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound_on run_admitted mh ->
    answers_left_of_unknown mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    use_knows_the_source inputs use ->
    brought_in_added_fresh join_choices join_depth fuel mh avoid inputs use ->
    kept_defined_at inputs analysis index ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    run_with_values use statics valuation ->
    ∃ valuation' : env,
      typing_env_satisfied_strictly statics valuation' target
      ∧ agrees_on_known use valuation valuation'
      ∧ agrees_on_known (source inputs) valuation valuation'
      ∧ definitions_hold (Analysis.definitions_in_joined_envs analysis) index
          valuation valuation'
      ∧ definitions_hold
          (Analysis.canonical_definitions_at_normal_mode analysis) index
          valuation valuation'
      ∧ run_admitted statics valuation' target
      ∧ ∀ x : variable,
          knows (source inputs) x
          ∨ knows use x
          ∨ is_bound x (Analysis.definitions_in_joined_envs analysis) = true
          ->
          ∃ v : value, lookup x valuation' = Some v.

(* The same premises, concluding the predicate of the contract,
   [join_admits_use_on], on the runs with values. *)
Definition join_on_runs_admits_fresh_on_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound_on run_admitted mh ->
    answers_left_of_unknown mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    use_knows_the_source inputs use ->
    brought_in_added_fresh join_choices join_depth fuel mh avoid inputs use ->
    kept_defined_at inputs analysis index ->
    join_admits_use_on (run_with_values use) (source inputs) use target
      (Analysis.definitions_in_joined_envs analysis)
      (Analysis.canonical_definitions_at_normal_mode analysis) index.

(* ======================================================================== *)
(* The model's own join                                                     *)
(* ======================================================================== *)

(* [own_join_admits_statement] (FlambdaJoinOwnSpec.v) in the same way:
   without the premise [brought_in_known_at], and with the test on the run,
   at the guarded meet, as a premise. *)
Definition own_join_admits_fresh_statement : Prop :=
  ∀ (A : Type) (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (statics : static_env) (valuation : env),
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    (* CR-someday mshinwell: This premise, here and in the statement below,
       leaves out the joins that do not answer with the guarded meet
       (FlambdaJoinOwnSpec.v). *)
    model_join_with Join_env.repaired_choices join_depth fuel
      (guarded_meet join_depth fuel) avoid inputs
    = Some (target, analysis) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    use_knows_the_source inputs use ->
    brought_in_added_fresh Join_env.repaired_choices join_depth fuel
      (guarded_meet join_depth fuel) avoid inputs use ->
    kept_defined_at inputs analysis index ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    run_with_values use statics valuation ->
    model_join Join_env.repaired_choices repaired_choices join_depth fuel
      avoid inputs
    = Some (target, analysis)
    ∧ ∃ valuation' : env,
        typing_env_satisfied_strictly statics valuation' target
        ∧ agrees_on_known use valuation valuation'
        ∧ agrees_on_known (source inputs) valuation valuation'
        ∧ definitions_hold (Analysis.definitions_in_joined_envs analysis)
            index valuation valuation'
        ∧ definitions_hold
            (Analysis.canonical_definitions_at_normal_mode analysis) index
            valuation valuation'
        ∧ run_admitted statics valuation' target
        ∧ ∀ x : variable,
            knows (source inputs) x
            ∨ knows use x
            ∨ is_bound x (Analysis.definitions_in_joined_envs analysis)
              = true
            ->
            ∃ v : value, lookup x valuation' = Some v.

(* The model's join gives the same target and analysis as the join with the
   guarded meet. The target admits the use for runs with values, as stated
   by [join_admits_use_on]. *)
Definition own_join_admits_fresh_on_statement : Prop :=
  ∀ (A : Type) (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t),
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    model_join_with Join_env.repaired_choices join_depth fuel
      (guarded_meet join_depth fuel) avoid inputs
    = Some (target, analysis) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    use_knows_the_source inputs use ->
    brought_in_added_fresh Join_env.repaired_choices join_depth fuel
      (guarded_meet join_depth fuel) avoid inputs use ->
    kept_defined_at inputs analysis index ->
    model_join Join_env.repaired_choices repaired_choices join_depth fuel
      avoid inputs
    = Some (target, analysis)
    ∧ join_admits_use_on (run_with_values use) (source inputs) use target
        (Analysis.definitions_in_joined_envs analysis)
        (Analysis.canonical_definitions_at_normal_mode analysis) index.
