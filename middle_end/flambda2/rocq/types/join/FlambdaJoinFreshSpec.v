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

(* The join of the uses of a continuation, at a use that does not
   know a variable that the join brings in, where the equations on
   such variables are added while the variables are fresh.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaJoinFreshProofs.v, which needs no review.

   READ THIS FIRST.
   - THE CONTRACT THAT THE MODEL STATES FOR ITS JOIN,
     [sound_join_where_values_are_read] (FlambdaJoinSpec.v), STAYS NOT
     PROVED. What is here is of ONE part of it, the sixth
     ([join_admits_use]); for the runs with values
     ([run_with_values], FlambdaJoinInTermsSpec.v), which are not the
     runs of that contract; and of fewer inputs.
   - THE LAST TWO STATEMENTS, ABOUT THE MODEL'S OWN JOIN, ARE OF THE
     MODEL'S JOIN WITH FOUR REPAIRS THAT THE COMPILER HAS NOT, AND NOT
     OF THE JOIN THAT THE COMPILER RUNS; and they are under the
     premise on the meets of FlambdaJoinOwnSpec.v ("the join answers
     with the guarded meet"). The head of that file says what the
     four repairs are and what that premise is. WHERE THAT PREMISE
     FAILS AT A JOIN, THEY SAY NOTHING OF THAT JOIN. Nothing here is
     of the compiler's own meet, or of the compiler's default path,
     the binary join.
   - THE FOUR STATEMENTS OF THE SIXTH PART HAVE A PREMISE THAT IS A
     TEST ON THE RUN OF THE JOIN ([brought_in_added_fresh]): on the
     state that its first phases answer and on the equations that
     its last phase adds, and not on the inputs and the answer
     alone. WHERE THE TEST SAYS FALSE AT A USE, NOTHING IS STATED OF
     THAT USE. It says false in three cases, (a) to (c) below; the
     definitions say exactly when. The check of freshness and
     plainness is on the forms of the type and of the environment:
     in [fresh_and_plain], a failed expansion, a failed lookup at
     the kind, or no answer of [must_be_singleton] makes that check
     false. The rules for stopping the checks of a list of equations
     are apart, in the comments of [added_fresh] and of
     [last_phase_added_fresh].
     (a) a variable brought in that the use does not know is NOT
         FRESH when an equation on it is added: its canonical
         element is not the variable itself, or [Typing_env.find],
         asked for it at the kind of the type added, does not answer
         a type that expands to the unknown type;
     (b) the type of such an equation is NOT PLAIN: it is an alias,
         or it expands to bottom, or [must_be_singleton] does not
         answer that it is not the type of one constant (it answers
         a constant, or nothing);
     (c) a relation that the join has kept, in the state that its
         first phases answer, has for SCRUTINEE (the name that the
         relation is of, not the variable that holds its result)
         such a variable, or a variable for which that state lists
         such a variable among its aliases.
     Whether the join is right at a use in those cases is NOT KNOWN
     here: nothing is proved of them.
   - NOTHING IS STATED OF WHAT THE VALUATION OF THE TARGET GIVES A
     VARIABLE BROUGHT IN THAT THE USE DOES NOT KNOW: a value, or
     none.

   What it is for. FlambdaJoinBroughtInSpec.v and FlambdaJoinOwnSpec.v
   state the sixth part of the contract of the join at a use that
   knows every variable that the join brings in
   ([brought_in_known_at]), and nothing at another use. At a use
   that does not know such a variable, the valuation of the target
   that the proofs start from ([target_valuation],
   FlambdaJoinStateSpec.v) gives the variable no value. The last
   phase of the join adds an equation on it to the target, through
   the meet; and what the second contract of a meet gives of the
   meet's environment ([add_equation_on], [add_env_extension_on],
   FlambdaMeetRunsSpec.v) is of equations on names that have
   values. So the equations cannot be added as one extension by
   that contract. Here they are added one after the other, as the
   function of the meet's environment adds them:
   - an equation on a name that has a value, by the second contract
     of the meet on the runs admitted, as in FlambdaJoinOwnSpec.v;
   - an equation on a variable that has no value, by what the
     function does where the variable is FRESH and the type PLAIN
     ([fresh_and_plain]). The meet is asked for the meet of the type
     with the unknown type. By the third law below, if it answers,
     it answers the type, or both, and the environment that it was
     given. Then the type is put in the environment for the
     variable, or nothing changes. The valuation stays as it is, and
     it satisfies the environment answered because the variable has
     no value.

   The definitions.
   - THE THIRD LAW OF A MEET ([answers_left_of_unknown]): if the
     first expanded type is not bottom, the second is the unknown
     type, AND THE MEET ANSWERS, its answer is the first type, or
     both, with exactly the environment that it was given. THE LAW
     DOES NOT ASK THAT THE MEET ANSWERS. It is a premise on the meet
     that is given. The meet of expanded types of the model has it,
     whatever the join, the choices and the fuel
     ([meet_answers_left_of_unknown_statement]; with no fuel that
     meet answers nothing, and has the law so); so has the guarded
     meet of FlambdaJoinOwnSpec.v
     ([guarded_meet_answers_left_of_unknown_statement]).
   - The variables that the test is about ([brought_in_unknown]): a
     variable that the source does not know, that the use does not
     know, and that some use that is not bottom knows.
   - Fresh and plain ([fresh_and_plain]: its comment says what the
     test is, function by function), and the test on the equations
     of a list ([added_fresh]). It follows [Meet_env.add_equations0]
     (FlambdaMeetEnv.v) with [raise_on_bottom] set, and before each
     equation on a variable that the test is about it asks that the
     variable is fresh and the type plain. Of the two extensions of
     the last phase: [last_phase_added_fresh].
   - The test on the relations ([relations_on_known]): case (c)
     above. It is of the relations of the state that the first
     phases answer, which [model_join_run] names, before the last
     phase; it is not a test of the second extension.
   - The test on a run ([run_adds_fresh]), and THE PREMISE
     ([brought_in_added_fresh]): the test says true of every run of
     the join on the inputs. A run is what [model_join_run]
     (FlambdaJoinMeetSpec.v) names by the equations that determine
     it.

   The statements.
   - The join with a meet that is given
     ([join_on_runs_admits_fresh_statement]; as the predicate of the
     contract, [join_on_runs_admits_fresh_on_statement]). They are
     [join_on_runs_admits_statement] and
     [join_on_runs_admits_on_statement] of FlambdaJoinOwnSpec.v with
     the premise [brought_in_known_at] REMOVED and two premises
     ADDED: the third law of the meet, and the test on the run. The
     conclusions are the same.
   - THE MODEL'S OWN JOIN ([own_join_admits_fresh_statement]; as the
     predicate of the contract,
     [own_join_admits_fresh_on_statement]). They are
     [own_join_admits_statement] and [own_join_admits_on_statement]
     of FlambdaJoinOwnSpec.v with the premise [brought_in_known_at]
     removed and the test on the run, with the guarded meet, added.
   - Where the use knows every variable that the join has brought in
     ([brought_in_known_at]), the test says true
     ([brought_in_known_gives_fresh_statement]): of the join with a
     meet that keeps what a meet keeps, on the inputs of the
     statements above, where the join answers.

   What is known of the test, BY A COMPUTATION THAT IS IN NO FILE OF
   THE TREE AND IS NOT A THEOREM (102 small inputs that the writer of
   this file made, each with two or three uses of one parameter; the
   repaired choices; the depth 5 of the join and one fuel; the
   guarded meet; the run computed as [model_join_run] spells it
   out). The join answers with the guarded meet at each of the 102.
   Of their uses, 225 are not bottom. At 100 of the 225 the target
   knows a variable that the test is about, so [brought_in_known_at]
   fails there: the test says true at 80 of the 100 and false at 20.
   At each of the 20 it is the test on the two extensions that says
   false; the test on the relations says true. At the 125 other
   uses the test says true. THE COMPUTATION IS OF THE TEST ONLY: it
   does not check the other premises of the statements at those
   inputs. NO CLOSED INSTANCE OF THE PREMISES IS ADDED TO THE TREE BY
   THIS UNIT.

   REACH. The count that there is, is of the premise that these
   statements REMOVE. The tester's test P2 says "fails" at 47 of the
   3720 uses that are not bottom at -O3, in 41 joins, and at no use
   at the default level; the head of FlambdaJoinBroughtInSpec.v says
   what P2 is, and of what it is a count. THE TEST OF THIS FILE IS
   NOT COUNTED IN THE COMPILER: no count says at how many of those
   uses it would say true. The other premises are not counted.

   What this does not cover: what "READ THIS FIRST" says; and, as
   FlambdaJoinOwnSpec.v, a run in which a variable that the use
   knows has no value, the range of the valuation, a use that is
   bottom, and that every variable that the target KNOWS has a
   value.

   Nothing is assumed beyond the premises of each statement. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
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
(* The third law of a meet                                                  *)
(* ======================================================================== *)

(* If the first expanded type is not bottom, the second is the unknown
   type, AND THE MEET ANSWERS, its answer is [Ok Left_input] or
   [Ok Both_inputs], with exactly the environment that it was given.
   The law does not ask that the meet answers. *)
Definition answers_left_of_unknown (mh : meet_expanded_head) : Prop :=
  ∀ (menv : Meet_env.t) (expanded1 expanded2 : Expanded_type.t)
    (result : Meet_result.t Expanded_type.t),
    Expanded_type.is_bottom expanded1 = false ->
    Expanded_type.is_unknown expanded2 = true ->
    mh menv expanded1 expanded2 = Some result ->
    result = Meet_result.Ok Left_input menv
    ∨ result = Meet_result.Ok Both_inputs menv.

(* The meet of expanded types of the model has it, whatever the join,
   the choices and the fuel. (With no fuel that meet answers nothing,
   and has the law so.) *)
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

(* A variable that the source does not know, that the use does not
   know, and that some use that is not bottom knows. *)
Definition brought_in_unknown {A : Type} (inputs : join_inputs A)
    (use : Typing_env.t) (x : variable) : bool :=
  negb (Typing_env.mem None (source inputs) (Name_var x))
  && negb (Typing_env.mem None use (Name_var x))
  && existsb
       (fun other : A * Typing_env.t =>
          negb (Typing_env.is_bottom (snd other))
          && Typing_env.mem None (snd other) (Name_var x))
       (uses inputs).

(* In the environment of a meet, a variable is FRESH and a type is
   PLAIN for it. It is a test on the form of the type and of the
   environment, made with the functions that the meet's environment
   calls:
   - the type is not an alias, [Expanded_type.of_non_alias_type]
     expands it, and what it expands to is not bottom;
   - the canonical element of the variable is the variable;
   - [Typing_env.find], asked for the variable at the kind of what
     the type expands to, answers a type that is not an alias and
     that expands to the unknown type;
   - [must_be_singleton], asked of what the type expands to, made a
     type again ([Expanded_type.to_type]), answers that it is not the
     type of one constant ([Some None]); and that type is no alias.
   Where one of those functions answers nothing, the test says false.
   "Fresh" says no more than the second and the third: not that the
   variable is used nowhere, and not that no other name is an alias
   of it. "Plain" is what [must_be_singleton] answers: it is not a
   decision that the type has more than one value. *)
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

(* The equations of a list are added one after the other, as
   [Meet_env.add_equations0] adds them with [raise_on_bottom] set
   (FlambdaMeetEnv.v); before each equation on a variable that
   [unknown] names, the variable is fresh and the type plain. Where
   the function adds no more (it answers nothing, or bottom, for an
   equation), the test asks nothing of the equations after that one;
   what it asks at that equation and before it stays. *)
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

(* The same of the two extensions that the last phase of the join
   adds, the second to the environment that [Meet_env.add_env_extension]
   answers for the first (a bottom environment, where an equation of
   the first answers bottom). Where it answers nothing, the test asks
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

(* The test on the relations that the join has kept. The relations
   kept for a variable, which holds their results, are those that
   [lookup] finds for it ([relation_recorded], FlambdaJoinEnvSpec.v):
   the map is read compacted. Of each of them the test looks at the
   SCRUTINEE, the name that the relation is of; the variable that
   holds the result is not looked at. A symbol passes. A variable
   passes if [unknown] does not name it, and names none of the
   variables that the state lists as its aliases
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

(* The test, on what a run of the join names ([model_join_run],
   FlambdaJoinMeetSpec.v): the state that the first phases answer,
   with its relations; the variables that the last phase defines; and
   the equations of its two extensions. The variables that [unknown]
   names are those of [brought_in_unknown] at the use, and the
   environment is the one in which the last phase has defined its
   variables ([model_join_defined]). *)
Definition run_adds_fresh {A : Type} (mh : meet_expanded_head)
    (inputs : join_inputs A) (use : Typing_env.t) (s3 : Join_env.t)
    (relations3 : Join_env.inverse_relations)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type)) : bool :=
  last_phase_added_fresh mh (brought_in_unknown inputs use)
    (model_join_defined inputs s3 kept) equations relation_equations
  && relations_on_known (brought_in_unknown inputs use) s3 relations3.

(* THE PREMISE: the test says true of every run of the join on the
   inputs. *)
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
    run_adds_fresh mh inputs use s3 relations3 kept equations
      relation_equations
    = true.

(* Where the use knows every variable that the join has brought in
   ([brought_in_known_at], FlambdaJoinBroughtInSpec.v), the test says
   true: [brought_in_unknown] then names no variable that an equation
   of the two extensions is on, no scrutinee of a relation kept, and
   no alias that the state lists for such a scrutinee. *)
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

(* [join_on_runs_admits_statement] (FlambdaJoinOwnSpec.v) with the
   premise [brought_in_known_at] removed, and with the third law of
   the meet and the test on the run for premises. *)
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

(* The same as the predicate of the contract, for the runs with
   values. *)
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

(* [own_join_admits_statement] (FlambdaJoinOwnSpec.v) in the same
   way: the premise [brought_in_known_at] removed, and the test on
   the run, with the guarded meet, for a premise. *)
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

(* The same as the predicate of the contract, for the runs with
   values. *)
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
