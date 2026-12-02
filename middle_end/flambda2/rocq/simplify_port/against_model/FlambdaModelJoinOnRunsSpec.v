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


(* The contract of a join of typing environments for the runs that
   have a property, and the handler of a continuation rewritten under
   such a join.

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. It
   moves to the model after the model's stage 140 has landed: what is
   about the contract beside types/join/FlambdaJoinInTermsSpec.v, and
   what is about [Let_cont] beside simplify/FlambdaSimplifyUsesSpec.v,
   which it continues.

   This file is to be reviewed: the three definitions and the seven
   statements.

   The strict contract ([join_guarantees], FlambdaJoinSpec.v) is of
   every valuation that satisfies a use and the source. Instances of
   the transcribed join have it not (FlambdaJoinEnvSpec.v,
   [transcribed_join_not_strict_statement]; discrepancy T5-10, which
   is issue 8104 of the compiler's repository; the change that closed
   it there, pull request 8191, is not in this tree, and the model
   follows this tree). What is proved is of the transcribed join with
   a meet that is given, for inputs of one shape and for some runs
   (FlambdaJoinInTermsSpec.v).

   WHICH JOIN. The transcribed join is the model's text of the
   compiler's N-WAY join of typing environments
   (types/join/FlambdaJoinEnv.v, which follows the compiler's
   types/env/join_env.ml). THE COMPILER'S DEFAULT IS THE BINARY
   JOIN, of which the model has no text. For the join of the uses of
   a continuation the compiler reads a flag for the join algorithm
   (the compiler's types/join_levels.ml 60 to 127), with three
   values: binary, the default (driver/oxcaml_flags.ml 212), where
   it makes the binary join; n-way, where it makes the n-way join;
   and checked, where it makes both and answers from what the n-way
   join answers. So no statement of this file about the transcribed
   join is about the join that the compiler makes by default.

   Here the contract takes the runs as a parameter, so that it may be
   true of that join, of the join as changed and of the binary join,
   each for its own runs; and the two statements that take the strict
   contract ([join_guarantees_in_machine_statement],
   FlambdaJoinSpec.v; [let_cont_handler_joined_statement],
   FlambdaSimplifyUsesSpec.v) are stated again for it.

   Not here: which runs the joins of Simplify have; the extra
   parameters of a handler; a recursive handler. Nothing is assumed
   beyond the premises of each statement. The proofs are in
   FlambdaModelJoinOnRunsProofs.v, which needs no review.

   THE MEET IS ASSUMED. [model_join_with_guarantees_on_statement] takes
   the meet of expanded types that the join calls as given, with its two
   contracts ([meet_expanded_head_keeps], [meet_expanded_head_sound]);
   no other statement of this file names a meet. The model's own text of
   the compiler's meet (the compiler's choices, join depth 5, fuel 20 of
   each kind) has not the second
   ([model_meet_not_sound_in_range_statement],
   FlambdaJoinMeetCarriedSpec.v 373 to 375), so at that meet the premise
   is false and that statement says nothing of its calls; that does not
   refute it. It is not shown that a compiler term can give the meet the
   counterexample's inputs and valuation.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaContextWhereSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaJoinMeet FlambdaJoinMeetSpec FlambdaJoinMeetFitsSpec
  FlambdaJoinInTermsSpec FlambdaSimplifyHandlersSpec
  FlambdaSimplifyPassSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The contract of a join, for the runs that have a property                *)
(* ======================================================================== *)

(* [join_guarantees] (FlambdaJoinSpec.v) with its sixth part for some
   runs only: at each use, for the valuations that have the property
   [run] of the index, the use and the static environment. The five
   other parts are as they are there. [run] may be given from the
   inputs, the target and the analysis, as [values_are_read] is. *)
Definition join_guarantees_on {A : Type}
    (run : Index.t -> Typing_env.t -> static_env -> env -> Prop)
    (typing_env_well_formed : Typing_env.t -> Prop) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) : Prop :=
  typing_env_well_formed target
  ∧ no_bottom_types target
  ∧ join_keeps_source (source inputs) target
  ∧ join_introduces avoid inputs target
  ∧ analysis_describes_uses inputs target analysis
  ∧ (∀ (index : Index.t) (use : Typing_env.t),
       use_at inputs index use ->
       join_admits_use_on (run index use) (source inputs) use target
         (Analysis.definitions_in_joined_envs analysis)
         (Analysis.canonical_definitions_at_normal_mode analysis) index).

(* Where every run has the property, it is the strict contract. *)
Definition join_guarantees_on_all_runs_statement : Prop :=
  ∀ (typing_env_well_formed : Typing_env.t -> Prop) (A : Type)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    join_guarantees_on (fun _ _ _ _ => True) typing_env_well_formed avoid
      inputs target analysis
    <-> join_guarantees typing_env_well_formed avoid inputs target analysis.

(* For the runs that have the values that the join reads
   ([values_are_read], FlambdaJoinSpec.v), it is the contract that
   that file states for the compiler's join. *)
Definition join_guarantees_on_where_read_statement : Prop :=
  ∀ (typing_env_well_formed : Typing_env.t -> Prop) (A : Type)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    join_guarantees_on
      (fun (index : Index.t) (_ : Typing_env.t) =>
         values_are_read inputs target
           (Analysis.definitions_in_joined_envs analysis) index)
      typing_env_well_formed avoid inputs target analysis
    <-> join_guarantees_where_values_are_read typing_env_well_formed avoid
          inputs target analysis.

(* Fewer runs: what is guaranteed for the runs that have a property is
   guaranteed for the runs that have another, if at each use the
   second gives the first. *)
Definition join_guarantees_on_fewer_runs_statement : Prop :=
  ∀ (run run' : Index.t -> Typing_env.t -> static_env -> env -> Prop)
    (typing_env_well_formed : Typing_env.t -> Prop) (A : Type)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    (∀ (index : Index.t) (use : Typing_env.t) (statics : static_env)
       (valuation : env),
       use_at inputs index use ->
       run' index use statics valuation ->
       run index use statics valuation) ->
    join_guarantees_on run typing_env_well_formed avoid inputs target
      analysis ->
    join_guarantees_on run' typing_env_well_formed avoid inputs target
      analysis.

(* ======================================================================== *)
(* In the machine                                                           *)
(* ======================================================================== *)

(* [join_guarantees_in_machine_statement] (FlambdaJoinSpec.v) for the
   contract on runs. If a variable that may occur in terms in the
   source may occur in terms at each use, a state of the machine that
   satisfies a use and the source through a valuation that has the
   property of the runs satisfies the target (the first three parts of
   the conclusion are [env_satisfies_strictly] of the target, with the
   valuation named). That valuation gives each variable that the use
   or the source knows what it had, and each variable with a
   definition at the normal mode, by a [Simple] that may occur in
   terms at the use, the value that the machine has for that
   [Simple]. *)
Definition join_guarantees_on_in_machine_statement : Prop :=
  ∀ (run : Index.t -> Typing_env.t -> static_env -> env -> Prop)
    (typing_env_well_formed : Typing_env.t -> Prop) (A : Type)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (statics : static_env) (vars valuation : env),
    join_guarantees_on run typing_env_well_formed avoid inputs target
      analysis ->
    terms_in_scope_at_uses inputs ->
    use_at inputs index use ->
    bound_in_terms use vars ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    agrees_in_terms use valuation vars ->
    run index use statics valuation ->
    bound_in_terms target vars
    ∧ ∃ valuation' : env,
        typing_env_satisfied_strictly statics valuation' target
        ∧ agrees_in_terms target valuation' vars
        ∧ agrees_on_known use valuation valuation'
        ∧ agrees_on_known (source inputs) valuation valuation'
        ∧ ∀ (x : variable) (simples : Simples_in_joined_envs.t)
            (kind : flambda_kind) (simple : simple),
            lookup x (Analysis.canonical_definitions_at_normal_mode analysis)
            = Some (simples, kind) ->
            Simples_in_joined_envs.find index simples = Some simple ->
            Typing_env.mem_simple (Some Name_mode.normal) use simple = true ->
            lookup x valuation' = eval_simple vars simple.

(* ======================================================================== *)
(* The transcribed join, with a meet that is given, on runs with values     *)
(* ======================================================================== *)

(* The transcribed join with a meet of expanded types that is given
   ([model_join_with], FlambdaJoinMeetSpec.v) has the contract for the
   runs [run_with_values] (FlambdaJoinInTermsSpec.v: the static
   environment is valid, every variable that the use knows has a
   value, and the blocks have tags in range). The premises are those
   of the statements of that file, which this one puts together: the
   meet has its two contracts; the inputs are those of the strict
   contract ([join_inputs_well_formed], [uses_kinded]); the uses have
   the names of the source at the kinds of the source
   ([uses_agree_with_source_on_kinds]); a meet may be made in the
   source and in each use ([typing_env_fits], [uses_fit_otherwise]);
   each use knows the variables of the source and no other
   ([uses_know_the_source]); and the answer passes the test
   [kept_defined_at_uses_b]. It is not of [model_join], the join with
   the model's meet.
   The uses that Simplify gives its join need not have that shape: a
   use knows the variables bound between the fork and the
   application, where there are any. *)
Definition model_join_with_guarantees_on_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    uses_know_the_source inputs ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    kept_defined_at_uses_b inputs analysis = true ->
    join_guarantees_on
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
      typing_env_invariant avoid inputs target analysis.

(* ======================================================================== *)
(* The handler of a continuation, under a join that has the contract        *)
(* ======================================================================== *)

(* [expr_refines_under] (FlambdaTypingEnvRefinementSpec.v) from the
   states that have a predicate: the premise is on the state of the
   first expression. *)
Definition expr_refines_under_from (inv : state -> Prop)
    (tenv : Typing_env.t) (e e' : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    inv (State e vars conts statics hp rd) ->
    env_satisfies_strictly tenv statics vars ->
    refines (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

(* The runs of the handler have the property [run]: every valuation
   has it through which a state that has [inv], and that is to run the
   handler, satisfies a use and the source. *)
Definition runs_had {A : Type} (inv : state -> Prop)
    (run : Index.t -> Typing_env.t -> static_env -> env -> Prop)
    (inputs : join_inputs A) (handler : expr) : Prop :=
  ∀ (index : Index.t) (use : Typing_env.t) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) (valuation : env),
    use_at inputs index use ->
    inv (State handler vars conts statics hp rd) ->
    bound_in_terms use vars ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    agrees_in_terms use valuation vars ->
    run index use statics valuation.

(* [let_cont_handler_joined_statement] (FlambdaSimplifyUsesSpec.v) for
   the contract on runs, from the states that have a predicate that a
   step keeps. The handler may be rewritten under an environment that
   has the guarantees of a join, for the runs that have a property,
   of the environments made for the applications of the continuation
   in the body; the runs of the handler are to have the property. *)
Definition let_cont_handler_joined_on_statement : Prop :=
  ∀ (inv : state -> Prop)
    (run : Index.t -> Typing_env.t -> static_env -> env -> Prop)
    (well_formed : Typing_env.t -> Prop) (A : Type) (avoid : list variable)
    (scope tenv : Typing_env.t) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler handler' body : expr)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    kept_by_step inv ->
    leaf_uses tenv k body = Some applications ->
    handler_env tenv params metadata = Some (source inputs) ->
    Forall2
      (fun application use =>
         use_env scope (fst application) params metadata (snd application)
         = Some (snd use))
      applications (uses inputs) ->
    join_guarantees_on run well_formed avoid inputs target analysis ->
    runs_had inv run inputs handler ->
    expr_refines_under_from inv target handler handler' ->
    expr_refines_under_from inv tenv
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k (Handler params metadata handler') body).

(* The same from every state, with the conclusion of
   [let_cont_handler_joined_statement] as it is there: under the
   environment of the [Let_cont], with the handler rewritten under the
   target of the join. The runs of the handler from any state are to
   have the property. *)
Definition let_cont_handler_joined_under_statement : Prop :=
  ∀ (run : Index.t -> Typing_env.t -> static_env -> env -> Prop)
    (well_formed : Typing_env.t -> Prop) (A : Type) (avoid : list variable)
    (scope tenv : Typing_env.t) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler handler' body : expr)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    leaf_uses tenv k body = Some applications ->
    handler_env tenv params metadata = Some (source inputs) ->
    Forall2
      (fun application use =>
         use_env scope (fst application) params metadata (snd application)
         = Some (snd use))
      applications (uses inputs) ->
    join_guarantees_on run well_formed avoid inputs target analysis ->
    runs_had (fun _ : state => True) run inputs handler ->
    expr_refines_under target handler handler' ->
    expr_refines_under tenv
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k (Handler params metadata handler') body).
