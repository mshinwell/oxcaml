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


(* This file states the contract of a join of typing environments for the
   runs that have a property, and the rewriting of the handler of a
   non-recursive continuation under such a join, in the model. The proofs
   are in FlambdaModelJoinOnRunsProofs.v; README.md explains the term model.

   The strict contract of a join ([join_guarantees], FlambdaJoinSpec.v)
   speaks of every valuation that satisfies a use, one of the environments
   joined, and the source. The transcribed join follows the compiler's
   n-way join (FlambdaJoinEnv.v, after types/env/join_env.ml), and an
   instance of it does not have the strict contract
   ([transcribed_join_not_strict_statement], FlambdaJoinEnvSpec.v;
   discrepancy T5-10). The compiler chooses the binary, n-way or checked
   join (types/join_levels.ml 60 to 127); binary is the default
   (driver/oxcaml_flags.ml 212). So [join_guarantees_on] takes as a
   parameter the runs: a property of a use, its index, a static
   environment and a valuation; no term is run.

   With every run, [join_guarantees_on] is the strict contract; with the
   runs of [values_are_read], it is the contract stated for the compiler's
   join; and it holds for fewer runs. A statement transfers it to the
   machine. For inputs of one shape, the transcribed join with a meet that
   has both contracts of a meet has the contract for the runs
   [run_with_values], where its answer passes [kept_defined_at_uses_b].
   The last two statements say when the handler of a [Let_cont] may be
   rewritten under the target of a join that has the contract. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec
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

(* This is [join_guarantees] (FlambdaJoinSpec.v), with its sixth part said
   only of the valuations that have the property [run] at a use. [run] may
   depend on the inputs, the target and the analysis, as in
   [values_are_read]. *)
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

(* With every run, it is the strict contract. *)
Definition join_guarantees_on_all_runs_statement : Prop :=
  ∀ (typing_env_well_formed : Typing_env.t -> Prop) (A : Type)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    join_guarantees_on (fun _ _ _ _ => True) typing_env_well_formed avoid
      inputs target analysis
    <-> join_guarantees typing_env_well_formed avoid inputs target analysis.

(* With the runs of [values_are_read] (FlambdaJoinSpec.v), it is the
   contract that that file states for the compiler's join
   ([join_guarantees_where_values_are_read]). *)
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

(* What holds for the runs [run] holds for the runs [run'] if, at each
   use, every run of [run'] is a run of [run]. *)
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

(* This is [join_guarantees_in_machine_statement] (FlambdaJoinSpec.v) for
   the contract on runs. It assumes the contract and
   [terms_in_scope_at_uses]. A state of the machine that satisfies a use and
   the source, through a valuation that has the property [run] at that use,
   then satisfies the target, through a valuation that keeps the values of
   the variables that the use or the source knows ([knows]). *)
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

(* If [model_join_with] (FlambdaJoinMeetSpec.v) returns an answer that
   passes [kept_defined_at_uses_b], then under the premises on the meet and
   on the inputs the answer has the contract for the runs [run_with_values]
   (FlambdaJoinInTermsSpec.v). *)
(* CR-someday mshinwell: [model_join_with_guarantees_on_statement] is not
   stated with both [uses_know_the_source] and [kept_defined_at_uses_b]
   dropped and nothing in their place. *)
Definition model_join_with_guarantees_on_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    meet_expanded_head_keeps mh ->
    (* CR-someday mshinwell: The model's meet, at the compiler's choices and
       at the depth and fuel that [model_meet_not_sound_in_range_statement]
       (FlambdaJoinMeetCarriedSpec.v) fixes, fails this premise, so this
       statement is not about [model_join]. *)
    meet_expanded_head_sound mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    (* CR-someday mshinwell: This premise leaves out the uses that Simplify
       gives its join where variables are bound between the fork and the
       application: such a use knows those variables too. *)
    uses_know_the_source inputs ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    (* CR-someday mshinwell: This premise leaves out the joins whose
       analysis keeps a variable that the source does not know and whose
       definition has no [Simple] at some use that is not bottom;
       [arms_shared_field_statement] (FlambdaJoinInTermsSpec.v) computes
       such a join. *)
    kept_defined_at_uses_b inputs analysis = true ->
    join_guarantees_on
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
      typing_env_invariant avoid inputs target analysis.

(* ======================================================================== *)
(* The handler of a continuation, under a join that has the contract        *)
(* ======================================================================== *)

(* This is [expr_refines_under] (FlambdaTypingEnvRefinementSpec.v), asked
   only from the states of the first expression that have [inv]. *)
Definition expr_refines_under_from (inv : state -> Prop)
    (tenv : Typing_env.t) (e e' : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    inv (State e vars conts statics hp rd) ->
    env_satisfies_strictly tenv statics vars ->
    refines (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

(* The runs of the handler have the property [run]: if a state that has
   [inv] is to run the handler and satisfies a use and the source through a
   valuation, that valuation is a run of [run] at that use. No statement of
   this folder gives [runs_had]. *)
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

(* This is [let_cont_handler_joined_statement] (FlambdaSimplifyUsesSpec.v)
   for the contract on runs, from the states that have a predicate [inv]
   that a step keeps. The join is of the environments made for the
   applications of the continuation in the body. The theorem assumes that
   the runs of the handler have the property [run] ([runs_had]). *)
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

(* This is the same statement from every state, with the conclusion of
   [let_cont_handler_joined_statement]: under the environment of the
   [Let_cont], with the handler rewritten under the target of the join. *)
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
