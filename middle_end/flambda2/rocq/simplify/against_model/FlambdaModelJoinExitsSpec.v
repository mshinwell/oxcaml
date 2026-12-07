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


(* These statements are about the model alone. They continue
   FlambdaModelJoinOnRunsSpec.v, where the body under a join is an
   application or a [Switch]; here the body of a [Let_cont] is any term, run
   alone. The main statement, [joined_exits_admit_statement], concludes
   [exits_admit] for the target of a join that has the contract for the
   runs with a property [run] ([join_guarantees_on]): from a good start in
   range with closed static code, at each exit by the continuation whose
   values have the handler's kinds and subkinds and bind its parameters, a
   run of the handler starts under the target.

   The main statement takes any source and use environments that hold
   ([source_shown], [uses_shown]). At an exit one valuation satisfies both
   the environment of the application and that of the [Let_cont]
   ([within]). The valuation of a use need only agree with it, after the
   parameters are bound, on the parameters and on the variables that the
   application knows ([agrees_at_use]); the contract of the join asks the
   valuation of the use to satisfy both the use and the source.

   Other statements take the environments that [handler_env] and [use_env]
   make, treat a handler without a join, including one put in the place of
   its one application, and give conditions for [run_with_values], the
   property of the runs for which the model's n-way join with a given meet
   is proved. README.md explains the term model; its paragraph "Which join
   and which meet" says which join is meant. The proofs are in
   FlambdaModelJoinExitsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaRunUnderSpec FlambdaClosuresSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinInTermsSpec FlambdaSimplifyHandlersSpec FlambdaSimplifyPassSpec.
From SimplifyAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The contract in the machine, at the variables of the source              *)
(* ======================================================================== *)

(* This is the contract on runs at a machine that binds the source
   variables that may occur in terms, under which a handler runs, rather
   than at one that binds those of the use as in
   [join_guarantees_on_in_machine_statement] (FlambdaModelJoinOnRunsSpec.v). *)
Definition join_guarantees_on_at_source_statement : Prop :=
  ∀ (run : Index.t -> Typing_env.t -> static_env -> env -> Prop)
    (typing_env_well_formed : Typing_env.t -> Prop) (A : Type)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (statics : static_env) (vars valuation : env),
    join_guarantees_on run typing_env_well_formed avoid inputs target
      analysis ->
    use_at inputs index use ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    run index use statics valuation ->
    bound_in_terms (source inputs) vars ->
    agrees_in_terms (source inputs) valuation vars ->
    bound_in_terms target vars
    ∧ ∃ valuation' : env,
        typing_env_satisfied_strictly statics valuation' target
        ∧ agrees_in_terms target valuation' vars
        ∧ agrees_on_known use valuation valuation'
        ∧ agrees_on_known (source inputs) valuation valuation'
        ∧ definitions_hold (Analysis.definitions_in_joined_envs analysis)
            index valuation valuation'
        ∧ definitions_hold
            (Analysis.canonical_definitions_at_normal_mode analysis) index
            valuation valuation'.

(* ======================================================================== *)
(* What is shown of the environments given to the join                      *)
(* ======================================================================== *)

(* The two valuations have the same lookup for each parameter and each
   variable that [tenv] knows. *)
Definition agrees_at_use (tenv : Typing_env.t) (params : list variable)
    (valuation valuation' : env) : Prop :=
  ∀ x : variable,
    knows tenv x ∨ among x params = true ->
    lookup x valuation' = lookup x valuation.

(* The source mentions only parameters and variables that the environment
   of each application knows, so that the valuation of a use can satisfy the
   source too. *)
Definition source_known (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (source : Typing_env.t) : Prop :=
  ∀ (application : Typing_env.t * list simple) (x : variable),
    application ∈ applications ->
    typing_env_mentions source x ->
    knows (fst application) x ∨ among x params = true.

(* The source holds where the handler is entered. If a valuation satisfies
   [tenv], the environment of the [Let_cont], and agrees with a machine that
   binds the variables that may occur in terms there, the same holds of the
   source once the parameters are bound to values of the handler's kinds
   and subkinds. *)
Definition source_shown (tenv : Typing_env.t) (params : list variable)
    (metadata : handler_metadata) (source : Typing_env.t) : Prop :=
  ∀ (statics : static_env) (vars valuation : env) (vs : list value)
    (handler_vars valuation' : env),
    bound_in_terms tenv vars ->
    typing_env_satisfied_strictly statics valuation tenv ->
    agrees_in_terms tenv valuation vars ->
    map kind_of_value vs = hm_params_kinds metadata ->
    values_of_subkinds statics vs (hm_params_subkinds metadata) = true ->
    bind_params params vs vars = Some handler_vars ->
    bind_params params vs valuation = Some valuation' ->
    typing_env_satisfied_strictly statics valuation' source
    ∧ bound_in_terms source handler_vars
    ∧ agrees_in_terms source valuation' handler_vars.

(* An environment made for a use holds of its application. For a valuation
   that starts the application, with the parameters bound to the values of
   the arguments, in range and of the handler's kinds and subkinds, some
   valuation that agrees with it ([agrees_at_use]) satisfies [use] and has
   [good_use]. That parameter says what the making of the environment shows
   of the valuation, for example that no name under a Get_tag relation holds
   an immediate, which the next meet needs. The values of an exit from a
   start in range are in range ([exit_in_range_statement],
   FlambdaModelExitsSpec.v). *)
Definition use_shown
    (good good_use : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable) (metadata : handler_metadata)
    (application : Typing_env.t * list simple) (use : Typing_env.t) : Prop :=
  ∀ (statics : static_env) (vars_use valuation : env) (vs : list value)
    (valuation' : env),
    starts good (fst application) statics vars_use valuation ->
    eval_simples vars_use (snd application) = Some vs ->
    map kind_of_value vs = hm_params_kinds metadata ->
    values_of_subkinds statics vs (hm_params_subkinds metadata) = true ->
    forallb value_in_range vs = true ->
    bind_params params vs valuation = Some valuation' ->
    ∃ valuation_use : env,
      agrees_at_use (fst application) params valuation' valuation_use
      ∧ typing_env_satisfied_strictly statics valuation_use use
      ∧ good_use use statics valuation_use.

(* Each application has a use of the join at its index, and that use holds
   of the application. *)
Definition uses_shown {A : Type}
    (good good_use : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable) (metadata : handler_metadata)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) : Prop :=
  ∀ (index : Index.t) (application : Typing_env.t * list simple),
    nth_error applications index = Some application ->
    ∃ use : Typing_env.t,
      use_at inputs index use
      ∧ use_shown good good_use params metadata application use.

(* Where a valuation is [good] at an application, a valuation of the use
   that agrees with it, parameters bound ([agrees_at_use]), has the property
   [run] at that use if it satisfies the use and the source and has
   [good_use] there. *)
Definition good_runs {A : Type}
    (good good_use : Typing_env.t -> static_env -> env -> Prop)
    (run : Index.t -> Typing_env.t -> static_env -> env -> Prop)
    (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) : Prop :=
  ∀ (index : Index.t) (application : Typing_env.t * list simple)
    (use : Typing_env.t) (statics : static_env)
    (valuation valuation' valuation_use : env) (vs : list value),
    nth_error applications index = Some application ->
    use_at inputs index use ->
    good (fst application) statics valuation ->
    bind_params params vs valuation = Some valuation' ->
    agrees_at_use (fst application) params valuation' valuation_use ->
    typing_env_satisfied_strictly statics valuation_use use ->
    good_use use statics valuation_use ->
    typing_env_satisfied_strictly statics valuation_use (source inputs) ->
    run index use statics valuation_use.

(* The exit statements assume that the target valuation has [good_h] when
   the conditions below hold for the application, use and target valuations.
   [target_good_always_statement] gives an instance. *)
(* CR-someday mshinwell: Nothing here gives the valuation of the target a
   value in range for each variable that the target knows, nor the property
   of Get_tag relations that the next meet needs, so these guarantees alone
   do not justify a second join that needs those properties. That needs a
   contract of the join that gives this property back for the valuation of
   the target. *)
Definition target_good {A : Type}
    (good good_use good_h : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) : Prop :=
  ∀ (index : Index.t) (application : Typing_env.t * list simple)
    (use : Typing_env.t) (statics : static_env)
    (valuation valuation' valuation_use valuation'' : env) (vs : list value),
    nth_error applications index = Some application ->
    use_at inputs index use ->
    good (fst application) statics valuation ->
    bind_params params vs valuation = Some valuation' ->
    agrees_at_use (fst application) params valuation' valuation_use ->
    typing_env_satisfied_strictly statics valuation_use use ->
    good_use use statics valuation_use ->
    typing_env_satisfied_strictly statics valuation'' target ->
    agrees_on_known use valuation_use valuation'' ->
    agrees_on_known (source inputs) valuation_use valuation'' ->
    definitions_hold (Analysis.definitions_in_joined_envs analysis) index
      valuation_use valuation'' ->
    definitions_hold (Analysis.canonical_definitions_at_normal_mode analysis)
      index valuation_use valuation'' ->
    good_h target statics valuation''.

(* ======================================================================== *)
(* The exits of a body, and a join                                          *)
(* ======================================================================== *)

(* Under its premises, [exits_admit] holds of the target of the join: at
   each exit of [body] by [k] that it covers, a run of the handler starts
   under the target. The exits are shown with a valuation that also
   satisfies [tenv] ([within]). *)
Definition joined_exits_admit_statement : Prop :=
  ∀ (good good_use good_h : Typing_env.t -> static_env -> env -> Prop)
    (run : Index.t -> Typing_env.t -> static_env -> env -> Prop)
    (well_formed : Typing_env.t -> Prop) (A : Type) (avoid : list variable)
    (tenv : Typing_env.t) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    (∀ vars : env,
       exits_shown (within good tenv vars) tenv body k metadata
         applications) ->
    source_shown tenv params metadata (source inputs) ->
    source_known params applications (source inputs) ->
    uses_shown good good_use params metadata applications inputs ->
    join_guarantees_on run well_formed avoid inputs target analysis ->
    good_runs good good_use run params applications inputs ->
    target_good good good_use good_h params applications inputs target
      analysis ->
    exits_admit good good_h tenv body k params metadata target.

(* [target_good] holds of [good_always], which every valuation has. *)
Definition target_good_always_statement : Prop :=
  ∀ (A : Type) (good good_use : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    target_good good good_use good_always params applications inputs target
      analysis.

(* [target_good] carries [within] of an outer environment through the join,
   if every variable that the outer environment mentions is known to the
   source and to each application and is not a parameter. A handler that
   applies an outer continuation needs this. *)
Definition within_target_good_statement : Prop :=
  ∀ (A : Type)
    (good good_use good_h : Typing_env.t -> static_env -> env -> Prop)
    (outer : Typing_env.t) (vars_outer : env) (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    (∀ x : variable, typing_env_mentions outer x -> knows (source inputs) x) ->
    (∀ (application : Typing_env.t * list simple) (x : variable),
       application ∈ applications ->
       typing_env_mentions outer x ->
       knows (fst application) x) ->
    (∀ x : variable, typing_env_mentions outer x -> among x params = false) ->
    target_good good good_use good_h params applications inputs target
      analysis ->
    target_good (within good outer vars_outer) good_use
      (within good_h outer vars_outer) params applications inputs target
      analysis.

(* ======================================================================== *)
(* The environments that the model makes are shown                          *)
(* ======================================================================== *)

Definition handler_env_source_shown_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list variable)
    (metadata : handler_metadata) (source : Typing_env.t),
    handler_env tenv params metadata = Some source ->
    source_shown tenv params metadata source.

(* If each use is what [use_env] makes of its application, for some scope,
   the uses hold of the applications, with [good_always] as [good_use]. *)
Definition use_env_uses_shown_statement : Prop :=
  ∀ (A : Type) (good : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable) (metadata : handler_metadata)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A),
    Forall2
      (fun application use =>
         ∃ scope : Typing_env.t,
           use_env scope (fst application) params metadata (snd application)
           = Some (snd use))
      applications (uses inputs) ->
    uses_shown good good_always params metadata applications inputs.

(* So [joined_exits_admit_statement] holds of a join of the environments
   that [handler_env] and [use_env] make. *)
Definition joined_exits_admit_of_use_env_statement : Prop :=
  ∀ (good good_h : Typing_env.t -> static_env -> env -> Prop)
    (run : Index.t -> Typing_env.t -> static_env -> env -> Prop)
    (well_formed : Typing_env.t -> Prop) (A : Type) (avoid : list variable)
    (tenv : Typing_env.t) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    (∀ vars : env,
       exits_shown (within good tenv vars) tenv body k metadata
         applications) ->
    handler_env tenv params metadata = Some (source inputs) ->
    source_known params applications (source inputs) ->
    Forall2
      (fun application use =>
         ∃ scope : Typing_env.t,
           use_env scope (fst application) params metadata (snd application)
           = Some (snd use))
      applications (uses inputs) ->
    join_guarantees_on run well_formed avoid inputs target analysis ->
    good_runs good good_always run params applications inputs ->
    target_good good good_always good_h params applications inputs target
      analysis ->
    exits_admit good good_h tenv body k params metadata target.

(* ======================================================================== *)
(* No join                                                                  *)
(* ======================================================================== *)

(* This is what is shown of an environment for a handler made with meets
   and no join (in Simplify, the parameters at the unknown types of their
   subkinds). It is [source_shown] where the start also has [good_start],
   the values are in range, and the valuation of [target] need only agree
   with the first valuation after the parameters are bound
   ([agrees_at_use]) and has [good_target]. *)
Definition target_shown (good_start good_target : static_env -> env -> Prop)
    (tenv : Typing_env.t) (params : list variable)
    (metadata : handler_metadata) (target : Typing_env.t) : Prop :=
  ∀ (statics : static_env) (vars valuation : env) (vs : list value)
    (handler_vars valuation' : env),
    bound_in_terms tenv vars ->
    typing_env_satisfied_strictly statics valuation tenv ->
    agrees_in_terms tenv valuation vars ->
    good_start statics valuation ->
    map kind_of_value vs = hm_params_kinds metadata ->
    values_of_subkinds statics vs (hm_params_subkinds metadata) = true ->
    forallb value_in_range vs = true ->
    bind_params params vs vars = Some handler_vars ->
    bind_params params vs valuation = Some valuation' ->
    bound_in_terms target handler_vars
    ∧ ∃ valuation_target : env,
        agrees_at_use tenv params valuation' valuation_target
        ∧ typing_env_satisfied_strictly statics valuation_target target
        ∧ agrees_in_terms target valuation_target handler_vars
        ∧ good_target statics valuation_target.

(* An environment that holds as a source holds as a target, through the
   first valuation with the parameters bound. *)
Definition source_shown_target_shown_statement : Prop :=
  ∀ (good_start : static_env -> env -> Prop) (tenv : Typing_env.t)
    (params : list variable) (metadata : handler_metadata)
    (source : Typing_env.t),
    source_shown tenv params metadata source ->
    target_shown good_start (fun _ _ => True) tenv params metadata source.

(* Several applications and no join: if the exits are shown and the
   handler's environment is shown ([target_shown]), [exits_admit] holds of
   that environment. The last two premises link [good] to [good_start] and
   [good_target] to [good_h]. *)
Definition unjoined_exits_admit_statement : Prop :=
  ∀ (good good_h : Typing_env.t -> static_env -> env -> Prop)
    (good_start good_target : static_env -> env -> Prop)
    (tenv : Typing_env.t) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple))
    (target : Typing_env.t),
    (∀ vars : env,
       exits_shown (within good tenv vars) tenv body k metadata
         applications) ->
    target_shown good_start good_target tenv params metadata target ->
    (∀ (application : Typing_env.t * list simple) (statics : static_env)
       (valuation : env),
       application ∈ applications ->
       good (fst application) statics valuation ->
       good_start statics valuation) ->
    (∀ (application : Typing_env.t * list simple) (statics : static_env)
       (valuation valuation' valuation_target : env) (vs : list value),
       application ∈ applications ->
       good (fst application) statics valuation ->
       bind_params params vs valuation = Some valuation' ->
       agrees_at_use tenv params valuation' valuation_target ->
       typing_env_satisfied_strictly statics valuation_target target ->
       good_target statics valuation_target ->
       good_h target statics valuation_target) ->
    exits_admit good good_h tenv body k params metadata target.

(* Here one application has its handler put in its place. The handler then
   runs under the variables of the application with the parameters bound,
   so what must be shown is [application_starts] (FlambdaModelExitsSpec.v),
   not a statement about the exits of the body. What the model states of one
   application ([application_admits], FlambdaSimplifyPassSpec.v) gives it;
   [use_env] has that property (FlambdaSimplifyUsesSpec.v). *)
Definition application_admits_starts_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable) (metadata : handler_metadata)
    (tenv_use : Typing_env.t) (args : list simple) (target : Typing_env.t),
    application_admits params metadata tenv_use args target ->
    application_starts good good_always params metadata tenv_use args target.

(* ======================================================================== *)
(* The valuations in range have the property of the runs                    *)
(* ======================================================================== *)

(* If the static environment is valid and [known_in_range] holds (it is in
   range, and each variable that the use knows has a value in range;
   FlambdaModelExitsSpec.v), [run_with_values] holds: the property of the
   runs for which the model's n-way join is proved
   (FlambdaJoinInTermsSpec.v). *)
Definition known_in_range_run_statement : Prop :=
  ∀ (use : Typing_env.t) (statics : static_env) (valuation : env),
    statics_valid statics ->
    known_in_range use statics valuation ->
    run_with_values use statics valuation.

(* So [good_runs] holds at [run_with_values] if [good_use] gives a valid
   static environment and [known_in_range]. *)
Definition good_runs_in_range_statement : Prop :=
  ∀ (A : Type) (good good_use : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A),
    (∀ (use : Typing_env.t) (statics : static_env) (valuation : env),
       good_use use statics valuation ->
       statics_valid statics ∧ known_in_range use statics valuation) ->
    good_runs good good_use
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use) params
      applications inputs.
