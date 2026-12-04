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


(* A join that has the contract on runs, at the exits of any body: the
   exits of a term by a continuation give its handler the target of
   the join.

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. It
   moves to the model after the model's stage 140 has landed, with
   FlambdaModelJoinOnRunsSpec.v, which it continues, and with
   FlambdaModelExitsSpec.v, which holds the definitions of the exits
   ([starts], [exits_shown], [within], [exits_admit],
   [application_starts]).

   This file is to be reviewed: the eight definitions and the twelve
   statements. FlambdaModelJoinOnRunsSpec.v states the handler under a
   join for a body that is an application or a [Switch]. Here the body
   is any term, run alone, and no term is rewritten.

   No function that makes an environment is named in the first
   statements. The source of the join and the environments of its uses
   are any environments of which two things are shown: the source
   holds where the environment of the [Let_cont] holds, with the
   parameters bound ([source_shown]); the environment made for an
   application holds of the valuation of that application, with the
   parameters bound to the values of the arguments ([uses_shown]). The
   model's [handler_env] and [use_env] make such environments
   ([handler_env_source_shown_statement],
   [use_env_uses_shown_statement]).

   The valuation of a use. An environment made for a use is made with
   meets, and a meet may define a variable that exists only in types.
   Satisfaction alone does not ask a value of such a variable; a
   property asked of the valuation of the use may ([known_in_range]
   asks one of every variable that the environment knows). So the
   valuation of a use NEED NOT BE the valuation of the application
   with the parameters bound: it is one that agrees with it on the
   variables that the environment of the application knows and on
   the parameters ([agrees_at_use]). [uses_shown] asks for such a
   valuation, and the property of the runs and the property of the
   target are asked of it. What else the making of the environment
   shows of that valuation is a property [good_use], a parameter: so
   that the names under a relation of the tag hold no immediate in
   it, which a claim about a meet gives back and the next meet needs.
   For it to satisfy the source too, the source is to mention only
   variables that each application's environment knows, or
   parameters ([source_known]).

   ONE valuation is asked at an exit, and it is to satisfy the
   environment of the application and the environment where the
   continuation is bound ([within]): the contract of a join is of such
   a valuation (FlambdaJoinSpec.v, [join_admits_use]), and that a use
   entails the source is not to be had (the CR there). The property of
   the runs is asked of a valuation that agrees with that one,
   parameters bound ([agrees_at_use]), as said above.

   What this gives, and what it does not. The statements are true
   with the runs and the properties [good] as parameters. Today they
   are discharged for no join that learns anything where the body
   binds a variable: what is proved of the transcribed join
   ([model_join_with_guarantees_on_statement]) is for uses that know
   the variables of the source and no other, AND WHERE THE ANSWER
   PASSES A TEST ([kept_defined_at_uses_b]), which a join of such
   uses can fail (FlambdaJoinInTermsSpec.v,
   [arms_shared_field_statement]). THAT JOIN IS THE TRANSCRIBED JOIN
   WITH A MEET THAT IS GIVEN and has its two contracts: it is not
   the model's join with the model's meet, and nothing here is of
   the compiler's join. (WHICH JOIN: the transcribed join is the
   model's text of the compiler's N-WAY join. The compiler's default
   is the BINARY join, of which the model has no text; it makes the
   n-way join where the flag for the join algorithm says n-way, and
   beside the binary join where it says checked. The head of
   FlambdaModelJoinOnRunsSpec.v names the lines.)
   Of the valuation of the target the contract gives no property but
   that it satisfies the target, that it agrees with the valuation of
   the use on what the use and the source know, and that the
   definitions of the two maps of the analysis hold in it: any other
   is the premise [target_good]. SO THESE ARE NOT GIVEN: that the
   valuation of the target gives a value to every variable that the
   target knows (a variable that the join brings in from the uses
   under its own name is not of the source and need have no
   definition: the head of FlambdaModelJoinInRangeSpec.v; whether a
   meet of the join can define a variable of the target too is not
   known here); that those values
   are in range; that no name under a relation of the tag holds an
   immediate in it, which the next meet needs.
   What it would take: the join for uses that know more than the
   source, and a contract that gives the property back for the
   valuation of the target, so that a second join may follow the
   first.

   Not here either: a recursive handler (an application of the
   continuation inside its own handler is no exit of the body); and
   the uses that are satisfied only with the exemption of the names
   that hold poison (every valuation here satisfies its environment
   strictly; the CR at [join_admits_use], FlambdaJoinSpec.v).

   The runs of the transcribed join. What is proved of it is for the
   runs [run_with_values] (FlambdaJoinInTermsSpec.v): the static
   environment is valid, every variable that the use knows has a
   value, and the blocks that those variables and the symbols hold
   have tags in range. The last two are had of a valuation that the
   way up keeps in range where the use knows ([known_in_range],
   FlambdaModelExitsSpec.v): the last two statements. Nothing here
   gives that property of the valuation of the target. For the
   environment of a use to have it, the values of the arguments have
   to be in range: [use_shown] and [target_shown] suppose it, and at
   an exit from a start in range they are
   (FlambdaModelExitsSpec.exit_in_range_statement).

   Nothing is assumed beyond the premises of each statement. The
   proofs are in FlambdaModelJoinExitsProofs.v, which needs no
   review.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaRunUnderSpec FlambdaClosuresSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinInTermsSpec FlambdaSimplifyHandlersSpec FlambdaSimplifyPassSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The contract in the machine, at the variables of the source              *)
(* ======================================================================== *)

(* [join_guarantees_on_in_machine_statement]
   (FlambdaModelJoinOnRunsSpec.v) is of a machine that has the
   variables of the use. A handler runs under the variables of the
   place where it is defined, with its parameters bound: those of the
   source. If a valuation satisfies a use and the source and has the
   property of the runs, and the machine binds the variables that may
   occur in terms in the source and agrees with the valuation on
   them, the machine satisfies the target, through a valuation that
   agrees with the first on what the use and the source know, and for
   which the definitions of the analysis hold. Nothing is asked of
   the scopes of the use. *)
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

(* The second valuation gives the variables that the environment
   knows, and the parameters, what the first gives them. *)
Definition agrees_at_use (tenv : Typing_env.t) (params : list variable)
    (valuation valuation' : env) : Prop :=
  ∀ x : variable,
    knows tenv x ∨ among x params = true ->
    lookup x valuation' = lookup x valuation.

(* The source mentions only variables that the environment of each
   application knows, or parameters. *)
Definition source_known (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (source : Typing_env.t) : Prop :=
  ∀ (application : Typing_env.t * list simple) (x : variable),
    application ∈ applications ->
    typing_env_mentions source x ->
    knows (fst application) x ∨ among x params = true.

(* The source holds where the handler is entered: where a valuation
   satisfies the environment of the [Let_cont] through the variables
   of the machine, the valuation and the variables, each with the
   parameters bound to values of the kinds and subkinds of the
   handler, satisfy the source so. *)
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

(* An environment made for a use holds of its application: for a
   valuation that starts the application, with the parameters bound to
   the values of the arguments, which are in range and of the kinds
   and subkinds of the handler, a valuation that agrees with it on
   what the environment of the application knows and on the parameters
   satisfies the environment and has the property [good_use]. (The
   values of an exit from a start in range are in range:
   FlambdaModelExitsSpec.exit_in_range_statement.) *)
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

(* Each application has a use of the join at its index, and that
   environment holds of the application. *)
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

(* Where a valuation is good at an application, a valuation of the
   use (one that agrees with it, parameters bound, on what the
   environment of the application knows and on the parameters) has
   the property of the runs at the environment made for that
   application, IF it satisfies that environment and the source and
   has [good_use] of that environment. *)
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

(* What the contract gives of the valuation of the target gives the
   property [good_h] of it: the valuation satisfies the target, agrees
   with the valuation of the use (which satisfies the use and has
   [good_use]) on what the use and the source know, and the
   definitions of the analysis hold. (The contract gives no more: so
   this is a premise, true of [good_always].) *)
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

(* The exits of any body by [k] give the handler the target of a join
   that has the contract on runs. The exits are shown of the
   applications recorded, each with one valuation that also satisfies
   the environment of the [Let_cont] and agrees in terms with the
   variables there ([within]); the source and the uses of the join
   are shown, and the source mentions only variables that the
   environment of each application knows, or parameters; the target
   has the guarantees for the runs; the good valuations have the
   property of the runs; and what the contract gives of the valuation
   of the target gives [good_h]. Then at every exit by [k] the
   variables of the start, with the parameters bound to the values of
   the exit, start the handler under the target. *)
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

(* [target_good] holds of the property that every valuation has. *)
Definition target_good_always_statement : Prop :=
  ∀ (A : Type) (good good_use : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    target_good good good_use good_always params applications inputs target
      analysis.

(* What is kept from an outer place goes through the join: if every
   variable that the outer environment mentions is known to the
   source and to each application and is no parameter, the valuation
   of the target satisfies
   the outer environment and agrees in terms with the outer
   variables where the valuation of the application does. (A handler
   that applies an outer continuation is to start so.) *)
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

(* Each use is what [use_env] makes of an application, for some
   scope. *)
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

(* So the statement of the exits holds of a join of the environments
   that the model makes. *)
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

(* An environment for a handler that is made with meets (in Simplify,
   the parameters at the unknown types of their subkinds): where a
   valuation that has [good_start] satisfies the environment of the
   [Let_cont] through the variables of the machine, the variables,
   with the parameters bound to values in range, of the kinds and
   subkinds of the handler, satisfy it through a valuation that agrees
   with the first, parameters bound, on what the environment of the
   [Let_cont] knows and on the parameters, and that has
   [good_target]. *)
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

(* An environment that is shown as a source is shown so: the valuation
   is the first, parameters bound, and nothing more is said of it. *)
Definition source_shown_target_shown_statement : Prop :=
  ∀ (good_start : static_env -> env -> Prop) (tenv : Typing_env.t)
    (params : list variable) (metadata : handler_metadata)
    (source : Typing_env.t),
    source_shown tenv params metadata source ->
    target_shown good_start (fun _ _ => True) tenv params metadata source.

(* Several applications and no join made: the handler is given an
   environment that holds where the environment of the [Let_cont]
   holds, with the parameters bound ([target_shown]). Every exit by
   [k] starts the handler under it. The two last premises say that a
   valuation that is good at an application has [good_start], and
   that the valuation which satisfies the environment of the handler
   and has [good_target] has [good_h]. *)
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

(* One application, whose handler is put in the place of it: the
   handler is given an environment made from that of the application,
   and runs under the variables of the application with the
   parameters bound, which the variables of the [Let_cont] do not
   have. So what is to be shown is of the application
   ([application_starts], FlambdaModelExitsSpec.v), not of the exits
   of the body. What the model states of one application
   (FlambdaSimplifyPassSpec.application_admits, which [use_env] has:
   FlambdaSimplifyUsesSpec.use_env_satisfied_statement) gives it. *)
Definition application_admits_starts_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable) (metadata : handler_metadata)
    (tenv_use : Typing_env.t) (args : list simple) (target : Typing_env.t),
    application_admits params metadata tenv_use args target ->
    application_starts good good_always params metadata tenv_use args target.

(* ======================================================================== *)
(* The valuations in range have the property of the runs                    *)
(* ======================================================================== *)

(* A valuation that gives every variable that the use knows a value
   in range, under a static environment in range ([known_in_range],
   FlambdaModelExitsSpec.v), has the property of the runs for which
   the transcribed join is proved ([run_with_values],
   FlambdaJoinInTermsSpec.v), if the static environment is valid:
   every variable that the use knows has a value, and every block
   that a [Simple] of those variables, or a symbol, holds has a tag
   in range. *)
Definition known_in_range_run_statement : Prop :=
  ∀ (use : Typing_env.t) (statics : static_env) (valuation : env),
    statics_valid statics ->
    known_in_range use statics valuation ->
    run_with_values use statics valuation.

(* So the premise [good_runs] of the statements of the exits is had
   for those runs, if the property of the valuation of a use says
   that the static environment is valid and that the valuation is in
   range where the use knows. *)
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
