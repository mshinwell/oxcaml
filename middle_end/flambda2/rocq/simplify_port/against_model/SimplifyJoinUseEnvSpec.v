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

(* THE ENVIRONMENT OF A USE OF A CONTINUATION: two statements about
   Join_points.v of Simplify.

   1. A SECOND STATEMENT OF THE LOOP [add_equations_on_params] (the
      first is in SimplifyJoinEquationsSpec.v). Under the premises of
      the first and ONE MORE THING ASKED OF THE CALLS OF THE LOOP
      ([loop_adds_no_name]: the environment that each meet and each
      equation of the loop answers knows no name that the one given
      did not), IF THE LOOP RETURNS, the environment returned reads as
      an environment that has [equations_added], as the first
      statement says, AND KNOWS NO NAME THAT THE ONE GIVEN DID NOT
      ([no_new_name]). The model's statement of the join of
      environments is for uses that know the variables of the source
      and no other; so the theorem about a handler has to have this of
      each use.
      WHY IT IS A PREMISE AND NO CONTRACT: it is known false of some
      meets. A meet of several cases, under the flag of the n-way
      join, defines variables that exist only in types (the head of
      SimplifyTypingEnvContractsSpec.v, 2). A loop with such a meet
      is shut out.

   2. THE STATEMENT OF [compute_use_env_with_ids], which makes the
      environment of a use: from the environment recorded with the
      use, it sets the replay history, defines the parameters of the
      continuation ([DE.define_parameters], SimplifyJoinDefineSpec.v)
      and gives each the type of its argument (the loop). Under the
      readings, the eight groups of contracts that it shows and ALL
      THE PREMISES OF THE STATEMENT: if the use reads as the
      environment [tenv_use] and the arguments [args], and the
      parameters as [params] and [kinds], then, IF THE FUNCTION
      RETURNS, the typing environment of the environment returned
      reads as an environment [tenv'] of the model that has
      [use_made]: it keeps [tenv_use]; THE NAMES THAT IT KNOWS ARE
      THOSE OF [tenv_use] AND THE PARAMETERS, AND NO OTHER; the
      simples that may occur in terms are those that could and the
      parameters; and it is SHOWN OF THE USE ([use_shown],
      FlambdaModelJoinExitsSpec.v), for a handler whose kinds and
      subkinds are [kinds]: where a run starts at the use with a
      valuation that is [good], and the parameters are bound to the
      values of the arguments, which are in range and of the kinds
      and subkinds, some valuation agrees with that one on what
      [tenv_use] knew and on the parameters, satisfies [tenv']
      strictly and has [use_good].

   [use_good] HAS THREE PARTS: the static environment is valid; no
   name under a [Get_tag] relation of the environment holds an
   immediate; and every variable that the environment knows has a
   value in range AND what every symbol is bound to is in range
   ([known_in_range], FlambdaModelExitsSpec.v). The first two are
   what the claims of a meet suppose of a valuation.
   The first and the third give the property [run_with_values] of
   the model's join (FlambdaJoinInTermsSpec.v), by
   FlambdaModelJoinExitsSpec.known_in_range_run_statement; they are
   not that property, and the third asks more of numbers than it
   does. (The join also asks that the valuation satisfies the source:
   that is in the statements of the exits, not here.) The property
   [good] of the statement is any property that gives [use_good].

   WHAT NO CONTRACT COVERS IS A PREMISE THAT THE STATEMENT SHOWS:
   - [use_inputs_fit]: the environment of the use fits; the
     parameters are distinct and it knows none of them; the arguments
     may occur in terms under it; and the type of each argument fits
     it and is of the kind of its parameter;
   - [use_asks]: WHAT IS ASKED OF THE CALLS. IT IS NO RECORD OF ONE
     RUN: wherever the call that sets the replay history returns, and
     from what it returns wherever the definition of the parameters
     returns, the loop from that environment is asked [loop_asks]
     (SimplifyJoinEquationsSpec.v) and [loop_adds_no_name]. It does
     not say that a call returns.

   REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
   STATED COVERAGE AND CONDITIONS: each of them assumes [equation_terms]
   of [environments] (coverage and conditions: the input environment,
   which fits, with its one variable in its own cache, the name and the
   type of the equation, and a faithful reading of the modes of the
   environment answered), which fails as specified in its entry
   (README.md, the section CLAIMS THAT DO NOT HOLD OF THE COMPILER). A
   reading outside an entry's coverage and conditions is not classified
   by that entry; another entry may still apply.

   ON RUNS: reach not shown. The table of reach (a count outside this
   tree, version 8, 27 November 2026) has no row for these two functions.
   (No run of Simplify on a term is recorded in which the premises
   hold together. What was checked, on states that the tester built:
   selected projections of some premises, as they were observed
   there, one at a time; no premise that is over every fuel and
   state is validated by it. OUTSIDE, by the premises: a use
   whose arguments have types that are not aliases of simples, as
   the use that a call records for its exception continuation has,
   and for its return continuation where the result types of the
   callee are not known and the callee returns at least one value;
   a loop with a meet that defines a variable that exists only in
   types.)

   NOT SAID: that the function returns. NOR AT WHICH KIND [tenv'] HAS
   EACH PARAMETER (the model's join asks that the source and a use
   have a name at one kind; no claim about [TE.add_definition] says
   the kind). Nothing is said of the other fields of the downwards
   environment, nor of the identifier and the kind of the use, which
   the function returns with the environment.
   THE LIMITS of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   The proofs are in SimplifyJoinUseEnvProofs.v. This file follows no
   file of the compiler; [loop_adds_no_name] names, in their order,
   the calls of the loop in the Rocq text of Simplify (Join_points.v
   389 to 437), as [loop_asks] does, and [use_asks] two calls of
   [compute_use_env_with_ids] (Join_points.v 453 to 455; the OCaml
   original: simplify/join_points.ml 305 to 315).

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env
  SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Bound_parameter Bound_parameters
  Downwards_env Flambda2_types Flambda_kind Name One_continuation_use
  Or_bottom Replay_history.
From SimplifyPortAgainstModel Require Export SimplifyJoinEquationsSpec
  SimplifyJoinDefineSpec SimplifyJoinUseEnvContractsSpec
  FlambdaModelJoinExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. No name becomes known: the second statement of the loop               *)
(* ======================================================================== *)

(* The second environment knows, at any name mode, no name that the
   first did not. *)
Definition no_new_name (tenv tenv' : Typing_env.t) : Prop :=
  forall n : name,
    Typing_env.mem None tenv' n = true -> Typing_env.mem None tenv n = true.

(* NO CONTRACT: TWO PREMISES ABOUT ONE CALL, in the form of
   [meet_keeps] and [equation_keeps]
   (SimplifyTypingEnvContractsSpec.v). KNOWN FALSE OF SOME MEETS (the
   head of that file, 2). What this meet answers knows no name that
   the environment given did not, for every reading of the two. *)
Definition meet_adds_no_name (R : readings) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) : Prop :=
  if_returns (T.meet te ty1 ty2)
    (fun answer =>
       forall (ty : T.t) (te' : T.Typing_env.t) (tenv tenv' : Typing_env.t),
         answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
         env_reads R te tenv ->
         env_reads R te' tenv' ->
         no_new_name tenv tenv').

(* The same of what this equation answers. *)
Definition equation_adds_no_name (R : readings) (te : T.Typing_env.t)
    (nm : SimplifyPort.decl.Name.t) (ty : T.t) : Prop :=
  if_returns (T.Typing_env.add_equation te nm ty)
    (fun te' =>
       forall tenv tenv' : Typing_env.t,
         env_reads R te tenv ->
         env_reads R te' tenv' ->
         no_new_name tenv tenv').

(* WHAT IS ASKED OF THE CALLS OF THE LOOP, ONE THING MORE: A PREMISE,
   NOT COVERED BY A CONTRACT. It follows the loop as [loop_asks]
   does (SimplifyJoinEquationsSpec.v), and IS NO RECORD OF ONE RUN:
   wherever a call of the loop returns, the meet and the equation
   that follow are asked [meet_adds_no_name] and
   [equation_adds_no_name], and the calls after them are asked from
   whatever they return. It does not say that a call returns. *)
Fixpoint loop_adds_no_name (R : readings) (te : T.Typing_env.t)
    (params : list SimplifyPort.decl.Bound_parameter.t) (tys : list T.t)
    {struct params} : Prop :=
  match params, tys with
  | param :: params, ty :: tys =>
    let step :=
      fun (te1 : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t)
        (ty1 : T.t) =>
        equation_adds_no_name R te1 nm ty1
        /\ if_returns (T.Typing_env.add_equation te1 nm ty1)
             (fun te' => loop_adds_no_name R te' params tys)
    in
    if_returns (SimplifyPort.decl.Bound_parameter.name param)
      (fun nm =>
         if_returns (SimplifyPort.decl.Bound_parameter.kind param)
           (fun ks =>
              if_returns (K.With_subkind.has_useful_subkind_info ks)
                (fun useful =>
                   if useful
                   then
                     if_returns (K.With_subkind.kind ks)
                       (fun raw_kind =>
                          if_returns (T.Typing_env.machine_width te)
                            (fun width =>
                               if_returns
                                 (T.unknown_with_subkind None width ks)
                                 (fun ty_kind =>
                                    meet_adds_no_name R te ty_kind ty
                                    /\ if_returns (T.meet te ty_kind ty)
                                         (fun answer =>
                                            match answer with
                                            | SimplifyPort.decl.Or_bottom
                                              .Bottom =>
                                              if_returns (T.bottom raw_kind)
                                                (fun ty_bottom =>
                                                   step te nm ty_bottom)
                                            | SimplifyPort.decl.Or_bottom.Ok
                                                (meet_ty, te1) =>
                                              step te1 nm meet_ty
                                            end))))
                   else step te nm ty)))
  | _, _ => True
  end.

Definition add_equations_on_params_names_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    environments R (name_of J) (subkind_of X) ->
    parameters R X J ->
    forall (te : T.Typing_env.t) (is_recursive : bool)
      (params' : SimplifyPort.decl.Bound_parameters.t) (tys : list T.t)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (args : list simple),
      env_reads R te tenv ->
      params_read X J params' params kinds ->
      arg_types_read R tys args ->
      equations_inputs_fit R tenv params kinds tys ->
      loop_asks R te (params_of J params') tys ->
      loop_adds_no_name R te (params_of J params') tys ->
      if_returns
        (SimplifyPort.Join_points.add_equations_on_params te is_recursive
           params' tys)
        (fun te' =>
           exists tenv' : Typing_env.t,
             env_reads R te' tenv'
             /\ equations_added tenv params kinds args tenv'
             /\ no_new_name tenv tenv').

(* ======================================================================== *)
(* 2. The environment of a use                                              *)
(* ======================================================================== *)

(* WHAT IS SAID OF THE VALUATION OF A USE: the static environment is
   valid; no name under a [Get_tag] relation of the environment holds
   an immediate in the valuation
   (FlambdaModelTagsSpec.tags_of_blocks); and every variable that the
   environment knows has, in it, a value in range, as has what every
   symbol is bound to (FlambdaModelExitsSpec.known_in_range). The
   first two are what the claims of a meet suppose. The first and the
   third give the property [run_with_values] of the runs for which
   the model's join is proved
   (FlambdaModelJoinExitsSpec.known_in_range_run_statement); the third
   asks more of numbers than that property does. *)
Definition use_good : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    statics_valid statics
    /\ tags_of_blocks valuation tenv
    /\ known_in_range tenv statics valuation.

(* THE PREMISES ON THE INPUTS. The environment of the use fits; the
   parameters are distinct, and it knows none of them; each argument
   may occur in terms under it; and each type, as it reads, fits it
   and is of the kind of the parameter at its place (so there are as
   many types as parameters). *)
Definition use_inputs_fit (R : readings) (tenv_use : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (args : list simple) (tys : list T.t) : Prop :=
  typing_env_fits tenv_use
  /\ NoDup params
  /\ Forall (fun x => Typing_env.mem None tenv_use (Name_var x) = false)
       params
  /\ Forall
       (fun s =>
          Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
            tenv_use s
          = true)
       args
  /\ Forall2
       (fun ty k =>
          forall t : flambda_type,
            type_reads R ty t -> type_fits tenv_use t /\ kind t = fst k)
       tys kinds.

(* WHAT IS ASKED OF THE CALLS: A PREMISE, NOT COVERED BY A CONTRACT.
   IT IS NO RECORD OF ONE RUN. Wherever [DE.with_replay_history]
   returns on the environment of the use, and wherever
   [DE.define_parameters] then returns on what it returned, the loop
   over the parameters and the types of the use, from the typing
   environment of that environment, is asked [loop_asks]
   (SimplifyJoinEquationsSpec.v) and [loop_adds_no_name]. It does not
   say that a call returns. *)
Definition use_asks (R : readings) (X : expr_readings) (J : join_readings)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (use : SimplifyPort.decl.One_continuation_use.t) : Prop :=
  if_returns
    (SimplifyPort.decl.Downwards_env.with_replay_history replay
       (SimplifyPort.env.One_continuation_use.env (ocu_text X use)))
    (fun denv1 =>
       if_returns
         (SimplifyPort.decl.Downwards_env.define_parameters false denv1
            params')
         (fun denv2 =>
            loop_asks R (denv_typing_env X denv2) (params_of J params')
              (SimplifyPort.env.One_continuation_use.arg_types
                 (ocu_text X use))
            /\ loop_adds_no_name R (denv_typing_env X denv2)
                 (params_of J params')
                 (SimplifyPort.env.One_continuation_use.arg_types
                    (ocu_text X use)))).

(* WHAT THE FUNCTION MAKES OF THE ENVIRONMENT OF A USE. [tenv'] keeps
   [tenv_use] ([typing_env_kept],
   rocq/types/meet/FlambdaMeetKeepsSpec.v). It knows, at any name
   mode, the names that [tenv_use] knows and the parameters, and no
   other. The simples that may occur in terms are those that could
   and the parameters. And it is shown of the use, with the property
   [use_good], for every handler whose parameters have the kinds and
   the subkinds [kinds] ([use_shown], FlambdaModelJoinExitsSpec.v). *)
Definition use_made (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv_use : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (tenv' : Typing_env.t) : Prop :=
  typing_env_kept tenv_use tenv'
  /\ (forall n : name,
        Typing_env.mem None tenv' n = true <->
        (exists x : variable, In x params /\ n = Name_var x)
        \/ Typing_env.mem None tenv_use n = true)
  /\ (forall s : simple,
        Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
          tenv' s
        = true <->
        (exists x : variable, In x params /\ s = Var x)
        \/ Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
             tenv_use s
           = true)
  /\ forall metadata : handler_metadata,
       hm_params_kinds metadata = map fst kinds ->
       hm_params_subkinds metadata = map snd kinds ->
       use_shown good use_good params metadata (tenv_use, args) tenv'.

Definition compute_use_env_with_ids_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    environments R (name_of J) (subkind_of X) ->
    parameters R X J ->
    definitions R (name_of J) (var_of J) kind_of ->
    parameter_variables J ->
    denv_texts X ->
    folds ->
    use_texts X ->
    use_denv_texts X ->
    forall good : Typing_env.t -> static_env -> env -> Prop,
      (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
         good tenv statics valuation -> use_good tenv statics valuation) ->
      forall (replay : option (SimplifyPort.decl.Replay_history.t * bool))
        (is_recursive : bool)
        (params' : SimplifyPort.decl.Bound_parameters.t)
        (use : SimplifyPort.decl.One_continuation_use.t)
        (tenv_use : Typing_env.t) (args : list simple)
        (params : list variable)
        (kinds : list (flambda_kind * param_subkind)),
        use_reads R X use (tenv_use, args) ->
        params_read X J params' params kinds ->
        use_inputs_fit R tenv_use params kinds args
          (SimplifyPort.env.One_continuation_use.arg_types (ocu_text X use)) ->
        use_asks R X J replay params' use ->
        if_returns
          (SimplifyPort.Join_points.compute_use_env_with_ids replay
             is_recursive params' use)
          (fun '(T3 denv' _ _) =>
             exists tenv' : Typing_env.t,
               env_reads R (denv_typing_env X denv') tenv'
               /\ use_made good tenv_use params kinds args tenv').
