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

(* THE ENVIRONMENT OF A HANDLER FOR ONE INLINABLE USE: a statement of
   [compute_handler_env] of Simplify (Join_points.v), which makes the
   environment under which the handler of a continuation is
   simplified.

   WHICH CASE. THE CONTINUATION IS NOT RECURSIVE AND HAS ONE USE, WHICH
   IS INLINABLE. Then the compiler makes no join and does not start
   from the environment of the [Let_cont] (the fork): THE HANDLER IS
   SIMPLIFIED UNDER THE ENVIRONMENT OF THAT USE, with the parameters
   defined and given the types of the arguments
   ([compute_use_env_with_ids], SimplifyJoinUseEnvSpec.v). From the
   environment of the fork it takes four fields that are no typing
   environment (the inlining state, the tracker of the inlining
   history, the inlined debugging information, whether it is at the
   toplevel of the unit). The other cases are for other statements:
   two uses or more with no join (SimplifyJoinHandlerNoJoinSpec.v),
   and a join.

   REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
   STATED COVERAGE AND CONDITIONS: it assumes [equation_terms] of
   [environments] (coverage and conditions: the input environment, which
   fits, with its one variable in its own cache, the name and the type
   of the equation, and a faithful reading of the modes of the
   environment answered), which fails as specified in its entry
   (README.md, the section CLAIMS THAT DO NOT HOLD OF THE COMPILER). A
   reading outside an entry's coverage and conditions is not classified
   by that entry; another entry may still apply.

   ON RUNS: reach not shown. A count outside this tree (version 8 of the
   table of reach, 27 November 2026, row compute_handler_env_one_use):
   at the default flags, 2454 calls of the function in this case, of
   which 2357 are calls where no premise that a run decides fails; at
   -O3, 2613 and 2514. The premises about the calls made inside are not
   decided there. THE RUNS OF THAT TABLE HAD NO FLAG FOR
   THE JOIN (the head of SimplifyJoinPointsJoinSpec.v says it of the
   same table): they ran the binary join and, with it, the meet of
   types/meet_and_join.ml, which the model has not (README.md of
   this folder, at the words WHICH JOIN AND WHICH MEET). No count
   under the n-way join is given here.
   (No run of Simplify on a term is recorded in which the
   premises hold together. What was checked, on states built for a
   test: selected projections of some premises, as they were observed
   there, one at a time; no premise that is over every fuel and
   state is validated by it. The seven fields of the groups that had
   no test have one now, on inputs built by hand (a test outside
   this tree, test 61, on 27 November 2026). OUTSIDE, by the
   premises: an addition of the constants lifted after the fork
   after which, on some return of the call, the typing environment
   does not read as each environment of the model that it read as
   before; extra parameters, which the lifting of continuations
   gives, off by default; a parameter whose kind with a subkind does
   not read as one of the model. THAT THE ENVIRONMENT READ FITS IS
   DECIDED IN THE RUNS OF THE TABLE (from its version 6), by tests
   extracted from the model, ON THE MODEL ENVIRONMENT THAT THE
   COMPILER'S ENVIRONMENT READS AS: at the default flags it holds of
   the environment of the fork on the 2405 calls where that
   environment reads (on 49 it does not read), and of the
   environment of the use on 2357. The comparison of types given to
   the test is TRUSTED to be exact, and its part about the levels
   holds by the way of reading: it is no evidence about the
   compiler's own levels. It is of those calls, and no witness of
   ALL THE PREMISES TOGETHER.)

   NOT COVERED, IN PLAIN WORDS:
   - EXTRA PARAMETERS FROM AN EARLIER PASS. The statement supposes
     that the extra parameters given to the function are none
     ([no_extra_params], SimplifyJoinHandlerNoJoinSpec.v). (The extra
     ARGUMENTS given are looked up for the use, and the function stops
     if there is none or if they say that the use is invalid: so
     nothing is supposed of them.)
   - CONSTANTS LIFTED AFTER THE FORK, WHERE ADDING THEM LOSES A
     READING. The statement supposes ([one_use_asks]) that, on each return
     of the call which adds them, under each return of the calls
     before it, the typing environment returned reads as EVERY
     environment of the model that the typing environment before
     the call read as. ONE WAY: it is not asked that the two read as
     the same environments, nor that nothing changed. NOT EVERY
     LIFTING IS SHUT OUT BY THIS: an addition that keeps every
     earlier reading is not excluded by this condition, subject to
     all the other premises. (Under a reading that asks of the
     model's environment the names that the compiler's knows, the
     addition of a new symbol is excluded.) One run that was
     observed does not give the premise: it is over every fuel and
     state.

   THE STATEMENT. Under the readings, the twelve groups of contracts
   that it shows and ALL THE PREMISES OF THE STATEMENT: if the use
   reads as the
   environment [tenv_use] and the arguments [args], and the parameters
   as [params] and [kinds], then, IF THE FUNCTION RETURNS, the result
   says that it is the case of one inlinable use, it has the extra
   parameters and arguments that were given, and the typing
   environment of its environment for the handler reads as an
   environment [target] of the model that has [one_use_made]: [target]
   keeps [tenv_use]; THE NAMES THAT IT KNOWS ARE THOSE OF [tenv_use]
   AND THE PARAMETERS, AND NO OTHER; the simples that may occur in
   terms are those of [tenv_use] and the parameters; and THE
   APPLICATION STARTS THE HANDLER UNDER IT ([application_starts],
   FlambdaModelExitsSpec.v), for every handler whose kinds and
   subkinds are [kinds]: where a run starts at the use with a
   valuation that is [good], and the arguments have values in range,
   of the kinds and subkinds, the variables of the use with the
   parameters bound to those values start a run under [target], with
   a valuation that has [use_good] (SimplifyJoinUseEnvSpec.v: the
   static environment is valid; no name under a [Get_tag] relation of
   the environment holds an immediate; THE WHOLE STATIC ENVIRONMENT
   IS IN RANGE, the numbers of the code that it binds and what each
   symbol is bound to ([statics_in_range]); and every variable that
   the environment knows has a value in range).
   WHAT IT IS FOR: the model's rules for a handler that is put where
   its one application is take [application_starts]. The rule of the
   way down takes it with ONE property on both sides: it is to be a
   property that gives [use_good] and that [use_good] gives.

   WHAT NO CONTRACT COVERS IS A PREMISE THAT THE STATEMENT SHOWS:
   - the premises of the statement of the environment of a use
     ([use_inputs_fit], [use_asks], and that [good] gives [use_good]);
   - THE USE IS INLINABLE ([use_inlinable]): wherever the getter of
     the kind of the use returns, it returns [Inlinable]. A premise
     about this use, and no claim;
   - [no_extra_params], above;
   - WHAT IS ASKED OF THE CALLS ([one_use_asks]). IT IS NO RECORD OF
     ONE RUN: wherever the function that makes the environment of the
     use returns, wherever the setting of the typing environment of
     what it returned to itself then returns, and wherever the call
     that adds the lifted constants then returns, the typing
     environment reads as before. It does not say that a call
     returns.

   NOT SAID: that the function returns. NOR AT WHICH KIND [target] HAS
   EACH PARAMETER. Nothing is said of the other fields of the
   downwards environment, so not of the four that are taken from the
   environment of the fork; nothing is supposed of that environment.
   THE LIMITS of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   The proofs are in SimplifyJoinHandlerOneUseProofs.v. This file
   follows no file of the compiler; [use_inlinable] names one call of
   the Rocq text of Simplify (Join_points.v 551; the OCaml original:
   simplify/join_points.ml 325) and [one_use_asks] three (561, 574 and
   587; 330, 347 and 359).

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
From SimplifyPort.decl Require Bound_parameters
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Lifted_constant_state One_continuation_use Replay_history Scope.
From SimplifyPortAgainstModel Require Export SimplifyJoinHandlerNoJoinSpec
  SimplifyJoinHandlerOneUseContractsSpec FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premises about the calls                                          *)
(* ======================================================================== *)

(* THE USE IS INLINABLE: A PREMISE ABOUT THE USE, NOT COVERED BY A
   CONTRACT. Wherever the getter of the kind of the use returns, with
   every fuel and from every state, it returns [Inlinable]. *)
Definition use_inlinable (use : SimplifyPort.decl.One_continuation_use.t)
    : Prop :=
  if_returns (SimplifyPort.decl.One_continuation_use.use_kind use)
    (fun kind => kind = SimplifyPort.decl.Continuation_use_kind.Inlinable).

(* WHAT IS ASKED OF THE CALLS: A PREMISE, NOT COVERED BY A CONTRACT.
   IT IS NO RECORD OF ONE RUN. Wherever the function that makes the
   environment of the use returns an environment; wherever
   [DE.with_typing_env] then returns, on that environment and its own
   typing environment (the function sets it so where there is no
   extra parameter); and wherever [DE.add_lifted_constant_state] then
   returns on what that returned, with the constants lifted after the
   fork, which may be defined already: the typing environment of what
   is returned reads as every environment of the model that the one
   before that call read as (NO EARLIER READING IS LOST BY THE
   ADDITION; one way). It does not say that a call returns. *)
Definition one_use_asks (R : readings) (X : expr_readings)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (use : SimplifyPort.decl.One_continuation_use.t)
    (lifted : SimplifyPort.decl.Lifted_constant_state.t) : Prop :=
  if_returns
    (SimplifyPort.Join_points.compute_use_env_with_ids replay false params'
       use)
    (fun '(T3 denv1 _ _) =>
       if_returns
         (SimplifyPort.decl.Downwards_env.with_typing_env denv1
            (denv_typing_env X denv1))
         (fun denv2 =>
            if_returns
              (SimplifyPort.decl.Downwards_env.add_lifted_constant_state
                 (Some tt) denv2 lifted)
              (fun denv3 =>
                 forall tenv : Typing_env.t,
                   env_reads R (denv_typing_env X denv2) tenv ->
                   env_reads R (denv_typing_env X denv3) tenv))).

(* ======================================================================== *)
(* 2. What the function gives                                               *)
(* ======================================================================== *)

(* WHAT THE FUNCTION MAKES OF THE ENVIRONMENT OF THE USE. [target]
   keeps [tenv_use] ([typing_env_kept],
   rocq/types/meet/FlambdaMeetKeepsSpec.v). It knows, at any name
   mode, the names that [tenv_use] knows and the parameters, and no
   other. The simples that may occur in terms are those that could and
   the parameters. And the application starts the handler under it,
   from the property [good] to the property [use_good], for every
   handler whose parameters have the kinds and the subkinds [kinds]
   ([application_starts], FlambdaModelExitsSpec.v). *)
Definition one_use_made (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv_use : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (target : Typing_env.t) : Prop :=
  typing_env_kept tenv_use target
  /\ (forall n : name,
        Typing_env.mem None target n = true <->
        (exists x : variable, In x params /\ n = Name_var x)
        \/ Typing_env.mem None tenv_use n = true)
  /\ (forall s : simple,
        Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
          target s
        = true <->
        (exists x : variable, In x params /\ s = Var x)
        \/ Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
             tenv_use s
           = true)
  /\ forall metadata : handler_metadata,
       hm_params_kinds metadata = map fst kinds ->
       hm_params_subkinds metadata = map snd kinds ->
       application_starts good use_good params metadata tenv_use args target.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

Definition compute_handler_env_one_use_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    environments R (name_of J) (subkind_of X) ->
    parameters R X J ->
    definitions R (name_of J) (var_of J) kind_of ->
    parameter_variables J ->
    denv_texts X ->
    folds ->
    use_texts X ->
    use_denv_texts X ->
    two_lists ->
    typing_env_texts X ->
    setter_texts X ->
    param_definitions J ->
    forall good : Typing_env.t -> static_env -> env -> Prop,
      (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
         good tenv statics valuation -> use_good tenv statics valuation) ->
      forall (replay : option (SimplifyPort.decl.Replay_history.t * bool))
        (cut_after : option SimplifyPort.decl.Scope.t)
        (use : SimplifyPort.decl.One_continuation_use.t)
        (env_at_fork : SimplifyPort.decl.Downwards_env.t)
        (lifted : SimplifyPort.decl.Lifted_constant_state.t)
        (params' : SimplifyPort.decl.Bound_parameters.t)
        (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
        (tenv_use : Typing_env.t) (args : list simple)
        (params : list variable)
        (kinds : list (flambda_kind * param_subkind)),
        use_reads R X use (tenv_use, args) ->
        params_read X J params' params kinds ->
        use_inputs_fit R tenv_use params kinds args
          (SimplifyPort.env.One_continuation_use.arg_types (ocu_text X use)) ->
        use_asks R X J replay params' use ->
        use_inlinable use ->
        no_extra_params J extra ->
        one_use_asks R X replay params' use lifted ->
        if_returns
          (SimplifyPort.Join_points.compute_handler_env replay cut_after [use]
             false env_at_fork lifted params' extra)
          (fun result =>
             SimplifyPort.Join_points.is_single_inlinable_use result = true
             /\ SimplifyPort.Join_points.extra_params_and_args result = extra
             /\ exists target : Typing_env.t,
                  env_reads R
                    (denv_typing_env X
                       (SimplifyPort.Join_points.handler_env result))
                    target
                  /\ one_use_made good tenv_use params kinds args target).
