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

(* The theorem here, proved in SimplifyJoinHandlerOneUseProofs.v, is about
   [compute_handler_env] (Join_points.v), which makes the environment of the
   handler of a continuation, when the continuation is not recursive and has one
   use, which is inlinable. Then no join is made: the environment is made from
   that of the use, not that of the [Let_cont] (the fork), with the parameters
   defined and given the types of the arguments ([compute_use_env_with_ids],
   SimplifyJoinUseEnvSpec.v). README.md explains the terms reading, contract,
   model, Rocq text of Simplify and [if_returns], and the join and meet meant.

   If the function returns a result, the result is marked as that of one
   inlinable use and has the extra parameters and arguments given. The typing
   environment of its environment for the handler has a reading [target] of
   which [one_use_made] holds.

   The theorem assumes twelve groups of contracts; the premises [use_reads],
   [params_read], [use_inputs_fit] and [use_asks] of the theorem about the
   environment of a use (SimplifyJoinUseEnvSpec.v); that [good] gives
   [use_good], the property of a start at a use defined there; and
   [use_inlinable], [no_extra_params] (SimplifyJoinHandlerNoJoinSpec.v) and
   [one_use_asks].

   The file follows no file of the compiler. [use_inlinable] names one call
   of the Rocq text of Simplify (Join_points.v line 551, following
   simplify/join_points.ml line 325) and [one_use_asks] three (lines 561,
   574 and 587, following lines 330, 347 and 359). *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points Simplify.env.Downwards_env
  Simplify.env.One_continuation_use.
From Simplify.decl Require Bound_parameters
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Lifted_constant_state One_continuation_use Replay_history Scope.
From SimplifyAgainstModel Require Export SimplifyJoinHandlerNoJoinSpec
  SimplifyJoinHandlerOneUseContractsSpec FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premises about the calls                                          *)
(* ======================================================================== *)

(* The use is inlinable: wherever [use_kind] returns on the use, with every
   fuel and from every state, it returns [Inlinable]. *)
Definition use_inlinable (use : Simplify.decl.One_continuation_use.t)
    : Prop :=
  if_returns (Simplify.decl.One_continuation_use.use_kind use)
    (fun kind => kind = Simplify.decl.Continuation_use_kind.Inlinable).

(* Wherever [compute_use_env_with_ids] returns, wherever [DE.with_typing_env]
   then returns on the environment of its result and that environment's own
   typing environment, and wherever [DE.add_lifted_constant_state] then returns
   on that with the constants lifted after the fork, which may be defined
   already: the typing environment of the last result has as a reading every
   environment of the model that is a reading of the typing environment before
   that last call. *)
Definition one_use_asks (R : readings) (X : expr_readings)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (params' : Simplify.decl.Bound_parameters.t)
    (use : Simplify.decl.One_continuation_use.t)
    (lifted : Simplify.decl.Lifted_constant_state.t) : Prop :=
  if_returns
    (Simplify.Join_points.compute_use_env_with_ids replay false params'
       use)
    (fun '(T3 denv1 _ _) =>
       if_returns
         (Simplify.decl.Downwards_env.with_typing_env denv1
            (denv_typing_env X denv1))
         (fun denv2 =>
            if_returns
              (Simplify.decl.Downwards_env.add_lifted_constant_state
                 (Some tt) denv2 lifted)
              (fun denv3 =>
                 forall tenv : Typing_env.t,
                   env_reads R (denv_typing_env X denv2) tenv ->
                   env_reads R (denv_typing_env X denv3) tenv))).

(* ======================================================================== *)
(* 2. What the function gives                                               *)
(* ======================================================================== *)

(* [target] keeps [tenv_use] ([typing_env_kept], FlambdaMeetKeepsSpec.v).
   The names that it binds, whatever their name mode, and the simples that
   may occur in terms, are those of [tenv_use] and the parameters. For every
   handler whose parameters have the kinds and subkinds [kinds],
   [application_starts] (FlambdaModelExitsSpec.v) holds from [good] to
   [use_good]: from a [good] start at the use whose arguments have values in
   range of those kinds and subkinds, the variables with the parameters bound
   to those values have a [use_good] start under [target]. *)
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
      forall (replay : option (Simplify.decl.Replay_history.t * bool))
        (cut_after : option Simplify.decl.Scope.t)
        (use : Simplify.decl.One_continuation_use.t)
        (env_at_fork : Simplify.decl.Downwards_env.t)
        (lifted : Simplify.decl.Lifted_constant_state.t)
        (params' : Simplify.decl.Bound_parameters.t)
        (extra : Simplify.decl.Continuation_extra_params_and_args.t)
        (tenv_use : Typing_env.t) (args : list simple)
        (params : list variable)
        (kinds : list (flambda_kind * param_subkind)),
        use_reads R X use (tenv_use, args) ->
        (* CR-someday mshinwell: This premise leaves out a parameter whose
           kind with a subkind has no reading in the model ([subkind_of]). *)
        params_read X J params' params kinds ->
        use_inputs_fit R tenv_use params kinds args
          (Simplify.env.One_continuation_use.arg_types (ocu_text X use)) ->
        use_asks R X J replay params' use ->
        use_inlinable use ->
        (* CR-someday mshinwell: This premise leaves out extra parameters
           given to the function, which the lifting of continuations gives;
           that lifting is off by default. *)
        no_extra_params J extra ->
        (* CR-someday mshinwell: This premise leaves out runs in which adding
           the constants lifted after the fork loses a reading that the
           typing environment had before ([one_use_asks]). *)
        one_use_asks R X replay params' use lifted ->
        if_returns
          (Simplify.Join_points.compute_handler_env replay cut_after [use]
             false env_at_fork lifted params' extra)
          (fun result =>
             Simplify.Join_points.is_single_inlinable_use result = true
             /\ Simplify.Join_points.extra_params_and_args result = extra
             /\ exists target : Typing_env.t,
                  env_reads R
                    (denv_typing_env X
                       (Simplify.Join_points.handler_env result))
                    target
                  /\ one_use_made good tenv_use params kinds args target).
