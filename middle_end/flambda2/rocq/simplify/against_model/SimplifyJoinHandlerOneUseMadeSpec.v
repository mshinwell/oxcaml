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

(* The theorem here, proved in SimplifyJoinHandlerOneUseMadeProofs.v, is about
   [compute_handler_env] (Join_points.v) in the case of
   SimplifyJoinHandlerOneUseSpec.v: the continuation is not recursive and has
   one use, which is inlinable. README.md explains the terms reading, contract,
   model, Rocq text of Simplify and [if_returns].

   The theorem takes the twelve groups of contracts and the premises of
   [compute_handler_env_one_use_statement], in the same order; its conclusion
   is stronger: if the function returns, the typing environment of the
   environment for the handler has a reading [target] of which [use_made]
   (SimplifyJoinUseEnvSpec.v) holds. The last part of [use_made] is
   [use_shown] (FlambdaModelJoinExitsSpec.v): where a run starts at the use
   from a [good] valuation, and the arguments have values in range of the
   kinds and subkinds [kinds], the valuation of the use with the parameters
   bound to those values agrees, on the variables that the environment of the
   use knows and on the parameters ([agrees_at_use]), with some valuation that
   satisfies [target] strictly and has [use_good]: the static environment is
   valid, and [tags_of_blocks] and [known_in_range] hold. [one_use_made]
   follows from [use_made] when the parameters are distinct (the first lemma
   of SimplifyJoinHandlerOneUseProofs.v).

   [use_made] is for the model's rule for a handler put where its one
   application is, taken at [within] (FlambdaModelExitsSpec.v);
   [application_starts] requires its witness to agree with the handler's
   variables on those that may occur in terms under [target]. *)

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
From SimplifyAgainstModel Require Export SimplifyJoinHandlerOneUseSpec.
Import ListNotations.

(* ======================================================================== *)
(* The statement                                                            *)
(* ======================================================================== *)

Definition handler_env_made_of_one_use_statement : Prop :=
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
        params_read X J params' params kinds ->
        use_inputs_fit R tenv_use params kinds args
          (Simplify.env.One_continuation_use.arg_types (ocu_text X use)) ->
        use_asks R X J replay params' use ->
        use_inlinable use ->
        no_extra_params J extra ->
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
                  /\ use_made good tenv_use params kinds args target).
