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

(* THE ENVIRONMENT OF A HANDLER FOR ONE INLINABLE USE, MADE OF THAT
   USE: a second statement of [compute_handler_env] of Simplify
   (Join_points.v) in the case of
   SimplifyJoinHandlerOneUseSpec.v: THE CONTINUATION IS NOT RECURSIVE
   AND HAS ONE USE, WHICH IS INLINABLE.

   WHAT IS THE SAME. The call, the case, the readings, the twelve
   groups of contracts and EVERY PREMISE are those of
   [compute_handler_env_one_use_statement] of that file, in the same
   order; no definition of a premise is new.

   WHAT IS NOT THE SAME: THE CONCLUSION SAYS MORE. That statement
   says that the typing environment of the environment for the
   handler reads as a [target] that has [one_use_made]: the
   application starts the handler under it ([application_starts],
   FlambdaModelExitsSpec.v). THIS ONE SAYS
   THAT [target] HAS [use_made] (SimplifyJoinUseEnvSpec.v): it keeps
   the environment of the use; the names that it knows are those of
   the use and the parameters, and no other; the simples that may
   occur in terms are those of the use and the parameters; and IT IS
   SHOWN OF THE USE ([use_shown], FlambdaModelJoinExitsSpec.v), for
   every handler whose kinds and subkinds are [kinds]: where a run
   starts at the use with a valuation that is [good], and the
   arguments have values in range, of the kinds and subkinds, THERE
   IS A VALUATION THAT AGREES WITH THE VALUATION OF THE USE, WITH THE
   PARAMETERS BOUND TO THOSE VALUES, ON WHAT THE ENVIRONMENT OF THE
   USE KNOWS AND ON THE PARAMETERS ([agrees_at_use]), satisfies
   [target] strictly and has [use_good].
   [one_use_made] follows from [use_made] where the parameters are
   distinct (the first lemma of SimplifyJoinHandlerOneUseProofs.v).
   NO CONVERSE IS PROVED HERE, and none is refuted.
   [application_starts] gives a valuation that agrees with the
   variables of the run on those that may occur in terms; it does
   not explicitly retain the agreement that [use_shown] states: with
   the valuation of the use, ON EVERY VARIABLE THAT THE ENVIRONMENT
   OF THE USE KNOWS, and on the parameters.

   WHAT IT IS FOR. The model's rule for a handler that is put where
   its one application is, taken at a property that keeps a place
   around the term ([within], FlambdaModelExitsSpec.v), asks that
   the application starts the handler with that place kept. It is
   kept by a valuation that agrees with the valuation of the use on
   what its environment knows: [use_shown] states that agreement;
   [application_starts] states an agreement on the variables that
   may occur in terms only.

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
   table of reach, 27 November 2026, row compute_handler_env_one_use,
   whose premises this statement shares): at the default flags, 2454
   calls of the function in this case, of which 2357 are calls where no
   premise that a run decides fails; at -O3, 2613 and 2514. The premises
   about the calls made inside are not decided there, and the table has
   no count of the conclusion. (No run of Simplify on a term is recorded
   in which the premises hold together. What was checked, on states that
   the tester built, for the statement of
   SimplifyJoinHandlerOneUseSpec.v, which has the same premises:
   selected projections of some premises, as they were observed
   there, one at a time; no premise that is over every fuel and
   state is validated by it. OUTSIDE, by the premises: an addition
   of the constants lifted after the fork after which, on some
   return of the call, the typing environment does not read as each
   environment of the model that it read as before; extra
   parameters, which the lifting of continuations gives, off by
   default; a parameter whose kind with a subkind does not read as
   one of the model. THAT THE ENVIRONMENT READ FITS IS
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

   NOT COVERED, IN PLAIN WORDS, as in SimplifyJoinHandlerOneUseSpec.v:
   - EXTRA PARAMETERS FROM AN EARLIER PASS: the statement supposes
     that the extra parameters given to the function are none
     ([no_extra_params]).
   - CONSTANTS LIFTED AFTER THE FORK, WHERE ADDING THEM LOSES A
     READING: the statement supposes ([one_use_asks]) that, on each
     return of the call which adds them, the typing environment
     returned reads as EVERY environment of the model that the
     typing environment before the call read as. ONE WAY. An
     addition that LOSES A PREVIOUS READING is outside; an addition
     that keeps every earlier reading is not excluded by this
     condition, subject to all the other premises.

   NOT SAID: that the function returns. NOR AT WHICH KIND [target] HAS
   EACH PARAMETER. Nothing is said of the other fields of the
   downwards environment. THE LIMITS of every theorem over the
   contracts are in the head of SimplifyContractsSpec.v.

   The proof is in SimplifyJoinHandlerOneUseMadeProofs.v. This file
   follows no file of the compiler and names no call of the Rocq
   text of Simplify but the one of the statement; the premises
   [use_inlinable] and [one_use_asks], of the earlier file, name four
   (their lines are given there). *)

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
From SimplifyPortAgainstModel Require Export SimplifyJoinHandlerOneUseSpec.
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
                  /\ use_made good tenv_use params kinds args target).
