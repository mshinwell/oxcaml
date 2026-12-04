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

(* THE ENVIRONMENT OF A HANDLER, WHERE NO JOIN IS MADE: a statement of
   [compute_handler_env] of Simplify (Join_points.v), which makes the
   environment under which the handler of a continuation is
   simplified, from the environment of the [Let_cont] (the fork) and
   the uses of the continuation in the body.

   WHICH CASE. THE CONTINUATION HAS TWO USES OR MORE, AND THE FLAG OF
   THE JOIN AT JOIN POINTS IS OFF. WHERE THE FLAG ITSELF IS NOT SET,
   IT IS OFF WITH NO LEVEL OF OPTIMISATION GIVEN AND AT -Oclassic,
   AND ON AT -O2, -O3 AND -O4 (driver/oxcaml_flags.ml 183 to 189,
   207, 253, 274 to 296 and 303; it is read at ui/flambda_features.ml
   21 to 26 and 40 to 41; -flambda2-join-points and
   -no-flambda2-join-points set it, driver/oxcaml_args.ml 679 to 693,
   2001 to 2002 and 2227 to 2228). OFF IS A PREMISE, AND IT IS: OFF
   IN EVERY STATE
   ([join_flag_off], below; it holds of no compiler in which some
   state has the flag set). Then the compiler makes no join: it
   gives each parameter, in the environment of the fork, the
   unknown type of its kind and subkind
   ([DE.add_parameters_with_unknown_types],
   SimplifyJoinUnknownTypesSpec.v). The other cases are for other
   statements: one use that is inlinable, where the handler is
   simplified under the environment of that use; and a join.

   REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes the premise
   [join_flag_off], which does not hold of the compiler, with no
   condition on the reading (README.md, the section CLAIMS THAT DO NOT
   HOLD OF THE COMPILER).

   ON RUNS: reach not shown. A count outside this tree (version 8 of the
   table of reach, 27 November 2026, row compute_handler_env_no_join):
   at the default flags, 386 calls of the function in this case, of
   which 377 are calls where no premise that a run decides fails (a run
   decides what the flag reads as at the call, which is off; the premise
   on the flag is of every state). The premises about the calls made
   inside are not decided there. THE RUNS OF THAT TABLE HAD NO FLAG FOR
   THE JOIN (the head of SimplifyJoinPointsJoinSpec.v says it of the
   same table): they ran the binary join and, with it, the meet of
   types/meet_and_join.ml, which the model has not (README.md of
   this folder, at the words WHICH JOIN AND WHICH MEET). No count
   under the n-way join is given here.
   (No run of Simplify on a term is
   recorded in which the premises hold together. What was checked, on
   states built for a test: selected projections of some premises,
   as they were observed there, one at a time; no premise that is over
   every fuel and state is validated by it. The five fields of the
   groups that had no test have one now, on inputs built by hand (a test
   outside this tree, test 61, on 27 November 2026); for one of them,
   [text_de_with_join_analysis], the test has no control. OUTSIDE,
   by the premises: EVERY COMPILER IN WHICH SOME STATE HAS THE FLAG
   SET: the premise on the flag ([join_flag_off]) holds of no such
   compiler, and of it the statement says nothing; an addition of
   the constants lifted after the fork after which, on some return
   of the call, the typing environment does not read as each
   environment of the model that it read as before; extra
   parameters, which the lifting of continuations gives, off by
   default; a parameter whose kind with a subkind does not read as
   one of the model; where there is a parameter, a machine that is
   not of 64 bits. THAT THE ENVIRONMENT READ FITS IS DECIDED IN THE
   RUNS OF THE TABLE (from its version 6), by tests extracted from
   the model, ON THE MODEL ENVIRONMENT THAT THE COMPILER'S
   ENVIRONMENT READS AS: it holds of the environment of the fork on
   the 383 calls where that environment reads (on 3 it does not
   read), and of the environments of the uses on 381. The comparison
   of types given to the test is TRUSTED to be exact, and its part
   about the levels holds by the way of reading: it is no evidence
   about the compiler's own levels. It is of those calls, and no
   witness of ALL THE PREMISES TOGETHER. THE THEOREM BY CASES ON THE
   FLAG, with no premise that the flag has one value, is
   [compute_handler_env_at_fork] (SimplifyJoinHandlerJoinSpec.v).)

   NOT COVERED, IN PLAIN WORDS:
   - EXTRA PARAMETERS FROM AN EARLIER PASS. The statement supposes
     that the extra parameters given to the function are none
     ([no_extra_params]). A continuation to which an earlier pass (an
     unboxing, a lifting) gave extra parameters is shut out.
   - CONSTANTS LIFTED AFTER THE FORK, WHERE ADDING THEM LOSES A
     READING. The statement supposes ([no_join_asks]) that, on each return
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

   THE STATEMENT. Under the readings, the nine groups of contracts
   that it shows and ALL THE PREMISES OF THE STATEMENT: if the typing
   environment of the environment of the fork reads as [tenv], and
   the parameters as [params] and [kinds], then, IF THE FUNCTION
   RETURNS, the result says that it is not the case of one inlinable
   use, it has the extra parameters and arguments that were given,
   and the typing environment of its environment for the handler
   reads as an environment [target] of the model that has
   [handler_made]: [target] keeps [tenv]; THE NAMES THAT IT KNOWS ARE
   THOSE OF [tenv] AND THE PARAMETERS, AND NO OTHER; the simples that
   may occur in terms are those of [tenv] and the parameters; and it
   is SHOWN AS A TARGET ([target_shown], FlambdaModelJoinExitsSpec.v)
   for every handler whose kinds and subkinds are [kinds]: where a
   valuation that has [use_good] at [tenv] satisfies [tenv] through
   the variables of the machine, the variables, with the parameters
   bound to values in range, of the kinds and subkinds, satisfy
   [target] through a valuation that agrees with the first,
   parameters bound, on what [tenv] knows and on the parameters, and
   that has [use_good] at [target]. ([use_good],
   SimplifyJoinUseEnvSpec.v: the static environment is valid; no name
   under a [Get_tag] relation of the environment holds an immediate;
   THE WHOLE STATIC ENVIRONMENT IS IN RANGE, the numbers of the code
   that it binds and what each symbol is bound to
   ([statics_in_range]); and every variable that the environment
   knows has a value in range.)
   WHAT IT IS FOR: the model's statement of the exits where several
   applications are not joined takes [target_shown]
   (FlambdaModelJoinExitsSpec.unjoined_exits_admit_statement).

   WHAT NO CONTRACT COVERS IS A PREMISE THAT THE STATEMENT SHOWS:
   - the environment of the fork fits; the parameters are distinct,
     and it knows none of them;
   - there are two uses or more;
   - THE FLAG IS OFF ([join_flag_off]): wherever the compiler's
     function that reads the flag returns, WITH EVERY FUEL AND FROM
     EVERY STATE, it returns [false]. A PREMISE ABOUT THE
     CONFIGURATION OF THE COMPILER, and no claim. THE FLAG IS
     MUTABLE: the function reads a reference at each call
     (ui/flambda_features.ml 40 to 41; driver/oxcaml_flags.ml 303),
     and from a state in which the flag is set it returns [true]. SO
     THE PREMISE IS FALSE WHERE ONE STATE THAT THE STATEMENT RANGES
     OVER HAS THE FLAG SET, and it ranges over every state of the
     declared type of the states: THE PREMISE HOLDS OF NO COMPILER
     IN WHICH SOME STATE HAS THE FLAG SET, whatever the flags of a
     run are. That the flag is off, or is never set, in one run
     does not give it. The statement read over fewer states is
     another statement, which is not made here and would need its
     own argument. THE THEOREM BY CASES ON THE FLAG, which has no
     such premise, is [compute_handler_env_at_fork]
     (SimplifyJoinHandlerJoinSpec.v);
   - [no_extra_params], above;
   - WHAT IS ASKED OF THE CALLS ([no_join_asks]). IT IS NO RECORD OF
     ONE RUN: wherever the call that sets the replay history returns,
     and from what it returns wherever the call that adds the lifted
     constants returns: the typing environment reads as before; if
     there is a parameter, the width of the machine is the 64-bit one;
     and the calls for the parameters are asked [unknown_types_asks]
     (SimplifyJoinUnknownTypesSpec.v). It does not say that a call
     returns.

   NOT SAID: that the function returns. (It makes the environment of
   every use first, which this handler does not need: if that stops
   for one use, the function stops.) NOR AT WHICH KIND [target] HAS
   EACH PARAMETER. Nothing is said of the other fields of the
   downwards environment (so not whether it is marked cold), nor of
   the field [escapes] of the result. THE LIMITS of every theorem
   over the contracts are in the head of SimplifyContractsSpec.v.

   The proofs are in SimplifyJoinHandlerNoJoinProofs.v. This file
   follows no file of the compiler; [no_join_asks] names two calls of
   the Rocq text of Simplify (Join_points.v 483 and 485; the OCaml
   original: simplify/join_points.ml 397 and 398), [join_flag_off]
   one (489; 400) and [no_extra_params] one (514; 419).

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
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_parameters
  Continuation_extra_params_and_args Downwards_env Flambda_features
  Lifted_constant_state One_continuation_use Replay_history Scope
  Target_system.
From SimplifyPortAgainstModel Require Export SimplifyJoinUnknownTypesSpec
  SimplifyJoinHandlerContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premises about the calls                                          *)
(* ======================================================================== *)

(* THE FLAG OF THE JOIN AT JOIN POINTS IS OFF: A PREMISE ABOUT THE
   CONFIGURATION, NOT COVERED BY A CONTRACT. Wherever the function
   that reads the flag returns, with every fuel and from every state,
   it returns [false]. *)
Definition join_flag_off : Prop :=
  if_returns (SimplifyPort.decl.Flambda_features.join_points tt)
    (fun flag => flag = false).

(* NO EXTRA PARAMETER: A PREMISE ABOUT THE EXTRA PARAMETERS AND
   ARGUMENTS GIVEN, NOT COVERED BY A CONTRACT. Wherever the getter of
   their parameters returns, what it returns reads as no parameter. *)
Definition no_extra_params (J : join_readings)
    (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t) : Prop :=
  if_returns
    (SimplifyPort.decl.Continuation_extra_params_and_args.extra_params extra)
    (fun extra_params => params_of J extra_params = []).

(* WHAT IS ASKED OF THE CALLS: A PREMISE, NOT COVERED BY A CONTRACT.
   IT IS NO RECORD OF ONE RUN. Wherever [DE.with_replay_history]
   returns on the environment of the fork, and wherever
   [DE.add_lifted_constant_state] then returns on what it returned,
   with the constants lifted after the fork:
   - the typing environment of what is returned reads as every
     environment of the model that the one before the call read as
     (NO EARLIER READING IS LOST BY THE ADDITION; one way);
   - if there is a parameter, the width of the machine of what is
     returned is the 64-bit one;
   - the calls for the parameters, from what is returned, are asked
     [unknown_types_asks].
   It does not say that a call returns. *)
Definition no_join_asks (R : readings) (X : expr_readings)
    (J : join_readings)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (env_at_fork : SimplifyPort.decl.Downwards_env.t)
    (lifted : SimplifyPort.decl.Lifted_constant_state.t)
    (params' : SimplifyPort.decl.Bound_parameters.t) : Prop :=
  if_returns
    (SimplifyPort.decl.Downwards_env.with_replay_history replay env_at_fork)
    (fun denv1 =>
       if_returns
         (SimplifyPort.decl.Downwards_env.add_lifted_constant_state None
            denv1 lifted)
         (fun denv2 =>
            (forall tenv : Typing_env.t,
               env_reads R (denv_typing_env X denv1) tenv ->
               env_reads R (denv_typing_env X denv2) tenv)
            /\ (params_of J params' <> [] ->
                SimplifyPort.env.Downwards_env.machine_width
                  (de_text X denv2)
                = SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four)
            /\ unknown_types_asks R X J denv2 params')).

(* ======================================================================== *)
(* 2. What the function gives                                               *)
(* ======================================================================== *)

(* WHAT THE FUNCTION MAKES OF THE ENVIRONMENT OF THE FORK. [target]
   keeps [tenv] ([typing_env_kept],
   rocq/types/meet/FlambdaMeetKeepsSpec.v). It knows, at any name
   mode, the names that [tenv] knows and the parameters, and no other.
   The simples that may occur in terms are those that could and the
   parameters. And it is shown as a target, from the property
   [use_good] at [tenv] to the property [use_good] at [target], for
   every handler whose parameters have the kinds and the subkinds
   [kinds] ([target_shown], FlambdaModelJoinExitsSpec.v). *)
Definition handler_made (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (target : Typing_env.t)
    : Prop :=
  typing_env_kept tenv target
  /\ (forall n : name,
        Typing_env.mem None target n = true <->
        (exists x : variable, In x params /\ n = Name_var x)
        \/ Typing_env.mem None tenv n = true)
  /\ (forall s : simple,
        Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
          target s
        = true <->
        (exists x : variable, In x params /\ s = Var x)
        \/ Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
             tenv s
           = true)
  /\ forall metadata : handler_metadata,
       hm_params_kinds metadata = map fst kinds ->
       hm_params_subkinds metadata = map snd kinds ->
       target_shown (use_good tenv) (use_good target) tenv params metadata
         target.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

Definition compute_handler_env_no_join_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    environments R (name_of J) (subkind_of X) ->
    parameters R X J ->
    definitions R (name_of J) (var_of J) kind_of ->
    parameter_variables J ->
    unknown_types_texts X ->
    two_lists ->
    use_denv_texts X ->
    handler_texts X ->
    maps ->
    forall (replay : option (SimplifyPort.decl.Replay_history.t * bool))
      (cut_after : option SimplifyPort.decl.Scope.t)
      (uses : list SimplifyPort.decl.One_continuation_use.t)
      (is_recursive : bool)
      (env_at_fork : SimplifyPort.decl.Downwards_env.t)
      (lifted : SimplifyPort.decl.Lifted_constant_state.t)
      (params' : SimplifyPort.decl.Bound_parameters.t)
      (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)),
      env_reads R (denv_typing_env X env_at_fork) tenv ->
      params_read X J params' params kinds ->
      typing_env_fits tenv ->
      NoDup params ->
      Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
      2 <= Datatypes.length uses ->
      join_flag_off ->
      no_extra_params J extra ->
      no_join_asks R X J replay env_at_fork lifted params' ->
      if_returns
        (SimplifyPort.Join_points.compute_handler_env replay cut_after uses
           is_recursive env_at_fork lifted params' extra)
        (fun result =>
           SimplifyPort.Join_points.is_single_inlinable_use result = false
           /\ SimplifyPort.Join_points.extra_params_and_args result = extra
           /\ exists target : Typing_env.t,
                env_reads R
                  (denv_typing_env X
                     (SimplifyPort.Join_points.handler_env result))
                  target
                /\ handler_made tenv params kinds target).
