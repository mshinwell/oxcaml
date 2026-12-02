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

(* THE ENVIRONMENT OF A HANDLER THAT IS MADE FROM THE ENVIRONMENT OF
   THE FORK, WITH A JOIN OR WITH NONE: a statement of
   [compute_handler_env] of Simplify (Join_points.v), which makes the
   environment under which the handler of a continuation is
   simplified, from the environment of the [Let_cont] (the fork) and
   the uses of the continuation in the body.

   WHERE A JOIN IS MADE, THIS STATEMENT IS OF A RETURN OF THE JOIN
   WITH NO ANALYSIS, WHICH THE N-WAY JOIN DOES NOT GIVE (it answers
   an analysis at each return): under the join that the model has,
   it says nothing of a call in which the join returns. WITH TWO USES
   OR MORE THE PREMISES OF THE JOIN ARE ASKED WHEREVER THE FLAG OF
   THE JOIN AT JOIN POINTS READS AS SET, from whatever state (BY
   CASES ON THE FLAG, below): so under that join it may say nothing
   also of a call in which no join is made. The statement for that
   join is in SimplifyJoinHandlerJoinNWaySpec.v.

   WHICH CASE ([not_one_inlinable]): EVERY CASE BUT THE ONE INLINABLE
   USE OF A CONTINUATION THAT IS NOT RECURSIVE (that one is
   SimplifyJoinHandlerOneUseSpec.v). In this case the compiler starts
   from the environment of the fork, and:
   - WITH NO USE, OR WITH ONE USE, it makes the environment of the
     handler by a join of the environments of the uses;
   - WITH TWO USES OR MORE, IT READS THE FLAG OF THE JOIN AT JOIN
     POINTS: where the flag reads true it makes the join; where it is
     off it makes none, and gives each parameter the unknown type of
     its kind and subkind. WHERE THE FLAG ITSELF IS NOT SET, IT IS OFF
     WITH NO LEVEL OF OPTIMISATION GIVEN AND AT -Oclassic, AND ON AT
     -O2, -O3 AND -O4 (driver/oxcaml_flags.ml 183 to 189, 207, 253,
     274 to 296 and 303; the head of SimplifyJoinHandlerNoJoinSpec.v
     names the other lines read).

   BY CASES ON THE FLAG. THE STATEMENT HAS NO PREMISE THAT THE FLAG
   HAS ONE VALUE. The flag is mutable, and a premise "wherever the
   function that reads it returns, it returns [false]" (or [true])
   is over every state: it holds of no compiler in which some state
   has the flag set (or off). Here the call that reads the flag is in
   its place among the calls of which something is asked
   ([flag_asks]): where it returns [true], the premises of the join
   are asked; where it returns [false], those of the handler with no
   join. And the conclusion, for two uses or more, is one or the
   other: the typing environment of the environment of the handler
   READS AS an environment that has [handler_made]
   (SimplifyJoinHandlerNoJoinSpec.v: no join), OR AS one that the
   relation [joined] relates to readings of the source and of the
   environments of the uses. WHICH OF THE TWO IS NOT SAID; and it is
   not said to be the answer of a join itself.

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
   table of reach, 27 November 2026, rows compute_handler_env_join and
   compute_handler_env_no_join, which split the calls of this case):
   where a join is made, 2516 calls at the default flags, of which 2234
   are calls where no premise that a run decides fails (3133 and 2783 at
   -O3); where none is made, 386 and 377 (that row is of the statement
   with the premise on the flag). The premises about the calls made
   inside are not decided there. (No run of Simplify on a term is
   recorded in which the premises hold together. OUTSIDE, by the
   premises. WHERE A JOIN IS MADE OR MAY BE (no use; one use; two uses
   or more if the flag reads as set from some state): a use whose
   arguments have types that are not aliases, AS THE USE THAT A CALL
   RECORDS FOR ITS EXCEPTION CONTINUATION HAS, AND FOR ITS RETURN
   CONTINUATION WHERE THE RESULT TYPES OF THE CALLEE ARE NOT KNOWN
   (the types are the unknown types of the arity): so a continuation
   that has such a use IS OUTSIDE. Where the result types of the
   callee are known, the use of the return continuation has alias
   types, of variables that the environment of the use has for types
   only: whether the other premises hold of such a use was not
   looked at. A RECURSIVE CONTINUATION IS OUTSIDE WHERE ONE OF THE
   USES GIVEN IS A USE OF A CONTINUATION WHOSE HANDLER HAS A
   PARAMETER OF ITS OWN ([uses_fit]): the function is given the
   invariant parameters only, and such a use has also the argument
   types of the handler's own parameters. Also outside: a use whose
   environment has, since the fork, an equation of a common
   subexpression that is propagated; a join of typing environments
   that returns an analysis, as the n-way join does. WHERE NO JOIN
   IS MADE OR MAY BE (two uses or more if the flag reads as off from
   some state): where there is a parameter, a machine that is not of
   64 bits. IN EVERY CASE: a parameter whose kind with a subkind
   does not read as one of the model ([params_read], a premise of
   the statement itself, on both sides of the flag); an addition of
   the constants lifted after the fork after which, on some return
   of the call, the typing environment does not read as each
   environment of the model that it read as before; extra
   parameters. The nine fields of the
   groups that had no test have one now, on inputs built by hand (a
   test outside this tree, test 61, on 27 November 2026); for one of
   them, [text_de_with_join_analysis], the test has no control.)

   THE JOIN, IN ONE SENTENCE: where a join is made, the typing
   environment of the environment of the handler READS AS an
   environment of the model that a relation [joined] relates to a
   source, which the environment of the fork with the parameters
   defined reads as, and to environments that those made for the
   uses read as. IT DOES NOT SAY THAT THE ENVIRONMENT OF THE HANDLER
   IS THE ANSWER OF THE JOIN ITSELF: the statement shows a reading,
   and a reading need not tell two environments apart. THE STATEMENT
   IS TRUE OF EVERY RELATION [joined] BETWEEN A SOURCE, THE
   ENVIRONMENTS OF THE USES AND AN ANSWER, ALSO OF ONE THAT NOTHING
   HAS: it says nothing of what a join answers. What a join answers
   is in the premise [handler_asks], about the calls; [joined] is
   what a statement that uses this one supposes of the answer.

   THE STATEMENT. Under the readings, the sixteen groups of contracts
   that it shows and ALL THE PREMISES OF THE STATEMENT: if the typing
   environment of the environment of the fork reads as [tenv] and
   the parameters as [params] and [kinds], then, IF THE FUNCTION
   RETURNS, the result says that it is not the case of one inlinable
   use, it has the extra parameters and arguments that were given,
   and the typing environment of its environment for the handler
   reads as an environment [target] of the model of which ONE OF TWO
   THINGS HOLDS:
   - NO JOIN: there are two uses or more, and [target] has
     [handler_made]: it keeps [tenv]; the names that it knows are
     those of [tenv] and the parameters, and no other; and it is
     shown as a target ([target_shown], FlambdaModelJoinExitsSpec.v);
   - A JOIN: there are a source and an environment for each use, of
     the model, such that the source is [tenv] with the parameters
     defined ([params_defined], SimplifyJoinDefineSpec.v), the
     environment for each use is made of its application
     ([use_made], SimplifyJoinUseEnvSpec.v), and [joined] holds of
     the source, those environments and [target].

   NOT COVERED, IN PLAIN WORDS. Each is a premise that the statement
   shows, and that no contract covers:
   - A PARAMETER WHOSE KIND WITH A SUBKIND DOES NOT READ AS ONE OF
     THE MODEL ([params_read]), IN EVERY CASE: it is a premise of the
     statement itself, not of one side of the flag.
   - A USE WHOSE ARGUMENTS HAVE TYPES THAT ARE NOT ALIASES ([use_reads]
     of each use, in [join_side]). See ON RUNS.
   - CONSTANTS LIFTED AFTER THE FORK, WHERE ADDING THEM LOSES A
     READING (in [handler_asks]): on each return of the call which
     adds them, the typing environment returned is to read as every
     environment of the model that the one before the call read as
     (one way). An addition that keeps every earlier reading is not
     excluded by this condition, subject to all the other premises.
   - WHAT THE STATEMENT OF [join] DOES NOT COVER
     (SimplifyJoinPointsJoinSpec.v): an equation of a common
     subexpression that is propagated; extra parameters; a use that
     the extra arguments say is invalid; a join of typing
     environments that returns an analysis (the n-way join, where it
     returns). THE MODEL'S JOIN IS THE TEXT OF THE N-WAY JOIN, AND
     THE MODEL HAS NO TEXT OF THE BINARY JOIN, the compiler's
     default: so no theorem of the model about its own join is about
     the binary join. THE RUNS OF THE COUNT ABOVE (ON RUNS) MADE THE
     BINARY JOIN: they had no flag for the join
     (SimplifyJoinPointsJoinSpec.v says more).
   - WHAT THE STATEMENT OF THE PARAMETERS AT THE UNKNOWN TYPES DOES
     NOT COVER (SimplifyJoinUnknownTypesSpec.v), where no join is
     made.

   THE OTHER PREMISES: the environment of the fork fits; the
   parameters are distinct and it knows none of them; that [good]
   gives [use_good]; [not_one_inlinable]; [no_extra_params].
   [handler_asks] IS NO RECORD OF ONE RUN: it says what calls return
   wherever they return, with every fuel and from every state, and
   does not say that a call returns. So, of two uses or more: UNDER
   AN INTERPRETATION OF THE DECLARED NAMES IN WHICH THE FLAG READS AS
   SET FROM ONE STATE AND AS OFF FROM ANOTHER, BOTH SIDES ARE ASKED,
   whatever the flag is in a run that is looked at.

   NOT SAID: that the function returns; which of the two things
   holds. Nothing is said of the other fields of the downwards
   environment (so not whether it is marked cold), nor of the field
   [escapes] of the result. THE LIMITS of every theorem over the
   contracts are in the head of SimplifyContractsSpec.v.

   The proofs are in SimplifyJoinHandlerJoinProofs.v. This file
   follows no file of the compiler; [not_one_inlinable] names one
   call of the Rocq text of Simplify (Join_points.v 551; the OCaml
   original: simplify/join_points.ml 325); [flag_asks] one (489;
   400); [use_envs_ask] names, for each use, the function of the
   text that makes the environment of one use (the text calls it on
   each use through the list function: 475; the original: 387 to
   389); [join_side] one call (503; 408) and [handler_asks] two (483
   and 485; 397 and 398); each as a property of what a call returns.
   NO PROGRAM OF THE TEXT IS WRITTEN HERE: the list function is not
   named.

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
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Flambda_features Lifted_constant_state One_continuation_use
  Replay_history Scope Target_system.
From SimplifyPortAgainstModel Require Export SimplifyJoinPointsJoinSpec
  SimplifyJoinHandlerJoinContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The case, and the premises about the calls                            *)
(* ======================================================================== *)

(* NOT THE ONE INLINABLE USE OF A CONTINUATION THAT IS NOT RECURSIVE:
   A PREMISE ABOUT THE CASE, NOT COVERED BY A CONTRACT. If there is
   one use: the continuation is recursive, or, wherever the getter of
   the kind of the use returns, it returns [Non_inlinable]. Of no
   use, and of two uses or more, nothing is asked. *)
Definition not_one_inlinable (is_recursive : bool)
    (uses : list SimplifyPort.decl.One_continuation_use.t) : Prop :=
  forall use : SimplifyPort.decl.One_continuation_use.t,
    uses = [use] ->
    is_recursive = true
    \/ if_returns (SimplifyPort.decl.One_continuation_use.use_kind use)
         (fun kind =>
            exists escapes : bool,
              kind
              = SimplifyPort.decl.Continuation_use_kind.Non_inlinable escapes).

(* WHAT IS ASKED AT THE FLAG OF THE JOIN AT JOIN POINTS: A PART OF THE
   PREMISE BELOW. Of no use and of one use, [with_join] is asked (the
   compiler makes the join whatever the flag is). Of two uses or
   more: wherever the compiler's function that reads the flag
   returns, WITH EVERY FUEL AND FROM EVERY STATE, [with_join] is
   asked if it returns [true], and [without_join] if it returns
   [false]. NOTHING IS SUPPOSED OF THE VALUE OF THE FLAG. *)
Definition flag_asks
    (uses : list SimplifyPort.decl.One_continuation_use.t)
    (with_join without_join : Prop) : Prop :=
  (Datatypes.length uses <= 1 -> with_join)
  /\ (2 <= Datatypes.length uses ->
      if_returns (SimplifyPort.decl.Flambda_features.join_points tt)
        (fun flag =>
           (flag = true -> with_join) /\ (flag = false -> without_join))).

(* The environments made for the uses read as environments of the
   model, one for one. *)
Definition use_envs_read (R : readings) (X : expr_readings)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t
            SimplifyPort.decl.Apply_cont_rewrite_id.t
            SimplifyPort.decl.Continuation_use_kind.t))
    (use_ms : list Typing_env.t) : Prop :=
  Forall2
    (fun u use_m =>
       match u with
       | T3 denv_use _ _ => env_reads R (denv_typing_env X denv_use) use_m
       end)
    use_envs use_ms.

(* WHAT IS ASKED OF THE ENVIRONMENTS MADE FOR THE USES, use by use: A
   PART OF THE PREMISE BELOW. Wherever the function of the text that
   makes the environment of one use returns, on the first use, with
   no replay history, the same is asked of the uses after it; and
   [asked] is asked of the environments that the calls returned, in
   the order of the uses. It does not say that a call returns. *)
Fixpoint use_envs_ask (is_recursive : bool)
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (uses : list SimplifyPort.decl.One_continuation_use.t)
    (asked :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t
            SimplifyPort.decl.Apply_cont_rewrite_id.t
            SimplifyPort.decl.Continuation_use_kind.t) ->
       Prop)
    {struct uses} : Prop :=
  match uses with
  | [] => asked []
  | use :: uses =>
    if_returns
      (SimplifyPort.Join_points.compute_use_env_with_ids None is_recursive
         params' use)
      (fun u =>
         use_envs_ask is_recursive params' uses (fun us => asked (u :: us)))
  end.

(* THE USES AND THEIR APPLICATIONS, one for one: each use reads as its
   application, and has the premises of the statement of the
   environment of a use (SimplifyJoinUseEnvSpec.v), with no replay
   history. *)
Definition uses_fit (R : readings) (X : expr_readings) (J : join_readings)
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (uses : list SimplifyPort.decl.One_continuation_use.t)
    (applications : list (Typing_env.t * list simple)) : Prop :=
  Forall2
    (fun use application =>
       use_reads R X use application
       /\ use_inputs_fit R (fst application) params kinds (snd application)
            (SimplifyPort.env.One_continuation_use.arg_types
               (ocu_text X use))
       /\ use_asks R X J None params' use)
    uses applications.

(* WHAT IS ASKED WHERE THE JOIN IS MADE: A PART OF THE PREMISE BELOW.
   The uses fit their applications ([uses_fit]); and, wherever the
   definition of the parameters returns, on the environment of the
   fork after the lifted constants, the three premises of the
   statement of [join] about its calls hold of what those calls
   returned ([extra_args_ok], [cse_join_nothing], [join_answers],
   SimplifyJoinPointsJoinSpec.v), the last with this property of the
   answer: [joined] holds of every source that the environment with
   the parameters defined reads as, of every list of environments
   that the environments made for the uses read as, and of the
   answer. *)
Definition join_side (R : readings) (X : expr_readings) (J : join_readings)
    (cut_after : option SimplifyPort.decl.Scope.t)
    (denv2 : SimplifyPort.decl.Downwards_env.t)
    (lifted : SimplifyPort.decl.Lifted_constant_state.t)
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
    (uses : list SimplifyPort.decl.One_continuation_use.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t
            SimplifyPort.decl.Apply_cont_rewrite_id.t
            SimplifyPort.decl.Continuation_use_kind.t))
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (applications : list (Typing_env.t * list simple))
    (joined : Typing_env.t -> list Typing_env.t -> Typing_env.t -> Prop)
    : Prop :=
  uses_fit R X J params' params kinds uses applications
  /\ if_returns
       (SimplifyPort.decl.Downwards_env.define_parameters false denv2
          params')
       (fun denv3 =>
          extra_args_ok extra use_envs
          /\ cse_join_nothing X denv3 use_envs params'
          /\ join_answers R X cut_after denv3 params' lifted use_envs extra
               (fun target =>
                  forall (source : Typing_env.t)
                    (use_ms : list Typing_env.t),
                    env_reads R (denv_typing_env X denv3) source ->
                    use_envs_read R X use_envs use_ms ->
                    joined source use_ms target)).

(* WHAT IS ASKED WHERE NO JOIN IS MADE: A PART OF THE PREMISE BELOW.
   What [no_join_asks] (SimplifyJoinHandlerNoJoinSpec.v) asks after
   the lifted constants: if there is a parameter, the width of the
   machine of the environment is the 64-bit one; and the calls for
   the parameters are asked [unknown_types_asks]
   (SimplifyJoinUnknownTypesSpec.v). *)
Definition no_join_side (R : readings) (X : expr_readings)
    (J : join_readings) (denv2 : SimplifyPort.decl.Downwards_env.t)
    (params' : SimplifyPort.decl.Bound_parameters.t) : Prop :=
  (params_of J params' <> [] ->
   SimplifyPort.env.Downwards_env.machine_width (de_text X denv2)
   = SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four)
  /\ unknown_types_asks R X J denv2 params'.

(* WHAT IS ASKED OF THE CALLS: A PREMISE, NOT COVERED BY A CONTRACT.
   IT IS NO RECORD OF ONE RUN. Wherever the environments of the uses
   are made ([use_envs_ask]); wherever the call that sets the replay
   history of the environment of the fork then returns; wherever the
   call that adds the lifted constants then returns: the typing
   environment of what is returned reads as every environment of the
   model that the one before the call read as (NO EARLIER READING IS
   LOST BY THE ADDITION; one way); and, at the flag ([flag_asks]),
   [join_side] is asked where the join is made and [no_join_side]
   where it is not. It does not say that a call returns. *)
Definition handler_asks (R : readings) (X : expr_readings)
    (J : join_readings)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (cut_after : option SimplifyPort.decl.Scope.t) (is_recursive : bool)
    (env_at_fork : SimplifyPort.decl.Downwards_env.t)
    (lifted : SimplifyPort.decl.Lifted_constant_state.t)
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
    (uses : list SimplifyPort.decl.One_continuation_use.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (applications : list (Typing_env.t * list simple))
    (joined : Typing_env.t -> list Typing_env.t -> Typing_env.t -> Prop)
    : Prop :=
  use_envs_ask is_recursive params' uses
    (fun use_envs =>
       if_returns
         (SimplifyPort.decl.Downwards_env.with_replay_history replay
            env_at_fork)
         (fun denv1 =>
            if_returns
              (SimplifyPort.decl.Downwards_env.add_lifted_constant_state None
                 denv1 lifted)
              (fun denv2 =>
                 (forall tenv : Typing_env.t,
                    env_reads R (denv_typing_env X denv1) tenv ->
                    env_reads R (denv_typing_env X denv2) tenv)
                 /\ flag_asks uses
                      (join_side R X J cut_after denv2 lifted params' extra
                         uses use_envs params kinds applications joined)
                      (no_join_side R X J denv2 params')))).

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

Definition compute_handler_env_at_fork_statement : Prop :=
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
    maps ->
    handler_texts X ->
    typing_env_texts X ->
    param_definitions J ->
    join_calls ->
    timed_calls ->
    unknown_types_texts X ->
    forall good : Typing_env.t -> static_env -> env -> Prop,
      (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
         good tenv statics valuation -> use_good tenv statics valuation) ->
      forall (joined :
                Typing_env.t -> list Typing_env.t -> Typing_env.t -> Prop)
        (replay : option (SimplifyPort.decl.Replay_history.t * bool))
        (cut_after : option SimplifyPort.decl.Scope.t)
        (uses : list SimplifyPort.decl.One_continuation_use.t)
        (is_recursive : bool)
        (env_at_fork : SimplifyPort.decl.Downwards_env.t)
        (lifted : SimplifyPort.decl.Lifted_constant_state.t)
        (params' : SimplifyPort.decl.Bound_parameters.t)
        (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
        (tenv : Typing_env.t) (params : list variable)
        (kinds : list (flambda_kind * param_subkind))
        (applications : list (Typing_env.t * list simple)),
        env_reads R (denv_typing_env X env_at_fork) tenv ->
        params_read X J params' params kinds ->
        typing_env_fits tenv ->
        NoDup params ->
        Forall (fun x => Typing_env.mem None tenv (Name_var x) = false)
          params ->
        not_one_inlinable is_recursive uses ->
        no_extra_params J extra ->
        handler_asks R X J replay cut_after is_recursive env_at_fork lifted
          params' extra uses params kinds applications joined ->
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
                  /\ ((2 <= Datatypes.length uses
                       /\ handler_made tenv params kinds target)
                      \/ exists (source : Typing_env.t)
                           (use_ms : list Typing_env.t),
                           params_defined tenv params (map fst kinds) source
                           /\ Forall2
                                (fun application use_m =>
                                   use_made good (fst application) params
                                     kinds (snd application) use_m)
                                applications use_ms
                           /\ joined source use_ms target)).
