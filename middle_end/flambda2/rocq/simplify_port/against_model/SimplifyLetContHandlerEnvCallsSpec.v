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

(* THE TWO CALLS THAT THE WAY DOWN OF A [Let_cont] MAKES ON THE
   ENVIRONMENT OF A HANDLER, AFTER THE JOIN, KEEP ITS READING: two
   claims of text, two claims on the typing environment each stated
   AT ONE CALL, and what they give. Definitions and two statements;
   the proofs are in SimplifyLetContHandlerEnvCallsProofs.v.

   WHY. Between the answer of [Join_points.compute_handler_env] and
   the call on the handler, the text of the way down of a
   [Let_cont] (Simplify_let_cont_expr.v, 1955 to 1959) calls
   [DE.with_code_age_relation] and [DE.bump_current_level_scope] on
   the environment answered. The clauses of that way down
   (SimplifyLetContClausesSpec.v, SimplifyLetContKeptClausesSpec.v)
   ask that the accumulator of the call on the handler reads as the
   environment of the handler, and the statements of
   [compute_handler_env] say what its answer reads as. This file
   says what the two calls between do to the reading of the typing
   environment of the text of the environment.

   WHAT THE TWO CALLS CHANGE, AND THE READING. The first replaces
   the code age relation of the typing environment; the second gives
   its current level the next scope, and the level keeps what it has
   (types/env/typing_env.ml 919, and 921 to 922 with 103). The
   reading of an environment ([env_reads], SimplifyReadingsSpec.v) is
   a relation, an argument of these proofs. THE MODEL'S ENVIRONMENT
   HAS BOTH: a code age relation and levels with their scopes
   (FlambdaTypingEnv.v, [Typing_env.t]), and its own
   [with_code_age_relation] and [bump_current_level_scope]. The
   claims on the functions of the typing environment
   (SimplifyTypingEnvContractsSpec.v) do not say what the reading
   does with either.
   THE TWO CLAIMS HERE ARE TRUE OF THE READING THAT THE REPLAY OF THE
   TESTS MAKES, BY ITS TEXT AND BY THE TEXT OF THE COMPILER'S TYPING
   ENVIRONMENT, AS FAR AS THE LINES NAMED HERE SHOW
   (middle_end/flambda2/tests/semantics/types/
   provers_of_compilations.ml, 186 to 324: it takes the names by a
   cut after the initial scope and the defined symbols, with their
   kinds, modes, types and canonical simples, and replays them in
   the model's empty environment).
   THE CODE AGE RELATION: that replay names none. The functions of
   types/env/typing_env.ml that it calls beside the cut
   ([defined_symbols]; [mem], which the replay's lines 174 to 177
   call; [find]; [aliases_of_simple];
   [get_canonical_simple_ignoring_name_mode];
   [stable_compare_simples]), with those of that file that they
   call (its lines 139 to 140, 318 to 319, 373 to 629, 992 to 1000
   and 1034 to 1044), name neither a code age relation nor the
   scope of a level, but where [find] prints an environment in the
   message of a fatal error (418, 427 and 464). The bottom flag,
   which the test puts on the result, is a field of the record
   (137).
   THE SCOPE: the replay names a scope in one place, its cut (187),
   AND THE CUT DOES READ THE SCOPES OF THE LEVELS: it answers
   nothing where the current scope is not after the scope given,
   and otherwise the current level with the earlier levels, the
   latest first, as long as their scope is after the one given
   (typing_env.ml 924 to 943, with 344). SO THE CLAIM ON THE SECOND
   CALL RESTS ON THIS, WHICH THE TEXT OF THAT FILE GIVES: NO LEVEL
   OF A TYPING ENVIRONMENT HAS THE INITIAL SCOPE. The type is
   abstract (typing_env.mli 17). That file writes out one record of
   it, in [create]: its current level has the scope next after the
   initial one, and it has no earlier level (346 to 360). It makes
   or changes a current level in these other places only:
   [increment_scope], at the scope next after the current one,
   which is the one place that makes an earlier level, of the level
   that was current (364 to 371); three additions to the current
   level, at the current scope (675, 706, 819); two functions that
   change what a level caches and keep its scope (83 to 87 with
   637; 94 to 99 with 1114 to 1117); and the second call itself, at
   the next scope (103 with 921 to 922). The scope next after a
   scope is one more, and the initial one is 0
   (term_basics/scope.ml 19 and 21; nothing here speaks of the
   overflow of an integer). So a cut after the initial scope takes
   every level of an environment, before the second call and after
   it, and the names that the replay takes are the same. The first
   call changes no level (typing_env.ml 919).
   NOT READ FOR THIS: the functions of other files that those
   functions call.
   IF THE READING WERE MEANT TO CARRY THE CODE AGE RELATION OR THE
   SCOPES, THE TRUE CLAIM WOULD BE that the environment answered
   reads as the model's [with_code_age_relation] (or
   [bump_current_level_scope]) of what the one given read as, AND
   EVERY CLAUSE OF THE WAY DOWN OF A [Let_cont] WOULD HAVE THAT
   ENVIRONMENT FOR ITS HANDLER.
   WHERE THIS BITES: the model's meet of two code identifiers reads
   the relation of its environment ([meet_code_id], FlambdaMeet.v,
   by [Meet_env.code_age_relation], FlambdaMeetEnv.v). What a type
   says of a code identifier rests on that relation, and a reading
   that does not read it does not carry that.
   TESTED, OF ONE READING, by a test outside this tree, on 1 and 2
   December 2026, on the compiler of this tree with a probe after
   the two calls (simplify_let_cont_expr.ml 1369 and 1370). THE PROGRAMS, eight
   sets: the 1021 .fl units of the tests of this tree and the 79
   implementations of the standard library, each at the default and
   at -O3, each with the binary join and with the n-way join.
   THE READING: the replay that the test makes (the names by a cut
   after the
   initial scope and the defined symbols, their kinds, modes, types
   and canonical simples, replayed in the model's empty environment,
   with the bottom flag of the compiler's environment put on the
   result). WHAT WAS COMPARED, at each call of the two lines in
   those runs, for each of the two calls: the replay of the
   environment answered against the replay of the environment
   given. THE COUNTS, the same for the two claims: the two replays
   are the same environment of the model at 5117 to 27582 calls a
   set of the eight; they differ, or one reads alone, at 0 calls of
   every set; neither reads at 239 to 25910 calls a set (the
   environment stores a type of arrays or a coerced simple, which
   the model has not), and there nothing is compared.
   NOT SHOWN BY THAT TEST: the two claims as they are stated, of
   every environment of the model that the one given reads as. It
   is ONE reading, and that reading names no code age relation and
   reads the scopes only in a cut that takes every level (above):
   the test could fail only if a call changed a name, a kind, a
   mode, a type, a canonical simple or the bottom flag. A READING
   THAT CARRIES THE RELATION OR
   THE SCOPES IS NOT TESTED. The calls are those of these runs, of
   every continuation, not sorted by arm. The environment between
   the two calls was computed again by the test, with the
   compiler's own function, and not taken from the run.
   THE TWO CLAIMS OF TEXT ([handler_denv_texts]) ARE TESTED ON MADE
   INPUTS, not on the calls of a run: the compiler's function
   against the function that Rocq extracts from the text, the two
   answers compared word for word. [text_de_with_code_age_relation]
   on 168 inputs (56 environments made of 5 distinct ones, each
   with 3 relations) and [text_de_bump_current_level_scope] on the
   56 environments: 0 differ. What the two texts call on the typing
   environment is the compiler's own function on both sides. The
   test was linked with a build of the extracted text of 26
   November 2026, not with the compiler of the runs above; the
   definitions of the text and the functions of the compiler that
   it compares are the same text in both.

   AT ONE CALL, NOT OF EVERY STATE ([code_age_reads_at],
   [bump_scope_reads_at]). Each is of one call: this fuel, this
   state, this environment. Where it returns, the environment
   answered reads, at the state after, as every environment of the
   model that the one given read as at the state of the call. A
   statement that takes one says at which call; the two statements
   here take each at the call that the text of the function on the
   environment makes.

   THE TWO CLAIMS OF TEXT ([handler_denv_texts]): the declared
   function on the environment runs as its text, in the form of
   [with_replay_history_text] (SimplifyJoinUseEnvTextsSpec.v): at
   every fuel and from every state, the text of the environment read
   at any state.

   WHAT IS STATED, of each of the two functions, at the states of
   record ([de_with_code_age_reads_statement],
   [de_bump_scope_reads_statement]): from a state with [ok] that
   holds what the call is given, where the declared call returns and
   the claim holds at the call that its text makes there, the typing
   environment of the text of the environment answered reads, at
   the state after, as every environment of the model that the one
   of the environment given read as. With the law that the text of
   an environment held follows the states ([de_text_follows] of
   [expr_state_laws], SimplifyExprStateLawsSpec.v).

   WHAT IS NOT HERE: the accumulator of the call on the handler.
   After these two calls the text puts the environment in the
   accumulator and makes other calls on the accumulator before the
   call on the handler; nothing here says what they do, and no
   clause is changed here.

   This file follows no file of the compiler: it names two
   functions of the Rocq text of Simplify and writes out none of
   them.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Downwards_env Flambda2_types.
From SimplifyPortAgainstModel Require Import SimplifyReadingsSpec
  SimplifyJoinUseEnvTextsSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Module DEd := SimplifyPort.decl.Downwards_env.
Module DEt := SimplifyPort.env.Downwards_env.
Module TEd := SimplifyPort.decl.Flambda2_types.Typing_env.

Local Abbreviation CARt :=
  SimplifyPort.decl.Flambda2_types.Code_age_relation.t.

(* ======================================================================== *)
(* 1. The two claims of text                                                *)
(* ======================================================================== *)

Record handler_denv_texts (Xs : ocaml_state -> expr_readings) : Prop := {
  (* [DE.with_code_age_relation] runs as its text, the text of the
     environment read at any state [sx]. *)
  (* ASSUMED. ASKED AT EVERY FUEL AND FROM EVERY STATE. Text:
     env/Downwards_env.v 1891 to 1896; the original:
     simplify/env/downwards_env.ml 764 to 767.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head).
     Tested: see the head (on made inputs; not on the calls of a
     run). *)
  text_de_with_code_age_relation :
    forall (sx : ocaml_state) (car : CARt) (denv : DEd.t),
      runs_as_text (DEd.with_code_age_relation car denv) (de_text (Xs sx))
        (DEt.with_code_age_relation car (de_text (Xs sx) denv));
  (* [DE.bump_current_level_scope] runs as its text, the text of the
     environment read at any state [sx]. *)
  (* ASSUMED. ASKED AT EVERY FUEL AND FROM EVERY STATE. Text:
     env/Downwards_env.v 754 to 757; the original:
     simplify/env/downwards_env.ml 329 to 330.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head).
     Tested: see the head (on made inputs; not on the calls of a
     run). *)
  text_de_bump_current_level_scope :
    forall (sx : ocaml_state) (denv : DEd.t),
      runs_as_text (DEd.bump_current_level_scope denv) (de_text (Xs sx))
        (DEt.bump_current_level_scope (de_text (Xs sx) denv))
}.

(* ======================================================================== *)
(* 2. The two claims on the typing environment, each at one call            *)
(* ======================================================================== *)

(* AT ONE CALL OF [T.Typing_env.with_code_age_relation]: at this fuel
   and from this state, on this environment and this relation, where
   the call returns, the environment answered reads, at the state
   after, as every environment of the model that the one given read
   as at the state of the call. *)
(* TO BE ASSUMED OF THE CALLS OF A RUN, NOT OF EVERY STATE. Read:
   types/env/typing_env.ml 919 (the record with the relation
   replaced). MEANT: THIS PRESERVATION AT THIS CALL; the claim does
   not say in general what the reading retains of the relation. MAY
   FAIL IF the reading carries it: the model's environment has one
   ([Typing_env.code_age_relation], FlambdaTypingEnv.v), and no claim
   of these proofs says what the reading does with it. Tested: see
   the head (of one reading, which names no code age relation). *)
Definition code_age_reads_at (Rs : ocaml_state -> readings) (te : TEd.t)
    (car : CARt) (n : nat) (s : ocaml_state) : Prop :=
  forall (te' : TEd.t) (s' : ocaml_state),
    run (TEd.with_code_age_relation te car) n s = Returned te' s' ->
    forall tenv : Typing_env.t,
      env_reads (Rs s) te tenv -> env_reads (Rs s') te' tenv.

(* AT ONE CALL OF [T.Typing_env.bump_current_level_scope]: the same. *)
(* TO BE ASSUMED OF THE CALLS OF A RUN, NOT OF EVERY STATE. Read:
   types/env/typing_env.ml 921 to 922, with 103 (the scope of the
   current level is the next one; the level keeps what it has).
   MEANT: THIS PRESERVATION AT THIS CALL; the claim does not say in
   general what the reading retains of the scope. MAY FAIL IF the
   reading carries it: the model's environment has levels with their
   scopes ([Typing_env.current_level], FlambdaTypingEnv.v), and no
   claim of these proofs says what the reading does with them.
   Tested: see the head (one reading, which does not depend on it). *)
Definition bump_scope_reads_at (Rs : ocaml_state -> readings) (te : TEd.t)
    (n : nat) (s : ocaml_state) : Prop :=
  forall (te' : TEd.t) (s' : ocaml_state),
    run (TEd.bump_current_level_scope te) n s = Returned te' s' ->
    forall tenv : Typing_env.t,
      env_reads (Rs s) te tenv -> env_reads (Rs s') te' tenv.

(* ======================================================================== *)
(* 3. What the two give of the calls on the environment                     *)
(* ======================================================================== *)

(* [DE.with_code_age_relation], AT A STATE OF RECORD: from a state with
   [ok] that holds the relation and the environment, where the
   declared call returns, and where the claim holds at the call of
   [T.Typing_env.with_code_age_relation] that its text makes there
   (on the typing environment of the text of the environment given):
   the typing environment of the text of the environment answered
   reads, at the state after, as every environment of the model that
   the one of the environment given read as, at the state of the
   call. *)
Definition de_with_code_age_reads_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings),
    let St := record_states starts in
    expr_state_laws St Xs Us Ws ->
    handler_denv_texts Xs ->
    forall (car : CARt) (denv denv' : DEd.t) (n : nat) (s s' : ocaml_state),
      ok St s ->
      held St s (car, denv) ->
      run (DEd.with_code_age_relation car denv) n s = Returned denv' s' ->
      code_age_reads_at Rs (port_de_te Xs s denv) car n s ->
      forall tenv : Typing_env.t,
        env_reads (Rs s) (port_de_te Xs s denv) tenv ->
        env_reads (Rs s') (port_de_te Xs s' denv') tenv.

(* [DE.bump_current_level_scope], AT A STATE OF RECORD: the same. *)
Definition de_bump_scope_reads_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings),
    let St := record_states starts in
    expr_state_laws St Xs Us Ws ->
    handler_denv_texts Xs ->
    forall (denv denv' : DEd.t) (n : nat) (s s' : ocaml_state),
      ok St s ->
      held St s denv ->
      run (DEd.bump_current_level_scope denv) n s = Returned denv' s' ->
      bump_scope_reads_at Rs (port_de_te Xs s denv) n s ->
      forall tenv : Typing_env.t,
        env_reads (Rs s) (port_de_te Xs s denv) tenv ->
        env_reads (Rs s') (port_de_te Xs s' denv') tenv.
