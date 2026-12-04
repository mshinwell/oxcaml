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


(* WHAT THE DECLARED [simplify_simples] AND [simplify_simple] RETURN, IN
   THE FORM OF THE STATES.

   WHAT IT IS OF. On the way down of an [Apply_cont] the text calls
   the declared [Simplify_simple.simplify_simples] on the arguments
   (Simplify_apply_cont_expr.v), and what it returns goes to the
   record of the use of the continuation: the simples, and their
   types, which the fold of the meets takes
   (SimplifyFoldMeetsStatesSpec.v). On the way down of a [Switch]
   the text calls the declared [Simplify_simple.simplify_simple] on
   the scrutinee (Simplify_switch_expr.v). The landed proofs say
   what the two calls return in the form of all states and of one
   reading: the lemma [simplify_simples_read]
   (SimplifyApplyContProofs.v), from the groups [texts],
   [accumulator] and [simples]; and, for the scrutinee, the field
   [text_simplify_simple] of the group [switches] with the theorem
   [simplify_simple_correct] (SimplifySimpleProofs.v; used in
   SimplifySwitchProofs.v). HERE THE READING IS OF EACH STATE ([Rs])
   and the premises are in the form
   of the states: the calls of [simplify_simple0] one after the
   other ([simple_calls], [simples_calls]), as the two statements of
   SimplifySimplesCallsPortSpec.v take them for the texts of the two
   functions.

   WHAT IS HERE.
   - [simplify_simples_text_claim], [simplify_simple_text_claim]: the
     field [text_simplify_simples] of the group [texts] and the
     field [text_simplify_simple] of the group [switches], each
     under a name.
   - [simplify_simples_read_states_statement]: the conclusion of
     [simplify_simples_read], with the readings at the states.
   - [simplify_simple_declared_states_statement]: the conclusion of
     [simplify_simple_states_statement], of the declared function.
   - [texts_give_simplify_simples_text_claim_statement],
     [switches_give_simplify_simple_text_claim_statement]: each
     group gives its claim.
   The four statements are proved in
   SimplifySimplesReadStatesProofs.v.

   THE PREMISES, EACH AS ITS DEFINITION SAYS IT. EACH IS ASSUMED
   WHERE A STATEMENT TAKES IT; NONE IS PROVED HERE.
   - [readings_follow] (SimplifyStatesSpec.v), of the states of the
     record and the readings [Rs]: from a state to a state that
     stays from it, a simple, a type and an environment that the
     state before held, and the type of a variable of an accumulator
     that it held, have the same reading; and the type that the
     reading gives a variable of an accumulator held at a state with
     [ok] is held there. A law of the readings. The proofs here give
     it to the two theorems of SimplifySimplesCallsPortProofs.v and
     take no field of it themselves.
   - [normal_mode_claim], [fold_right_text_claim]
     (SimplifySimplesCallsPortSpec.v): [Name_mode.normal] is the
     constructor [Normal]; the declared [List.fold_right] runs as
     its text. The statement of the one simple does not take the
     claim of the fold.
   - [simplify_simples_text_claim], [simplify_simple_text_claim]:
     each declared function runs as its text. TWO CONTRACTS OF TEXT.
   - THE PREMISE ON THE CALLS, inside [if_returns_okp]: from the
     state of the call, the calls of [simplify_simple0] are as
     [simples_calls] asks (as [simple_calls] asks, for the one
     simple) for the model's environment [tenv]: where
     [DA.typing_env] returns, the environment answered reads as
     [tenv], and the calls after it are as [type_simple_calls] and
     [coercion_calls] ask. A PREMISE ON THE CALLS OF A STATEMENT, AND
     NO CLAIM OF A GROUP; the head of SimplifySimplesCallsPortSpec.v
     says what may not hold of the compiler there.
   - AT THE STATE OF THE CALL (a state with [ok] of the record that
     holds the accumulator and the simples, where the call returns):
     for the list, the simples read as [args_m], each may occur in
     terms of [tenv] at the normal name mode, and the arguments are
     of the kinds [ks_m] ([args_of_kinds], SimplifyApplyContSpec.v:
     where the model's environment answers a type and a canonical
     element for an argument, the type is of the kind and the
     element may occur in terms and is of the kind).
   THE CONCLUSION FOR THE LIST, AT THE STATE AFTER: the five parts of
   the conclusion of [simplify_simples_read]. The simples returned
   read as [args_m'], the canonical elements of the arguments; the
   types returned read as aliases of those elements; each type has a
   reading that fits [tenv] and is of the kind at its place; each
   element may occur in terms of [tenv] at the normal name mode.
   These are what [fold_meets_states_statement]
   (SimplifyFoldMeetsStatesSpec.v) takes at the state of the fold.
   THE CONCLUSION FOR THE ONE SIMPLE: that of
   [simplify_simple_states_statement], word for word.

   WHAT MAY NOT HOLD OF THE COMPILER, as far as it is known. The two
   contracts of text are of the declared functions and of Simplify's
   Rocq text of them (Simplify_simple.v): each stands or not with
   that text and with the reading of the declared result as the
   record of the text ([simples_result_text]); the comments at the
   two fields that they repeat say what was read for each and, for
   [simplify_simple], what a test outside this tree ran. The premise
   on the calls is not shown; a count on runs was made at the
   compiler's call of the typing of a simple, and a count is not the
   premise (the head of SimplifySimplesCallsPortSpec.v, at the words
   WHAT A COUNT ON RUNS FOUND AT THE CALL).

   WHAT THE TWO RETURNED-ANSWER STATEMENTS DO NOT SAY.
   - Nothing where a call raises or the fuel runs out.
   - They are of the states of a record of runs ([record_states
     starts]), as the two theorems that the proofs use are.
   - Nothing of what the states keep over the call: the two
     declared functions are calls of the list of the record (the
     Lemmas [simplify_simples_keeps] and [simplify_simple_keeps] of
     SimplifySimplesReadStatesProofs.v).
   - USED BY ONE CASE, THROUGH TWO WALKS. The theorem
     [simplify_simples_read_states] (SimplifySimplesReadStatesProofs.v)
     is applied in the proofs of the walks down of an [Apply_cont] and
     of a [Switch] in the form of the states
     (SimplifyApplyContDownCallsProofs.v,
     SimplifySwitchDownCallsProofs.v), and
     [simplify_simple_declared_states] in the second. THE CASE over
     the two walks is the way down of a [Switch] at its calls
     ([simplify_switch_down_calls_statement],
     SimplifySwitchDownCallsCaseSpec.v). NOT SO: no case of the way
     down of an [Apply_cont] is over its walk, and no statement of
     another file takes a definition of this file by its name.

   WHERE THE TEXT IS FROM. [simplify_simples_text_claim] repeats the
   field [text_simplify_simples] of [texts]
   (SimplifyExprContractsSpec.v), and [simplify_simple_text_claim]
   the field [text_simplify_simple] of [switches]
   (SimplifySwitchContractsSpec.v). The premises and the conclusion
   of [simplify_simples_read_states_statement] repeat those of
   [simplify_simples_read] (SimplifyApplyContProofs.v), in the form
   of [simplify_simples_states_statement]
   (SimplifySimplesCallsPortSpec.v): the reading of the accumulator
   is inside [simples_calls], and the readings of the result are at
   the state after. [simplify_simple_declared_states_statement]
   repeats [simplify_simple_states_statement] of that file with the
   declared function in the place of the text and one premise more,
   the contract of text.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_simple.
From SimplifyPort.decl Require Downwards_acc Flambda2_types Name_mode Simple
  Simplify_simple.
From SimplifyPortAgainstModel Require Import SimplifyExprContractsSpec
  SimplifyApplyContSpec SimplifySwitchContractsSpec.
From SimplifyPortAgainstModel Require Export SimplifySimplesCallsPortSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The two claims of text                                                *)
(* ======================================================================== *)

(* The declared [Simplify_simple.simplify_simples] runs as its text,
   through the reading of its result as the record of the text
   ([simples_result_text]). *)
(* ASSUMED where a statement takes it. A CONTRACT OF TEXT. The evidence
   of the field [text_simplify_simples] of [texts]
   (SimplifyExprContractsSpec.v), which says this. *)
Definition simplify_simples_text_claim : Prop :=
  forall (dacc : SimplifyPort.decl.Downwards_acc.t)
    (simples : list SimplifyPort.decl.Simple.t),
    runs_as_text
      (SimplifyPort.decl.Simplify_simple.simplify_simples dacc simples)
      simples_result_text
      (SimplifyPort.Simplify_simple.simplify_simples dacc simples).

(* The declared [Simplify_simple.simplify_simple] runs as its text. *)
(* ASSUMED where a statement takes it. A CONTRACT OF TEXT. The evidence
   of the field [text_simplify_simple] of [switches]
   (SimplifySwitchContractsSpec.v), which says this. *)
Definition simplify_simple_text_claim : Prop :=
  forall (dacc : SimplifyPort.decl.Downwards_acc.t)
    (smp : SimplifyPort.decl.Simple.t)
    (mode : SimplifyPort.decl.Name_mode.t),
    runs_as_text
      (SimplifyPort.decl.Simplify_simple.simplify_simple dacc smp mode)
      (fun p => p)
      (SimplifyPort.Simplify_simple.simplify_simple dacc smp mode).

(* ======================================================================== *)
(* 2. What the declared [simplify_simples] returns                          *)
(* ======================================================================== *)

(* THE DECLARED [simplify_simples], IN THE FORM OF THE STATES. At each
   state with [ok] of the record that holds the accumulator and the
   list, from which the calls of [simplify_simple0] are as
   [simples_calls] asks for the model's environment [tenv], where the
   call returns: if, AT THE STATE OF THE CALL, the simples read as
   [args_m], each may occur in terms of [tenv] at the normal name
   mode, and the arguments are of the kinds [ks_m]
   ([args_of_kinds]), then, AT THE STATE AFTER, the simples returned
   read as the canonical elements of the arguments, the types
   returned read as aliases of those elements, each type has a
   reading that fits [tenv] and is of the kind at its place, and each
   canonical element may occur in terms of [tenv] at the normal name
   mode. *)
Definition simplify_simples_read_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings),
    readings_follow (record_states starts) Rs ->
    normal_mode_claim ->
    fold_right_text_claim ->
    simplify_simples_text_claim ->
    forall (dacc : SimplifyPort.decl.Downwards_acc.t)
      (args : list SimplifyPort.decl.Simple.t) (tenv : Typing_env.t)
      (ks_m : list flambda_kind),
      if_returns_okp (record_states starts)
        (simples_calls (record_states starts) Rs dacc args tenv)
        (dacc, args)
        (SimplifyPort.decl.Simplify_simple.simplify_simples dacc args)
        (fun s r s' =>
           forall args_m : list simple,
             Forall2 (simple_reads (Rs s)) args args_m ->
             Forall
               (fun arg_m =>
                  Typing_env.mem_simple
                    (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                  = true)
               args_m ->
             args_of_kinds tenv args_m ks_m ->
             exists args_m' : list simple,
               Forall2 (simple_reads (Rs s'))
                 (SimplifyPort.decl.Simplify_simple.simples r) args_m'
               /\ Forall2
                    (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
                    args_m args_m'
               /\ Forall2 (alias_read (Rs s'))
                    (SimplifyPort.decl.Simplify_simple.simple_tys r) args_m'
               /\ Forall2
                    (fun ty k =>
                       exists t : flambda_type,
                         type_reads (Rs s') ty t /\ type_fits tenv t
                         /\ kind t = k)
                    (SimplifyPort.decl.Simplify_simple.simple_tys r) ks_m
               /\ Forall
                    (fun c =>
                       Typing_env.mem_simple
                         (Some FlambdaBindingTime.Name_mode.normal) tenv c
                       = true)
                    args_m').

(* ======================================================================== *)
(* 3. What the declared [simplify_simple] returns                           *)
(* ======================================================================== *)

(* THE DECLARED [simplify_simple] at any name mode [mode], IN THE FORM
   OF THE STATES: the conclusion of [simplify_simple_states_statement]
   (SimplifySimplesCallsPortSpec.v), from a state from which the
   calls of [simplify_simple0] are as [simple_calls] asks. *)
Definition simplify_simple_declared_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings),
    readings_follow (record_states starts) Rs ->
    normal_mode_claim ->
    simplify_simple_text_claim ->
    forall (dacc : SimplifyPort.decl.Downwards_acc.t)
      (smp : SimplifyPort.decl.Simple.t)
      (mode : SimplifyPort.decl.Name_mode.t) (tenv : Typing_env.t),
      if_returns_okp (record_states starts)
        (simple_calls (record_states starts) Rs dacc smp mode tenv)
        (dacc, smp, mode)
        (SimplifyPort.decl.Simplify_simple.simplify_simple dacc smp mode)
        (fun s
           (answer :
             SimplifyPort.decl.Flambda2_types.t * SimplifyPort.decl.Simple.t)
           s' =>
           forall arg_m : simple,
             simple_reads (Rs s) smp arg_m ->
             Typing_env.mem_simple None tenv arg_m = true ->
             exists (ty_m : flambda_type) (c_m : simple),
               type_reads (Rs s') (fst answer) ty_m
               /\ simple_reads (Rs s') (snd answer) c_m
               /\ Typing_env.type_simple_in_term_exn tenv
                    (Some (name_mode_of mode)) arg_m
                  = Some (Some (ty_m, c_m))
               /\ (mode = SimplifyPort.decl.Name_mode.normal ->
                   Typing_env.mem_simple
                     (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                   = true ->
                   FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m
                     ty_m
                   /\ FlambdaTypingEnvRefinementSpec.canonical_in_terms
                        tenv arg_m c_m)).

(* ======================================================================== *)
(* 4. From the groups [texts] and [switches]                                *)
(* ======================================================================== *)

(* THE GROUP [texts] GIVES THE CLAIM OF [simplify_simples]: its field
   [text_simplify_simples] says it, at any reading. *)
Definition texts_give_simplify_simples_text_claim_statement : Prop :=
  forall X : expr_readings, texts X -> simplify_simples_text_claim.

(* THE GROUP [switches] GIVES THE CLAIM OF [simplify_simple]: its field
   [text_simplify_simple] says it, at any readings. *)
Definition switches_give_simplify_simple_text_claim_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings),
    switches R X S -> simplify_simple_text_claim.
