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


(* CR mshinwell: [simple_calls], through [coercion_calls], asks four
   calls of the text of [simplify_simple0] (Simplify_simple.v 50, 55,
   59 and 60; simplify/simplify_simple.ml 24, 25, 28 and 29) one after
   another, in the order of that text: [DA.typing_env], then
   [TE.type_simple_in_term_exn] on the environment answered, then
   [Simple.coercion] on the simple answered and [Coercion.is_id] on
   that coercion. They are predicates of these proofs (nests of
   [later_ok]), and not a transcription of that text as a function
   (PROVENANCE.md has the row). This file has the MIT header of an
   original file: are more credits owed? *)

(* The statements here say what [simplify_simple] and [simplify_simples]
   (Simplify_simple.v) give under premises on the calls that
   [simplify_simple0] makes, in the form of the states. They are proved in
   SimplifySimplesCallsPortProofs.v. README.md explains the terms reading,
   contract, the form of the states, nest of premises on calls, anchored,
   the machine of the text, states of record and readings follow the states.

   The premises follow the calls of [simplify_simple0] at lines 50, 55, 59
   and 60 of Simplify_simple.v, which follow lines 24, 25, 28 and 29 of
   simplify/simplify_simple.ml: [DA.typing_env], then
   [TE.type_simple_in_term_exn], then [Simple.coercion] and [Coercion.is_id].
   [type_simple_calls] and [coercion_calls] repeat the fields
   [type_simple_in_term] and [coercion_of_reading] of [simples]
   (SimplifySimpleContractsSpec.v), with the readings at the states.

   [simplify_simple_states_statement] and
   [simplify_simples_states_statement] conclude, at the states of record,
   what [simplify_simple_correct_statement] and
   [simplify_simples_correct_statement] (SimplifySimpleSpec.v) conclude,
   with the readings at the states. Three statements derive the premises
   from the group [simples], the last with [accumulator], at a reading that
   is the same at every state; one derives from [simples] the two claims
   [normal_mode_claim] and [fold_right_text_claim]. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_simple.
From Simplify.decl Require Coercion Downwards_acc Flambda2_types List
  Name_mode Simple.
From SimplifyAgainstModel Require Export SimplifySimpleContractsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyReachedSpec SimplifyTextCallsSpec
  SimplifySimplesCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premise on a call of the typing of a simple                       *)
(* ======================================================================== *)

(* From each state after [s0] with [ok] that holds the inputs, if this call
   of [TE.type_simple_in_term_exn] returns: for readings [tenv] of [te] and
   [arg_m] of [smp] at that state with [mem_simple None] true of them, the
   model's [type_simple_in_term_exn] answers a type and a canonical element
   that are readings of the returned type and simple at the state after. No
   statement of this folder gives this premise of a call of the compiler;
   [simples_give_type_simple_calls_statement] gives it from [simples] at one
   reading for all states. *)
Definition type_simple_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (mode : Simplify.decl.Name_mode.t)
    (smp : Simple.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, mode, smp)
    (T.Typing_env.type_simple_in_term_exn te (Some mode) smp)
    (fun s answer s' =>
       forall (tenv : FlambdaTypingEnv.Typing_env.t)
         (arg_m : FlambdaIdentifiers.simple),
         env_reads (Rs s) te tenv ->
         simple_reads (Rs s) smp arg_m ->
         FlambdaTypingEnv.Typing_env.mem_simple None tenv arg_m = true ->
         exists (ty_m : FlambdaTypeGrammar.flambda_type)
           (c_m : FlambdaIdentifiers.simple),
           FlambdaTypingEnv.Typing_env.type_simple_in_term_exn tenv
             (Some (name_mode_of mode)) arg_m
           = Some (Some (ty_m, c_m))
           /\ type_reads (Rs s') (fst answer) ty_m
           /\ simple_reads (Rs s') (snd answer) c_m).

(* This is [gtype_simple_calls] (SimplifySimplesCallsSpec.v) at the
   machine of the text and the declared call. *)
Definition port_type_simple_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (mode : Simplify.decl.Name_mode.t) (smp : Simple.t)
    (s0 : ocaml_state) : Prop :=
  gtype_simple_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of Simplify.decl.Name_mode.t)
    (dcode_of T.t) (dcode_of Simple.t) (fun s => port_readings (Rs s))
    name_mode_of T.Typing_env.type_simple_in_term_exn te mode smp s0.

(* The two forms of the premise are equivalent. *)
Definition port_type_simple_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (mode : Simplify.decl.Name_mode.t) (smp : Simple.t)
    (s0 : ocaml_state),
    port_type_simple_calls St Rs te mode smp s0
    <-> type_simple_calls St Rs te mode smp s0.

(* ======================================================================== *)
(* 2. The premise on a call of the coercion of a simple                     *)
(* ======================================================================== *)

(* From each state after [s0] with [ok] that holds [smp], if
   [Simple.coercion] returns and [smp] has a reading at that state: from
   each state after that return with [ok] that holds the coercion, a return
   of [Coercion.is_id] on it is [true]. No statement of this folder gives
   this premise of a call of the compiler;
   [simples_give_coercion_calls_statement] gives it from [simples] at one
   reading for all states. *)
Definition coercion_calls (St : states) (Rs : ocaml_state -> readings)
    (smp : Simple.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 smp (Simple.coercion smp)
    (fun s coercion s1 =>
       forall c_m : FlambdaIdentifiers.simple,
         simple_reads (Rs s) smp c_m ->
         (* CR-someday mshinwell: This asks that the coercion of a simple
            with a reading be the identity, so the statements that take
            [simple_calls] do not cover the branch of [simplify_simple0]
            where [Coercion.is_id] answers [false]. *)
         later_ok St s1 coercion (Simplify.decl.Coercion.is_id coercion)
           (fun _ b _ => b = true)).

(* This is [gcoercion_calls] (SimplifySimplesCallsSpec.v) at the machine
   of the text and the declared calls. *)
Definition port_coercion_calls (St : states) (Rs : ocaml_state -> readings)
    (smp : Simple.t) (s0 : ocaml_state) : Prop :=
  gcoercion_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simple.t) (dcode_of Simplify.decl.Coercion.t)
    (fun s => port_readings (Rs s)) Simple.coercion
    Simplify.decl.Coercion.is_id smp s0.

(* The two forms of the premise are equivalent. *)
Definition port_coercion_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (smp : Simple.t)
    (s0 : ocaml_state),
    port_coercion_calls St Rs smp s0 <-> coercion_calls St Rs smp s0.

(* ======================================================================== *)
(* 3. The calls of [simplify_simple0], one after the other                  *)
(* ======================================================================== *)

(* [DA.typing_env dacc] is asked from each later [ok] state holding [dacc]
   after [s0]. Its returned environment has reading [tenv] at the return
   state, which anchors [type_simple_calls]. The typing call's return state
   anchors [coercion_calls] on the returned simple. No statement of this
   folder gives this premise of a call of the compiler. *)
Definition simple_calls (St : states) (Rs : ocaml_state -> readings)
    (dacc : DA.t) (smp : Simple.t) (mode : Simplify.decl.Name_mode.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 dacc (DA.typing_env dacc)
    (fun _ te s1 =>
       env_reads (Rs s1) te tenv
       /\ type_simple_calls St Rs te mode smp s1
       /\ later_ok St s1 (te, mode, smp)
            (T.Typing_env.type_simple_in_term_exn te (Some mode) smp)
            (fun _ answer s2 => coercion_calls St Rs (snd answer) s2)).

(* This asks [simple_calls] of each simple of [args] at the normal name
   mode, all anchored at [s0], where [simplify_simples] is called. *)
Definition simples_calls (St : states) (Rs : ocaml_state -> readings)
    (dacc : DA.t) (args : list Simple.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (s0 : ocaml_state) : Prop :=
  Forall
    (fun smp =>
       simple_calls St Rs dacc smp Simplify.decl.Name_mode.normal tenv s0)
    args.

(* ======================================================================== *)
(* 4. The two claims of the group [simples] that name no reading            *)
(* ======================================================================== *)

(* [Name_mode.normal] is the constructor [Normal]. This is the field
   [normal_is_normal] of [simples] (SimplifySimpleContractsSpec.v) under a
   name, assumed by the statements that take it. *)
Definition normal_mode_claim : Prop :=
  Simplify.decl.Name_mode.normal = Simplify.decl.Name_mode.Normal.

(* [List.fold_right] runs as its text [fold_right_text]: for every
   function, list, start, fuel and state, with the same end, value and state.
   This is the field [list_fold_right] of [simples] under a name, assumed by
   the statements that take it. *)
Definition fold_right_text_claim : Prop :=
  forall (A Acc : Type) (f : A -> Acc -> M Acc) (l : list A) (accu : Acc)
    (n : nat) (st : ocaml_state),
    run (Simplify.decl.List.fold_right f l accu) n st
    = run (fold_right_text f l accu) n st.

(* ======================================================================== *)
(* 5. What the calls give                                                   *)
(* ======================================================================== *)

(* Assume [readings_follow], [normal_mode_claim] and [simple_calls]. If
   [simplify_simple] returns from a state of record holding its inputs,
   then for each initial simple reading accepted by [mem_simple None], the
   returned pair has the model's answer at [mode] as its final readings.
   At normal mode, if [mem_simple] accepts that reading at normal mode,
   the pair of readings satisfies [argument_type] and [canonical_in_terms]. *)
Definition simplify_simple_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings),
    readings_follow (record_states starts) Rs ->
    normal_mode_claim ->
    forall (dacc : DA.t) (smp : Simple.t)
      (mode : Simplify.decl.Name_mode.t)
      (tenv : FlambdaTypingEnv.Typing_env.t),
      if_returns_okp (record_states starts)
        (simple_calls (record_states starts) Rs dacc smp mode tenv)
        (dacc, smp, mode)
        (Simplify.Simplify_simple.simplify_simple dacc smp mode)
        (fun s (answer : T.t * Simple.t) s' =>
           forall arg_m : FlambdaIdentifiers.simple,
             simple_reads (Rs s) smp arg_m ->
             (* CR-someday mshinwell: The conclusion leaves out a simple
                whose reading [mem_simple None] rejects in [tenv]. *)
             FlambdaTypingEnv.Typing_env.mem_simple None tenv arg_m = true ->
             exists (ty_m : FlambdaTypeGrammar.flambda_type)
               (c_m : FlambdaIdentifiers.simple),
               type_reads (Rs s') (fst answer) ty_m
               /\ simple_reads (Rs s') (snd answer) c_m
               /\ FlambdaTypingEnv.Typing_env.type_simple_in_term_exn tenv
                    (Some (name_mode_of mode)) arg_m
                  = Some (Some (ty_m, c_m))
               /\ (mode = Simplify.decl.Name_mode.normal ->
                   FlambdaTypingEnv.Typing_env.mem_simple
                     (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                   = true ->
                   FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m
                     ty_m
                   /\ FlambdaTypingEnvRefinementSpec.canonical_in_terms
                        tenv arg_m c_m)).

(* Assume [readings_follow], both claims and [simples_calls]. Suppose
   [simplify_simples] returns from a state of record holding its inputs.
   For each list of initial argument readings all accepted by [mem_simple]
   at normal mode, the returned types and simples have final readings that
   satisfy [argument_type] and [canonical_in_terms] for each argument in
   order. *)
Definition simplify_simples_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings),
    readings_follow (record_states starts) Rs ->
    normal_mode_claim ->
    fold_right_text_claim ->
    forall (dacc : DA.t) (args : list Simple.t)
      (tenv : FlambdaTypingEnv.Typing_env.t),
      if_returns_okp (record_states starts)
        (simples_calls (record_states starts) Rs dacc args tenv)
        (dacc, args)
        (Simplify.Simplify_simple.simplify_simples dacc args)
        (fun s result s' =>
           forall args_m : list FlambdaIdentifiers.simple,
             Forall2 (simple_reads (Rs s)) args args_m ->
             (* CR-someday mshinwell: The conclusion leaves out a list
                with a reading that [mem_simple] rejects in [tenv] at the
                normal name mode. *)
             Forall
               (fun arg_m =>
                  FlambdaTypingEnv.Typing_env.mem_simple
                    (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                  = true)
               args_m ->
             exists (tys_m : list FlambdaTypeGrammar.flambda_type)
               (canonicals_m : list FlambdaIdentifiers.simple),
               Forall2 (type_reads (Rs s'))
                 (Simplify.Simplify_simple.simple_tys result) tys_m
               /\ Forall2 (simple_reads (Rs s'))
                    (Simplify.Simplify_simple.simples result)
                    canonicals_m
               /\ Forall2 (FlambdaSimplifyPrimitivesSpec.argument_type tenv)
                    args_m tys_m
               /\ Forall2
                    (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
                    args_m canonicals_m).

(* ======================================================================== *)
(* 6. From the group [simples], at a reading that is the same at each state *)
(* ======================================================================== *)

(* The field [type_simple_in_term] of [simples] gives [type_simple_calls]
   at every anchor, where the reading at every state is that of the group. *)
Definition simples_give_type_simple_calls_statement : Prop :=
  forall R : readings,
    simples R ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (te : T.Typing_env.t) (mode : Simplify.decl.Name_mode.t)
        (smp : Simple.t) (s0 : ocaml_state),
        type_simple_calls St Rs te mode smp s0.

(* The field [coercion_of_reading] of [simples] gives [coercion_calls] at
   every anchor, where the reading at every state is that of the group. *)
Definition simples_give_coercion_calls_statement : Prop :=
  forall R : readings,
    simples R ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (smp : Simple.t) (s0 : ocaml_state), coercion_calls St Rs smp s0.

(* The group [simples] gives the two claims. *)
Definition simples_give_two_claims_statement : Prop :=
  forall R : readings,
    simples R -> normal_mode_claim /\ fold_right_text_claim.

(* The groups [accumulator] and [simples] give [simple_calls] at every
   anchor, for an accumulator with the reading [tenv], where the reading at
   every state is that of the groups. *)
Definition simples_give_simple_calls_statement : Prop :=
  forall R : readings,
    accumulator R ->
    simples R ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (dacc : DA.t) (smp : Simple.t)
        (mode : Simplify.decl.Name_mode.t)
        (tenv : FlambdaTypingEnv.Typing_env.t) (s0 : ocaml_state),
        accumulator_reads R dacc tenv ->
        simple_calls St Rs dacc smp mode tenv s0.
