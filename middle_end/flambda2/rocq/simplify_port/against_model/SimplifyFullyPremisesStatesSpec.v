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


(* THE THREE PREMISES THAT A STATEMENT IN THE FORM THAT A [Let] TAKES
   ADDS TO THE STATEMENT OF A RESULT BOUND, IN THE FORM OF THE STATES,
   AND WHAT SUCH A RESULT GIVES THE [Let], READ THROUGH THE TEXT:
   STATEMENTS. NOTHING IS PROVED HERE; the proofs are in
   SimplifyFullyPremisesStatesProofs.v.

   WHAT THIS FILE IS FOR. The landed statements in the form with more
   (SimplifyBinaryBindsFullySpec.v) are about functions of Simplify's
   Rocq text that give the variable of a result its type
   ([DA.add_variable]) and then make the result ([SPR.create]). Each
   concludes the landed [result_binds_fully] (SimplifyBindsFullySpec.v)
   and takes, against the statement with [result_binds], the group
   [result_names] and the premise [kept_by_add_variable]. At the
   states of record each is stated again as the theorem of its result
   bound with THREE PREMISES MORE AND NO LAW MORE. The three name
   [SPR.create], [DA.add_variable] and the calls of the binding, and
   no other call of one function: so they are stated ONCE, and a unit
   takes this file as it is. So is what the result gives. The three
   over a machine and over codes are in
   SimplifyFullyPremisesMachineSpec.v, which names no function of
   the text.

   THE THREE PREMISES, in the form of the states (section 1).
   1. THE FREE NAMES OF THE TERM THAT A RESULT KEEPS
      ([result_names_ok]): one claim on [SPR.create], with a reading
      of sets of names of each state. What it says is read at the
      state after the call. IT IS ASKED FROM EVERY STATE OF RECORD
      WITH [ok] THAT HOLDS THE THREE INPUTS OF THE CALL, as each claim
      on a call is: IT IS NOT ANCHORED AT THE STATE OF A CALL OF THE
      FUNCTION. It is the one field of the landed group
      [result_names]; the landed group at one reading gives it at
      that reading taken at every state, and is given by it
      ([result_names_ok_iff_statement]).
   2. WHAT THE CALLER KEEPS ([kept_by_binding_after]): ANCHORED AT THE
      STATE [s] OF THE CALL of the function. [kept] is a relation of
      an accumulator at a state and an accumulator at a state. Of
      the accumulator and the variable of the call, and of every
      type: from a state of record after [s] that holds the three,
      if [DA.add_variable] returns, [kept] holds from the accumulator
      given at [s] to the accumulator answered at every state after
      the one where [DA.add_variable] ended. It is in the place of
      the landed [kept_by_add_variable] (every accumulator, variable,
      type, fuel and state). The landed premise gives it for a
      relation that reads no state
      ([kept_by_add_variable_gives_statement]). The record of the
      uses of continuations ([uses_kept_states],
      SimplifyBindingFullyStatesSpec.v) has it, under two laws of
      texts ([uses_kept_by_binding_after_statement]).
   3. THE NEST OF THE BINDING, FOR EVERY TYPE THAT THE FUNCTION MAY GIVE
      THE VARIABLE ([binding_keeps_given]): ANCHORED AT THE STATE [s]
      OF THE CALL too. It is [binding_keeps_after]
      (SimplifyBindingFullyStatesSpec.v) at every state of record
      after [s] that holds the accumulator, the variable and a type,
      where the type reads there as a type of the model that
      [may_give] has. The function makes the type before it adds the
      variable, so a caller cannot name the type or the state of
      that call. It is the fifth part of the landed
      [binds_premises], which asks the landed nest [binding_keeps]
      of every type that reads so. NO CLAIM GIVES IT (the head of
      SimplifyBindingFullyMachineSpec.v says why). It does not say
      that a call returns.
   SO, OF THE THREE: THE FIRST IS ASKED AT EVERY STATE OF RECORD WITH
   [ok] THAT HOLDS ITS INPUTS; ONLY THE OTHER TWO ARE ANCHORED, and they
   are asked from the states of record after the state of the call.

   THE INSTANCES AT THE MACHINE OF THE TEXT (section 2), of the three
   over a machine: [port_result_names_ok],
   [port_kept_by_binding_after], [port_binding_keeps_given]. Each is
   the premise in the form of the states
   ([port_fully_premises_iff_statement]).

   WHAT THE RESULT GIVES ([result_binds_fully_text], section 3): the
   landed [result_binds_fully] at two states, with the accumulator of
   the result read through its text. It gives the landed form
   ([result_binds_fully_text_gives_landed_statement]).

   EACH OF THE THREE IS A PREMISE: ASSUMED BY A THEOREM THAT TAKES IT,
   NOT PROVED. NOTHING HERE IS PROVED OF THE COMPILER. REACH: reach not
   shown. No count of these premises on a run of the compiler exists.

   This file follows no file of the compiler: it names functions of
   the Rocq text of Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_var Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Name Name_mode Or_invalid
  Simple Simplified_named Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Export FlambdaModelPrimitiveRunsSpec
  SimplifyResultBindsSpec SimplifyBindsFullySpec SimplifyBindingStatesSpec
  SimplifyBindingFullyMachineSpec SimplifyBindingFullyStatesSpec
  SimplifyFullyPremisesMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The three premises, in the form of the states                         *)
(* ======================================================================== *)

(* WHAT A RESULT SAYS OF ITS NAMES, at one reading and one reading of
   sets of names: the conclusion of the landed field
   [names_of_create] of [result_names] (SimplifyBindsFullySpec.v).
   Where the result is [Simplified] with a term, the free names that
   the term kept has read as the free variables of every term of the
   model that it reads as BY [binary_result_reads]. OF A RESULT THAT IS
   REWRITTEN OR INVALID IT SAYS NOTHING, as landed. *)
Definition result_names_fit (R : readings) (U : up_readings) (r : SPR.t)
    : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Ok sn =>
      forall d' : named,
        binary_result_reads R
          (SimplifyPort.decl.Simplified_named.named sn) d' ->
        names_read U (SimplifyPort.decl.Simplified_named.free_names sn)
          (FlambdaBindersSpec.free_variables_of_named d')
    | SimplifyPort.decl.Or_invalid.Invalid => True
    end
  | SimplifyPort.decl.Simplified_named.Rewritten _ => True
  end.

(* THE CLAIM, IN THE FORM OF THE STATES: from EVERY state of record
   with [ok] that holds the term, the flag and the accumulator, if
   [SPR.create] returns, the result has [result_names_fit] AT THE
   READINGS OF THE STATE AFTER. *)
(* ASSUMED, NOT PROVED. The evidence is that of the landed field
   [names_of_create], which is of readings of no state: the tests
   named there read the names of a set after the result is made. NOT
   OBSERVED: a reading of names at each state. *)
Definition result_names_ok (St : states) (Rs : ocaml_state -> readings)
    (Us : ocaml_state -> up_readings) : Prop :=
  forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
    if_returns_ok St (term, try_reify, dacc) (SPR.create term try_reify dacc)
      (fun _ r s' => result_names_fit (Rs s') (Us s') r).

(* The landed group holds of one reading exactly where the claim
   holds of that reading taken at every state, at every record of
   states. *)
Definition result_names_ok_iff_statement : Prop :=
  forall (R : readings) (U : up_readings),
    result_names R U
    <-> forall St : states, result_names_ok St (fun _ => R) (fun _ => U).

(* WHAT THE CALLER KEEPS, of the state [s] of the call: from a state of
   record after [s] that holds the accumulator, the variable and a
   type, if [DA.add_variable] returns, [kept] holds from the
   accumulator at [s] to the accumulator answered at every state
   after the one where the call ended. *)
Definition kept_by_binding_after (St : states)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop) (dacc : DA.t)
    (x : Bound_var.t) (s : ocaml_state) : Prop :=
  forall ty : T.t,
    later_ok St s (dacc, x, ty)
      (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
      (fun _ dacc' sb' =>
         forall s1 : ocaml_state, stays St sb' s1 -> kept s dacc s1 dacc').

(* The landed premise gives it, for a relation that reads no state. *)
Definition kept_by_add_variable_gives_statement : Prop :=
  forall (St : states) (kept : DA.t -> DA.t -> Prop) (dacc : DA.t)
    (x : Bound_var.t) (s : ocaml_state),
    kept_by_add_variable kept ->
    kept_by_binding_after St (fun _ da _ da' => kept da da') dacc x s.

(* THE RECORD OF THE USES OF CONTINUATIONS HAS IT, from a state of
   record that holds the accumulator: under the law that the text of
   an accumulator held is held, the claims of text of the adding of
   a variable, and the two laws of texts that the theorem of the
   binding takes for the record of the uses. *)
Definition uses_kept_by_binding_after_statement : Prop :=
  forall (starts : run_start -> Prop) (Xs : ocaml_state -> expr_readings)
    (dacc : DA.t) (x : Bound_var.t) (s : ocaml_state),
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    (forall s : ocaml_state, binding_text_claims (Xs s)) ->
    reading_follows (record_states starts) (fun s => da_text (Xs s)) ->
    reading_follows (record_states starts) (fun s => cue_text (Xs s)) ->
    ok (record_states starts) s ->
    held (record_states starts) s dacc ->
    kept_by_binding_after (record_states starts) (uses_kept_states Xs) dacc x
      s.

(* THE NEST OF THE BINDING, FOR EVERY TYPE THAT THE FUNCTION MAY GIVE, of
   the state [s] of the call: [binding_keeps_after] at every state
   [sb] of record after [s] that holds the accumulator, the variable
   and a type, where the type reads at [sb] as a type of the model
   that [may_give] has. *)
Definition binding_keeps_given (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (may_give : flambda_type -> Prop)
    (dacc : DA.t) (x : Bound_var.t) (s : ocaml_state) : Prop :=
  forall (sb : ocaml_state) (ty : T.t) (ty_m : flambda_type),
    ok St sb -> stays St s sb -> held St sb (dacc, x, ty) ->
    type_reads (Rs sb) ty ty_m -> may_give ty_m ->
    binding_keeps_after St Rs Xs dacc x ty sb.

(* ======================================================================== *)
(* 2. The instances at the machine of the text                              *)
(* ======================================================================== *)

(* The claim on [SPR.create], at the declared call and at what a
   result says of its names at the readings of a state. *)
Definition port_result_names_ok (St : states) (Rs : ocaml_state -> readings)
    (Us : ocaml_state -> up_readings) : Prop :=
  gresult_names_ok opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of Named.t) SPR.t SPR.create
    (fun st r => result_names_fit (Rs st) (Us st) r).

(* What the caller keeps, at the declared adding of a variable. *)
Definition port_kept_by_binding_after (St : states)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop) (dacc : DA.t)
    (x : Bound_var.t) (s : ocaml_state) : Prop :=
  gkept_by_binding_after opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.t) (dcode_of Bound_var.t)
    SimplifyPort.decl.Downwards_acc.add_variable kept dacc x s.

(* The nest for the types given, at the declared calls and the text
   of an accumulator, as [port_binding_keeps_after]
   (SimplifyBindingFullyStatesSpec.v). *)
Definition port_binding_keeps_given (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (may_give : flambda_type -> Prop) (dacc : DA.t) (x : Bound_var.t)
    (s : ocaml_state) : Prop :=
  gbinding_keeps_given opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Bound_name.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.env.Downwards_acc.t)
    (fun st => port_readings (Rs st)) (fun st => da_text (Xs st))
    SimplifyPort.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv)
    SimplifyPort.decl.Name.var T.kind SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation may_give dacc x s.

(* Each instance is the premise in the form of the states. *)
Definition port_fully_premises_iff_statement : Prop :=
  (forall (St : states) (Rs : ocaml_state -> readings)
     (Us : ocaml_state -> up_readings),
     port_result_names_ok St Rs Us <-> result_names_ok St Rs Us)
  /\ (forall (St : states)
        (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
        (dacc : DA.t) (x : Bound_var.t) (s : ocaml_state),
        port_kept_by_binding_after St kept dacc x s
        <-> kept_by_binding_after St kept dacc x s)
  /\ (forall (St : states) (Rs : ocaml_state -> readings)
        (Xs : ocaml_state -> expr_readings)
        (may_give : flambda_type -> Prop) (dacc : DA.t) (x : Bound_var.t)
        (s : ocaml_state),
        port_binding_keeps_given St Rs Xs may_give dacc x s
        <-> binding_keeps_given St Rs Xs may_give dacc x s).

(* ======================================================================== *)
(* 3. What the result gives the [Let], with more, read through the text     *)
(* ======================================================================== *)

(* THE LANDED [result_binds_fully] (SimplifyBindsFullySpec.v), AT TWO
   STATES: [s] is the state of the call, [s'] the state after; [dacc]
   is the accumulator given; [d] is the defining expression of the
   [Let], [x_m] its variable and [kind] its kind; [tenv] is the
   environment where the [Let] is. The result is read at [s']. A
   result that is rewritten is rejected. In the place of the landed
   parts:
   - an Invalid result: the expression never runs ([never_runs],
     which gives the landed [named_no_value]);
   - the term reads as an expression that [d] runs as ([runs_as],
     which gives the landed [named_as]), and the names kept read as
     its free variables at [s'];
   - [kept] holds from [dacc] at [s] to the accumulator of the result
     at [s'];
   - THE TYPING ENVIRONMENT OF THE TEXT OF THE ACCUMULATOR of the
     result, read at [s'], reads as [tenv'], with the three landed
     parts of [binding_after] and two more: the variable is in scope
     in terms under [tenv'], and that accumulator reads as [tenv']
     at every state of the record after [s'].
   NOT SAID: of an Invalid result, anything of its accumulator or of
   [kept]; that the term of the result or its names read at a later
   state as they read at [s']. *)
Definition result_binds_fully_text
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (x_m : variable) (kind : flambda_kind)
    (tenv : Typing_env.t) (d : named) (dacc : DA.t) (s : ocaml_state)
    (r : SPR.t) (s' : ocaml_state) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Invalid => never_runs tenv d
    | SimplifyPort.decl.Or_invalid.Ok sn =>
      (exists d' : named,
         result_term_reads (Rs s')
           (SimplifyPort.decl.Simplified_named.named sn) d'
         /\ runs_as tenv d d'
         /\ names_read (Us s')
              (SimplifyPort.decl.Simplified_named.free_names sn)
              (FlambdaBindersSpec.free_variables_of_named d'))
      /\ kept s dacc s' (SPR.dacc simplified)
      /\ exists tenv' : Typing_env.t,
           env_reads (Rs s')
             (accumulator_typing_env (Xs s') (SPR.dacc simplified)) tenv'
           /\ typing_env_kept tenv tenv'
           /\ terms_kept tenv tenv'
           /\ in_scope_in_terms tenv' x_m
           /\ (forall s1 : ocaml_state,
                 stays St s' s1 ->
                 env_reads (Rs s1)
                   (accumulator_typing_env (Xs s1) (SPR.dacc simplified))
                   tenv')
           /\ let_starts_all good good' tenv x_m kind d tenv'
    end
  end.

(* It gives the landed [result_binds_fully], with the relation of
   the two states in the place of [kept], under the two claims of
   text of a value at the reading of expressions of the state
   after. *)
Definition result_binds_fully_text_gives_landed_statement : Prop :=
  forall (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (x_m : variable) (kind : flambda_kind)
    (tenv : Typing_env.t) (d : named) (dacc : DA.t) (s : ocaml_state)
    (r : SPR.t) (s' : ocaml_state),
    value_text_claims (Xs s') ->
    result_binds_fully_text kept good good' St Rs Xs Us x_m kind tenv d dacc
      s r s' ->
    result_binds_fully (result_term_reads (Rs s')) (Us s')
      (fun da da' => kept s da s' da') good good' (Rs s') x_m kind tenv d
      dacc r.
