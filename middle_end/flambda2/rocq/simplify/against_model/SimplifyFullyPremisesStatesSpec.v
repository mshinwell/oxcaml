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


(* This file defines three premises over the states of a run. The theorems
   of SimplifyBinaryBindsFullySpec.v are about functions that bind the
   result variable ([DA.add_variable]) and then make the result
   ([SPR.create]). For physical equality, [phys_equal_bound_fully_statement]
   (SimplifyPhysFullyStatesSpec.v) adds these three premises to those of
   [phys_equal_bound_statement] and strengthens [result_binds_text] to
   [result_binds_fully_text]. Both are stated over the states reached from
   the starts of Simplify ([record_states], SimplifyTextCallsSpec.v). The
   premises name no call special to one function, so they are stated once,
   here, and the theorems that take them assume them. README.md explains
   the terms reading, contract, model, Rocq text of Simplify and
   accumulator. The proofs are in SimplifyFullyPremisesStatesProofs.v.

   The premises are over a record of states [St] ([states],
   SimplifyStatesSpec.v); a state after [s] is one with [stays St s s'].
   - [result_names_ok]: [names_of_create] on [SPR.create], from every state
     with [ok] that holds the inputs of the call.
   - [kept_by_binding_after]: [kept] holds from the accumulator at the
     call's state [s] to what [DA.add_variable] returns after [s].
   - [binding_keeps_given]: the counterpart of [binding_keeps] over the
     states; no contract gives it (SimplifyBindingFullyMachineSpec.v).
   Section 2 states them at the machine of the text. Section 3 defines
   [result_binds_fully_text], which gives [result_binds_fully] under
   [value_text_claims] at the return state. This file follows no file of
   the compiler. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_name Bound_var Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Name Name_mode Or_invalid
  Simple Simplified_named Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Export FlambdaModelPrimitiveRunsSpec
  SimplifyResultBindsSpec SimplifyBindsFullySpec SimplifyBindingStatesSpec
  SimplifyBindingFullyMachineSpec SimplifyBindingFullyStatesSpec
  SimplifyFullyPremisesMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The three premises over the states                                    *)
(* ======================================================================== *)

(* The conclusion of [names_of_create] (SimplifyBindsFullySpec.v) at [R]
   and [U]: the free names kept by a result with a term have as a reading
   the free variables of each term [d'] that [binary_result_reads] relates
   to the term. *)
Definition result_names_fit (R : readings) (U : up_readings) (r : SPR.t)
    : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Ok sn =>
      forall d' : named,
        binary_result_reads R
          (Simplify.decl.Simplified_named.named sn) d' ->
        names_read U (Simplify.decl.Simplified_named.free_names sn)
          (FlambdaBindersSpec.free_variables_of_named d')
    | Simplify.decl.Or_invalid.Invalid => True
    end
  | Simplify.decl.Simplified_named.Rewritten _ => True
  end.

(* [names_of_create] over the states: from every state with [ok] that
   holds the term, the flag and the accumulator, if [SPR.create] returns,
   [result_names_fit] holds at the readings of the return state. *)
Definition result_names_ok (St : states) (Rs : ocaml_state -> readings)
    (Us : ocaml_state -> up_readings) : Prop :=
  forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
    if_returns_ok St (term, try_reify, dacc) (SPR.create term try_reify dacc)
      (fun _ r s' => result_names_fit (Rs s') (Us s') r).

(* [result_names] holds at [R] and [U] exactly when [result_names_ok]
   holds, for every record of states, at [R] and [U] taken at every
   state. *)
Definition result_names_ok_iff_statement : Prop :=
  forall (R : readings) (U : up_readings),
    result_names R U
    <-> forall St : states, result_names_ok St (fun _ => R) (fun _ => U).

(* Let [s] be the state of the call. From every state after [s] with [ok]
   that holds [dacc], [x] and a type, if [DA.add_variable] returns [dacc'],
   [kept] holds from [dacc] at [s] to [dacc'] at every state after the one
   where that call ended. *)
Definition kept_by_binding_after (St : states)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop) (dacc : DA.t)
    (x : Bound_var.t) (s : ocaml_state) : Prop :=
  forall ty : T.t,
    later_ok St s (dacc, x, ty)
      (Simplify.decl.Downwards_acc.add_variable dacc x ty)
      (fun _ dacc' sb' =>
         forall s1 : ocaml_state, stays St sb' s1 -> kept s dacc s1 dacc').

(* [kept_by_add_variable] (SimplifyBindsFullySpec.v) gives
   [kept_by_binding_after] for a relation that does not depend on the
   states. *)
Definition kept_by_add_variable_gives_statement : Prop :=
  forall (St : states) (kept : DA.t -> DA.t -> Prop) (dacc : DA.t)
    (x : Bound_var.t) (s : ocaml_state),
    kept_by_add_variable kept ->
    kept_by_binding_after St (fun _ da _ da' => kept da da') dacc x s.

(* At the states of record, [kept_by_binding_after] holds of
   [uses_kept_states] (SimplifyBindingFullyStatesSpec.v) at a state with [ok]
   that holds [dacc], under [reading_held] for [da_text], [reading_follows]
   for both [da_text] and [cue_text], and [binding_text_claims] at every
   state. *)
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

(* Let [s] be the state of the call. [binding_keeps_after] holds at every
   state [sb] after [s] with [ok] that holds [dacc], [x] and a type with a
   reading at [sb] that satisfies [may_give]. A caller cannot name the type
   or [sb]: the function makes the type before it binds the variable. *)
Definition binding_keeps_given (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (may_give : flambda_type -> Prop)
    (dacc : DA.t) (x : Bound_var.t) (s : ocaml_state) : Prop :=
  forall (sb : ocaml_state) (ty : T.t) (ty_m : flambda_type),
    ok St sb -> stays St s sb -> held St sb (dacc, x, ty) ->
    type_reads (Rs sb) ty ty_m -> may_give ty_m ->
    binding_keeps_after St Rs Xs dacc x ty sb.

(* ======================================================================== *)
(* 2. The premises at the machine of the text                               *)
(* ======================================================================== *)

(* This is [gresult_names_ok] (SimplifyFullyPremisesMachineSpec.v) at the
   machine of the text, the declared [SPR.create] and [result_names_fit] at
   the readings of each state. *)
Definition port_result_names_ok (St : states) (Rs : ocaml_state -> readings)
    (Us : ocaml_state -> up_readings) : Prop :=
  gresult_names_ok opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of Named.t) SPR.t SPR.create
    (fun st r => result_names_fit (Rs st) (Us st) r).

(* This is [gkept_by_binding_after] at the machine of the text and the
   declared [DA.add_variable]. *)
Definition port_kept_by_binding_after (St : states)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop) (dacc : DA.t)
    (x : Bound_var.t) (s : ocaml_state) : Prop :=
  gkept_by_binding_after opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.t) (dcode_of Bound_var.t)
    Simplify.decl.Downwards_acc.add_variable kept dacc x s.

(* This is [gbinding_keeps_given] at the machine of the text, the declared
   calls and the text of an accumulator, as [port_binding_keeps_after]
   (SimplifyBindingFullyStatesSpec.v). *)
Definition port_binding_keeps_given (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (may_give : flambda_type -> Prop) (dacc : DA.t) (x : Bound_var.t)
    (s : ocaml_state) : Prop :=
  gbinding_keeps_given opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Bound_name.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.env.Downwards_acc.t)
    (fun st => port_readings (Rs st)) (fun st => da_text (Xs st))
    Simplify.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv)
    Simplify.decl.Name.var T.kind Simplify.decl.Bound_var.var
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation may_give dacc x s.

(* Each of the three is equivalent to its premise of section 1. *)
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
(* 3. What a result gives the [Let], at two states                          *)
(* ======================================================================== *)

(* [result_binds_fully] (SimplifyBindsFullySpec.v) at the state [s] of the
   call and the return state [s']. A rewritten result is ruled out, and an
   Invalid one requires [never_runs]. For a result with a term, [runs_as]
   and [names_read] hold of a reading of the term at [s'], [kept] relates
   [dacc] at [s] to the result's accumulator at [s'], and the typing
   environment of that accumulator's text has at [s'] a reading [tenv']
   that meets the other conditions of [binding_after], has [x_m] in scope
   in terms and stays a reading at every state after [s']. *)
Definition result_binds_fully_text
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (x_m : variable) (kind : flambda_kind)
    (tenv : Typing_env.t) (d : named) (dacc : DA.t) (s : ocaml_state)
    (r : SPR.t) (s' : ocaml_state) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Rewritten _ => False
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Invalid => never_runs tenv d
    | Simplify.decl.Or_invalid.Ok sn =>
      (exists d' : named,
         result_term_reads (Rs s')
           (Simplify.decl.Simplified_named.named sn) d'
         /\ runs_as tenv d d'
         /\ names_read (Us s')
              (Simplify.decl.Simplified_named.free_names sn)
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

(* Under [value_text_claims] at the return state, [result_binds_fully_text]
   gives [result_binds_fully] at the readings of that state, with [kept]
   fixed at the two states. *)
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
