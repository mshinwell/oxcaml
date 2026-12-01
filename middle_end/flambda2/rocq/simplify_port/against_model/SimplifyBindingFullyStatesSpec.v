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

(* CR mshinwell: [binding_keeps_after] asks the calls of the adding of a
   variable ([DA.add_variable]) in the order of the compiler's text. It
   is a predicate of these proofs, and not a transcription of that text
   as a function (PROVENANCE.md has the row). This file has the MIT
   header of an original file: are more credits owed? *)


(* THE BINDING OF THE VARIABLE OF A RESULT, IN THE FORM THAT A [Let]
   TAKES, ASKED FROM THE STATES REACHED: the statements of
   SimplifyBindingFullySpec.v ([add_variable_starts_fully]) and of
   SimplifyBindingTermsSpec.v ([add_variable_keeps_terms]) stated
   again, at the states of record, in the form of
   SimplifyBindingStatesSpec.v. The landed theorems stay as they are.

   THE STATEMENTS OF THIS FILE.
   - [add_variable_keeps_terms_carried_statement]: THE THEOREM. What
     the theorem of SimplifyBindingStatesSpec.v
     ([add_variable_starts_carried]) concludes, AND MORE. THE RECORD OF
     THE USES of continuations of the accumulator answered, read at
     the state after, is that of the accumulator given, read at the
     state of the call. And, of the ONE environment [tenv'] that the
     typing environment of the text of the accumulator answered reads
     as at the state after: it keeps the environment given
     ([typing_env_kept], whose first part is that it fits); what may
     occur in terms under that one may occur in terms under it
     ([terms_kept]); the variable may occur in terms under it; the
     accumulator answered reads as it at every later state; and it
     follows the [Let] at the two properties with any list of outer
     places kept ([let_starts_all]). These are the five parts that
     the two landed statements say of the environment, word for
     word, and the reading at the later states.
   - [add_variable_starts_fully_states_statement]: the statement that
     concludes what the landed [add_variable_starts_fully] concludes
     (without [terms_kept] and the later states). A COROLLARY.
   - [add_variable_keeps_terms_machine_statement]: the theorem with
     ONE PREMISE, the instance at the machine of the text of the
     conjunction [gbinding_fully_premise]
     (SimplifyBindingFullyMachineSpec.v). It is the theorem
     ([binding_fully_machine_statement_iff_statement]).

   WHAT A CALLER MUST GIVE THAT THE THEOREM OF THE BINDING DID NOT ASK.
   - THE NEST [binding_keeps_after], of the state of the call: what
     the equation of the binding answers keeps the environment that
     the definition answered. It is the landed premise
     [binding_keeps] (SimplifyBindingSpec.v) with each of its six
     calls asked FROM THE STATES OF RECORD AFTER THE STATE WHERE THE ONE
     BEFORE ENDED, that hold its inputs, the first from the states
     after the state of the call; the typing environment given to
     the definition is that of the text of the accumulator read at
     the state of the call; what the equation keeps is read with the
     two states of its call. The landed premise is of every fuel and
     every state at each call. NO CLAIM GIVES IT: the like is known
     false of some meets (the head of SimplifyBindingSpec.v), so it
     is a premise of the call and no field of a group. It does not
     say that a call returns.
     IT IS THE DEBT THAT THE THEOREM OF THE BINDING LEFT TO A CALLER:
     that this equation keeps. Without it nothing says that the
     environment answered fits; with it the conclusion has
     [typing_env_kept], whose first part is that it fits.
   - TWO LAWS OF TEXTS, for the record of the uses only: the text of
     an accumulator held, and the text of a record of uses held,
     read the same at a later state ([da_text_follows] and
     [cue_text_follows] of the group [expr_state_laws],
     SimplifyExprStateLawsSpec.v, taken alone: the group is not
     taken).
   NOTHING ELSE IS ADDED: the other premises are those of
   [add_variable_starts_carried], word for word.

   WHAT THE STATEMENTS DO NOT SAY, as landed: which environment of
   the model the accumulator reads as; that [DA.add_variable]
   returns. And: that the type that a later find answers for the
   variable is the type given.

   REACH: reach not shown. No count of the premises of these on a run
   of the compiler exists.

   The proofs are in SimplifyBindingFullyStatesPremiseProofs.v (the
   two equivalences) and SimplifyBindingFullyStatesProofs.v. This
   file follows no file of the compiler: it names the functions of
   the Rocq text of Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env.
From SimplifyPort.decl Require Bound_name Bound_var Continuation_uses_env
  Downwards_acc Downwards_env Flambda2_types Flambda_kind Int_ids Name
  Name_mode Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Export SimplifyBindingTermsSpec
  SimplifyBindingStatesSpec SimplifyBindingFullyMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The nest, and the record of the uses                                  *)
(* ======================================================================== *)

(* WHAT THE EQUATION ANSWERS KEEPS THE ENVIRONMENT THAT THE DEFINITION
   ANSWERED, as a nest over the six calls that the text of
   [DA.add_variable] makes on [x] and [ty] ([binding_keeps] of
   SimplifyBindingSpec.v), each asked from the states of record after
   the state where the one before ended, the first from the states
   after [s0]. The typing environment given to the definition is that
   of the text of the accumulator READ AT [s0]. The environment given
   to the equation is read at the state of that call, the environment
   answered at the state after. *)
Definition binding_keeps_after (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (dacc : SimplifyPort.decl.Downwards_acc.t)
    (x : SimplifyPort.decl.Bound_var.t) (ty : T.t) (s0 : ocaml_state)
    : Prop :=
  later_ok St s0 (dacc, x, ty) (T.kind ty)
    (fun _ k s1 =>
       later_ok St s1 x (SimplifyPort.decl.Bound_name.create_var x)
         (fun _ the_name s2 =>
            later_ok St s2 (accumulator_typing_env (Xs s0) dacc, the_name, k)
              (T.Typing_env.add_definition
                 (accumulator_typing_env (Xs s0) dacc) the_name k)
              (fun _ te' s3 =>
                 later_ok St s3 x (SimplifyPort.decl.Bound_var.var x)
                   (fun _ v s4 =>
                      later_ok St s4 v (SimplifyPort.decl.Name.var v)
                        (fun _ nm s5 =>
                           later_ok St s5 (te', nm, ty)
                             (T.Typing_env.add_equation te' nm ty)
                             (fun s te'' s' =>
                                forall tenv tenv' : Typing_env.t,
                                  env_reads (Rs s) te' tenv ->
                                  env_reads (Rs s') te'' tenv' ->
                                  typing_env_kept tenv tenv')))))).

(* THE INSTANCE OF THE NEST OVER A MACHINE ([gbinding_keeps_after],
   SimplifyBindingFullyMachineSpec.v), at the declared calls and the
   two functions of the text. *)
Definition port_binding_keeps_after (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (dacc : SimplifyPort.decl.Downwards_acc.t)
    (x : SimplifyPort.decl.Bound_var.t) (ty : T.t) (s0 : ocaml_state)
    : Prop :=
  gbinding_keeps_after opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Downwards_acc.t) (dcode_of T.Typing_env.t)
    (dcode_of T.t) (dcode_of Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t) (dcode_of K.t)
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
    T.Typing_env.add_equation dacc x ty s0.

(* The instance is the nest in the form of the states. *)
Definition port_binding_keeps_after_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (dacc : SimplifyPort.decl.Downwards_acc.t)
    (x : SimplifyPort.decl.Bound_var.t) (ty : T.t) (s0 : ocaml_state),
    port_binding_keeps_after St Rs Xs dacc x ty s0
    <-> binding_keeps_after St Rs Xs dacc x ty s0.

(* THE RECORD OF THE USES OF CONTINUATIONS IS THE SAME: that of
   [dacc'], read at [s'], is that of [dacc], read at [s]. *)
Definition uses_kept_states (Xs : ocaml_state -> expr_readings)
    (s : ocaml_state) (dacc : SimplifyPort.decl.Downwards_acc.t)
    (s' : ocaml_state) (dacc' : SimplifyPort.decl.Downwards_acc.t) : Prop :=
  cue_of (Xs s') dacc' = cue_of (Xs s) dacc.

(* ======================================================================== *)
(* 2. The statements                                                        *)
(* ======================================================================== *)

(* THE THEOREM. [d] is the defining expression of the [Let] that binds
   the variable; [ty] is the type that Simplify gives the variable,
   which reads as [ty_m] at the state of the call; the kind of the
   [Let] is the kind of that type. The premises are those of
   [add_variable_starts_carried_statement], the two laws of the texts
   for the record of the uses, and the nest at the state of the
   call. *)
Definition add_variable_keeps_terms_carried_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    type_env_follow (record_states starts) Rs ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, binding_text_claims (Xs s)) ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    definition_joined (record_states starts) Rs Vs kind_of definition_holds ->
    equation_claims (record_states starts) Rs tnm nmr ->
    reading_follows (record_states starts) (fun s => da_text (Xs s)) ->
    reading_follows (record_states starts) (fun s => cue_text (Xs s)) ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : SimplifyPort.decl.Downwards_acc.t)
      (x : SimplifyPort.decl.Bound_var.t) (ty : T.t)
      (tenv : Typing_env.t) (x_m : variable) (ty_m : flambda_type)
      (d : named),
      typing_env_well_formed tenv = true ->
      Typing_env.mem None tenv (Name_var x_m) = false ->
      typing_env_fits tenv ->
      type_fits tenv ty_m ->
      (forall y : variable,
         In y (free_variables ty_m) -> in_scope_in_terms tenv y) ->
      runs_typed tenv d ty_m ->
      good_valid good ->
      type_tags_hold good tenv x_m d ty_m ->
      good_kept_by_binding good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
        d ->
      if_returns_okp (record_states starts)
        (fun s =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv
           /\ type_reads (Rs s) ty ty_m
           /\ bound_variable_reads_after (record_states starts) Vs s x x_m
           /\ binding_keeps_after (record_states starts) Rs Xs dacc x ty s)
        (dacc, x, ty)
        (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
        (fun s dacc' s' =>
           uses_kept_states Xs s dacc s' dacc'
           /\ exists tenv' : Typing_env.t,
                env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
                /\ typing_env_kept tenv tenv'
                /\ terms_kept tenv tenv'
                /\ in_scope_in_terms tenv' x_m
                /\ (forall s1 : ocaml_state,
                      stays (record_states starts) s' s1 ->
                      env_reads (Rs s1)
                        (accumulator_typing_env (Xs s1) dacc') tenv')
                /\ let_starts_all good good' tenv x_m
                     (FlambdaTypeGrammar.kind ty_m) d tenv').

(* THE STATEMENT THAT CONCLUDES WHAT THE LANDED
   [add_variable_starts_fully] CONCLUDES: the same premises; of the
   environment, the reading at the state after, that it keeps the
   environment given, that the variable is in scope and
   [let_starts_all]. A COROLLARY OF THE THEOREM. *)
Definition add_variable_starts_fully_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    type_env_follow (record_states starts) Rs ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, binding_text_claims (Xs s)) ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    definition_joined (record_states starts) Rs Vs kind_of definition_holds ->
    equation_claims (record_states starts) Rs tnm nmr ->
    reading_follows (record_states starts) (fun s => da_text (Xs s)) ->
    reading_follows (record_states starts) (fun s => cue_text (Xs s)) ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : SimplifyPort.decl.Downwards_acc.t)
      (x : SimplifyPort.decl.Bound_var.t) (ty : T.t)
      (tenv : Typing_env.t) (x_m : variable) (ty_m : flambda_type)
      (d : named),
      typing_env_well_formed tenv = true ->
      Typing_env.mem None tenv (Name_var x_m) = false ->
      typing_env_fits tenv ->
      type_fits tenv ty_m ->
      (forall y : variable,
         In y (free_variables ty_m) -> in_scope_in_terms tenv y) ->
      runs_typed tenv d ty_m ->
      good_valid good ->
      type_tags_hold good tenv x_m d ty_m ->
      good_kept_by_binding good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
        d ->
      if_returns_okp (record_states starts)
        (fun s =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv
           /\ type_reads (Rs s) ty ty_m
           /\ bound_variable_reads_after (record_states starts) Vs s x x_m
           /\ binding_keeps_after (record_states starts) Rs Xs dacc x ty s)
        (dacc, x, ty)
        (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
        (fun s dacc' s' =>
           uses_kept_states Xs s dacc s' dacc'
           /\ exists tenv' : Typing_env.t,
                env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
                /\ typing_env_kept tenv tenv'
                /\ in_scope_in_terms tenv' x_m
                /\ let_starts_all good good' tenv x_m
                     (FlambdaTypeGrammar.kind ty_m) d tenv').

(* ======================================================================== *)
(* 3. The statement over a machine                                          *)
(* ======================================================================== *)

(* THE WHOLE PREMISE OF THE THEOREM AT THE MACHINE OF THE TEXT: the
   instance of the one conjunction over a machine
   ([gbinding_fully_premise], SimplifyBindingFullyMachineSpec.v) at
   the codes of the declared types and of the two records of the
   text, the readings of each state, the declared normal mode, the
   declared calls and the two functions of the text. Its first
   conjunct is [port_binding_premise] of SimplifyBindingStatesSpec.v. *)
Definition port_binding_fully_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {Dn : Type} (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (dacc : SimplifyPort.decl.Downwards_acc.t)
    (x : SimplifyPort.decl.Bound_var.t) (ty : T.t) (tenv : Typing_env.t)
    (x_m : variable) (ty_m : flambda_type) (d : named) (s : ocaml_state)
    : Prop :=
  gbinding_fully_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Downwards_acc.t) (dcode_of T.Typing_env.t)
    (dcode_of T.t) (dcode_of Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t) (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Bound_name.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.env.Downwards_acc.t)
    (dcode_of SimplifyPort.env.Downwards_env.t)
    (dcode_of SimplifyPort.decl.Continuation_uses_env.t) Dn
    SimplifyPort.decl.Name_mode.t SimplifyPort.env.Continuation_uses_env.t
    (fun st => port_readings (Rs st)) tnm nmr Vs kind_of
    SimplifyPort.decl.Name_mode.normal (fun st => da_text (Xs st))
    (fun st => de_text (Xs st)) SimplifyPort.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv)
    (fun st => cue_text (Xs st)) SimplifyPort.decl.Downwards_acc.denv
    SimplifyPort.decl.Downwards_env.typing_env
    SimplifyPort.decl.Downwards_acc.add_variable
    SimplifyPort.env.Downwards_acc.add_variable
    SimplifyPort.decl.Downwards_env.add_variable
    SimplifyPort.env.Downwards_env.add_variable SimplifyPort.decl.Name.var
    T.kind SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation good good' dacc x ty tenv x_m ty_m d s.

(* THE STATEMENT WITH THAT CONJUNCTION AS ITS ONE PREMISE: no premise
   of it is in a form over [M]. *)
Definition add_variable_keeps_terms_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (dacc : SimplifyPort.decl.Downwards_acc.t)
    (x : SimplifyPort.decl.Bound_var.t) (ty : T.t) (tenv : Typing_env.t)
    (x_m : variable) (ty_m : flambda_type) (d : named) (n : nat)
    (s : ocaml_state),
    port_binding_fully_premise (record_states starts) Rs Xs tnm nmr Vs
      kind_of good good' dacc x ty tenv x_m ty_m d s ->
    wp (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
      (fun dacc' s' =>
         uses_kept_states Xs s dacc s' dacc'
         /\ exists tenv' : Typing_env.t,
              env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
              /\ typing_env_kept tenv tenv'
              /\ terms_kept tenv tenv'
              /\ in_scope_in_terms tenv' x_m
              /\ (forall s1 : ocaml_state,
                    stays (record_states starts) s' s1 ->
                    env_reads (Rs s1) (accumulator_typing_env (Xs s1) dacc')
                      tenv')
              /\ let_starts_all good good' tenv x_m
                   (FlambdaTypeGrammar.kind ty_m) d tenv')
      any_exn n s.

(* The statement over a machine and the theorem are one. *)
Definition binding_fully_machine_statement_iff_statement : Prop :=
  add_variable_keeps_terms_machine_statement
  <-> add_variable_keeps_terms_carried_statement.
