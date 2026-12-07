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


(* The theorems stated here are about [DA.add_variable], which binds the
   result variable of a [Let] in the downward accumulator. They restate
   [add_variable_starts_fully_statement] (SimplifyBindingFullySpec.v) and
   [add_variable_keeps_terms_statement] (SimplifyBindingTermsSpec.v) at the
   states of record ([record_states]), in the form of the states of
   SimplifyBindingStatesSpec.v; SimplifyBindingFullyStatesProofs.v proves
   them. README.md explains the terms reading, accumulator, form of the
   states, states of record, nest of premises on calls and over a machine.

   - [add_variable_keeps_terms_carried_statement], the theorem. The
     accumulator that the call returns keeps the record of the uses of
     continuations ([uses_kept_states]). Its typing environment has a
     reading [tenv'], at the state after and every later state, that keeps
     [tenv] ([typing_env_kept]) and has at the normal name mode every simple
     that [tenv] has at that mode ([terms_kept]). [x_m] may occur in terms
     under [tenv'], and [let_starts_all] holds for every list of outer places
     known to [tenv].
   - [add_variable_starts_fully_states_statement], a corollary, concludes
     the same without [terms_kept] and the readings at later states.
   - [add_variable_keeps_terms_machine_statement] takes the one premise
     [port_binding_fully_premise] and is equivalent to the theorem.

   The theorem takes the premises of [add_variable_starts_carried_statement]
   and three more: the laws [da_text_follows] and [cue_text_follows]
   (SimplifyExprStateLawsSpec.v) and the nest [binding_keeps_after]. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env
  Simplify.env.Continuation_uses_env.
From Simplify.decl Require Bound_name Bound_var Continuation_uses_env
  Downwards_acc Downwards_env Flambda2_types Flambda_kind Int_ids Name
  Name_mode Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Export SimplifyBindingTermsSpec
  SimplifyBindingStatesSpec SimplifyBindingFullyMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The nest, and the record of the uses                                  *)
(* ======================================================================== *)

(* The premise [binding_keeps] (SimplifyBindingSpec.v) as a nest over the
   six calls that the text of [DA.add_variable] makes on [x] and [ty]. Each
   call is asked from the states with [ok] that come after the end of the
   call before and hold its inputs; the first, from those that come after
   [s0]. The definition is given the typing environment of [dacc] as its
   text has it at [s0] ([accumulator_typing_env]). Every reading of the
   environment returned by the equation, at the state after, keeps every
   reading of the environment given to it, at the state of that call. It is
   a premise and not a contract because a like claim is known to be false
   of some meets (SimplifyBindingSpec.v). *)
Definition binding_keeps_after (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (dacc : Simplify.decl.Downwards_acc.t)
    (x : Simplify.decl.Bound_var.t) (ty : T.t) (s0 : ocaml_state)
    : Prop :=
  later_ok St s0 (dacc, x, ty) (T.kind ty)
    (fun _ k s1 =>
       later_ok St s1 x (Simplify.decl.Bound_name.create_var x)
         (fun _ the_name s2 =>
            later_ok St s2 (accumulator_typing_env (Xs s0) dacc, the_name, k)
              (T.Typing_env.add_definition
                 (accumulator_typing_env (Xs s0) dacc) the_name k)
              (fun _ te' s3 =>
                 later_ok St s3 x (Simplify.decl.Bound_var.var x)
                   (fun _ v s4 =>
                      later_ok St s4 v (Simplify.decl.Name.var v)
                        (fun _ nm s5 =>
                           later_ok St s5 (te', nm, ty)
                             (T.Typing_env.add_equation te' nm ty)
                             (fun s te'' s' =>
                                forall tenv tenv' : Typing_env.t,
                                  env_reads (Rs s) te' tenv ->
                                  env_reads (Rs s') te'' tenv' ->
                                  typing_env_kept tenv tenv')))))).

(* The instance of [gbinding_keeps_after] (SimplifyBindingFullyMachineSpec.v)
   at the machine of the text and its declared calls. *)
Definition port_binding_keeps_after (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (dacc : Simplify.decl.Downwards_acc.t)
    (x : Simplify.decl.Bound_var.t) (ty : T.t) (s0 : ocaml_state)
    : Prop :=
  gbinding_keeps_after opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Downwards_acc.t) (dcode_of T.Typing_env.t)
    (dcode_of T.t) (dcode_of Simple.t)
    (dcode_of Simplify.decl.Bound_var.t) (dcode_of K.t)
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
    T.Typing_env.add_equation dacc x ty s0.

(* The instance and [binding_keeps_after] are equivalent. *)
Definition port_binding_keeps_after_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (dacc : Simplify.decl.Downwards_acc.t)
    (x : Simplify.decl.Bound_var.t) (ty : T.t) (s0 : ocaml_state),
    port_binding_keeps_after St Rs Xs dacc x ty s0
    <-> binding_keeps_after St Rs Xs dacc x ty s0.

(* The record of the uses of continuations of [dacc'] at [s'] is that of
   [dacc] at [s] ([cue_of]). *)
Definition uses_kept_states (Xs : ocaml_state -> expr_readings)
    (s : ocaml_state) (dacc : Simplify.decl.Downwards_acc.t)
    (s' : ocaml_state) (dacc' : Simplify.decl.Downwards_acc.t) : Prop :=
  cue_of (Xs s') dacc' = cue_of (Xs s) dacc.

(* ======================================================================== *)
(* 2. The statements                                                        *)
(* ======================================================================== *)

(* [d] is the defining expression of the [Let] that binds the variable, and
   [ty] is the type that Simplify gives the variable; the theorem assumes
   that [ty] has the reading [ty_m] at the state of the call. The kind of
   the [Let] is that of [ty_m].
   The premises are those of [add_variable_starts_carried_statement], the
   two laws [reading_follows] of the texts of accumulators and of records of
   uses, and [binding_keeps_after] at the state of the call. *)
(* CR-someday mshinwell: The type of [x_m] in [tenv'] is not stated: no
   conclusion says that a lookup of [x_m] in [tenv'] gives [ty_m]. *)
Definition add_variable_keeps_terms_carried_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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
      (dacc : Simplify.decl.Downwards_acc.t)
      (x : Simplify.decl.Bound_var.t) (ty : T.t)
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
           (* CR-someday mshinwell: This premise leaves out the runs in which a
              reading of the environment that the equation of
              [DA.add_variable] returns does not keep a reading of the one
              that it is given. The corollary and [port_binding_fully_premise]
              take the same premise. *)
           /\ binding_keeps_after (record_states starts) Rs Xs dacc x ty s)
        (dacc, x, ty)
        (Simplify.decl.Downwards_acc.add_variable dacc x ty)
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

(* A corollary of the theorem, with the same premises. Its conclusion is
   that of the theorem without [terms_kept] and the readings at later
   states. *)
Definition add_variable_starts_fully_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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
      (dacc : Simplify.decl.Downwards_acc.t)
      (x : Simplify.decl.Bound_var.t) (ty : T.t)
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
        (Simplify.decl.Downwards_acc.add_variable dacc x ty)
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

(* The instance of [gbinding_fully_premise]
   (SimplifyBindingFullyMachineSpec.v) at the machine of the text: at the
   codes of the declared types and of the two records of the text, the
   readings of each state, the declared normal mode and the declared calls.
   Its first conjunct is [port_binding_premise] of
   SimplifyBindingStatesSpec.v. *)
Definition port_binding_fully_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {Dn : Type} (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (dacc : Simplify.decl.Downwards_acc.t)
    (x : Simplify.decl.Bound_var.t) (ty : T.t) (tenv : Typing_env.t)
    (x_m : variable) (ty_m : flambda_type) (d : named) (s : ocaml_state)
    : Prop :=
  gbinding_fully_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Downwards_acc.t) (dcode_of T.Typing_env.t)
    (dcode_of T.t) (dcode_of Simple.t)
    (dcode_of Simplify.decl.Bound_var.t) (dcode_of K.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Bound_name.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.env.Downwards_acc.t)
    (dcode_of Simplify.env.Downwards_env.t)
    (dcode_of Simplify.decl.Continuation_uses_env.t) Dn
    Simplify.decl.Name_mode.t Simplify.env.Continuation_uses_env.t
    (fun st => port_readings (Rs st)) tnm nmr Vs kind_of
    Simplify.decl.Name_mode.normal (fun st => da_text (Xs st))
    (fun st => de_text (Xs st)) Simplify.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv)
    (fun st => cue_text (Xs st)) Simplify.decl.Downwards_acc.denv
    Simplify.decl.Downwards_env.typing_env
    Simplify.decl.Downwards_acc.add_variable
    Simplify.env.Downwards_acc.add_variable
    Simplify.decl.Downwards_env.add_variable
    Simplify.env.Downwards_env.add_variable Simplify.decl.Name.var
    T.kind Simplify.decl.Bound_var.var
    Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation good good' dacc x ty tenv x_m ty_m d s.

(* The theorem with [port_binding_fully_premise] at the state [s] as its one
   premise, and its conclusion stated by [wp] at the fuel [n] from [s]. No
   premise is stated over the monad [M]. *)
Definition add_variable_keeps_terms_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (dacc : Simplify.decl.Downwards_acc.t)
    (x : Simplify.decl.Bound_var.t) (ty : T.t) (tenv : Typing_env.t)
    (x_m : variable) (ty_m : flambda_type) (d : named) (n : nat)
    (s : ocaml_state),
    port_binding_fully_premise (record_states starts) Rs Xs tnm nmr Vs
      kind_of good good' dacc x ty tenv x_m ty_m d s ->
    wp (Simplify.decl.Downwards_acc.add_variable dacc x ty)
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

(* The statement over a machine and the theorem are equivalent. *)
Definition binding_fully_machine_statement_iff_statement : Prop :=
  add_variable_keeps_terms_machine_statement
  <-> add_variable_keeps_terms_carried_statement.
