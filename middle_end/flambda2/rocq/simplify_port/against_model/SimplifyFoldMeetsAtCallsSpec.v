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


(* THE FOLD OF THE MEETS OF THE ARGUMENTS OF A USE, WITH EACH CLAIM ON
   THE MEET AND ON THE UNKNOWN TYPE ASKED AT THE CALLS OF THE FOLD
   ALONE.

   WHAT IT ANSWERS. [fold_meets_states_statement]
   (SimplifyFoldMeetsStatesSpec.v) takes three groups,
   [subkind_claims], [meet_claims] and [meet_kept_claims]
   (SimplifyEnvironmentsPortSpec.v). Each is of EACH call of its
   function, at each state with [ok] that holds the inputs: where a
   field of a group is false of one call, that statement says
   nothing. Its proof uses three fields of them:
   [subkind_type_witness_ok], [meet_witness_ok] and
   [meet_alias_left_ok]. HERE THE THREE ARE TAKEN AT THE CALLS OF THE
   FOLD ALONE, in a nest of premises on those calls.

   WHAT IS HERE.
   - [fold_meets_claims_calls]: THE CALLS OF THE FOLD FROM THE STATE
     [s0], ONE AFTER THE OTHER, with the three premises. At the call
     of [T.unknown_with_subkind] for the kind of a parameter:
     [subkind_type_witness_calls] (SimplifyAliasSubkindCallsPortSpec.v).
     Where that call returns a type, at the meet of the type of the
     argument with it: [meet_witness_calls]
     (SimplifyMeetClaimsCallsPortSpec.v) and [meet_alias_left_calls]
     (SimplifyAliasSubkindCallsPortSpec.v), each asked from the state
     after. And where the meet returns, the same of the rest of the
     two lists, from the state after, with the environment that the
     meet answered (the environment given, where it answered
     [Bottom]). It has the shape of [fold_meets_calls]
     (SimplifyFoldMeetsStatesSpec.v), which carries the two other
     premises of the fold ([meet_keeps_calls], [meet_terms_calls])
     and is not changed.
   - [fold_meets_at_calls_statement]: the conclusion of
     [fold_meets_states_statement], word for word, with the nest in
     the place of the three groups.
   - [claims_give_fold_meets_claims_calls_statement]: the three
     groups give the nest, of each fold and at each [s0].
   - [fold_meets_at_calls_gives_states_statement]: this statement
     gives [fold_meets_states_statement]. So it asks no more of the
     meet and of the unknown type than that one; and it asks nothing
     of a call that is not a call of the fold.
   The statements are proved in SimplifyFoldMeetsAtCallsProofs.v.

   WHAT THE STATEMENT TAKES AND SAYS. What it says is what
   [fold_meets_states_statement] says; the head of
   SimplifyFoldMeetsStatesSpec.v says it in the words of its
   definition. It takes, as that statement does: that the readings of
   an environment and of a type follow the states
   ([type_env_follow]); the two claims of text
   ([fold_left_map2_text_claim], [list_rev_claim]); the two
   properties of [good]; that the function given to the fold runs as
   the step ([runs_as_meets_fold_step]); and the nest
   [fold_meets_calls]. IN THE PLACE OF THE THREE GROUPS it takes the
   nest [fold_meets_claims_calls], at the state of the call of the
   fold. EACH IS ASSUMED WHERE THE STATEMENT TAKES IT; NONE IS PROVED
   HERE.

   WHAT MAY NOT HOLD OF THE COMPILER, as far as it is known: of each
   premise of the nest, the head of its file. Of the fold, of its two
   other premises and of what a count on runs found at the compiler's
   meet of this fold: the head of SimplifyFoldMeetsStatesSpec.v (at
   the words WHAT A COUNT ON RUNS FOUND AT THE MEET OF THE FOLD); no
   count is added here. THE MEET IS ASSUMED: the head of
   SimplifyMeetClaimsCallsSpec.v, at those words. No sentence of this
   file says what the model shows.

   THE LIMITS.
   1. A PREMISE IS NOT A FACT. Nothing here shows a premise of a call
      of the compiler.
   2. ONE FOLD. The statement is of the fold of one use. The record
      of the use around it and the way down of an [Apply_cont] or of
      a [Switch] in the form of the states are not here.
   3. THIS FILE STATES HELPERS, NOT A CASE OF THE INDUCTION OVER A
      TERM.
   4. WHAT IS GAINED OVER [fold_meets_states_statement] IS ONLY THIS:
      where a field of one of the three groups is false of a call
      that is NO call of this fold, that statement says nothing, and
      this one still speaks of this fold. Each premise of the nest is
      still of each fuel and of each state with [ok] that its anchor
      stays to and that holds the inputs, and not of the states of a
      run only.
   5. [meet_bottom_ok] IS NOT TAKEN, at the calls or as a group: the
      proof of the fold does not use that field of [meet_claims].
      Where a meet answers [Bottom], the fold goes on with the
      environment and the type given.
   6. THE NEST IS AT THE WIDTH OF 64 BITS, as the fold's step is.

   WHERE THE TEXT IS FROM. The statement is the text of
   [fold_meets_states_statement] (SimplifyFoldMeetsStatesSpec.v)
   without the three groups and with the nest as one premise more.
   The nest follows [fold_meets_calls] of that file. The statement
   asks the calls of the text of the fold in their order; the head of
   that file says where that text is from.
   No function of the compiler is transcribed in this file. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Alloc_mode Flambda2_types Flambda_kind List
  Misc Name Or_bottom Target_system.
From SimplifyPortAgainstModel Require Import SimplifyExprContractsSpec
  SimplifyTypingEnvContractsSpec SimplifyApplyContSpec.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyReachedSpec SimplifyTextCallsSpec
  SimplifyEnvironmentsPortSpec SimplifyJoinEquationsStatesSpec
  SimplifyTermsCallsPortSpec SimplifyFoldLeftMap2TextSpec.
From SimplifyPortAgainstModel Require Export SimplifyFoldMeetsStatesSpec
  SimplifyMeetClaimsCallsSpec SimplifyMeetClaimsCallsPortSpec
  SimplifyAliasSubkindCallsSpec SimplifyAliasSubkindCallsPortSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The three claims at the calls of the fold                             *)
(* ======================================================================== *)

(* THE CALLS OF THE FOLD FROM THE STATE [s0], ONE AFTER THE OTHER, of
   the environment [te], the types [tys] and the kinds [kss], WITH THE
   THREE PREMISES: the unknown type of the kind is true of the values
   of the subkind ([subkind_type_witness_calls]); where that call
   returns, the meet of the type of the argument with it loses no
   value ([meet_witness_calls]) and answers the type given
   ([meet_alias_left_calls]), each asked from the state after; and
   where the meet returns, the same of the rest of the two lists,
   from the state after, with the environment that the meet answered
   (the environment given, where it answered [Bottom]). A PREMISE ON
   THE CALLS OF A STATEMENT, AND NO CLAIM OF A GROUP. *)
(* ASSUMED where a statement takes it. Not shown. *)
Fixpoint fold_meets_claims_calls (St : states)
    (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    (te : T.Typing_env.t) (tys : list T.t) (kss : list K.With_subkind.t)
    (s0 : ocaml_state) {struct tys} : Prop :=
  match tys, kss with
  | ty :: tys, ks :: kss =>
    subkind_type_witness_calls St Rs subkind_of None ks s0
    /\ later_ok St s0
         (@None SimplifyPort.decl.Alloc_mode.For_types.t,
          SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four, ks)
         (T.unknown_with_subkind None
            SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four ks)
         (fun _ kind_ty s1 =>
            meet_witness_calls St Rs te ty kind_ty s1
            /\ meet_alias_left_calls St Rs te ty kind_ty s1
            /\ later_ok St s1 (te, ty, kind_ty) (T.meet te ty kind_ty)
                 (fun _ r s2 =>
                    match r with
                    | SimplifyPort.decl.Or_bottom.Bottom =>
                      fold_meets_claims_calls St Rs subkind_of te tys kss s2
                    | SimplifyPort.decl.Or_bottom.Ok (_, te') =>
                      fold_meets_claims_calls St Rs subkind_of te' tys kss s2
                    end))
  | _, _ => True
  end.

(* ======================================================================== *)
(* 2. What the fold gives, from the calls alone                             *)
(* ======================================================================== *)

(* THE FOLD OF THE MEETS: the statement [fold_meets_states_statement]
   with the nest in the place of the three groups. *)
Definition fold_meets_at_calls_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    (good : Typing_env.t -> static_env -> env -> Prop),
    type_env_follow (record_states starts) Rs ->
    fold_left_map2_text_claim -> list_rev_claim ->
    good_meet_valued good -> good_kept_by_meets good ->
    forall
      f :
        T.Typing_env.t -> T.t -> K.With_subkind.t ->
        M (T.Typing_env.t * T.t),
      runs_as_meets_fold_step f ->
      forall (te : T.Typing_env.t) (tys : list T.t)
        (kss : list K.With_subkind.t) (tenv : Typing_env.t)
        (args_m : list simple) (kinds : list (flambda_kind * param_subkind)),
        typing_env_fits tenv ->
        Forall
          (fun c =>
             Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
               tenv c
             = true)
          args_m ->
        Forall2 (fun ks k_m => subkind_of ks = Some k_m) kss kinds ->
        if_returns_ok (record_states starts) (te, tys, kss)
          (SimplifyPort.decl.Misc.Stdlib.List.fold_left_map2 f te tys kss)
          (fun s p s' =>
             env_reads (Rs s) te tenv ->
             Forall2 (alias_read (Rs s)) tys args_m ->
             Forall2
               (fun ty k =>
                  exists t : flambda_type,
                    type_reads (Rs s) ty t /\ type_fits tenv t /\ kind t = k)
               tys (map fst kinds) ->
             fold_meets_calls (record_states starts) Rs te tys kss s ->
             fold_meets_claims_calls (record_states starts) Rs subkind_of te
               tys kss s ->
             exists tenv_u : Typing_env.t,
               env_reads (Rs s') (fst p) tenv_u
               /\ meets_chain good tenv tenv_u args_m kinds
               /\ Forall2 (alias_read (Rs s')) (snd p) args_m).

(* ======================================================================== *)
(* 3. From the three groups                                                 *)
(* ======================================================================== *)

(* THE THREE GROUPS GIVE THE NEST, of each fold and at each [s0]. *)
Definition claims_give_fold_meets_claims_calls_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    subkind_claims St Rs subkind_of ->
    meet_claims St Rs ->
    meet_kept_claims St Rs ->
    forall (te : T.Typing_env.t) (tys : list T.t)
      (kss : list K.With_subkind.t) (s0 : ocaml_state),
      fold_meets_claims_calls St Rs subkind_of te tys kss s0.

(* THIS STATEMENT GIVES THE ONE THAT TAKES THE THREE GROUPS. *)
Definition fold_meets_at_calls_gives_states_statement : Prop :=
  fold_meets_at_calls_statement -> fold_meets_states_statement.
