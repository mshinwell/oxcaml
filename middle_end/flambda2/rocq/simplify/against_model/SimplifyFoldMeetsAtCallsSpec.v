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


(* This file is about the fold of the meets over the arguments of a use of a
   continuation, in [add_continuation_use] (env/Continuation_uses_env.v).
   [fold_meets_states_statement] (SimplifyFoldMeetsStatesSpec.v) states what
   the fold gives. It assumes three groups of contracts, [subkind_claims],
   [meet_claims] and [meet_kept_claims] (SimplifyEnvironmentsPortSpec.v),
   and its proof uses three of their fields, [subkind_type_witness_ok],
   [meet_witness_ok] and [meet_alias_left_ok]. Here the same three are
   assumed only at the calls of the fold, by the premise
   [fold_meets_claims_calls]. README.md explains the term contract.

   The statements, proved in SimplifyFoldMeetsAtCallsProofs.v, are:
   - [fold_meets_at_calls_statement]: the conclusion of
     [fold_meets_states_statement], with [fold_meets_claims_calls] instead
     of the three groups;
   - [claims_give_fold_meets_claims_calls_statement]: the three groups imply
     [fold_meets_claims_calls];
   - [fold_meets_at_calls_gives_states_statement]: the first statement
     implies [fold_meets_states_statement].

   [fold_meets_claims_calls] has the same recursive structure as
   [fold_meets_calls] in SimplifyFoldMeetsStatesSpec.v. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Alloc_mode Flambda2_types Flambda_kind List
  Misc Name Or_bottom Target_system.
From SimplifyAgainstModel Require Import SimplifyExprContractsSpec
  SimplifyTypingEnvContractsSpec SimplifyApplyContSpec.
From SimplifyAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyReachedSpec SimplifyTextCallsSpec
  SimplifyEnvironmentsPortSpec SimplifyJoinEquationsStatesSpec
  SimplifyTermsCallsPortSpec SimplifyFoldLeftMap2TextSpec.
From SimplifyAgainstModel Require Export SimplifyFoldMeetsStatesSpec
  SimplifyMeetClaimsCallsSpec SimplifyMeetClaimsCallsPortSpec
  SimplifyAliasSubkindCallsSpec SimplifyAliasSubkindCallsPortSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The three claims at the calls of the fold                             *)
(* ======================================================================== *)

(* For each pair of a type of [tys] and a kind of [kss], this premise asks
   [subkind_type_witness_calls] at the call of [T.unknown_with_subkind] and,
   if that call returns, [meet_witness_calls] and [meet_alias_left_calls] at
   the meet that follows. Each is asked through [later_ok]: at every fuel and
   every state [s] with [ok] that holds the inputs and such that
   [stays St a s] holds, where the anchor [a] is [s0] for the first call and
   then the state at which the call before returned.
   [claims_give_fold_meets_claims_calls_statement] gives this premise from
   [subkind_claims], [meet_claims] and [meet_kept_claims], which are assumed
   of the compiler's calls, not proved. *)
Fixpoint fold_meets_claims_calls (St : states)
    (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    (te : T.Typing_env.t) (tys : list T.t) (kss : list K.With_subkind.t)
    (s0 : ocaml_state) {struct tys} : Prop :=
  match tys, kss with
  | ty :: tys, ks :: kss =>
    subkind_type_witness_calls St Rs subkind_of None ks s0
    /\ later_ok St s0
         (@None Simplify.decl.Alloc_mode.For_types.t,
          Simplify.decl.Target_system.Machine_width.mk_Sixty_four, ks)
         (T.unknown_with_subkind None
            Simplify.decl.Target_system.Machine_width.mk_Sixty_four ks)
         (fun _ kind_ty s1 =>
            meet_witness_calls St Rs te ty kind_ty s1
            /\ meet_alias_left_calls St Rs te ty kind_ty s1
            /\ later_ok St s1 (te, ty, kind_ty) (T.meet te ty kind_ty)
                 (fun _ r s2 =>
                    match r with
                    | Simplify.decl.Or_bottom.Bottom =>
                      fold_meets_claims_calls St Rs subkind_of te tys kss s2
                    | Simplify.decl.Or_bottom.Ok (_, te') =>
                      fold_meets_claims_calls St Rs subkind_of te' tys kss s2
                    end))
  | _, _ => True
  end.

(* ======================================================================== *)
(* 2. What the fold gives, from the calls alone                             *)
(* ======================================================================== *)

(* This is [fold_meets_states_statement] with [fold_meets_claims_calls], at
   the state of the call of the fold, in the place of the three groups. *)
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
          (Simplify.decl.Misc.Stdlib.List.fold_left_map2 f te tys kss)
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

(* The three groups imply [fold_meets_claims_calls] at every environment,
   list of types, list of kinds and state [s0]. *)
Definition claims_give_fold_meets_claims_calls_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    subkind_claims St Rs subkind_of ->
    meet_claims St Rs ->
    meet_kept_claims St Rs ->
    forall (te : T.Typing_env.t) (tys : list T.t)
      (kss : list K.With_subkind.t) (s0 : ocaml_state),
      fold_meets_claims_calls St Rs subkind_of te tys kss s0.

(* [fold_meets_at_calls_statement] implies [fold_meets_states_statement], so
   it assumes no more of [T.meet] and of [T.unknown_with_subkind] than that
   statement does. *)
Definition fold_meets_at_calls_gives_states_statement : Prop :=
  fold_meets_at_calls_statement -> fold_meets_states_statement.
