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


(* CR mshinwell: [meets_fold_step] writes out in the monad the
   callback given to [Misc.Stdlib.List.fold_left_map2] in
   [add_continuation_use] of env/Continuation_uses_env.v (lines 155
   to 161). That text follows
   middle_end/flambda2/simplify/env/continuation_uses_env.ml
   (lines 81 to 88; Git blob
   6e36ec2883044b77c7c9897d3bca57c0e6083a5b), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The definition
   writes the calls of [T.unknown_with_subkind] and [T.meet] and the
   results of both branches; [runs_as_meets_fold_step] states a claim
   about that body. The head and PROVENANCE.md credit the project
   predicates reused elsewhere in this file. The head above is the
   MIT head of this folder. For this mixed file, which notice should
   it carry: the donor's head, this one, or both with separately
   scoped notices? *)

(* The theorems here, proved in SimplifyFoldMeetsStatesProofs.v, are about the
   fold in [add_continuation_use] (env/Continuation_uses_env.v, which follows
   env/continuation_uses_env.ml lines 80 to 90). The fold meets each argument
   type with the unknown type of the kind of its parameter. The first two
   theorems are stated at the states of a record of runs, and the first with
   a reading [Rs s] at each state [s]. README.md explains the terms reading,
   contract, declared function, model and Rocq text of Simplify.

   [fold_meets_states_statement]: if the fold returns, the environment
   answered has a reading [tenv_u] with [meets_chain good tenv tenv_u args_m
   kinds], and the types answered have readings that are aliases of [args_m].
   It assumes premises on the inputs, their readings and [good]; the claims
   [fold_left_map2_text_claim] and [list_rev_claim] that the declared fold and
   [List.rev] run as Rocq texts; [type_env_follow]; the groups
   [subkind_claims], [meet_claims] and [meet_kept_claims], of which the proof
   takes [subkind_type_witness_ok], [meet_witness_ok] and [meet_alias_left_ok];
   that the function given runs as [meets_fold_step]; and [fold_meets_calls].
   [fold_meets_keeps_statement]: the fold keeps the states of the record.
   [environments_give_fold_meets_calls_statement]: for any record of states
   and a reading that is the same at each state, the group [environments] and
   [subkind_meets_keep] give [fold_meets_calls].
   [fold_meets_calls] follows the last three levels of [loop_asks_calls]
   (SimplifyJoinEquationsStatesSpec.v) and [subkind_meets_keep]
   (SimplifyApplyContSpec.v). Section 3 re-expresses [values_fit], [chain_kept]
   and [met_chain] of SimplifyApplyContProofs.v. *)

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
Import ListNotations.

(* ======================================================================== *)
(* 1. Two claims of text, and the function given to the fold                *)
(* ======================================================================== *)

(* A contract of text: the declared [List.rev] runs as the reverse of the
   list. The field [list_rev] of [inline_terms]
   (SimplifyExprInlineContractsSpec.v) states the same. *)
Definition list_rev_claim : Prop :=
  forall (A : Type) (l : list A),
    runs_as_text (Simplify.decl.List.rev l) (fun r => r) (ret (rev l)).

(* This is the function that [add_continuation_use] gives to the fold, at the
   machine width [w]. If the meet answers [Bottom], it returns the environment
   and the type given. *)
Definition meets_fold_step
    (w : Simplify.decl.Target_system.Machine_width.t)
    (te : T.Typing_env.t) (ty : T.t) (ks : K.With_subkind.t)
    : M (T.Typing_env.t * T.t) :=
  bind (T.unknown_with_subkind None w ks)
    (fun kind_ty =>
       bind (T.meet te ty kind_ty)
         (fun r =>
            ret
              match r with
              | Simplify.decl.Or_bottom.Bottom => (te, ty)
              | Simplify.decl.Or_bottom.Ok (ty', te') => (te', ty')
              end)).

(* [f] runs as [meets_fold_step] at the width of 64 bits: for every
   environment, type, kind, fuel and state, the two runs end the same. *)
Definition runs_as_meets_fold_step
    (f :
       T.Typing_env.t -> T.t -> K.With_subkind.t ->
       M (T.Typing_env.t * T.t)) : Prop :=
  forall (te : T.Typing_env.t) (ty : T.t) (ks : K.With_subkind.t) (n : nat)
    (s : ocaml_state),
    run (f te ty ks) n s
    = run
        (meets_fold_step
           Simplify.decl.Target_system.Machine_width.mk_Sixty_four te ty
           ks)
        n s.

(* ======================================================================== *)
(* 2. The premises at the calls of the fold                                 *)
(* ======================================================================== *)

(* From [s0], for each argument type and parameter kind, the meet of the type
   with the unknown type of the kind satisfies [meet_keeps_calls] and
   [meet_terms_calls], in the environment so far. At the calls of the fold in
   a run of the compiler, that each meet keeps the environment and its simples
   at the normal name mode is assumed, not proved. *)
Fixpoint fold_meets_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (tys : list T.t) (kss : list K.With_subkind.t)
    (s0 : ocaml_state) {struct tys} : Prop :=
  match tys, kss with
  | ty :: tys, ks :: kss =>
    later_ok St s0
      (@None Simplify.decl.Alloc_mode.For_types.t,
       Simplify.decl.Target_system.Machine_width.mk_Sixty_four, ks)
      (T.unknown_with_subkind None
         Simplify.decl.Target_system.Machine_width.mk_Sixty_four ks)
      (fun _ kind_ty s1 =>
         meet_keeps_calls St Rs te ty kind_ty s1
         /\ meet_terms_calls St Rs te ty kind_ty s1
         /\ later_ok St s1 (te, ty, kind_ty) (T.meet te ty kind_ty)
              (fun _ r s2 =>
                 match r with
                 | Simplify.decl.Or_bottom.Bottom =>
                   fold_meets_calls St Rs te tys kss s2
                 | Simplify.decl.Or_bottom.Ok (_, te') =>
                   fold_meets_calls St Rs te' tys kss s2
                 end))
  (* CR-someday mshinwell: If one list ends before the other, this arm asks
     nothing of the rest of the longer one. The fold calls
     [Stdlib.invalid_arg] in that case.
     [environments_give_fold_meets_calls_statement] concludes with
     [fold_meets_calls] directly. It also occurs through [record_use_calls] in
     the conclusions of [environments_give_record_use_calls_statement] and
     [switch_groups_give_calls_statement]. *)
  | _, _ => True
  end.

(* ======================================================================== *)
(* 3. What the fold gives                                                   *)
(* ======================================================================== *)

(* [tenv'] keeps [tenv] ([typing_env_kept]) and has the same simples at the
   normal name mode ([same_terms]). *)
Definition meets_chain_kept (tenv tenv' : Typing_env.t) : Prop :=
  typing_env_kept tenv tenv' /\ same_terms tenv tenv'.

(* In [vars], each argument of [args] has a value of the kind and the subkind
   of [kinds] at its place. *)
Definition meets_values_fit (statics : static_env) (vars : env)
    (args : list simple) (kinds : list (flambda_kind * param_subkind))
    : Prop :=
  Forall2
    (fun s ks =>
       exists v : value,
         eval_simple vars s = Some v
         /\ kind_of_value v = fst ks
         /\ value_at statics (snd ks) v = true)
    args kinds.

(* [meets_chain_kept tenv tenv'] holds, and under the premises below each
   valuation that strictly satisfies [tenv] and is [good] for it has an
   extension ([extended_from]) that strictly satisfies [tenv'] and is [good]
   for [tenv']. *)
Definition meets_chain (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (args : list simple)
    (kinds : list (flambda_kind * param_subkind)) : Prop :=
  meets_chain_kept tenv tenv'
  /\ forall (statics : static_env) (vars valuation : env),
       bound_in_terms tenv vars ->
       typing_env_satisfied_strictly statics valuation tenv ->
       agrees_in_terms tenv valuation vars ->
       good tenv statics valuation ->
       meets_values_fit statics vars args kinds ->
       exists valuation' : env,
         typing_env_satisfied_strictly statics valuation' tenv'
         /\ extended_from tenv valuation valuation'
         /\ good tenv' statics valuation'.

(* This adapts the fold in [text_add_continuation_use]
   (SimplifyApplyContProofs.v), with the reading [Rs s] of the inputs at the
   call and [Rs s'] of the outputs after it. Where that proof takes the rule
   [fold_left_map2_inv] of [library], this statement assumes
   [fold_left_map2_text_claim]. *)
Definition fold_meets_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    (good : Typing_env.t -> static_env -> env -> Prop),
    type_env_follow (record_states starts) Rs ->
    fold_left_map2_text_claim -> list_rev_claim ->
    subkind_claims (record_states starts) Rs subkind_of ->
    meet_claims (record_states starts) Rs ->
    meet_kept_claims (record_states starts) Rs ->
    good_meet_valued good -> good_kept_by_meets good ->
    forall
      f :
        T.Typing_env.t -> T.t -> K.With_subkind.t ->
        M (T.Typing_env.t * T.t),
      (* CR-someday mshinwell: [runs_as_meets_fold_step] and [fold_meets_calls]
         fix the machine width at 64 bits, so this statement and
         [fold_meets_keeps_statement] leave out targets of 32 bits. *)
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
             exists tenv_u : Typing_env.t,
               env_reads (Rs s') (fst p) tenv_u
               /\ meets_chain good tenv tenv_u args_m kinds
               /\ Forall2 (alias_read (Rs s')) (snd p) args_m).

(* From a state with [ok] that holds the inputs, if the fold returns or
   raises, the state after has [ok], holds what it returned or raised and all
   that the state before held, and comes after it ([call_keeps]). *)
Definition fold_meets_keeps_statement : Prop :=
  forall starts : run_start -> Prop,
    fold_left_map2_text_claim ->
    forall
      f :
        T.Typing_env.t -> T.t -> K.With_subkind.t ->
        M (T.Typing_env.t * T.t),
      runs_as_meets_fold_step f ->
      forall (te : T.Typing_env.t) (tys : list T.t)
        (kss : list K.With_subkind.t),
        call_keeps (record_states starts) (te, tys, kss)
          (Simplify.decl.Misc.Stdlib.List.fold_left_map2 f te tys kss).

(* ======================================================================== *)
(* 4. From the group [environments], at a reading that is the same at each  *)
(*    state                                                                 *)
(* ======================================================================== *)

(* With [environments] at [R], and [R] the reading at each state,
   [subkind_meets_keep], which the premise [fold_meets_keep]
   (SimplifyApplyContSpec.v) asks of the fold, gives [fold_meets_calls]. *)
Definition environments_give_fold_meets_calls_statement : Prop :=
  forall (R : readings) (name_of : Simplify.decl.Name.t -> option name)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    environments R name_of subkind_of ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (te : T.Typing_env.t) (tys : list T.t)
        (kss : list K.With_subkind.t) (s0 : ocaml_state),
        subkind_meets_keep R te tys kss ->
        fold_meets_calls St Rs te tys kss s0.
