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


(* The statements here are about [DA.record_continuation_use]
   (env/Downwards_acc.v 282 to 291; simplify/env/downwards_acc.ml 135 to
   140), in the form of the states. Through [CUE.record_continuation_use]
   and [add_continuation_use] (env/Continuation_uses_env.v 134 to 191;
   simplify/env/continuation_uses_env.ml 65 to 109), the call finds the
   arity recorded for the continuation, folds the meets of the argument
   types with the unknown types of the subkinds of the parameters, and adds
   the use to the uses of the continuation. The way down of a [Switch] and
   that of an [Apply_cont] make this call after [simplify_simples] and
   before [DA.map_flow_acc]. README.md explains the terms reading, the form
   of the states, states and list of record, [held], [ok] and keeps the
   states. The proofs are in SimplifyRecordUseStatesProofs.v.

   - [record_use_states_statement] has the conclusion of
     [da_record_continuation_use] (SimplifyApplyContProofs.v), with a
     reading of each state. Instead of the group [environments], it assumes
     premises at the calls of the fold of the meets ([record_use_calls]),
     and [cue_update_keeps] and [cue_parts_held], unproved laws of the
     states of record.
   - [environments_give_record_use_calls_statement]: at one reading for
     every state, [texts], [environments] and premises on calls give
     [record_use_calls].
   - [environments_give_subkind_claims_statement]: at one reading for every
     state, the group [environments] gives [subkind_claims]. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_acc Simplify.env.Continuation_uses_env.
From Simplify.decl Require Continuation Continuation_uses
  Continuation_use_kind Downwards_acc Downwards_env Flambda2_types
  Flambda_arity One_continuation_use Target_system.
From SimplifyAgainstModel Require SimplifyRecordUseStatesText.
From SimplifyAgainstModel Require Import SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyTypingEnvContractsSpec
  SimplifyApplyContSpec SimplifyApplyContProofs.
From SimplifyAgainstModel Require Export SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec
  SimplifyEnvironmentsPortSpec SimplifyJoinEquationsStatesSpec
  SimplifyTermsCallsPortSpec SimplifyFoldLeftMap2TextSpec
  SimplifyFoldMeetsStatesSpec SimplifyMeetClaimsCallsPortSpec
  SimplifyAliasSubkindCallsPortSpec SimplifyFoldMeetsAtCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The update of the uses keeps the states                                *)
(* ======================================================================== *)

(* [Text] of SimplifyRecordUseStatesText.v holds [cue_update_text], the
   text of env/Continuation_uses_env.v 169 to 180. *)
Module Text := SimplifyRecordUseStatesText.Text.

(* The call of [Continuation.Map.update] that adds the use
   (env/Continuation_uses_env.v 169 to 180; continuation_uses_env.ml 96 to
   102) keeps the states. The list of record has no site of this call. *)
Definition cue_update_keeps (St : states) : Prop :=
  forall (cont : Simplify.decl.Continuation.t)
    (arity : Simplify.decl.Flambda_arity.t_Unarized)
    (use : Simplify.decl.One_continuation_use.t)
    (uses_map :
       Simplify.decl.Continuation.Map.t
         Simplify.decl.Continuation_uses.t),
    call_keeps St (cont, arity, use, uses_map)
      (Text.cue_update_text cont arity use uses_map).

(* At a state with [ok] that holds an accumulator, the maps of the arities
   and of the uses of its record of uses, as [X] gives it, are held. No call
   of the list of record returns either map from the accumulator. *)
Definition cue_parts_held (St : states) (X : expr_readings) : Prop :=
  forall (s : ocaml_state) (dacc : Simplify.decl.Downwards_acc.t),
    ok St s -> held St s dacc ->
    held St s
      (Simplify.env.Continuation_uses_env.continuation_arities
         (cue_of X dacc))
    /\ held St s
         (Simplify.env.Continuation_uses_env.continuation_uses
            (cue_of X dacc)).

(* ======================================================================== *)
(* 2. The premises at the calls                                             *)
(* ======================================================================== *)

(* Each call is asked from [ok] states holding its input, after [s0] for the
   first call and after the preceding return for each later call. A returned
   width must be 64 bits; both fold premises use the returned components. *)
Definition record_use_calls (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (dacc : Simplify.decl.Downwards_acc.t)
    (cont : Simplify.decl.Continuation.t)
    (denv : Simplify.decl.Downwards_env.t)
    (tys : list Simplify.decl.Flambda2_types.t) (s0 : ocaml_state)
    : Prop :=
  later_ok St s0 denv (Simplify.decl.Downwards_env.typing_env denv)
    (fun _ te s1 =>
       later_ok St s1 te (T.Typing_env.machine_width te)
         (fun _ width s2 =>
            (* CR-someday mshinwell: This conjunct leaves out the runs in
               which the machine width is not 64 bits, as in a 32-bit
               build. *)
            width
            = Simplify.decl.Target_system.Machine_width.mk_Sixty_four
            /\ forall arity : Simplify.decl.Flambda_arity.t_Unarized,
                 cmap_find X _
                   (Simplify.env.Continuation_uses_env
                    .continuation_arities (cue_of X dacc)) cont
                 = Some arity ->
                 later_ok St s2 arity
                   (Simplify.decl.Flambda_arity.unarized_components arity)
                   (fun _ kss s3 =>
                      fold_meets_calls St Rs te tys kss s3
                      /\ fold_meets_claims_calls St Rs (subkind_of X) te tys
                           kss s3))).

(* ======================================================================== *)
(* 3. The record in the form of the states                                  *)
(* ======================================================================== *)

(* If the call returns from a state with [ok] that holds the inputs and from
   which [record_use_calls] holds, and the premises below hold at that state,
   the other continuations keep their uses and [cont] has one more use in
   front, with a reading at the state after whose environment [meets_chain]
   relates to [tenv]. *)
Definition record_use_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (good : Typing_env.t -> static_env -> env -> Prop),
    texts X -> cmaps X -> library ->
    type_env_follow (record_states starts) Rs ->
    fold_left_map2_text_claim -> list_rev_claim ->
    good_meet_valued good -> good_kept_by_meets good ->
    cue_update_keeps (record_states starts) ->
    cue_parts_held (record_states starts) X ->
    forall (dacc : Simplify.decl.Downwards_acc.t)
      (cont : Simplify.decl.Continuation.t)
      (use_kind : Simplify.decl.Continuation_use_kind.t)
      (denv : Simplify.decl.Downwards_env.t)
      (tys : list Simplify.decl.Flambda2_types.t)
      (tenv : Typing_env.t) (args_m : list simple)
      (kinds : list (flambda_kind * param_subkind)),
      if_returns_okp (record_states starts)
        (record_use_calls (record_states starts) Rs X dacc cont denv tys)
        (dacc, cont, use_kind, denv, tys)
        (Simplify.decl.Downwards_acc.record_continuation_use dacc cont
           use_kind denv tys)
        (fun s p s' =>
           env_reads (Rs s) (denv_typing_env X denv) tenv ->
           typing_env_fits tenv ->
           Forall2 (alias_read (Rs s)) tys args_m ->
           Forall2
             (fun ty k =>
                exists t : flambda_type,
                  type_reads (Rs s) ty t /\ type_fits tenv t /\ kind t = k)
             tys (map fst kinds) ->
           Forall
             (fun c =>
                Typing_env.mem_simple
                  (Some FlambdaBindingTime.Name_mode.normal) tenv c
                = true)
             args_m ->
           arity_recorded X dacc cont kinds ->
           (forall k, k <> cont ->
              cmap_find X _ (cuses X (fst p)) k
              = cmap_find X _ (cuses X dacc) k)
           /\ exists cu' u tenv_u,
                cmap_find X _ (cuses X (fst p)) cont = Some cu'
                /\ Simplify.env.Continuation_uses.uses (cu_text X cu')
                   = u :: old_uses X (cuses X dacc) cont
                /\ use_reads (Rs s') X u (tenv_u, args_m)
                /\ meets_chain good tenv tenv_u args_m kinds).

(* ======================================================================== *)
(* 4. From the group [environments], at one fixed reading                    *)

(* At a reading that is the same at every state, [texts], [environments],
   the width and fold premises and [meet_alias_left_calls] give
   [record_use_calls]. In its guarded alias case that premise asks that the
   meet return its first input type; the field [meet_alias_left] gives only
   a reading of the returned type. *)
Definition environments_give_record_use_calls_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option name),
    texts X -> environments R name_of (subkind_of X) ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (dacc : Simplify.decl.Downwards_acc.t)
        (cont : Simplify.decl.Continuation.t)
        (denv : Simplify.decl.Downwards_env.t)
        (tys : list Simplify.decl.Flambda2_types.t) (s0 : ocaml_state),
        if_returns (T.Typing_env.machine_width (denv_typing_env X denv))
          (fun w =>
             w = Simplify.decl.Target_system.Machine_width.mk_Sixty_four)
        ->
        (forall arity : Simplify.decl.Flambda_arity.t_Unarized,
           cmap_find X _
             (Simplify.env.Continuation_uses_env.continuation_arities
                (cue_of X dacc)) cont
           = Some arity ->
           if_returns (Simplify.decl.Flambda_arity.unarized_components
                         arity)
             (fun kss =>
                subkind_meets_keep R (denv_typing_env X denv) tys kss)) ->
        (forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (s : ocaml_state),
           meet_alias_left_calls St Rs te ty1 ty2 s) ->
        record_use_calls St Rs X dacc cont denv tys s0.

(* At a reading that is the same at every state, the group [environments]
   gives [subkind_claims]: [subkind_type_witness_ok] follows from the fields
   [subkind_type_reads] and [subkind_type_ok] of [environments]. *)
Definition environments_give_subkind_claims_statement : Prop :=
  forall (R : readings) (name_of : Simplify.decl.Name.t -> option name)
    (subkind_of :
       Simplify.decl.Flambda_kind.With_subkind.t ->
       option (flambda_kind * param_subkind)),
    environments R name_of subkind_of ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) -> subkind_claims St Rs subkind_of.
