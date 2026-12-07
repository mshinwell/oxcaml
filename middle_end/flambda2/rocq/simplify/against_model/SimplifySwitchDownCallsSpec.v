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


(* The statements here, proved in SimplifySwitchDownCallsProofs.v, are about
   the way down of a [Switch] in the form of the states: the text of
   [simplify_switch] (Simplify_switch_expr.v 1667 to 1754;
   simplify/simplify_switch_expr.ml 1040 to 1096) and of [simplify_arm]
   (Simplify_switch_expr.v 1369 to 1427; simplify_switch_expr.ml 848 to
   887). README.md explains the terms reading, contract, walk, the form of
   the states and nest of premises on calls.

   [switch_down_states_statement] is the walk of that text. It assumes the
   groups of contracts of [simplify_switch_down_within_wide]
   (SimplifySwitchCorrectProofs.v) other than [simples] and [environments],
   and premises on the accumulator, the [Switch] and its arms. In place of
   those two groups it assumes premises on the calls of the text
   ([switch_down_calls]): [type_simple_calls] and [meet_terms_calls] ask at
   these calls what the fields [type_simple_in_term] of [simples] and
   [meet_terms] of [environments] ask of every call. It also assumes claims
   of text ([ti_filter_map_text_claim] and others), [switch_keeps],
   [cue_update_keeps], the laws [switch_bindings_held] and [cue_parts_held]
   of [held], and [readings_follow].

   [switch_groups_give_calls_statement] states that [simples],
   [environments] and the other groups, with those premises on the
   accumulator, the [Switch] and its arms and one premise more on the meets,
   give [switch_down_calls] from every state. In both statements the
   readings [R], [X] and [S] are the same at every state. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaBindingTime FlambdaTypingEnvRefinementSpec
  FlambdaTypingEnvKindedSpec FlambdaTypeMeaningSpec FlambdaMeetSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_switch_expr.
From Simplify.decl Require Continuation Continuation_uses_env Flambda
  Flambda2_types Flow Name Name_mode Or_bottom Simplified_expr
  Simplify_common Target_system Simplify_simple Continuation_use_kind
  Downwards_env Downwards_acc Are_lifting_conts Switch_arm
  Target_ocaml_int.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env
  Simplify.env.Continuation_uses_env.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  SimplifyExprFormsSpec SimplifyApplyClausesSpec.
From SimplifyAgainstModel Require Export SimplifySwitchWithinSpec
  SimplifyStatesSpec SimplifyCodesDecl SimplifyReachedSpec
  SimplifyTextCallsSpec SimplifySimplesCallsPortSpec
  SimplifyTermsCallsPortSpec SimplifyArmMeetCallsPortSpec
  SimplifyMeetClaimsCallsPortSpec SimplifyEnvironmentsPortSpec
  SimplifyFoldLeftMap2TextSpec SimplifyFoldMeetsStatesSpec
  SimplifyAliasSubkindCallsPortSpec SimplifyFoldMeetsAtCallsSpec
  SimplifyRecordUseStatesSpec SimplifySwitchTextClaimsSpec.
Import ListNotations.

Module DA := Simplify.decl.Downwards_acc.
Module DE := Simplify.decl.Downwards_env.
Module AC := Simplify.decl.Flambda.Apply_cont.
Module SA := Simplify.decl.Switch_arm.
Module TI := Simplify.decl.Target_ocaml_int.
Module SS := Simplify.decl.Simplify_simple.

(* ======================================================================== *)
(* 1. The premises on the calls                                              *)
(* ======================================================================== *)

(* This asks premises on the meets of the arms (simplify_switch_expr.ml
   1049 to 1053; [T.meet] at 1051), in the order of the bindings: at each
   arm, the four premises of [arm_meet_at_call] (SimplifyArmMeetAtCallSpec.v)
   on the meet of [sty] with the shape of the arm's number; then, from the
   state after the meet, those of the next arms. *)
Fixpoint arms_meet_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (sty : T.t) (l : list (TI.t * SA.t))
    (s0 : ocaml_state) {struct l} : Prop :=
  match l with
  | [] => True
  | (i, _) :: l =>
    later_ok St s0 i (T.this_naked_immediate i)
      (fun _ shape s1 =>
         meet_witness_calls St Rs te sty shape s1
         /\ meet_bottom_calls St Rs te sty shape s1
         /\ meet_kept_calls St Rs te sty shape s1
         /\ meet_terms_calls St Rs te sty shape s1
         /\ later_ok St s1 (te, sty, shape) (T.meet te sty shape)
              (fun _ _ s2 => arms_meet_calls St Rs te sty l s2))
  end.

(* This asks premises on the calls of [simplify_arm] at one arm kept (one
   whose meet with the type of the scrutinee is not bottom), in the order of
   the text: [simples_calls] on the arguments of the action
   (simplify_switch_expr.ml 856 to 857), for every reading of the arm's
   typing environment [env], and [record_use_calls]
   (SimplifyRecordUseStatesSpec.v) on the record of its use (865 to 866).
   Where [simplify_arm] returns, [K] must hold of its answer at the state
   after. *)
Definition arm_calls (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (i : TI.t) (sarm : SA.t) (env : T.Typing_env.t)
    (arms_acc : TI.Map.t Simplify.decl.Simplified_expr.arms_tuple)
    (dacc : DA.t)
    (K : TI.Map.t Simplify.decl.Simplified_expr.arms_tuple -> DA.t ->
         ocaml_state -> Prop)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 sarm (SA.action sarm)
    (fun _ action s1 =>
       later_ok St s1 dacc (DA.denv dacc)
         (fun _ d1 s2 =>
            later_ok St s2 (d1, env) (DE.with_typing_env d1 env)
              (fun _ denv_at_use s3 =>
                 later_ok St s3 action (AC.args action)
                   (fun _ args s4 =>
                      later_ok St s4 (dacc, denv_at_use)
                        (DA.with_denv dacc denv_at_use)
                        (fun _ dacc_s s5 =>
                           (forall tenv_d : FlambdaTypingEnv.Typing_env.t,
                              env_reads (Rs s5) env tenv_d ->
                              simples_calls St Rs dacc_s args tenv_d s5)
                           /\ later_ok St s5 (dacc_s, args)
                                (SS.simplify_simples dacc_s args)
                                (fun _ res s6 =>
                                   let use_at :=
                                     fun (denv2 : DE.t) (s7 : ocaml_state) =>
                                       later_ok St s7 action
                                         (AC.continuation action)
                                         (fun _ k s8 =>
                                            record_use_calls St Rs X dacc k
                                              denv2 (SS.simple_tys res) s8)
                                   in
                                   later_ok St s6 sarm (SA.is_cold sarm)
                                     (fun _ cold s7 =>
                                        if cold
                                        then
                                          later_ok St s7 denv_at_use
                                            (DE.mark_as_cold denv_at_use)
                                            (fun _ denv2 s8 =>
                                               use_at denv2 s8)
                                        else use_at denv_at_use s7)))))))
  /\ later_ok St s0 (i, sarm, env, arms_acc, dacc)
       (Simplify.Simplify_switch_expr.simplify_arm i (sarm, env)
          (arms_acc, dacc))
       (fun _ p s' => K (fst p) (snd p) s').

(* This asks [arm_calls] at each arm kept of the fold of [simplify_arm],
   each arm from the state after the arm before. *)
Fixpoint arms_calls (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (l : list (TI.t * (SA.t * T.Typing_env.t)))
    (arms_acc : TI.Map.t Simplify.decl.Simplified_expr.arms_tuple)
    (dacc : DA.t) (s0 : ocaml_state) {struct l} : Prop :=
  match l with
  | [] => True
  | (i, (sarm, env)) :: l =>
    arm_calls St Rs X i sarm env arms_acc dacc
      (fun arms_acc' dacc' s' => arms_calls St Rs X l arms_acc' dacc' s') s0
  end.

(* Where one arm is kept, this asks [simples_calls] on the arguments of its
   action, for every reading of its typing environment [env], and
   [record_use_calls] on the record of its use (Simplify_switch_expr.v 1693
   to 1704, then [simplify_apply_cont], Simplify_apply_cont_expr.v 243 to
   260; simplify_switch_expr.ml 1057 to 1065 and simplify_apply_cont_expr.ml
   177 to 186). *)
Definition one_arm_calls (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (dacc : DA.t) (arm : SA.t) (env : T.Typing_env.t)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 dacc (DA.denv dacc)
    (fun _ d1 s1 =>
       later_ok St s1 (d1, env) (DE.with_typing_env d1 env)
         (fun _ denv_at_use s2 =>
            later_ok St s2 (dacc, denv_at_use)
              (DA.with_denv dacc denv_at_use)
              (fun _ dacc' s3 =>
                 later_ok St s3 arm (SA.action arm)
                   (fun _ ac s4 =>
                      later_ok St s4 ac (AC.args ac)
                        (fun _ args s5 =>
                           (forall tenv_d : FlambdaTypingEnv.Typing_env.t,
                              env_reads (Rs s5) env tenv_d ->
                              simples_calls St Rs dacc' args tenv_d s5)
                           /\ later_ok St s5 (dacc', args)
                                (SS.simplify_simples dacc' args)
                                (fun _ res s6 =>
                                   later_ok St s6 dacc' (DA.denv dacc')
                                     (fun _ d2 s7 =>
                                        later_ok St s7 ac
                                          (AC.continuation ac)
                                          (fun _ k s8 =>
                                             record_use_calls St Rs X dacc' k
                                               d2 (SS.simple_tys res)
                                               s8)))))))).

(* The premises on the calls of one [Switch], from the state [s0] where
   [simplify_switch] is called, are [simple_calls] at the scrutinee
   (simplify_switch_expr.ml 1042 to 1043) and the model's typing environment
   [tenv], then [arms_meet_calls], then [one_arm_calls] if one arm is kept
   and [arms_calls] otherwise. *)
Definition switch_down_calls (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (S : switch_readings) (dacc : DA.t)
    (sw : Simplify.decl.Flambda.Switch.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 sw (Simplify.decl.Flambda.Switch.scrutinee sw)
    (fun _ scr s1 =>
       simple_calls St Rs dacc scr Simplify.decl.Name_mode.normal tenv s1
       /\ later_ok St s1 (dacc, scr, Simplify.decl.Name_mode.normal)
            (SS.simplify_simple dacc scr Simplify.decl.Name_mode.normal)
            (fun _ p s2 =>
               later_ok St s2 dacc (DA.typing_env dacc)
                 (fun _ te s3 =>
                    later_ok St s3 sw
                      (Simplify.decl.Flambda.Switch.arms sw)
                      (fun _ arms s4 =>
                         arms_meet_calls St Rs te (fst p)
                           (ti_bindings S _ arms) s4
                         /\ later_ok St s4 (te, fst p, arms)
                              (TI.Map.filter_map
                                 (switch_arm_meet te (fst p)) arms)
                              (fun _ arms' s5 =>
                                 match ti_bindings S _ arms' with
                                 | [(_, (arm, env))] =>
                                   one_arm_calls St Rs X dacc arm env s5
                                 | l =>
                                   arms_calls St Rs X l TI.Map.empty dacc s5
                                 end))))).

(* ======================================================================== *)
(* 2. The walk in the form of the states                                     *)
(* ======================================================================== *)

(* The walk of [simplify_switch] from a state [s0] with [ok] that holds the
   accumulator and the [Switch]. It assumes [uses_read_wide] of the old uses
   [old] (SimplifyApplyClausesSpec.v). Suppose that from each later state
   with [ok] that holds [dacc'] and [se], under the conditions that the
   statement lists on the uses of [dacc'], on [kept dacc dacc'] and on
   [switch_described] of [se], [Q s0] holds wherever [down_to_up dacc' se]
   returns. Then, at every fuel, wherever [simplify_switch] returns from
   [s0], [Q s0] holds of its answer and the state after. *)
Definition switch_down_states_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop),
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    library -> switches R X S ->
    normal_mode_claim -> fold_right_text_claim ->
    fold_left_map2_text_claim -> list_rev_claim ->
    readings_follow (record_states starts) (fun _ => R) ->
    good_meet_valued good -> good_kept_by_meets good ->
    ti_filter_map_text_claim S -> switch_keeps (record_states starts) ->
    cue_update_keeps (record_states starts) ->
    switch_bindings_held (record_states starts) S ->
    cue_parts_held (record_states starts) X ->
    forall (Q : ocaml_state ->
                Simplify.decl.Simplified_expr.t * DA.t -> ocaml_state ->
                Prop)
      (dacc : DA.t) (sw : Simplify.decl.Flambda.Switch.t)
      (s_m : FlambdaIdentifiers.simple)
      (arms_m : list (Z * FlambdaApplyContExpr.apply_cont))
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (old : Simplify.decl.Continuation.t ->
             list (FlambdaTypingEnv.Typing_env.t * list FlambdaIdentifiers.simple))
      (metadata_of :
         Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
      (down_to_up :
         Simplify.decl.Simplify_common.down_to_up
           Simplify.decl.Simplified_expr.t)
      (kept : DA.t -> DA.t -> Prop),
      (forall d : DA.t, kept d d) ->
      (forall d1 d2 d3 : DA.t, kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
      (forall (d : DA.t) (cont : Simplify.decl.Continuation.t)
         (kind : Simplify.decl.Continuation_use_kind.t)
         (denv : Simplify.decl.Downwards_env.t)
         (tys : list Simplify.decl.Flambda2_types.t),
         if_returns
           (Simplify.decl.Downwards_acc.record_continuation_use d cont
              kind denv tys)
           (fun r => kept d (fst r))) ->
      (forall (d : DA.t)
         (f : Simplify.decl.Flow.Acc.t -> M Simplify.decl.Flow.Acc.t),
         if_returns (Simplify.decl.Downwards_acc.map_flow_acc d f)
           (fun d' => kept d d')) ->
      arm_env_kept R X S dacc sw kept ->
      specialized_kept R X S dacc sw kept ->
      accumulator_reads R dacc tenv ->
      FlambdaMeetSpec.typing_env_fits tenv ->
      no_extensions tenv ->
      switch_reads R X S sw s_m arms_m ->
      FlambdaTypingEnv.Typing_env.mem_simple
        (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
      = true ->
      FlambdaTypingEnvKindedSpec.simple_of_kind tenv s_m
        (FlambdaKind.Naked_number FlambdaKind.Kind_naked_immediate)
      ->
      (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
         In (d, ac_m) arms_m ->
         Forall
           (fun arg_m =>
              FlambdaTypingEnv.Typing_env.mem_simple
                (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
              = true)
           (FlambdaApplyContExpr.ac_args ac_m)) ->
      (forall k, SimplifyApplyClausesSpec.uses_read_wide R X dacc k (old k)) ->
      (forall arm,
         In arm (ti_bindings S _ (snd (switch_parts S sw))) ->
         arity_recorded_as X dacc (arm_continuation X S (snd arm))
           (metadata_of (arm_continuation X S (snd arm)))) ->
      arms_run_ok R X S dacc sw metadata_of ->
      forall s0 : ocaml_state,
        ok (record_states starts) s0 ->
        held (record_states starts) s0 (dacc, sw) ->
        switch_down_calls (record_states starts) (fun _ => R) X S dacc sw tenv
          s0 ->
        (forall (s1 : ocaml_state) (dacc' : DA.t)
           (se : Simplify.decl.Simplified_expr.t) (n : nat),
           ok (record_states starts) s1 ->
           stays (record_states starts) s0 s1 ->
           held (record_states starts) s1 (dacc', se) ->
           (forall k : Simplify.decl.Continuation.t,
              exists new,
                SimplifyApplyClausesSpec.uses_read_wide R X dacc' k
                  (new ++ old k)
                /\ FlambdaModelExitsSpec.exits_shown_all good tenv
                     (FlambdaTermLanguage.Switch s_m arms_m) (cont_of X k)
                     (metadata_of k) new
                /\ SimplifyExprFormsSpec.uses_know tenv new) ->
           kept dacc dacc' ->
           switch_described R X S good tenv s_m arms_m se ->
           wp (down_to_up dacc' se) (Q s0) any_exn n s1) ->
        forall n : nat,
          wp (Simplify.Simplify_switch_expr.simplify_switch dacc sw
                down_to_up)
            (Q s0) any_exn n s0.

(* ======================================================================== *)
(* 3. What the groups give                                                   *)
(* ======================================================================== *)

(* At a reading [R] that is the same at every state, the groups of the walk,
   including [simples] and [environments], and its premises on the
   accumulator, the [Switch] and the arms give [switch_down_calls] from every
   state, for every record of states [St], with the two claims of [simples]
   that name no reading. It also assumes [meet_alias_left_calls] at every
   call of [T.meet]: for input readings satisfying [meet_asked], suppose the
   first type denotes an alias of a constant or of a name present at normal
   mode in the reading of the meet's environment. If the meet returns [Ok],
   the returned type equals the first input type. The field
   [meet_alias_left] of [environments] asks only that it has the reading of
   that alias type. *)
Definition switch_groups_give_calls_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings)
    (name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop),
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    simples R -> library -> switches R X S ->
    environments R name_of (subkind_of X) ->
    good_meet_valued good -> good_kept_by_meets good ->
    forall (St : states) (dacc : DA.t)
      (sw : Simplify.decl.Flambda.Switch.t) (s_m : FlambdaIdentifiers.simple)
      (arms_m : list (Z * FlambdaApplyContExpr.apply_cont))
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (metadata_of :
         Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
      (kept : DA.t -> DA.t -> Prop),
      arm_env_kept R X S dacc sw kept ->
      accumulator_reads R dacc tenv ->
      FlambdaMeetSpec.typing_env_fits tenv ->
      no_extensions tenv ->
      switch_reads R X S sw s_m arms_m ->
      FlambdaTypingEnv.Typing_env.mem_simple
        (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
      = true ->
      FlambdaTypingEnvKindedSpec.simple_of_kind tenv s_m
        (FlambdaKind.Naked_number FlambdaKind.Kind_naked_immediate)
      ->
      (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
         In (d, ac_m) arms_m ->
         Forall
           (fun arg_m =>
              FlambdaTypingEnv.Typing_env.mem_simple
                (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
              = true)
           (FlambdaApplyContExpr.ac_args ac_m)) ->
      (forall arm,
         In arm (ti_bindings S _ (snd (switch_parts S sw))) ->
         arity_recorded_as X dacc (arm_continuation X S (snd arm))
           (metadata_of (arm_continuation X S (snd arm)))) ->
      arms_run_ok R X S dacc sw metadata_of ->
      (forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (s : ocaml_state),
         meet_alias_left_calls St (fun _ => R) te ty1 ty2 s) ->
      forall s0 : ocaml_state,
        switch_down_calls St (fun _ => R) X S dacc sw tenv s0
        /\ normal_mode_claim /\ fold_right_text_claim.
