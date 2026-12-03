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


(* THE WAY DOWN OF A [Switch] IN THE FORM OF THE STATES, WITH PREMISES ON
   ITS CALLS IN THE PLACE OF THE GROUPS [simples] AND [environments]:
   THE FIRST LAYER. Definitions and statements only; the proofs are in
   SimplifySwitchDownCallsProofs.v. This file does not name
   [correct_down_case]: the statement at the choice of the induction is
   the second layer, SimplifySwitchDownCallsCaseSpec.v, made over this
   one.

   WHAT IT IS OF. The text of [simplify_switch] (Simplify_switch_expr.v
   1667 to 1754; simplify/simplify_switch_expr.ml 1040 to 1096) and of
   [simplify_arm] (Simplify_switch_expr.v 1369 to 1427;
   simplify_switch_expr.ml 848 to 887). The landed walk of that text
   ([simplify_switch_down_within_wide], SimplifySwitchCorrectProofs.v,
   after [simplify_switch_down_within], SimplifySwitchWithinSpec.v) is in
   the form of all states and of one reading, and takes the groups
   [simples] and [environments] whole. HERE THE WALK IS IN THE FORM OF
   THE STATES: each call of the text that a field of those groups was
   used at is asked, as a premise, at the states of that call.

   THE CALLS AND THEIR PREMISES ([switch_down_calls], below):
   1. The scrutinee (simplify_switch_expr.ml 1042 to 1043):
      [simple_calls] (SimplifySimplesCallsPortSpec.v) of the call of
      [S.simplify_simple]: [type_simple_calls] and [coercion_calls].
   2. The meet of each arm (1049 to 1053; [T.meet] at 1051): the four
      premises of [arm_meet_at_call] (SimplifyArmMeetAtCallSpec.v):
      [meet_witness_calls] and [meet_bottom_calls]
      (SimplifyMeetClaimsCallsPortSpec.v), [meet_kept_calls]
      (SimplifyArmMeetCallsPortSpec.v) and [meet_terms_calls]
      (SimplifyTermsCallsPortSpec.v).
   3. The arguments of each arm kept, where more than one is kept (856 to
      857): [simples_calls] of the call of [S.simplify_simples].
   4. The use recorded for each arm kept (865 to 866):
      [record_use_calls] (SimplifyRecordUseStatesSpec.v), whose meets and
      unknown types of subkinds are asked by [fold_meets_calls] and
      [fold_meets_claims_calls] (SimplifyFoldMeetsAtCallsSpec.v):
      [meet_keeps_calls], [meet_terms_calls], [subkind_type_witness_calls],
      [meet_witness_calls] and [meet_alias_left_calls] at each call of
      the fold.
   5. Where one arm is kept (1057 to 1065): 3. and 4. at the calls of
      [simplify_apply_cont] (simplify_apply_cont_expr.ml 177 to 186).
   [meet_terms_calls] at 2. and 4. is the sentence, at a call, of the
   field [meet_terms] of [environments], which the README of this folder
   records among the claims that do not hold of the compiler (the
   comment at the field, SimplifyTypingEnvContractsSpec.v, says what is
   known); [type_simple_calls] at 1. and 3. is so of the field
   [type_simple_in_term] of [simples]. What is gained is that each is
   asked of the states of the calls of this text only.

   WHAT [switch_down_states_statement] ASKS LESS than the landed walk:
   - no group [simples] and no group [environments];
   - so [equation_terms] (and every field [equation_*], [meet_names],
     [meet_alias_right]) is not asked at all;
   - [type_simple_in_term] and [meet_terms] only at the calls above.
   WHAT IT ASKS MORE, which the landed groups do not give. The bridge
   below ([switch_groups_give_calls_statement]) takes
   [meet_alias_left_calls] at every call as an extra premise. At every
   anchor its conclusion is the nest together with [normal_mode_claim]
   and [fold_right_text_claim]; it does not conclude the remaining
   assumptions of the walk, among them these:
   - [ti_filter_map_text_claim] and [switch_keeps]
     (SimplifySwitchTextClaimsSpec.v) and [cue_update_keeps]
     (SimplifyRecordUseStatesSpec.v): the walk of the calls that take a
     function, in the place of the walk owed [switch_text_keeps] of the
     landed case;
   - two laws of [held], owed: [switch_bindings_held]
     (SimplifySwitchTextClaimsSpec.v), the bindings that [ti_bindings]
     gives of a map of arms held are held, and [cue_parts_held]
     (SimplifyRecordUseStatesSpec.v), the maps of the arities and of the
     uses of a held accumulator are held. A premise at a call asks its
     input held, and no proved law gives these values held;
   - [fold_left_map2_text_claim] and [list_rev_claim], where the landed
     lemmas took the rule [fold_left_map2_inv] of [library];
   - [readings_follow] at the reading, which [simplify_simples] in the
     form of the states takes: at a reading that is the same at each
     state four of its fields hold by computation, and
     [variable_type_held] does not.
   - AT THE MEETS OF THE FOLD OF 4., [meet_alias_left_calls]: the landed
     walk took that the answer of the meet READS AS the alias type (the
     field [meet_alias_left] of [environments]); the fold of the meets
     in the form of the states takes that it IS the first type given,
     an equality of values of the machine, and a reading does not give
     an equality. (Of the group [meet_kept_claims] whose field this is,
     the other field, [meet_kept_witness_ok], is given by the fields
     [meet_answer_reads] and [meet_kept] of [environments]; neither is
     asked here as a group.)
   WHAT IT STILL TAKES OVER EVERY CALL: NO GROUP OF THE CALLS OF [T.meet],
   OF [T.unknown_with_subkind] OR OF [TE.type_simple_in_term_exn]. What
   is left is of every call of a function by its nature: the claims of
   text ([ti_filter_map_text_claim], [fold_left_map2_text_claim],
   [list_rev_claim], [fold_right_text_claim], [normal_mode_claim]), the
   keeps ([switch_keeps], [cue_update_keeps]), the laws of [held]
   ([switch_bindings_held], [cue_parts_held]), [readings_follow] (a law
   of the readings and the states), the laws of [good], and the landed
   groups of one reading that are not of these calls ([texts], [cmaps],
   [apply_conts], [simplified], [accumulator], [library], [switches])
   with the landed premises on the accumulator, the [Switch] and the
   arms. NEITHER IS SAID TO FOLLOW FROM THE OTHER. The bridge states its
   particular conditional result.

   THE READINGS. As in the landed case and in the row of
   [simplify_expr_correct] of the README: the readings [R], [X] and [S]
   are of no state. The premises on calls are asked at the reading of
   each state [fun _ => R].

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaBindingTime FlambdaTypingEnvRefinementSpec
  FlambdaTypingEnvKindedSpec FlambdaTypeMeaningSpec FlambdaMeetSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_switch_expr.
From SimplifyPort.decl Require Continuation Continuation_uses_env Flambda
  Flambda2_types Flow Name Name_mode Or_bottom Simplified_expr
  Simplify_common Target_system Simplify_simple Continuation_use_kind
  Downwards_env Downwards_acc Are_lifting_conts Switch_arm
  Target_ocaml_int.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  SimplifyExprFormsSpec SimplifyApplyClausesSpec.
From SimplifyPortAgainstModel Require Export SimplifySwitchWithinSpec
  SimplifyStatesSpec SimplifyCodesDecl SimplifyReachedSpec
  SimplifyTextCallsSpec SimplifySimplesCallsPortSpec
  SimplifyTermsCallsPortSpec SimplifyArmMeetCallsPortSpec
  SimplifyMeetClaimsCallsPortSpec SimplifyEnvironmentsPortSpec
  SimplifyFoldLeftMap2TextSpec SimplifyFoldMeetsStatesSpec
  SimplifyAliasSubkindCallsPortSpec SimplifyFoldMeetsAtCallsSpec
  SimplifyRecordUseStatesSpec SimplifySwitchTextClaimsSpec.
Import ListNotations.

Module DA := SimplifyPort.decl.Downwards_acc.
Module DE := SimplifyPort.decl.Downwards_env.
Module AC := SimplifyPort.decl.Flambda.Apply_cont.
Module SA := SimplifyPort.decl.Switch_arm.
Module TI := SimplifyPort.decl.Target_ocaml_int.
Module SS := SimplifyPort.decl.Simplify_simple.

(* ======================================================================== *)
(* 2. The premises at the calls                                             *)
(* ======================================================================== *)

(* THE MEETS OF THE ARMS, from the state [s0], in the order of the
   bindings: for each arm, where [T.this_naked_immediate] of its number
   returns, the four premises of [arm_meet_at_call] at the environment at
   the use, the type of the scrutinee and the shape answered, and from
   the state after the meet, the arms after. *)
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

(* THE CALLS OF [simplify_arm] AT ONE ARM KEPT, from the state [s0], in
   the order of the text, then [K] at the end of the call: where the
   action, [DA.denv], [DE.with_typing_env] at the environment of the arm,
   the arguments and [DA.with_denv] return, the calls of
   [S.simplify_simples] of the arguments are as [simples_calls] asks for
   every environment of the model that the environment of the arm reads
   as; and where [S.simplify_simples], [Switch_arm.is_cold] (and
   [DE.mark_as_cold] if it answers [true]) and the continuation of the
   action return, the record of the use is as [record_use_calls] asks.
   And where [simplify_arm] returns, [K] of what it answers, from the
   state after. *)
Definition arm_calls (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (i : TI.t) (sarm : SA.t) (env : T.Typing_env.t)
    (arms_acc : TI.Map.t SimplifyPort.decl.Simplified_expr.arms_tuple)
    (dacc : DA.t)
    (K : TI.Map.t SimplifyPort.decl.Simplified_expr.arms_tuple -> DA.t ->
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
       (SimplifyPort.Simplify_switch_expr.simplify_arm i (sarm, env)
          (arms_acc, dacc))
       (fun _ p s' => K (fst p) (snd p) s').

(* THE CALLS OF THE FOLD OF [simplify_arm] over the arms kept, from the
   state [s0], each arm from the state after the arm before. *)
Fixpoint arms_calls (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (l : list (TI.t * (SA.t * T.Typing_env.t)))
    (arms_acc : TI.Map.t SimplifyPort.decl.Simplified_expr.arms_tuple)
    (dacc : DA.t) (s0 : ocaml_state) {struct l} : Prop :=
  match l with
  | [] => True
  | (i, (sarm, env)) :: l =>
    arm_calls St Rs X i sarm env arms_acc dacc
      (fun arms_acc' dacc' s' => arms_calls St Rs X l arms_acc' dacc' s') s0
  end.

(* THE CALLS OF THE BRANCH OF ONE ARM, from the state [s0], in the order
   of the text (Simplify_switch_expr.v 1693 to 1704, then
   [simplify_apply_cont], Simplify_apply_cont_expr.v 243 to 260): where
   [DA.denv], [DE.with_typing_env] at the environment of the arm,
   [DA.with_denv], the action and its arguments return, the calls of
   [S.simplify_simples] are as [simples_calls] asks for every environment
   of the model that the environment of the arm reads as; and where
   [S.simplify_simples], [DA.denv] and the continuation of the action
   return, the record of the use is as [record_use_calls] asks. *)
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

(* THE CALLS OF THIS [Switch], from the state [s0] of the call of
   [simplify_switch], for the model's environment [tenv] that the
   accumulator reads as: 1. at the scrutinee; where [S.simplify_simple],
   [DA.typing_env] and the arms of the [Switch] return, 2. at the meets
   of the arms; and where [TI.Map.filter_map] returns, 5. if one arm is
   kept, and 3. and 4. at each arm kept otherwise. A PREMISE ON THE CALLS
   OF A STATEMENT. *)
Definition switch_down_calls (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (S : switch_readings) (dacc : DA.t)
    (sw : SimplifyPort.decl.Flambda.Switch.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 sw (SimplifyPort.decl.Flambda.Switch.scrutinee sw)
    (fun _ scr s1 =>
       simple_calls St Rs dacc scr SimplifyPort.decl.Name_mode.normal tenv s1
       /\ later_ok St s1 (dacc, scr, SimplifyPort.decl.Name_mode.normal)
            (SS.simplify_simple dacc scr SimplifyPort.decl.Name_mode.normal)
            (fun _ p s2 =>
               later_ok St s2 dacc (DA.typing_env dacc)
                 (fun _ te s3 =>
                    later_ok St s3 sw
                      (SimplifyPort.decl.Flambda.Switch.arms sw)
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
(* 3. The walk in the form of the states                                    *)
(* ======================================================================== *)

(* THE WAY DOWN OF A [Switch], IN THE FORM OF THE STATES. The premises of
   [simplify_switch_down_within_wide] (SimplifySwitchCorrectProofs.v)
   that are not of the groups [simples] and [environments], with the
   old uses read wide ([uses_read_wide], SimplifyApplyClausesSpec.v); the
   claims named in the head; and, at the state [s0] of the call, with
   [ok] of the record, holding the accumulator and the [Switch], the
   calls of this [Switch] as [switch_down_calls] asks. Where the rest
   [down_to_up], from every state with [ok] after [s0] that holds what it
   is given, ends in [Q s0] where the landed walk gives it what it says,
   the text ends in [Q s0]. *)
Definition switch_down_states_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop),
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
                SimplifyPort.decl.Simplified_expr.t * DA.t -> ocaml_state ->
                Prop)
      (dacc : DA.t) (sw : SimplifyPort.decl.Flambda.Switch.t)
      (s_m : FlambdaModel.simple)
      (arms_m : list (Z * FlambdaModel.apply_cont))
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (old : SimplifyPort.decl.Continuation.t ->
             list (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple))
      (metadata_of :
         SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
      (down_to_up :
         SimplifyPort.decl.Simplify_common.down_to_up
           SimplifyPort.decl.Simplified_expr.t)
      (kept : DA.t -> DA.t -> Prop),
      (forall d : DA.t, kept d d) ->
      (forall d1 d2 d3 : DA.t, kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
      (forall (d : DA.t) (cont : SimplifyPort.decl.Continuation.t)
         (kind : SimplifyPort.decl.Continuation_use_kind.t)
         (denv : SimplifyPort.decl.Downwards_env.t)
         (tys : list SimplifyPort.decl.Flambda2_types.t),
         if_returns
           (SimplifyPort.decl.Downwards_acc.record_continuation_use d cont
              kind denv tys)
           (fun r => kept d (fst r))) ->
      (forall (d : DA.t)
         (f : SimplifyPort.decl.Flow.Acc.t -> M SimplifyPort.decl.Flow.Acc.t),
         if_returns (SimplifyPort.decl.Downwards_acc.map_flow_acc d f)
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
        (FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate)
      ->
      (forall (d : Z) (ac_m : FlambdaModel.apply_cont),
         In (d, ac_m) arms_m ->
         Forall
           (fun arg_m =>
              FlambdaTypingEnv.Typing_env.mem_simple
                (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
              = true)
           (FlambdaModel.ac_args ac_m)) ->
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
           (se : SimplifyPort.decl.Simplified_expr.t) (n : nat),
           ok (record_states starts) s1 ->
           stays (record_states starts) s0 s1 ->
           held (record_states starts) s1 (dacc', se) ->
           (forall k : SimplifyPort.decl.Continuation.t,
              exists new,
                SimplifyApplyClausesSpec.uses_read_wide R X dacc' k
                  (new ++ old k)
                /\ FlambdaModelExitsSpec.exits_shown_all good tenv
                     (FlambdaModel.Switch s_m arms_m) (cont_of X k)
                     (metadata_of k) new
                /\ SimplifyExprFormsSpec.uses_know tenv new) ->
           kept dacc dacc' ->
           switch_described R X S good tenv s_m arms_m se ->
           wp (down_to_up dacc' se) (Q s0) any_exn n s1) ->
        forall n : nat,
          wp (SimplifyPort.Simplify_switch_expr.simplify_switch dacc sw
                down_to_up)
            (Q s0) any_exn n s0.

(* ======================================================================== *)
(* 4. The bridge: what the landed premises give                             *)
(* ======================================================================== *)

(* WHAT THE LANDED PREMISES GIVE: at a reading that is the same at each
   state, the groups of the landed walk, with [simples] and
   [environments], and its premises on the accumulator, the [Switch] and
   the arms, WITH ONE PREMISE MORE, [meet_alias_left_calls] at every call,
   give the calls of this [Switch] as [switch_down_calls] asks, at every
   anchor, and the two claims of [simples] that name no reading. EVERY
   SENTENCE OF THE NEST BUT [meet_alias_left_calls] IS GIVEN BY THE
   LANDED GROUPS: [type_simple_calls] and [coercion_calls] by [simples]
   (simples_give_type_simple_calls_statement,
   simples_give_coercion_calls_statement, SimplifySimplesCallsPortSpec.v);
   the four premises of each arm's meet by [environments]
   (environments_give_arm_meet_calls_statement and
   environments_give_meet_claims_statement,
   SimplifyArmMeetCallsPortSpec.v, with meet_claims_give_calls_statement,
   SimplifyMeetClaimsCallsPortSpec.v); [fold_meets_calls] by
   environments_give_fold_meets_calls_statement
   (SimplifyFoldMeetsStatesSpec.v); [subkind_type_witness_calls] and
   [meet_witness_calls] of [fold_meets_claims_calls] by
   [environments_give_subkind_claims_statement]
   (SimplifyRecordUseStatesSpec.v) and
   [environments_give_meet_claims_statement], with
   subkind_claims_give_calls_statement
   (SimplifyAliasSubkindCallsPortSpec.v) and
   meet_claims_give_calls_statement. [meet_alias_left_calls] is taken as
   an additional premise here (SimplifyRecordUseStatesSpec.v, the comment
   at [environments_give_subkind_claims_statement]). The bridge does not
   give [ti_filter_map_text_claim], [switch_keeps], [cue_update_keeps],
   [switch_bindings_held], [cue_parts_held], [fold_left_map2_text_claim],
   [list_rev_claim] or [variable_type_held]. *)
Definition switch_groups_give_calls_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop),
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    simples R -> library -> switches R X S ->
    environments R name_of (subkind_of X) ->
    good_meet_valued good -> good_kept_by_meets good ->
    forall (St : states) (dacc : DA.t)
      (sw : SimplifyPort.decl.Flambda.Switch.t) (s_m : FlambdaModel.simple)
      (arms_m : list (Z * FlambdaModel.apply_cont))
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (metadata_of :
         SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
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
        (FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate)
      ->
      (forall (d : Z) (ac_m : FlambdaModel.apply_cont),
         In (d, ac_m) arms_m ->
         Forall
           (fun arg_m =>
              FlambdaTypingEnv.Typing_env.mem_simple
                (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
              = true)
           (FlambdaModel.ac_args ac_m)) ->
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
