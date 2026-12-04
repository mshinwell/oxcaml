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


(* THE PROOFS OF THE STATEMENTS OF SimplifySwitchDownCallsSpec.v: THE WAY
   DOWN OF A [Switch] IN THE FORM OF THE STATES, AND WHAT THE LANDED
   PREMISES GIVE.

   WHAT IS PROVED.
   - [switch_down_states_of_apply_cont]: the statement
     [apply_cont_down_states_statement] (SimplifyApplyContDownCallsSpec.v,
     the walk of [simplify_apply_cont] on the way down) gives
     [switch_down_states_statement]. The branch of one arm kept is that
     walk.
   - [switch_down_states]: [switch_down_states_statement], from it and
     the proof of that walk, [apply_cont_down_states]
     (SimplifyApplyContDownCallsProofs.v).
   - [switch_groups_give_calls]: [switch_groups_give_calls_statement].

   HOW.
   - The walk of the text of [simplify_switch], call by call (sections
     3 to 6): each declared call keeps by the list of record (section
     1); the calls that take a function keep by [switch_keeps] and
     [cue_update_keeps]. What a call answers is the landed field of a
     group of one reading, at the state of the call, or, at the calls
     that the groups [simples] and [environments] were used at, the
     theorem of the form of the states at that call:
     [simplify_simple_declared_states] and
     [simplify_simples_read_states] (SimplifySimplesReadStatesProofs.v),
     [arm_meet_at_call] (SimplifyArmMeetAtCallProofs.v),
     [record_use_states] (SimplifyRecordUseStatesProofs.v), each with
     its premise on calls from [switch_down_calls]. [TI.Map.filter_map]
     is walked by its claim of text ([filter_map_by_text],
     [filter_walk_states]); the fold of the arms by [ti_fold]
     ([fold_arms_states], each arm by [simplify_arm_step_states]). The
     landed invariant of the fold ([switch_inv_wide]) and the landed
     reasoning at the end of the walk are those of
     [simplify_switch_down_within_wide] (SimplifySwitchCorrectProofs.v)
     and of [simplify_arm_step_wide], copied.
   - The bridge (section 7): the call premises supplied by fields of the
     landed groups at the one reading ([lo_if]) are as the head of
     SimplifySwitchDownCallsSpec.v lists; [meet_alias_left_calls] at
     every call is an additional premise. What each kept arm's
     accumulator keeps of the given one is [arm_shape].

   WHAT IS ASSUMED: the premises of the statements. What Print
   Assumptions prints for them are names that the port declares.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Sorting Lia.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaBindingTime.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_switch_expr SimplifyPort.Simplify_expr.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env.
From SimplifyPort.decl Require Branch_annotations Are_lifting_conts
  Continuation_use_kind
  Flambda_arity Flow Continuation Flambda Flambda2_types Simplified_expr
  Simplify_common Simplify_simple Downwards_acc Downwards_env Switch_arm
  Target_ocaml_int Simple Debuginfo Common_subexpression_elimination
  Name_occurrences Apply_cont_rewrite_id Symbol Name_mode
  Removed_operations.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyReadingsSpec
  SimplifyExprReadingsSpec SimplifyExprContractsSpec SimplifyApplyContSpec
  SimplifyApplyContProofs SimplifySwitchReadingsSpec
  SimplifySwitchContractsSpec.
Import ListNotations.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaMeetSpec
  FlambdaSimplifySwitchProofs FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelSwitchArmSpec FlambdaModelSwitchArmProofs
  SimplifyTypingEnvContractsSpec SimplifySwitchSpec.
From SimplifyPortAgainstModel Require Import SimplifyApplyContProofs
  FlambdaModelExitsProofs.
From SimplifyPortAgainstModel Require Import SimplifySimpleProofs
  SimplifySwitchProofs SimplifyApplyContWithinProofs SimplifySwitchWithinSpec
  SimplifySwitchWithinProofs.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyReachedSpec
  SimplifyReachedProofs SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyDeclCallsSpec SimplifyTextCallsSpec SimplifyListTactics
  SimplifyStatesProofs SimplifyExprCorrectProofs
  SimplifyApplyContCorrectProofs SimplifySwitchCorrectSpec
  SimplifySwitchCorrectProofs.
From SimplifyPortAgainstModel Require SimplifyApplyClausesSpec.
From SimplifyPortAgainstModel Require Import SimplifySimplesReadStatesSpec
  SimplifySimplesReadStatesProofs SimplifyFoldMeetsStatesProofs
  SimplifyArmMeetAtCallSpec SimplifyArmMeetAtCallProofs
  SimplifyRecordUseStatesSpec SimplifyRecordUseStatesProofs
  SimplifySwitchTextClaimsSpec SimplifySwitchDownCallsSpec
  SimplifyApplyContDownCallsSpec SimplifySimplesCallsPortProofs
  SimplifyMeetClaimsCallsPortProofs SimplifyArmMeetCallsPortProofs.
Import ListNotations.

Local Abbreviation URW := SimplifyApplyClausesSpec.uses_read_wide.

(* ======================================================================== *)
(* 1. The calls of the list that the text makes                             *)
(* ======================================================================== *)

Section Keeps.
Variable starts : run_start -> Prop.
Local Abbreviation St := (record_states starts).

Lemma k_scrutinee (sw : SimplifyPort.decl.Flambda.Switch.t) :
  call_keeps St sw (SimplifyPort.decl.Flambda.Switch.scrutinee sw).
Proof.
  keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Flambda.Switch.scrutinee p))
    sw using (in_list calls_Flambda).
Qed.

Lemma k_arms (sw : SimplifyPort.decl.Flambda.Switch.t) :
  call_keeps St sw (SimplifyPort.decl.Flambda.Switch.arms sw).
Proof.
  keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Flambda.Switch.arms p))
    sw using (in_list calls_Flambda).
Qed.

Lemma k_condition_dbg (sw : SimplifyPort.decl.Flambda.Switch.t) :
  call_keeps St sw (SimplifyPort.decl.Flambda.Switch.condition_dbg sw).
Proof.
  keeps_by
    (mk_call _ _ (fun p => SimplifyPort.decl.Flambda.Switch.condition_dbg p))
    sw using (in_list calls_Flambda).
Qed.

Lemma k_da_typing_env (d : DA.t) : call_keeps St d (DA.typing_env d).
Proof.
  keeps_by (mk_call _ _ (fun p => DA.typing_env p)) d
    using (in_list calls_Downwards_acc).
Qed.

Lemma k_da_denv (d : DA.t) : call_keeps St d (DA.denv d).
Proof.
  keeps_by (mk_call _ _ (fun p => DA.denv p)) d
    using (in_list calls_Downwards_acc).
Qed.

Lemma k_da_shareable_constants (d : DA.t) :
  call_keeps St d (DA.shareable_constants d).
Proof.
  keeps_by (mk_call _ _ (fun p => DA.shareable_constants p)) d
    using (in_list calls_Downwards_acc).
Qed.

Lemma k_da_with_denv (d : DA.t) (denv : DE.t) :
  call_keeps St (d, denv) (DA.with_denv d denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DA.with_denv (F p) (S p))) (d, denv)
    using (in_list calls_Downwards_acc).
Qed.

Lemma k_da_record_use (d : DA.t) (k : SimplifyPort.decl.Continuation.t)
    (kind : SimplifyPort.decl.Continuation_use_kind.t) (denv : DE.t)
    (tys : list T.t) :
  call_keeps St (d, k, kind, denv, tys)
    (DA.record_continuation_use d k kind denv tys).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          DA.record_continuation_use (F (F (F (F p)))) (S (F (F (F p))))
            (S (F (F p))) (S (F p)) (S p)))
    (d, k, kind, denv, tys) using (in_list calls_Downwards_acc).
Qed.

Lemma k_de_with_typing_env (denv : DE.t) (te : T.Typing_env.t) :
  call_keeps St (denv, te) (DE.with_typing_env denv te).
Proof.
  keeps_by (mk_call _ _ (fun p => DE.with_typing_env (F p) (S p)))
    (denv, te) using (in_list calls_Downwards_env).
Qed.

Lemma k_de_add_inlined_debuginfo (denv : DE.t)
    (dbg : SimplifyPort.decl.Debuginfo.t) :
  call_keeps St (denv, dbg) (DE.add_inlined_debuginfo denv dbg).
Proof.
  keeps_by (mk_call _ _ (fun p => DE.add_inlined_debuginfo (F p) (S p)))
    (denv, dbg) using (in_list calls_Downwards_env).
Qed.

Lemma k_de_cse (denv : DE.t) : call_keeps St denv (DE.cse denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DE.cse p)) denv
    using (in_list calls_Downwards_env).
Qed.

Lemma k_de_mark_as_cold (denv : DE.t) :
  call_keeps St denv (DE.mark_as_cold denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DE.mark_as_cold p)) denv
    using (in_list calls_Downwards_env).
Qed.

Lemma k_this_naked_immediate (i : TI.t) :
  call_keeps St i (T.this_naked_immediate i).
Proof.
  keeps_by (mk_call _ _ (fun p => T.this_naked_immediate p)) i
    using (in_list calls_Flambda2_types).
Qed.

Lemma k_meet (te : T.Typing_env.t) (ty1 ty2 : T.t) :
  call_keeps St (te, ty1, ty2) (T.meet te ty1 ty2).
Proof.
  keeps_by (mk_call _ _ (fun p => T.meet (F (F p)) (S (F p)) (S p)))
    (te, ty1, ty2) using (in_list calls_Flambda2_types).
Qed.

Lemma k_get_singleton (m : TI.Map.t (SA.t * T.Typing_env.t)) :
  call_keeps St m (TI.Map.get_singleton m).
Proof.
  keeps_by
    (mk_call _ _
       (fun p => @TI.Map.get_singleton (SA.t * T.Typing_env.t) p))
    m using (in_list calls_Target_ocaml_int).
Qed.

Lemma k_cardinal
    (m : TI.Map.t SimplifyPort.decl.Simplified_expr.arms_tuple) :
  call_keeps St m (TI.Map.cardinal m).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          @TI.Map.cardinal SimplifyPort.decl.Simplified_expr.arms_tuple p))
    m using (in_list calls_Target_ocaml_int).
Qed.

Lemma k_ti_add (i : TI.t) (a : SimplifyPort.decl.Simplified_expr.arms_tuple)
    (m : TI.Map.t SimplifyPort.decl.Simplified_expr.arms_tuple) :
  call_keeps St (i, a, m) (TI.Map.add i a m).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          @TI.Map.add SimplifyPort.decl.Simplified_expr.arms_tuple (F (F p))
            (S (F p)) (S p)))
    (i, a, m) using (in_list calls_Target_ocaml_int).
Qed.

Lemma held_ti_empty (s : ocaml_state) :
  ok St s ->
  held St s (@TI.Map.empty SimplifyPort.decl.Simplified_expr.arms_tuple).
Proof.
  intro Hok.
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts)
       (dcode_of (TI.Map.t SimplifyPort.decl.Simplified_expr.arms_tuple))
       (@TI.Map.empty SimplifyPort.decl.Simplified_expr.arms_tuple) s
       ltac:(in_values values_Target_ocaml_int) Hok).
Qed.

Lemma k_free_names (smp : SimplifyPort.decl.Simple.t) :
  call_keeps St smp (SimplifyPort.decl.Simple.free_names smp).
Proof.
  keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Simple.free_names p)) smp
    using (in_list calls_Simple).
Qed.

Lemma k_sa_action (a : SA.t) : call_keeps St a (SA.action a).
Proof.
  keeps_by (mk_call _ _ (fun p => SA.action p)) a
    using (in_list calls_Switch_arm).
Qed.

Lemma k_sa_annotations (a : SA.t) : call_keeps St a (SA.annotations a).
Proof.
  keeps_by (mk_call _ _ (fun p => SA.annotations p)) a
    using (in_list calls_Switch_arm).
Qed.

Lemma k_sa_is_cold (a : SA.t) : call_keeps St a (SA.is_cold a).
Proof.
  keeps_by (mk_call _ _ (fun p => SA.is_cold p)) a
    using (in_list calls_Switch_arm).
Qed.

Lemma k_ac_args (ac : AC.t) : call_keeps St ac (AC.args ac).
Proof.
  keeps_by (mk_call _ _ (fun p => AC.args p)) ac using (in_list calls_Flambda).
Qed.

Lemma k_ac_continuation (ac : AC.t) : call_keeps St ac (AC.continuation ac).
Proof.
  keeps_by (mk_call _ _ (fun p => AC.continuation p)) ac
    using (in_list calls_Flambda).
Qed.

Lemma k_ac_debuginfo (ac : AC.t) : call_keeps St ac (AC.debuginfo ac).
Proof.
  keeps_by (mk_call _ _ (fun p => AC.debuginfo p)) ac
    using (in_list calls_Flambda).
Qed.

Lemma k_ac_with_debuginfo (ac : AC.t) (dbg : SimplifyPort.decl.Debuginfo.t) :
  call_keeps St (ac, dbg) (AC.with_debuginfo ac dbg).
Proof.
  keeps_by (mk_call _ _ (fun p => AC.with_debuginfo (F p) (S p))) (ac, dbg)
    using (in_list calls_Flambda).
Qed.

Lemma k_ac_update_args (ac : AC.t) (args : list SimplifyPort.decl.Simple.t) :
  call_keeps St (ac, args) (AC.update_args ac args).
Proof.
  keeps_by (mk_call _ _ (fun p => AC.update_args (F p) (S p))) (ac, args)
    using (in_list calls_Flambda).
Qed.

Lemma k_use_kind (ctx : SimplifyPort.decl.Simplify_common.apply_cont_context)
    (ac : AC.t) :
  call_keeps St (ctx, ac)
    (SimplifyPort.decl.Simplify_common.apply_cont_use_kind ctx ac).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          SimplifyPort.decl.Simplify_common.apply_cont_use_kind (F p) (S p)))
    (ctx, ac) using (in_list calls_Simplify_common).
Qed.

Lemma held_switch_branch (s : ocaml_state) :
  ok St s ->
  held St s SimplifyPort.decl.Simplify_common.Switch_branch.
Proof.
  intro Hok.
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts)
       (dcode_of SimplifyPort.decl.Simplify_common.apply_cont_context)
       SimplifyPort.decl.Simplify_common.Switch_branch s
       ltac:(in_values values_Simplify_common) Hok).
Qed.

Lemma held_simple_tys (r : SS.simplify_simples_result) (s : ocaml_state) :
  ok St s -> held St s r -> held St s (SS.simple_tys r).
Proof.
  intros Hok Hr.
  exact
    (held_of_ret_call list_of_record (simplify_start starts)
       (simplify_seed starts) (dcode_of SS.simplify_simples_result)
       (dcode_of (list T.t)) (fun r => SS.simple_tys r) r s
       ltac:(in_values values_Simplify_simple) Hok Hr).
Qed.

Lemma held_simples (r : SS.simplify_simples_result) (s : ocaml_state) :
  ok St s -> held St s r -> held St s (SS.simples r).
Proof.
  intros Hok Hr.
  exact
    (held_of_ret_call list_of_record (simplify_start starts)
       (simplify_seed starts) (dcode_of SS.simplify_simples_result)
       (dcode_of (list SimplifyPort.decl.Simple.t)) (fun r => SS.simples r) r
       s ltac:(in_values values_Simplify_simple) Hok Hr).
Qed.

Lemma held_arms_tuple (ac : AC.t)
    (ann : SimplifyPort.decl.Branch_annotations.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (ar : SimplifyPort.decl.Flambda_arity.t_Unarized) (te : T.Typing_env.t)
    (s : ocaml_state) :
  ok St s -> held St s (ac, ann, id, ar, te) ->
  held St s (SimplifyPort.decl.Simplified_expr.Arms_tuple ac ann id ar te).
Proof.
  intros Hok Hx.
  exact
    (held_of_ret_call list_of_record (simplify_start starts)
       (simplify_seed starts)
       (dcode_of (AC.t * SimplifyPort.decl.Branch_annotations.t
                  * SimplifyPort.decl.Apply_cont_rewrite_id.t
                  * SimplifyPort.decl.Flambda_arity.t_Unarized
                  * T.Typing_env.t))
       (dcode_of SimplifyPort.decl.Simplified_expr.arms_tuple)
       (fun p =>
          SimplifyPort.decl.Simplified_expr.Arms_tuple (F (F (F (F p))))
            (S (F (F (F p)))) (S (F (F p))) (S (F p)) (S p))
       (ac, ann, id, ar, te) s
       ltac:(in_values values_Simplified_expr) Hok Hx).
Qed.

Lemma k_simplified_switch
    (arms : TI.Map.t SimplifyPort.decl.Simplified_expr.arms_tuple)
    (dbg : SimplifyPort.decl.Debuginfo.t)
    (scr : SimplifyPort.decl.Simple.t) (sty : T.flambda_type)
    (sh : SimplifyPort.decl.Flambda.Import_.Static_const.Map.t
            SimplifyPort.decl.Symbol.t)
    (te : T.Typing_env.t)
    (cse : SimplifyPort.decl.Common_subexpression_elimination.t) :
  call_keeps St (arms, dbg, scr, sty, sh, te, cse)
    (SimplifyPort.decl.Simplified_expr.simplified_switch arms dbg scr sty sh
       te cse).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          SimplifyPort.decl.Simplified_expr.simplified_switch
            (F (F (F (F (F (F p)))))) (S (F (F (F (F (F p))))))
            (S (F (F (F (F p))))) (S (F (F (F p)))) (S (F (F p))) (S (F p))
            (S p)))
    (arms, dbg, scr, sty, sh, te, cse) using (in_list calls_Simplified_expr).
Qed.

Lemma held_name_mode_normal (s : ocaml_state) :
  ok St s -> held St s SimplifyPort.decl.Name_mode.normal.
Proof.
  intro Hok.
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts) (dcode_of SimplifyPort.decl.Name_mode.t)
       SimplifyPort.decl.Name_mode.normal s
       ltac:(in_values values_Name_mode) Hok).
Qed.

Lemma k_notify_removed (r : SimplifyPort.decl.Removed_operations.t)
    (se : SimplifyPort.decl.Simplified_expr.t) :
  call_keeps St (r, se) (SimplifyPort.decl.Simplified_expr.notify_removed r se).
Proof.
  keeps_by
    (mk_call _ _
       (fun p => SimplifyPort.decl.Simplified_expr.notify_removed (F p) (S p)))
    (r, se) using (in_list calls_Simplified_expr).
Qed.

Lemma held_branch (s : ocaml_state) :
  ok St s -> held St s SimplifyPort.decl.Removed_operations.branch.
Proof.
  intro Hok.
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts)
       (dcode_of SimplifyPort.decl.Removed_operations.t)
       SimplifyPort.decl.Removed_operations.branch s
       ltac:(in_values values_Removed_operations) Hok).
Qed.

End Keeps.

(* ======================================================================== *)
(* 2. Small laws                                                            *)
(* ======================================================================== *)

(* A value that a call of the list answers by [ret] at once is held at
   the state of the call. *)
Lemma held_by_ret (St : states) {Xt A : Type} {CX : dcoded Xt}
    {CA : dcoded A} (x : Xt) (v : A) (s : ocaml_state) :
  call_keeps St x (ret v) -> ok St s -> held St s x -> held St s v.
Proof.
  intros K Hok Hx. specialize (K 0 s Hok Hx). unfold wp, ends in K.
  rewrite run_ret in K. exact (proj1 (proj2 K)).
Qed.

(* ONE STEP at a call whose text is a name for a computation that binds:
   as the tactic [walk], without taking the binds of the text apart. *)
Tactic Notation "walk_here" constr(L) open_constr(K) "with" open_constr(C)
    "as" ident(a) ident(s') ident(H) :=
  eapply (wp_step _ _ _ _ _ _ _ _ K);
  [ walk_side L | walk_side L | eapply C; walk_side L | ];
  intros a s' H ? ? ? ?; cbv beta in H.

Tactic Notation "walk_here" constr(L) open_constr(K) "as" ident(a)
    ident(s') :=
  eapply (wp_step _ _ _ _ _ _ _ _ K);
  [ walk_side L | walk_side L | apply wp_true | ];
  intros a s' _ ? ? ? ?.

(* ======================================================================== *)
(* 3. One arm of the fold                                                   *)
(* ======================================================================== *)

Lemma simplify_arm_step_states (starts : run_start -> Prop) (R : readings)
    (X : expr_readings) (S : switch_readings) (good : good_type)
    (tenv : Typing_env.t) (s_m : simple) (arms_m : list (Z * apply_cont))
    (old : SimplifyPort.decl.Continuation.t ->
           list (Typing_env.t * list simple))
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (dacc0 : DA.t)
    (l : list (SimplifyPort.decl.Target_ocaml_int.t
               * SimplifyPort.decl.Switch_arm.t))
    (l' : list (SimplifyPort.decl.Target_ocaml_int.t
                * (SimplifyPort.decl.Switch_arm.t * T.Typing_env.t))) :
  texts X -> cmaps X -> apply_conts X -> accumulator R ->
  library -> switches R X S ->
  normal_mode_claim -> fold_right_text_claim ->
  fold_left_map2_text_claim -> list_rev_claim ->
  readings_follow (record_states starts) (fun _ => R) ->
  good_meet_valued good -> good_kept_by_meets good ->
  switch_keeps (record_states starts) ->
  cue_update_keeps (record_states starts) ->
  cue_parts_held (record_states starts) X ->
  arms_read R X S l arms_m ->
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l ->
  filtered_as (arm_kept_w R X S good tenv s_m dacc0 metadata_of) l l' ->
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l' ->
  (forall (d : Z) (ac_m : apply_cont),
     In (d, ac_m) arms_m ->
     Forall
       (fun arg_m =>
          Typing_env.mem_simple (Some Name_mode.normal) tenv arg_m = true)
       (ac_args ac_m)) ->
  (forall arm,
     In arm l ->
     arity_recorded_as X dacc0 (arm_continuation X S (snd arm))
       (metadata_of (arm_continuation X S (snd arm)))) ->
  forall seen e rest p,
    l' = seen ++ e :: rest ->
    switch_inv_wide R X S good tenv s_m arms_m old metadata_of dacc0 seen p ->
    forall (K : TI.Map.t SimplifyPort.decl.Simplified_expr.arms_tuple ->
                DA.t -> ocaml_state -> Prop)
      (s0 : ocaml_state) (n : nat) (s : ocaml_state),
      ok (record_states starts) s -> stays (record_states starts) s0 s ->
      held (record_states starts) s
        (fst e, fst (snd e), snd (snd e), fst p, snd p) ->
      arm_calls (record_states starts) (fun _ => R) X (fst e) (fst (snd e))
        (snd (snd e)) (fst p) (snd p) K s0 ->
      wp (SimplifyPort.Simplify_switch_expr.simplify_arm (fst e) (snd e) p)
        (fun p' s' =>
           switch_inv_wide R X S good tenv s_m arms_m old metadata_of dacc0
             (seen ++ [e]) p'
           /\ ok (record_states starts) s'
           /\ held (record_states starts) s' p'
           /\ stays (record_states starts) s s'
           /\ grows (record_states starts) s s')
        any_exn n s.
Proof.
  intros T C A AC L W Hnm Hfr Hfl Hrev F Hval Hkept SK Hupd Hparts Harms
    Hsorted Hf Hsorted' Hargs Harity seen e rest p Heq
    (kept & newf & Hdata & Hkd & Hkeys & Har & (cue0 & fa0 & Hdt) & Huses)
    K s0 n s Hok Hs0 Hheld Hcalls.
  pose proof (fm_stays_laws starts) as SL.
  destruct SK as (Kused & Kflow & Karity & Kspec & Kfilter).
  destruct e as [i [arm env]]. destruct p as [arms_c dacc_c].
  cbn [fst snd] in *.
  held_split SL.
  destruct Hcalls as [Hc1 _].
  assert (Hin' : In (i, (arm, env)) l')
    by (rewrite Heq; apply in_or_app; right; left; reflexivity).
  destruct (filtered_from _ l l' Hf i (arm, env) Hin')
    as (a & Hin & Ea & tenv_d & Henv & Hstarts & Hmemd & Hfits_d & Hkept_d
        & Hw & Hak & Hfmk).
  cbn [fst snd] in Ea, Henv, Hw, Hak, Hfmk. subst a.
  destruct (arms_read_in R X S l arms_m Harms i arm Hin)
    as (ac_m & Hin_m & Hac).
  pose proof (Hak tenv_d ac_m Henv Hac) as Hks.
  pose proof (find_arm_of_in R X S l arms_m Hsorted Harms _ _ Hin_m)
    as Hfind.
  destruct (Harity (i, arm) Hin) as (kinds & Hkinds & Hmk & Hms).
  unfold arm_continuation in Hkinds, Hmk, Hms, Hks.
  cbn [snd] in Hkinds, Hmk, Hms.
  assert (Hmem_d :
            Forall
              (fun arg_m =>
                 Typing_env.mem_simple (Some Name_mode.normal) tenv_d arg_m
                 = true)
              (ac_args ac_m)).
  { eapply Forall_impl; [ | exact (Hargs _ _ Hin_m)].
    intros x Hx. rewrite Hmemd. exact Hx. }
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X (arm_action S arm)) as [[cont args0] trap]
    eqn:Hparts_ac.
  destruct Hac as (Hk & Hargs0 & Htrap).
  cbn [fst snd] in Hkinds, Hmk, Hms, Hks, Hfmk.
  assert (Hkinds_c : arity_recorded X dacc_c cont kinds)
    by exact (arity_recorded_same X dacc0 dacc_c cont kinds Har Hkinds).
  unfold SimplifyPort.Simplify_switch_expr.simplify_arm.
  apply wp_bind_ret. cbv beta iota.
  apply wp_bind_ret. cbv beta iota.
  (* the action *)
  walk2 SL (k_sa_action starts arm)
    with (arm_get_action R X S W arm) and Hc1 as ac s1 Hac0 Hc2.
  subst ac.
  walk SL (k_sa_annotations starts arm) as annotations s2.
  (* the environment at the use *)
  walk2 SL (k_da_denv starts dacc_c)
    with (text_ret_wp _ _ _ n s2 (text_da_denv X T dacc_c)) and Hc2
    as d0 s3 Hd0 Hc3.
  destruct Hd0 as [Hd0 ->]. subst d0.
  walk2 SL (k_de_with_typing_env starts _ env)
    with (if_returns_conj _ _ _ (de_with_typing_env_text X T _ env)
            (de_with_typing_env_record X T _ env))
    and Hc3 as denv1 s4 Hdenv Hc4.
  destruct Hdenv as [Hdenv1 Hdt1].
  (* the arguments *)
  walk2 SL (k_ac_args starts (arm_action S arm))
    with (text_ret_wp _ _ _ n s4 (ac_get_args X A (arm_action S arm)))
    and Hc4 as a0 s5 Ha0 Hc5.
  destruct Ha0 as [Ha0 ->]. rewrite Hparts_ac in Ha0. cbn in Ha0. subst a0.
  pose proof (held_switch_branch starts s4 ltac:(assumption)) as Hsb.
  walk SL (k_use_kind starts SimplifyPort.decl.Simplify_common.Switch_branch
             (arm_action S arm)) as use_kind s6.
  (* the accumulator at the use, and the arguments *)
  walk_assoc.
  walk2 SL (k_da_with_denv starts dacc_c denv1)
    with (if_returns_conj _ _ _ (da_with_denv_text R X S W dacc_c denv1)
            (da_with_denv_record R X S W dacc_c denv1))
    and Hc5 as dacc_u s7 Hdu0 Hc6.
  destruct Hdu0 as ((Hcu & Hdu) & Hdut).
  assert (Haccu : accumulator_reads R dacc_u tenv_d).
  { apply (accumulator_reads_of_text R X T). rewrite Hdu, Hdenv1.
    exact Henv. }
  pose proof (proj1 Hc6 tenv_d Henv) as Hsc.
  walk2 SL (simplify_simples_keeps starts dacc_u args0)
    with (simplify_simples_read_states starts (fun _ => R) F Hnm Hfr
            (texts_give_simplify_simples_text_claim X T) dacc_u args0 tenv_d
            _)
    and (proj2 Hc6) as res s8 Hres Hc7.
  destruct (Hres _ Hargs0 Hmem_d Hks)
    as (args_m' & Hargs' & Hcan & Htys & Hfk & Hmemc).
  assert (Hhtys : held (record_states starts) s8 (SS.simple_tys res))
    by (apply held_simple_tys; assumption).
  assert (Hhargs : held (record_states starts) s8 (SS.simples res))
    by (apply held_simples; assumption).
  destruct res as [args tys]. cbn [SS.simples SS.simple_tys] in *.
  cbv beta iota.
  (* cold or not *)
  apply wp_bind.
  apply (wp_weaken _
           (fun denv2 s10 =>
              denv_typing_env X denv2 = denv_typing_env X denv1
              /\ later_ok (record_states starts) s10 (arm_action S arm)
                   (AC.continuation (arm_action S arm))
                   (fun _ k s11 =>
                      record_use_calls (record_states starts) (fun _ => R) X
                        dacc_c k denv2 tys s11)
              /\ ok (record_states starts) s10
              /\ held (record_states starts) s10 denv2
              /\ stays (record_states starts) s8 s10
              /\ grows (record_states starts) s8 s10) _ any_exn);
    [ | | intros e s' _; exact I].
  { walk SL (k_sa_is_cold starts arm) with Hc7 as cold s9 Hc8.
    destruct cold.
    - eapply (wp_end _ _ _ _ _ _ _ (k_de_mark_as_cold starts denv1));
        [ walk_side SL | walk_side SL
        | apply wp_and;
          [eapply (de_mark_as_cold_text R X S W denv1)
          | eapply Hc8; walk_side SL] | ].
      intros denv2 s10 [Hd2 Hc9] ? ? ? ?. cbv beta in Hd2, Hc9.
      split; [exact Hd2 | split; [exact Hc9 | ]].
      split; [assumption | split; [assumption | ]].
      split; [stays_chain SL | grows_chain].
    - apply wp_ret.
      split; [reflexivity | split; [exact Hc8 | ]].
      split; [assumption | split; [held_solve SL | ]].
      split; [stays_chain SL | grows_chain]. }
  intros denv2 s10 (Hdenv2 & Hc10 & Hok10 & Hhd2 & Hst10 & Hgr10).
  assert (Hte2 : env_reads R (denv_typing_env X denv2) tenv_d)
    by (rewrite Hdenv2, Hdenv1; exact Henv).
  rewrite Hmk in Hfk.
  (* the record of the use *)
  walk_assoc.
  walk2 SL (k_ac_continuation starts (arm_action S arm))
    with (text_ret_wp _ _ _ n s10 (ac_get_continuation X A (arm_action S arm)))
    and Hc10 as k0 s11 Hk0 Hc11.
  destruct Hk0 as [Hk0 ->]. rewrite Hparts_ac in Hk0. cbn in Hk0. subst k0.
  walk2 SL (k_da_record_use starts dacc_c cont use_kind denv2 tys)
    with (record_use_states starts (fun _ => R) X good T C L
            (readings_follow_type_env _ _ F) Hfl Hrev Hval Hkept Hupd Hparts
            dacc_c cont use_kind denv2 tys tenv_d args_m' kinds)
    and (if_returns_conj _ _ _
           (da_record_arities X T dacc_c cont use_kind denv2 tys)
           (da_record_record X T dacc_c cont use_kind denv2 tys))
    as r1 s12 Hr1 Hr1'.
  destruct (Hr1 Hte2 Hfits_d Htys Hfk Hmemc Hkinds_c)
    as (Helse & cu' & u & tenv_u & Hhere & Huses1 & Hu & Hchain).
  destruct Hr1' as [Har1 (cue1 & Hd1)].
  destruct r1 as [dacc1 id]. cbn [fst snd] in *. cbv beta iota.
  held_split SL.
  (* the arity, the action and its debug information *)
  walk_here SL (Karity tys) as arity s13.
  walk SL (k_ac_update_args starts (arm_action S arm) args)
    with (ac_update_args R X S W (arm_action S arm) args) as ac1 s14 Hac1.
  rewrite Hparts_ac in Hac1. cbn in Hac1.
  walk SL (k_ac_debuginfo starts ac1) as dbg s15.
  walk_assoc.
  walk SL (k_da_denv starts dacc1) as d5 s16.
  walk SL (k_de_add_inlined_debuginfo starts d5 dbg) as dbg2 s17.
  walk SL (k_ac_with_debuginfo starts ac1 dbg2)
    with (ac_with_debuginfo X A ac1 dbg2) as ac2 s18 Hac2.
  (* the flow of the arguments *)
  walk_assoc.
  walk SL (k_ac_continuation starts ac2) as k2 s19.
  assert (HF :
            if_returns (Text.arm_flow_text dacc1 id k2 args)
              (fun d =>
                 cue_of X d = cue_of X dacc1
                 /\ exists fa : SimplifyPort.decl.Flow.Acc.t,
                      da_text X d
                      = SimplifyPort.env.Downwards_acc.update_flow_acc
                          (da_text X dacc1) fa)).
  { unfold Text.arm_flow_text. m_any f.
    exact (if_returns_conj _ _ _ (da_map_flow_acc_cue X T dacc1 f)
             (da_map_flow_acc_record X T dacc1 f)). }
  walk_here SL (Kflow dacc1 id k2 args) with HF as dacc2 s20 Hd2.
  destruct Hd2 as [Hcue2 (fa2 & Hd2)].
  (* the arm added *)
  assert (Hlast :
            forall b,
              In b (ti_bindings S _ arms_c) ->
              (ti_value S (fst b) < ti_value S i)%Z).
  { intros b Hb.
    assert (Hfb : In (fst b) (map fst seen))
      by (rewrite <- Hkeys; apply in_map; exact Hb).
    apply in_map_iff in Hfb as (x & Ex & Hx).
    rewrite Heq in Hsorted'.
    pose proof (sorted_before _ seen (i, (arm, env)) rest Hsorted' x Hx)
      as Hlt.
    cbn [fst] in Hlt. rewrite <- Ex. exact Hlt. }
  assert (Hht : held (record_states starts) s20
                  (SimplifyPort.decl.Simplified_expr.Arms_tuple ac2
                     annotations id arity env))
    by (apply held_arms_tuple; [assumption | held_solve SL]).
  walk SL (k_ti_add starts i
             (SimplifyPort.decl.Simplified_expr.Arms_tuple ac2 annotations id
                arity env) arms_c)
    with (ti_add_last R X S W _ i
            (SimplifyPort.decl.Simplified_expr.Arms_tuple ac2 annotations id
               arity env)
            arms_c Hlast)
    as arms2 s21 Harms2.
  apply wp_ret.
  split;
    [ | split; [assumption | split; [held_solve SL | ]]];
    [ | split; [stays_chain SL | grows_chain]].
    assert (Hcuses2 : cuses X dacc2 = cuses X dacc1)
      by (unfold cuses; rewrite Hcue2; reflexivity).
    assert (Helse2 : forall k', k' <> cont ->
              cmap_find X _ (cuses X dacc2) k'
              = cmap_find X _ (cuses X dacc_c) k')
      by (intros k' Hk'; rewrite Hcuses2; exact (Helse k' Hk')).
    assert (Hhere2 : cmap_find X _ (cuses X dacc2) cont = Some cu')
      by (rewrite Hcuses2; exact Hhere).
    pose (newf' := fun k =>
                     if cont_eq_dec X C k cont
                     then (tenv_u, args_m') :: newf k
                     else newf k).
    exists (kept ++ [(ti_value S i, ac_m, tenv_d)]), newf'.
    cbn [fst snd].
    split.
    { rewrite Harms2. apply Forall2_app; [exact Hdata | ].
      constructor; [ | constructor].
      unfold data_arm_reads. cbn [fst snd].
      split; [reflexivity | split; [exact Henv | ]].
      exists (Apply_cont_expr (ac_continuation ac_m) args_m'
                (ac_trap_action ac_m)).
      split; [ | split; [reflexivity | split; [reflexivity | exact Hcan]]].
      unfold apply_cont_reads. rewrite Hac2, Hac1. cbn.
      split; [exact Hk | split; [exact Hargs' | exact Htrap]]. }
    split.
    { apply Forall2_app; [exact Hkd | ]. constructor; [ | constructor].
      unfold arm_kept_data_w. cbn [fst snd].
      split; [reflexivity | split; [exact Hfind | ]].
      split; [exact Hstarts | exact Hkept_d]. }
    split.
    { rewrite Harms2, !map_app, Hkeys. reflexivity. }
    split.
    { unfold arities. rewrite Hcue2. exact (eq_trans Har1 Har). }
    split.
    { exists cue1, fa2. rewrite Hd2, Hd1, Hdt. reflexivity. }
    intros k.
    destruct (uses_after_wide R X C dacc_c dacc2 cont cu' u (tenv_u, args_m')
                (fun k => newf k ++ old k) Helse2 Hhere2 Huses1 Hu
                (fun k => proj1 (Huses k)) k)
      as (new' & Hnew' & Hne & Heq').
    unfold newf'. destruct (cont_eq_dec X C k cont) as [-> | Hkne].
    - rewrite (Heq' eq_refl) in Hnew'. split; [exact Hnew' | split].
      + intros kb Hkb outers Hknown.
        apply in_app_or in Hkb as [Hkb | [Ekb | []]].
        * apply (exits_shown_included (within_all good outers) _ _ _ _
                   (newf cont)); [intros use Hu0; right; exact Hu0 | ].
          exact (proj1 (proj2 (Huses cont)) kb Hkb outers Hknown).
        * subst kb. cbn [fst snd] in Hknown |- *.
          apply (exits_shown_included (within_all good outers) _ _ _ _
                   [(tenv_u, args_m')]);
            [intros use [<- | []]; left; reflexivity | ].
          rewrite Hk.
          exact (apply_cont_recorded_use_shown (within_all good outers) tenv_d
                   tenv_u ac_m args_m' kinds _ Hcan
                   (met_chain_within_all good tenv_d tenv_u outers _ _ Hknown
                      Hchain)
                   Hmk Hms).
      + unfold SimplifyExprFormsSpec.uses_know.
        constructor; [ | exact (proj2 (proj2 (Huses cont)))].
        cbn [fst]. split.
        * exact (typing_env_kept_trans _ _ _ Hkept_d (proj1 (proj1 Hchain))).
        * intros x0 Hs. rewrite (proj2 (proj1 Hchain) x0), Hmemd. exact Hs.
    - rewrite (Hne Hkne) in Hnew'. split; [exact Hnew' | split].
      + intros kb Hkb outers Hknown.
        apply in_app_or in Hkb as [Hkb | [Ekb | []]].
        * exact (proj1 (proj2 (Huses k)) kb Hkb outers Hknown).
        * subst kb. cbn [fst snd].
          apply (exits_shown_included (within_all good outers) _ _ _ _ []);
            [intros use [] | ].
          apply apply_cont_exits_shown_other. rewrite <- Hk.
          intros E'. apply Hkne. exact (cont_of_injective X C _ _ E').
      + exact (proj2 (proj2 (Huses k))).
Qed.

(* ======================================================================== *)
(* 4. The fold of the arms                                                  *)
(* ======================================================================== *)

Lemma fold_arms_states (starts : run_start -> Prop) (R : readings)
    (X : expr_readings) (S : switch_readings) (good : good_type)
    (tenv : Typing_env.t) (s_m : simple) (arms_m : list (Z * apply_cont))
    (old : SimplifyPort.decl.Continuation.t ->
           list (Typing_env.t * list simple))
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (dacc0 : DA.t) (kp : DA.t -> DA.t -> Prop)
    (l : list (SimplifyPort.decl.Target_ocaml_int.t
               * SimplifyPort.decl.Switch_arm.t))
    (l' : list (SimplifyPort.decl.Target_ocaml_int.t
                * (SimplifyPort.decl.Switch_arm.t * T.Typing_env.t))) :
  texts X -> cmaps X -> apply_conts X -> accumulator R ->
  library -> switches R X S ->
  normal_mode_claim -> fold_right_text_claim ->
  fold_left_map2_text_claim -> list_rev_claim ->
  readings_follow (record_states starts) (fun _ => R) ->
  good_meet_valued good -> good_kept_by_meets good ->
  switch_keeps (record_states starts) ->
  cue_update_keeps (record_states starts) ->
  cue_parts_held (record_states starts) X ->
  (forall d1 d2 d3 : DA.t, kp d1 d2 -> kp d2 d3 -> kp d1 d3) ->
  (forall (d : DA.t) (cont : SimplifyPort.decl.Continuation.t)
     (kind : SimplifyPort.decl.Continuation_use_kind.t)
     (denv : SimplifyPort.decl.Downwards_env.t)
     (tys : list SimplifyPort.decl.Flambda2_types.t),
     if_returns
       (SimplifyPort.decl.Downwards_acc.record_continuation_use d cont kind
          denv tys)
       (fun r => kp d (fst r))) ->
  (forall (d : DA.t)
     (f : SimplifyPort.decl.Flow.Acc.t -> M SimplifyPort.decl.Flow.Acc.t),
     if_returns (SimplifyPort.decl.Downwards_acc.map_flow_acc d f)
       (fun d' => kp d d')) ->
  arms_read R X S l arms_m ->
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l ->
  filtered_as (arm_kept_w R X S good tenv s_m dacc0 metadata_of) l l' ->
  StronglySorted
    (fun b1 b2 => (ti_value S (fst b1) < ti_value S (fst b2))%Z) l' ->
  (forall (d : Z) (ac_m : apply_cont),
     In (d, ac_m) arms_m ->
     Forall
       (fun arg_m =>
          Typing_env.mem_simple (Some Name_mode.normal) tenv arg_m = true)
       (ac_args ac_m)) ->
  (forall arm,
     In arm l ->
     arity_recorded_as X dacc0 (arm_continuation X S (snd arm))
       (metadata_of (arm_continuation X S (snd arm)))) ->
  forall rest seen p (s0 : ocaml_state) (n : nat) (s : ocaml_state),
    l' = seen ++ rest ->
    switch_inv_wide R X S good tenv s_m arms_m old metadata_of dacc0 seen p ->
    kp dacc0 (snd p) ->
    ok (record_states starts) s -> stays (record_states starts) s0 s ->
    held (record_states starts) s p ->
    (forall b, In b rest -> held (record_states starts) s b) ->
    arms_calls (record_states starts) (fun _ => R) X rest (fst p) (snd p) s0 ->
    wp (fold_bindings SimplifyPort.Simplify_switch_expr.simplify_arm rest p)
      (fun p' s' =>
         switch_inv_wide R X S good tenv s_m arms_m old metadata_of dacc0 l'
           p'
         /\ kp dacc0 (snd p')
         /\ ok (record_states starts) s'
         /\ held (record_states starts) s' p'
         /\ stays (record_states starts) s s'
         /\ grows (record_states starts) s s')
      any_exn n s.
Proof.
  intros T C A AC L W Hnm Hfr Hfl Hrev F Hval Hkept SK Hupd Hparts Htrans
    Hrec Hmap Harms Hsorted Hf Hsorted' Hargs Harity.
  pose proof (fm_stays_laws starts) as SL.
  induction rest as [ | e rest IH];
    intros seen p s0 n s Heq Hinv Hkp Hok Hs0 Hh Hrest Hcalls.
  - cbn [fold_bindings]. apply wp_ret. rewrite app_nil_r in Heq. subst l'.
    split; [exact Hinv | split; [exact Hkp | split; [exact Hok | ]]].
    split; [exact Hh | split; [exact (stays_refl _ SL s) | ]].
    exact (grows_refl _ s).
  - destruct e as [i [arm env]]. cbn [fold_bindings arms_calls] in *.
    destruct p as [arms_c dacc_c]. cbn [fst snd] in *.
    assert (Hb : held (record_states starts) s (i, (arm, env)))
      by (apply Hrest; left; reflexivity).
    held_split SL.
    assert (Hx : held (record_states starts) s (i, arm, env, arms_c, dacc_c))
      by held_solve SL.
    apply wp_bind.
    eapply wp_weaken;
      [ apply wp_and;
        [ exact (simplify_arm_step_states starts R X S good tenv s_m arms_m old
                   metadata_of dacc0 l l' T C A AC L W Hnm Hfr Hfl Hrev F Hval
                   Hkept SK Hupd Hparts Harms Hsorted Hf Hsorted' Hargs Harity
                   seen (i, (arm, env)) rest (arms_c, dacc_c) Heq Hinv _ s0 n s
                   Hok Hs0 Hx Hcalls)
        | apply wp_and;
          [ exact (simplify_arm_kept kp dacc0 Htrans Hrec Hmap i (arm, env)
                     (arms_c, dacc_c) Hkp n s)
          | exact (proj2 Hcalls n s Hok Hs0 Hx) ] ]
      | | intros e s' _; exact I ].
    intros [arms' dacc'] s'
      ((Hinv' & Hok' & Hh' & Hst' & Hgr') & Hkp' & Hcalls').
    cbn [fst snd] in *.
    eapply wp_weaken;
      [ apply (IH (seen ++ [(i, (arm, env))]) (arms', dacc') s' n s');
        [ rewrite Heq, <- app_assoc; reflexivity
        | exact Hinv' | exact Hkp' | exact Hok' | exact (stays_refl _ SL s')
        | exact Hh'
        | intros b Hinb;
          exact (held_later _ s s' b (Hrest b (or_intror Hinb)) Hgr')
        | exact Hcalls' ]
      | | intros e s'' _; exact I ].
    intros p'' s'' (Hq1 & Hq2 & Hq3 & Hq4 & Hq5 & Hq6).
    split; [exact Hq1 | split; [exact Hq2 | split; [exact Hq3 | ]]].
    split; [exact Hq4 | split; [exact (stays_trans _ SL s s' s'' Hst' Hq5) | ]].
    exact (grows_trans _ s s' s'' Hgr' Hq6).
Qed.

(* ======================================================================== *)
(* 5. The meets of the arms                                                 *)
(* ======================================================================== *)

(* What the function of [filter_map] answers of an arm, with what the
   landed premises on the arms give. *)
Definition arm_kept_env (R : readings) (X : expr_readings)
    (S : switch_readings) (good : good_type) (tenv : Typing_env.t)
    (s_m : simple) (dacc : DA.t)
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (kp : DA.t -> DA.t -> Prop) (i : SimplifyPort.decl.Target_ocaml_int.t)
    (a : SimplifyPort.decl.Switch_arm.t)
    (o : option (SimplifyPort.decl.Switch_arm.t * T.Typing_env.t)) : Prop :=
  arm_kept_w R X S good tenv s_m dacc metadata_of i a o
  /\ match o with
     | Some p => env_given_kept dacc (snd p) kp
     | None => True
     end.

Lemma filter_walk_states (starts : run_start -> Prop) (R : readings)
    (X : expr_readings) (S : switch_readings) (good : good_type)
    (dacc : DA.t)
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (kp : DA.t -> DA.t -> Prop) (te : T.Typing_env.t) (sty : T.t)
    (tenv : Typing_env.t) (s_m c_m : simple) (ty_m : flambda_type) :
  switches R X S -> good_meet_valued good -> good_kept_by_meets good ->
  env_reads R te tenv -> typing_env_fits tenv -> no_extensions tenv ->
  Typing_env.mem_simple (Some Name_mode.normal) tenv s_m = true ->
  simple_of_kind tenv s_m (Naked_number Kind_naked_immediate) ->
  Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) s_m
  = Some (Some (ty_m, c_m)) ->
  type_reads R sty ty_m ->
  forall (lst : list (SimplifyPort.decl.Target_ocaml_int.t
                      * SimplifyPort.decl.Switch_arm.t)),
    (forall i a,
       In (i, a) lst ->
       if_returns (T.this_naked_immediate i)
         (fun shape =>
            if_returns (T.meet te sty shape)
              (fun r =>
                 match r with
                 | SimplifyPort.decl.Or_bottom.Bottom => True
                 | SimplifyPort.decl.Or_bottom.Ok (_, te') =>
                   arm_answer_ok R X S dacc metadata_of a te'
                 end)
            /\ if_returns (T.meet te sty shape)
                 (fun r =>
                    match r with
                    | SimplifyPort.decl.Or_bottom.Bottom => True
                    | SimplifyPort.decl.Or_bottom.Ok (_, te') =>
                      env_given_kept dacc te' kp
                    end))) ->
    forall (s0 : ocaml_state) (n : nat) (s : ocaml_state),
      ok (record_states starts) s -> stays (record_states starts) s0 s ->
      held (record_states starts) s (te, sty) ->
      (forall b, In b lst -> held (record_states starts) s b) ->
      arms_meet_calls (record_states starts) (fun _ => R) te sty lst s0 ->
      wp (filter_map_bindings_text (switch_arm_meet te sty) lst)
        (fun l' s' =>
           filtered_as
             (arm_kept_env R X S good tenv s_m dacc metadata_of kp) lst l'
           /\ ok (record_states starts) s'
           /\ stays (record_states starts) s s'
           /\ grows (record_states starts) s s')
        any_exn n s.
Proof.
  intros W Hval Hkept Hte Hfits Hnoext Hmem Hkind Htsit Hsty.
  pose proof (fm_stays_laws starts) as SL.
  induction lst as [ | [i a] lst IH];
    intros Hper s0 n s Hok Hs0 Hh Hrest Hcalls.
  - cbn [filter_map_bindings_text]. apply wp_ret.
    split; [constructor | split; [exact Hok | ]].
    split; [exact (stays_refl _ SL s) | exact (grows_refl _ s)].
  - cbn [filter_map_bindings_text arms_meet_calls] in *.
    assert (Hb : held (record_states starts) s (i, a))
      by (apply Hrest; left; reflexivity).
    held_split SL.
    unfold switch_arm_meet.
    walk_assoc.
    walk2 SL (k_this_naked_immediate starts i)
      with (if_returns_conj _ _ _ (type_this_naked_immediate R X S W i)
              (Hper i a (or_introl eq_refl)))
      and Hcalls as shape s1 Hsh Hc1.
    destruct Hsh as (Hshape & Hans & Hgiven).
    destruct Hc1 as (Hw & Hbot & Hkc & Htc & Hc2).
    walk_assoc.
    eapply (wp_step _ _ _ _ _ _ _ _ (k_meet starts te sty shape));
      [ walk_side SL | walk_side SL
      | apply wp_and;
        [ eapply (arm_meet_at_call _ (fun _ => R) good Hval Hkept te sty shape
                    s1 Hw Hbot Hkc Htc); walk_side SL
        | apply wp_and;
          [ exact (if_returns_conj _ _ _ Hans Hgiven n s1)
          | eapply Hc2; walk_side SL ] ]
      | ].
    intros r s2 (Hr & Hg & Hc3) Hok2 Hhr Hgr2 Hst2. cbv beta in Hr, Hg, Hc3.
    specialize (Hr tenv s_m c_m ty_m (ti_value S i) Hte Hfits Hnoext Hmem
                  Hkind Htsit Hsty Hshape).
    destruct r as [[mty env] | ]; apply wp_bind_ret; apply wp_bind;
      (eapply wp_weaken;
       [ apply (IH (fun i0 a0 Hin => Hper i0 a0 (or_intror Hin)) s2 n s2
                  Hok2 (stays_refl _ SL s2) ltac:(held_solve SL)
                  (fun b Hinb =>
                     held_later _ s s2 b (Hrest b (or_intror Hinb))
                       ltac:(grows_chain))
                  Hc3)
       | | intros e s' _; exact I ]);
      intros l' s3 (Hf & Hok3 & Hst3 & Hgr3); apply wp_ret;
      (split; [ | split; [exact Hok3 | ]];
       [ | split; [stays_chain SL | grows_chain]]).
    + destruct Hg as [Hg1 Hg2].
      apply filtered_keep; [ | exact Hf].
      split; [ | exact Hg2].
      split; [reflexivity | ].
      destruct Hr as (tenv_d & Henv & Hst & Hmd & Hfd & Hkd).
      exists tenv_d. cbn [snd].
      split; [exact Henv | split; [exact Hst | split; [exact Hmd | ]]].
      split; [exact Hfd | split; [exact Hkd | exact Hg1]].
    + apply filtered_drop; [ | exact Hf].
      split; [exact Hr | exact I].
Qed.

(* ======================================================================== *)
(* 6. The walk                                                              *)
(* ======================================================================== *)

(* [TI.Map.filter_map], by the claim of its text, ends where the walk of
   the bindings ends, with the bindings answered. *)
Lemma filter_map_by_text (S : switch_readings) {A B : Type}
    (f : SimplifyPort.decl.Target_ocaml_int.t -> A -> M (option B))
    (m : SimplifyPort.decl.Target_ocaml_int.Map.t A)
    (Q : list (SimplifyPort.decl.Target_ocaml_int.t * B) -> ocaml_state ->
         Prop)
    (n : nat) (s : ocaml_state) :
  ti_filter_map_text_claim S ->
  wp (filter_map_bindings_text f (ti_bindings S A m)) Q any_exn n s ->
  wp (SimplifyPort.decl.Target_ocaml_int.Map.filter_map f m)
    (fun m' s' => Q (ti_bindings S B m') s') any_exn n s.
Proof.
  intros H W. specialize (H A B f m n s). unfold wp, ends in *.
  destruct (Port_monad.run
              (SimplifyPort.decl.Target_ocaml_int.Map.filter_map f m) n s)
    as [m' s1 | e1 s1 | ];
    destruct (Port_monad.run (filter_map_bindings_text f (ti_bindings S A m))
                n s)
      as [l s2 | e2 s2 | ];
    try contradiction; try exact I.
  destruct H as [-> <-]. exact W.
Qed.

(* WHAT THE WALK OF AN [Apply_cont] GIVES OF THE USES, in the form that
   the rest of the walk of a [Switch] takes: the proof of
   [simplify_apply_cont_within_wide] (SimplifyApplyContCorrectProofs.v)
   after its call of the core. *)
Lemma uses_core_to_within (R : readings) (X : expr_readings) (C : cmaps X)
    (good : good_type) (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (ac_m : apply_cont) (tenv : Typing_env.t)
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (kinds : list (flambda_kind * param_subkind))
    (dacc' : DA.t) (old : SimplifyPort.decl.Continuation.t ->
                          list (Typing_env.t * list simple)) :
  apply_cont_reads R X ac ac_m ->
  hm_params_kinds (metadata_of (fst (fst (ac_parts X ac)))) = map fst kinds ->
  hm_params_subkinds (metadata_of (fst (fst (ac_parts X ac))))
  = map snd kinds ->
  (forall k,
     exists new,
       URW R X dacc' k (new ++ old k)
       /\ (k <> fst (fst (ac_parts X ac)) -> new = [])
       /\ (k = fst (fst (ac_parts X ac)) ->
           exists tenv_u args_m',
             new = [(tenv_u, args_m')]
             /\ Forall2
                  (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
                  (ac_args ac_m) args_m'
             /\ meets_chain good tenv tenv_u args_m' kinds)) ->
  forall k,
    exists new,
      URW R X dacc' k (new ++ old k)
      /\ FlambdaModelExitsSpec.exits_shown_all good tenv
           (FlambdaModel.Apply_cont ac_m) (cont_of X k) (metadata_of k) new
      /\ SimplifyExprFormsSpec.uses_know tenv new.
Proof.
  intros Hac Hmk Hms Huses k.
  destruct (Huses k) as (new & Hnew & Hne & Heq).
  exists new. split; [exact Hnew | ].
  assert (Hk : cont_of X (fst (fst (ac_parts X ac)))
               = FlambdaModel.ac_continuation ac_m).
  { unfold apply_cont_reads in Hac.
    destruct (ac_parts X ac) as [[c a] t]. exact (proj1 Hac). }
  destruct (cont_eq_dec X C k (fst (fst (ac_parts X ac)))) as [E | E].
  - destruct (Heq E) as (tenv_u & args' & -> & Hcan & Hchain).
    subst k. split.
    + intros outers Hknown. rewrite Hk.
      exact (apply_cont_recorded_use_shown (within_all good outers) tenv
               tenv_u ac_m args' kinds _ Hcan
               (met_chain_within_all good tenv tenv_u outers args' kinds
                  Hknown Hchain)
               Hmk Hms).
    + constructor; [ | constructor].
      destruct Hchain as [[Hkept_u Hmem_u] _].
      split; [exact Hkept_u | ].
      intros x Hs. rewrite Hmem_u. exact Hs.
  - rewrite (Hne E). split; [ | constructor].
    intros outers _. apply apply_cont_exits_shown_other.
    rewrite <- Hk. intros E'. apply E.
    exact (cont_of_injective X C _ _ E').
Qed.

Lemma switch_down_states_of_apply_cont :
  apply_cont_down_states_statement -> switch_down_states_statement.
Proof.
  intros Hacd starts R X S good T C A SI AC L W Hnm Hfr Hfl Hrev F Hval Hkept
    Htf SK Hupd Hbh Hparts Q dacc sw s_m arms_m tenv old metadata_of down_to_up
    kp Hrefl Htrans Hrec Hmap Hwd Hspec Hacc Hfits Hnoext Hsw Hmem Hkind
    Hargs Hold Harity Hrun s0 Hok Hheld Hcalls Hdown n.
  pose proof (fm_stays_laws starts) as SL.
  pose proof SK as (Kused & Kflow & Karity & Kspec & Kfilter).
  held_split SL.
  unfold switch_reads in Hsw.
  destruct (switch_parts S sw) as [scr arms_map] eqn:Hparts_sw.
  destruct Hsw as (Hscr & Harms).
  cbn [snd] in Harity.
  pose proof (ti_sorted R X S W _ arms_map) as Hsorted.
  unfold arms_run_ok in Hrun. rewrite Hparts_sw in Hrun.
  cbn [fst snd] in Hrun.
  unfold specialized_kept in Hspec. rewrite Hparts_sw in Hspec.
  cbn [fst snd] in Hspec.
  unfold arm_env_kept in Hwd. rewrite Hparts_sw in Hwd. cbn [fst snd] in Hwd.
  unfold SimplifyPort.Simplify_switch_expr.simplify_switch.
  (* the scrutinee *)
  walk2 SL (k_scrutinee starts sw)
    with (sw_get_scrutinee R X S W sw) and Hcalls as scr0 s1 Hscr0 Hc1.
  rewrite Hparts_sw in Hscr0. cbn in Hscr0. subst scr0.
  destruct Hc1 as [Hsc Hc2].
  pose proof (held_name_mode_normal starts s1 ltac:(assumption)) as Hnormal.
  eapply (wp_step _ _ _ _ _ _ _ _
            (simplify_simple_keeps starts dacc scr
               SimplifyPort.decl.Name_mode.normal));
    [ walk_side SL | walk_side SL
    | apply wp_and;
      [ eapply (simplify_simple_declared_states starts (fun _ => R) F Hnm
                  (switches_give_simplify_simple_text_claim R X S W) dacc scr
                  SimplifyPort.decl.Name_mode.normal tenv); walk_side SL
      | apply wp_and;
        [ exact (if_returns_conj _ _ _ Hrun
                   (if_returns_conj _ _ _ Hspec Hwd) n s1)
        | eapply Hc2; walk_side SL ] ]
    | ].
  intros [sty scr'] s2 (Hss & (Hrun1 & Hspec1 & Hwd1) & Hc3) Hok2 Hh2 Hgr2
    Hst2.
  cbv beta in Hss, Hrun1, Hspec1, Hwd1, Hc3. cbn [fst snd] in *.
  destruct (Hss s_m Hscr (mem_normal_mem_none tenv s_m Hmem))
    as (ty_m & c_m & Hsty & Hscr' & Htsit & Hnorm).
  destruct (Hnorm eq_refl Hmem) as (_ & Hcan).
  rewrite Hnm in Htsit. cbn [name_mode_of] in Htsit.
  held_split SL.
  cbv beta iota zeta.
  (* the environment at the use *)
  walk2 SL (k_da_typing_env starts dacc)
    with (if_returns_conj _ _ _
            (if_returns_conj _ _ _
               (typing_env_of_accumulator R AC dacc tenv Hacc) Hrun1)
            Hwd1)
    and Hc3 as te s3 Hte0 Hc4.
  destruct Hte0 as ((Hte & Hrun2) & Hwd2).
  (* the arms, and the meets *)
  walk_assoc.
  walk2 SL (k_arms starts sw)
    with (sw_get_arms R X S W sw) and Hc4 as am s4 Ham Hc5.
  rewrite Hparts_sw in Ham. cbn in Ham. subst am.
  destruct Hc5 as [Hmc Hc6].
  match goal with
  | H : held _ s4 arms_map |- _ => rename H into Hharms
  end.
  assert (Hok4 : ok (record_states starts) s4) by assumption.
  eapply (wp_step _ _ _ _ _ _ _ _ (Kfilter te sty arms_map));
    [ walk_side SL | walk_side SL
    | apply wp_and;
      [ eapply (filter_map_by_text S (switch_arm_meet te sty) arms_map _ n s4
                 Htf);
        exact (filter_walk_states starts R X S good dacc metadata_of kp te sty
                 tenv s_m c_m ty_m W Hval Hkept Hte Hfits Hnoext Hmem Hkind
                 Htsit Hsty (ti_bindings S _ arms_map)
                 (fun i a Hin =>
                    if_returns_conj _ _ _ (Hrun2 (i, a) Hin) (Hwd2 (i, a) Hin))
                 s4 n s4 Hok4 (stays_refl _ SL s4) ltac:(held_solve SL)
                 (fun b Hb => proj1 Hbh s4 arms_map b Hok4 Hharms Hb) Hmc)
      | eapply Hc6; walk_side SL ]
    | ].
  intros arms' s5 ((Hfilt' & _ & _ & _) & Hc7) Hok5 Hh5 Hgr5 Hst5.
  cbv beta in Hfilt', Hc7.
  pose proof (filtered_weaken _ _ _ _
                (fun i a o (H : arm_kept_env R X S good tenv s_m dacc
                                  metadata_of kp i a o) => proj1 H) Hfilt')
    as Hfilt.
  (* one arm, or another number of arms *)
  walk SL (k_get_singleton starts arms')
    with (ti_get_singleton R X S W _ arms') as g s6 Hg.
  destruct g as [[i [arm env]] | ]; cbv beta iota in Hg.
  - (* ONE ARM LEFT: the [Apply_cont] of that arm. *)
    rewrite Hg in Hfilt, Hfilt', Hc7.
    destruct (filtered_from _ _ _ Hfilt' i (arm, env) (or_introl eq_refl))
      as (a1 & _ & _ & Hwe). cbn [snd] in Hwe.
    destruct (filtered_from _ _ _ Hfilt i (arm, env) (or_introl eq_refl))
      as (a & Hin & Ea & tenv_d & Henv & Hstarts & Hmemd & Hfits_d & Hkept_d
          & Hw & Hak & Hfmk).
    cbn [fst snd] in Ea, Henv, Hw, Hak, Hfmk. subst a.
    destruct (arms_read_in R X S _ _ Harms i arm Hin)
      as (ac_m & Hin_m & Hac).
    pose proof (find_arm_of_in R X S _ _ Hsorted Harms _ _ Hin_m) as Hfind.
    pose proof (others_not_taken_w R X S good tenv s_m dacc metadata_of _
                  arms_m i (arm, env) Harms Hfilt) as Hothers.
    assert (Hhb : held (record_states starts) s5 (i, (arm, env))).
    { apply (proj2 Hbh s5 arms' _ Hok5 Hh5). rewrite Hg. left. reflexivity. }
    held_split SL.
    walk_assoc.
    walk2 SL (k_da_denv starts dacc)
      with (if_returns_conj _ _ _ (rat_ret _ _ _ (text_da_denv X T dacc)) Hwe)
      and Hc7 as d0 s7 Hd0 Hc8.
    destruct Hd0 as [Hd0 Hwe0]. cbv beta in Hd0. subst d0.
    walk2 SL (k_de_with_typing_env starts _ env)
      with (if_returns_conj _ _ _
              (if_returns_conj _ _ _ (de_with_typing_env_text X T _ env)
                 (de_with_typing_env_record X T _ env))
              Hwe0)
      and Hc8 as denv1 s8 Hdv Hc9.
    destruct Hdv as ((Hdenv1 & Hdt1) & Hwe1).
    walk2 SL (k_da_with_denv starts dacc denv1)
      with (if_returns_conj _ _ _
              (if_returns_conj _ _ _ (da_with_denv_text R X S W dacc denv1)
                 (da_with_denv_record R X S W dacc denv1))
              Hwe1)
      and Hc9 as dacc1 s9 Hd1 Hc10.
    destruct Hd1 as (((Hcue1 & Hdd1) & Hd1t) & Hk1).
    walk2 SL (k_sa_action starts arm)
      with (arm_get_action R X S W arm) and Hc10 as ac0 s10 Hac0 Hc11.
    subst ac0.
    refine (via_text_wp _ (fun p => p) _ (Q s0) n s10
              (text_simplify_apply_cont R X S W dacc1 _ _) _).
    destruct (Harity (i, arm) Hin) as (kinds & Hkinds & Hmk & Hms).
    unfold arm_continuation in Hkinds, Hmk, Hms. cbn [snd] in Hkinds, Hmk, Hms.
    pose proof (Hak tenv_d ac_m Henv Hac) as Hks.
    unfold arm_continuation in Hks. rewrite Hmk in Hks.
    apply (Hacd starts R X good T C A SI AC L Hnm Hfr Hfl Hrev F Hval Hkept
             Hupd Hparts (fun _ => Q s0) dacc1 (arm_action S arm) ac_m tenv_d
             old kinds _ kp Htrans Hrec Hmap).
    + apply (accumulator_reads_of_text R X T). rewrite Hdd1, Hdenv1.
      exact Henv.
    + exact Hfits_d.
    + exact Hac.
    + eapply Forall_impl; [ | exact (Hargs _ _ Hin_m)].
      intros x Hx. rewrite Hmemd. exact Hx.
    + intros k. exact (uses_read_same_wide R X dacc dacc1 k (old k) Hcue1
                         (Hold k)).
    + apply (arity_recorded_same X dacc dacc1); [ | exact Hkinds].
      unfold arities. rewrite Hcue1. reflexivity.
    + exact Hks.
    + assumption.
    + held_solve SL.
    + intros n' s' Hok' Hst' Hh'.
      eapply wp_weaken;
        [ exact (Hc11 n' s' Hok' Hst' Hh') | | intros e s'' _; exact I ].
      intros args s'' [Hsc1 Hrest1]. split; [exact (Hsc1 tenv_d Henv) | ].
      exact Hrest1.
    + intros sr dacc' se n1 Hokr Hstr Hhr Huses Hk' Hdata. cbv beta.
      held_split SL.
      pose proof (held_branch starts sr Hokr) as Hbr.
      walk SL (k_notify_removed starts
                 SimplifyPort.decl.Removed_operations.branch se)
        with (se_notify_removed R X S W
                SimplifyPort.decl.Removed_operations.branch se)
        as se2 sq Hse2.
      pose proof (uses_core_to_within R X C good (arm_action S arm) ac_m
                    tenv_d metadata_of kinds dacc' old Hac Hmk Hms Huses)
        as Huses'.
      apply (Hdown sq dacc' se2 n1 ltac:(assumption) ltac:(stays_chain SL)
               ltac:(held_solve SL)).
      * intros k. destruct (Huses' k) as (new & Hnew & Hex & Hknow).
        exists new. split; [exact Hnew | split].
        -- intros outers Hknown.
           apply switch_exits_shown. intros d' ac' Hfind'.
           destruct (Z.eq_dec d' (ti_value S i)) as [-> | Hne].
           ++ right. rewrite Hfind in Hfind'. injection Hfind' as <-.
              exists tenv_d, new.
              split; [exact (Hstarts outers Hknown) | split; [ | auto]].
              apply Hex.
              exact (outers_known_more tenv tenv_d outers
                       (fun x Hx => proj2 (proj2 (proj2 Hkept_d))
                                      (Name_var x) Hx)
                       Hknown).
           ++ left. exact (not_taken_within_all good outers tenv s_m d'
                             (Hothers d' ac' Hfind' Hne)).
        -- unfold SimplifyExprFormsSpec.uses_know in Hknow |- *.
           eapply Forall_impl; [ | exact Hknow].
           intros use (Hku & Hmu). split.
           ++ exact (typing_env_kept_trans _ _ _ Hkept_d Hku).
           ++ intros x Hx. apply Hmu. rewrite Hmemd. exact Hx.
      * exact (Htrans _ _ _ Hk1 Hk').
      * right. exists (ti_value S i), ac_m, tenv_d.
        split; [exact Hfind
               | split; [exact (Hstarts [] (outers_known_nil tenv)) | split]].
        -- intros d' ac' Hfind' Hne. exact (Hothers d' ac' Hfind' Hne).
        -- destruct Hdata as (ac' & args & id & Hsimp & Hdesc).
           exists ac', args, id. split; [ | exact Hdesc].
           destruct Hsimp as (sac & removed & is_cold & Hp & Hsac).
           cbv beta in Hse2. rewrite Hp in Hse2. cbv beta iota in Hse2.
           destruct Hse2 as (removed' & Hp2).
           exists sac, removed', is_cold. exact (conj Hp2 Hsac).
  - (* SEVERAL ARMS, OR NONE *)
    assert (Hc8 :
              arms_calls (record_states starts) (fun _ => R) X
                (ti_bindings S _ arms') TI.Map.empty dacc s5).
    { destruct (ti_bindings S _ arms') as [ | b [ | b' l1]] eqn:E;
        [exact Hc7 | | exact Hc7].
      destruct b as [? [? ?]]. destruct (Hg _ eq_refl). }
    pose proof (filtered_sorted _
                  (fun i j => (ti_value S i < ti_value S j)%Z)
                  _ _ Hfilt Hsorted) as Hsorted'.
    assert (Hhb : forall b,
               In b (ti_bindings S _ arms') ->
               held (record_states starts) s6 b).
    { intros b Hb.
      exact (held_later _ s5 s6 b (proj2 Hbh s5 arms' b Hok5 Hh5 Hb)
               ltac:(grows_chain)). }
    pose proof (held_ti_empty starts s6 ltac:(assumption)) as Hempty.
    walk_assoc. apply wp_bind.
    eapply wp_weaken;
      [ eapply wp_runs_as;
        [ exact (ti_fold R X S W _ _ _ arms' _ n s6)
        | exact (fold_arms_states starts R X S good tenv s_m arms_m old
                   metadata_of dacc kp _ _ T C A AC L W Hnm Hfr Hfl Hrev F
                   Hval Hkept SK Hupd Hparts Htrans Hrec Hmap Harms Hsorted
                   Hfilt Hsorted' Hargs Harity (ti_bindings S _ arms') []
                   (TI.Map.empty, dacc) s5 n s6 eq_refl
                   ltac:(exists [], (fun _ => []); cbn [fst snd];
                         rewrite (ti_empty R X S W);
                         split; [constructor | split; [constructor | ]];
                         split; [reflexivity | split; [reflexivity | ]];
                         split;
                         [ exists (SimplifyPort.env.Downwards_acc
                                     .continuation_uses_env (da_text X dacc)),
                             (SimplifyPort.env.Downwards_acc.flow_acc
                                (da_text X dacc));
                           destruct (da_text X dacc); reflexivity
                         | intros k;
                           split; [exact (Hold k) | split; [intros kb [] | ]];
                           unfold SimplifyExprFormsSpec.uses_know;
                           constructor ])
                   (Hrefl dacc) ltac:(assumption) ltac:(stays_chain SL)
                   ltac:(held_solve SL) Hhb Hc8) ]
      | | intros e s' _; exact I ].
    intros [arms_f dacc_f] s7
      ((kept & newf & Hdata & Hkd & Hkeys & Har_f & (cue_f & fa_f & Hdt_f)
        & Huses_f) & Hkf & Hok7 & Hh7 & Hst7 & Hgr7).
    cbn [fst snd] in *. cbv beta iota.
    pose proof (choosing_of_inv X dacc dacc_f cue_f fa_f Har_f Hdt_f) as Hch_f.
    held_split SL.
    (* the flow of the scrutinee *)
    apply wp_bind.
    apply (wp_weaken _
             (fun d s9 =>
                (cue_of X d = cue_of X dacc_f /\ kp dacc d
                 /\ choosing_accumulator X dacc d)
                /\ ok (record_states starts) s9
                /\ held (record_states starts) s9 d
                /\ stays (record_states starts) s7 s9
                /\ grows (record_states starts) s7 s9) _ any_exn);
      [ | | intros e s' _; exact I].
    { walk SL (k_cardinal starts arms_f) as c s8.
      match goal with |- wp (if ?b then _ else _) _ _ _ _ => destruct b end.
      - apply wp_ret.
        split; [split; [reflexivity | split; [exact Hkf | exact Hch_f]] | ].
        split; [assumption | split; [held_solve SL | ]].
        split; [stays_chain SL | grows_chain].
      - walk SL (k_free_names starts scr') as fn s9.
        assert (HU :
                  if_returns (Text.used_flow_text dacc_f fn)
                    (fun d =>
                       cue_of X d = cue_of X dacc_f
                       /\ (exists fa : SimplifyPort.decl.Flow.Acc.t,
                             da_text X d
                             = SimplifyPort.env.Downwards_acc.update_flow_acc
                                 (da_text X dacc_f) fa)
                       /\ kp dacc_f d)).
        { unfold Text.used_flow_text. m_any f3.
          exact (if_returns_conj _ _ _ (da_map_flow_acc_cue X T dacc_f f3)
                   (if_returns_conj _ _ _ (da_map_flow_acc_record X T dacc_f f3)
                      (Hmap dacc_f f3))). }
        eapply (wp_end _ _ _ _ _ _ _ (Kused dacc_f fn));
          [ walk_side SL | walk_side SL | exact (HU n s9) | ].
        intros d s10 (Hc & (fa & Hd) & Hk) ? ? ? ?.
        split;
          [ split; [exact Hc | split; [exact (Htrans _ _ _ Hkf Hk) | ]]
          | ];
          [ exact (choosing_flow X dacc dacc_f d fa Hch_f Hd) | ].
        split; [assumption | split; [assumption | ]].
        split; [stays_chain SL | grows_chain]. }
    intros dacc3 s10 ((Hcue3 & Hk3 & Hch3) & Hok10 & Hh10 & Hst10 & Hgr10).
    (* the debug information of the condition *)
    walk SL (k_condition_dbg starts sw) as cd s11.
    walk SL (k_da_denv starts dacc3) as d11 s12.
    walk SL (k_de_add_inlined_debuginfo starts d11 cd) as condition_dbg s13.
    (* the specialization *)
    assert (HS :
              if_returns (Text.specialize_text dacc3 sw scr')
                (fun d => cue_of X d = cue_of X dacc3 /\ kp dacc d)).
    { unfold Text.specialize_text.
      eapply if_returns_bind; [exact (Hspec1 dacc3 Hch3) | ].
      intros r Hr.
      destruct r as [ | | | | | | | | | | | | kc cost];
        try (m_ret; split; [reflexivity | exact Hk3]).
      destruct Hr as (Hdec & Hlift & Hadd).
      m_with (if_returns_conj _ _ _ (da_decrease_cue R X S W dacc3 cost)
                (Hdec dacc3 cost))
        as d1 (Hs1 & Hk1).
      eapply if_returns_bind.
      { m_any lift.
        exact (if_returns_conj _ _ _
                 (da_with_are_lifting_conts_cue R X S W d1 lift)
                 (Hlift d1 lift)). }
      intros d2 (Hs2 & Hk2).
      m_with (if_returns_conj _ _ _
                (da_add_continuation_to_specialize_cue R X S W d2 kc)
                (Hadd d2 kc))
        as d3 (Hs3 & Hk4).
      m_ret. split; [rewrite Hs3, Hs2; exact Hs1 | ].
      exact (Htrans _ _ _ (Htrans _ _ _ (Htrans _ _ _ Hk3 Hk1) Hk2) Hk4). }
    walk_here SL (Kspec dacc3 sw scr') with HS as dacc4 s14 Hd4.
    destruct Hd4 as [Hcue4 Hk_4].
    (* the parts of the simplified [Switch] *)
    walk SL (k_da_shareable_constants starts dacc) as shareable s15.
    walk SL (k_da_typing_env starts dacc)
      with (typing_env_of_accumulator R AC dacc tenv Hacc) as te0 s16' Hte0.
    walk SL (k_da_denv starts dacc) as d17 s17.
    walk SL (k_de_cse starts d17) as cse s18.
    eapply (wp_step _ _ _ _ _ _ _ _
              (k_simplified_switch starts arms_f condition_dbg scr' sty
                 shareable te0 cse));
      [ walk_side SL | walk_side SL
      | exact (se_simplified_switch R X S W arms_f condition_dbg scr' sty
                 shareable te0 cse n s18) | ].
    intros se s16 Hse ? ? ? ?. cbv beta in Hse.
    assert (Hcue_f : cue_of X dacc4 = cue_of X dacc_f)
      by (rewrite Hcue4; exact Hcue3).
    assert (Hkept_of :
              forall (d : Z) (ac : apply_cont),
                find_arm d arms_m = Some ac ->
                arm_not_taken good tenv s_m d
                \/ exists tenv_d : Typing_env.t,
                     In (d, ac, tenv_d) kept
                     /\ (forall outers : list (Typing_env.t * env),
                           outers_known tenv outers ->
                           arm_starts (within_all good outers)
                             (within_all good outers) tenv s_m d tenv_d)
                     /\ typing_env_kept tenv tenv_d).
    { intros d ac Hfind'.
      destruct (arms_read_from R X S _ _ Harms d ac
                  (FlambdaSemanticsLawsProofs.find_arm_in d arms_m ac Hfind'))
        as (i' & a' & Hin' & Hi' & _).
      destruct (filtered_in _ _ _ Hfilt i' a' Hin')
        as [Hnone | (b & Hinb & _)].
      - left. rewrite <- Hi'. exact Hnone.
      - right.
        destruct (Forall2_in_l _ _ _ Hkd (i', b) Hinb)
          as ([[d0 ac0] tenv0] & Hinkb & Hd0 & Hfind0 & Hstarts0 & Hkt0).
        cbn [fst snd] in Hd0, Hfind0, Hstarts0, Hkt0. subst d0.
        rewrite Hi' in Hfind0, Hstarts0. rewrite Hfind' in Hfind0.
        injection Hfind0 as <-. rewrite Hi' in Hinkb.
        exists tenv0.
        split; [exact Hinkb | split; [exact Hstarts0 | exact Hkt0]]. }
    apply (Hdown s16 dacc4 se n ltac:(assumption) ltac:(stays_chain SL)
             ltac:(held_solve SL)).
    + intros k. exists (newf k).
      split; [exact (uses_read_same_wide R X dacc_f dacc4 k _ Hcue_f
                       (proj1 (Huses_f k))) | split].
      * intros outers Hknown.
        apply switch_exits_shown. intros d ac Hfind'.
        destruct (Hkept_of d ac Hfind')
          as [Hnot | (tenv_d & Hinkb & Hst & Hkt)];
          [left; exact (not_taken_within_all good outers tenv s_m d Hnot)
          | right].
        exists tenv_d, (newf k).
        split; [exact (Hst outers Hknown) | split; [ | auto]].
        apply (proj1 (proj2 (Huses_f k)) _ Hinkb).
        exact (outers_known_more tenv tenv_d outers
                 (fun x H => proj2 (proj2 (proj2 Hkt)) (Name_var x) H)
                 Hknown).
      * exact (proj2 (proj2 (Huses_f k))).
    + exact Hk_4.
    + left. eexists. exists c_m, kept.
      split; [exact Hse | ].
      split.
      { unfold switch_data_reads. cbn.
        split; [exact Hscr' | split; [exact Hte0 | ]].
        eapply Forall2_impl; [ | exact Hdata].
        intros b [[d ac] tenv_d] Hq. exact Hq. }
      split; [exact Hcan | ].
      split.
      * intros d ac tenv_d Hin.
        destruct (Forall2_in_r _ _ _ Hkd _ Hin)
          as (e & _ & Hd & Hfind0 & Hstarts0 & _).
        cbn [fst snd] in Hd, Hfind0, Hstarts0.
        split; [exact Hfind0 | exact (Hstarts0 [] (outers_known_nil tenv))].
      * intros d ac Hfind' Hnot.
        destruct (Hkept_of d ac Hfind') as [Hq | (tenv_d & Hinkb & _ & _)];
          [exact Hq | ].
        destruct (Hnot ac tenv_d Hinkb).
Qed.

(* ======================================================================== *)
(* 7. The bridge: what the landed premises give                             *)
(* ======================================================================== *)

(* A call after another, of which what is asked of the answer follows
   from what the answer is, as a premise of all states says. *)
Lemma lo_if (St : states) (s0 : ocaml_state) {Xt A : Type} {CX : dcoded Xt}
    (x : Xt) (m : M A) (P : A -> Prop)
    (Q : ocaml_state -> A -> ocaml_state -> Prop) :
  if_returns m P -> (forall s a s', P a -> Q s a s') ->
  later_ok St s0 x m Q.
Proof.
  intros H HQ n s _ _ _.
  eapply wp_weaken; [exact (H n s) | | intros e s' _; exact I].
  intros a s' Ha. exact (HQ s a s' Ha).
Qed.

Lemma lo_any (St : states) (s0 : ocaml_state) {Xt A : Type}
    {CX : dcoded Xt} (x : Xt) (m : M A)
    (Q : ocaml_state -> A -> ocaml_state -> Prop) :
  (forall s a s', Q s a s') -> later_ok St s0 x m Q.
Proof.
  intros HQ n s _ _ _. apply wp_any; [intros a s'; exact (HQ s a s') | ].
  intros e s'. exact I.
Qed.

Section Bridge.
Variables (R : readings) (X : expr_readings) (S : switch_readings)
  (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
  (St : states).
Hypotheses (T : texts X) (C : cmaps X) (A : apply_conts X)
  (AC : accumulator R) (SM : simples R) (W : switches R X S)
  (E : environments R name_of (subkind_of X))
  (HA : forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (s : ocaml_state),
          meet_alias_left_calls St (fun _ => R) te ty1 ty2 s).

Let HRs : forall s : ocaml_state, (fun _ : ocaml_state => R) s = R :=
  fun _ => eq_refl.

(* The meets of every list of arms. *)
Lemma arms_meet_all (te : T.Typing_env.t) (sty : T.t) :
  forall (l : list (TI.t * SA.t)) (s0 : ocaml_state),
    arms_meet_calls St (fun _ => R) te sty l s0.
Proof.
  pose proof (environments_give_meet_claims R name_of (subkind_of X) E St
                (fun _ => R) HRs) as HM.
  induction l as [ | [i a] l IH]; intros s0; cbn [arms_meet_calls];
    [exact I | ].
  apply lo_any. intros _ shape s1.
  destruct (meet_claims_give_calls St (fun _ => R) HM te sty shape s1)
    as [Hw Hb].
  destruct (environments_give_arm_meet_calls R name_of (subkind_of X) E St
              (fun _ => R) HRs te sty shape s1) as [Hk Ht].
  split; [exact Hw | split; [exact Hb | ]].
  split; [exact Hk | split; [exact Ht | ]].
  apply lo_any. intros _ _ s2. exact (IH s2).
Qed.

(* The calls of the record of a use, where the width of the environment
   is 64 bits and the meets of the arity recorded keep. *)
Lemma record_use_from (dacc : DA.t) (cont : SimplifyPort.decl.Continuation.t)
    (denv : DE.t) (tys : list T.t)
    (arity0 : SimplifyPort.decl.Flambda_arity.t_Unarized) :
  if_returns (T.Typing_env.machine_width (denv_typing_env X denv))
    (fun w =>
       w = SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four) ->
  cmap_find X _
    (SimplifyPort.env.Continuation_uses_env.continuation_arities
       (cue_of X dacc)) cont
  = Some arity0 ->
  if_returns (SimplifyPort.decl.Flambda_arity.unarized_components arity0)
    (fun kss => subkind_meets_keep R (denv_typing_env X denv) tys kss) ->
  forall s0 : ocaml_state,
    record_use_calls St (fun _ => R) X dacc cont denv tys s0.
Proof.
  intros Hw Hf Hmk s0.
  apply (environments_give_record_use_calls R X name_of T E St (fun _ => R)
           HRs dacc cont denv tys s0 Hw); [ | exact HA].
  intros arity Ha. rewrite Hf in Ha. injection Ha as <-. exact Hmk.
Qed.

(* What an arm keeps of the accumulator: the arities, and the text up to
   its uses and its flow. *)
Definition arm_shape (dacc0 d : DA.t) : Prop :=
  arities X d = arities X dacc0
  /\ exists (cue : SimplifyPort.decl.Continuation_uses_env.t)
       (fa : SimplifyPort.decl.Flow.Acc.t),
       da_text X d
       = SimplifyPort.env.Downwards_acc.update_flow_acc
           (SimplifyPort.env.Downwards_acc.update_continuation_uses_env
              (da_text X dacc0) cue)
           fa.

Lemma simplify_arm_shape (dacc0 : DA.t) :
  forall i e p,
    arm_shape dacc0 (snd p) ->
    if_returns (SimplifyPort.Simplify_switch_expr.simplify_arm i e p)
      (fun p' => arm_shape dacc0 (snd p')).
Proof.
  intros i [arm env] [arms_c dacc_c] (Har & cue0 & fa0 & Hdt).
  cbn [snd] in Har, Hdt.
  unfold SimplifyPort.Simplify_switch_expr.simplify_arm.
  m_pure. m_pure.
  m_any action. m_any annotations. m_any denv1. m_any args. m_any use_kind.
  m_any [args' tys]. cbv beta iota.
  m_any denv2.
  eapply if_returns_bind.
  { m_any c.
    exact (if_returns_conj _ _ _
             (da_record_arities X T dacc_c c use_kind denv2 tys)
             (da_record_record X T dacc_c c use_kind denv2 tys)). }
  intros [dacc1 id] [H1 (cue1 & Hd1)]. cbn [fst] in H1, Hd1. cbv beta iota.
  m_any arity. m_any ac1. m_any dbg. m_any dbg2. m_any ac2.
  eapply if_returns_bind.
  { m_any c. m_any f.
    exact (if_returns_conj _ _ _ (da_map_flow_acc_cue X T dacc1 f)
             (da_map_flow_acc_record X T dacc1 f)). }
  intros dacc2 [H2 (fa2 & Hd2)].
  m_any arms2. m_ret. cbn [snd]. split.
  - unfold arities in *. rewrite H2, H1. exact Har.
  - exists cue1, fa2. rewrite Hd2, Hd1, Hdt.
    destruct (da_text X dacc0); reflexivity.
Qed.

(* THE CALLS OF THE FOLD OF THE ARMS, from the arms of the walk on, at
   every accumulator that [arm_shape] relates to the one given. *)
Lemma arms_calls_all (good : good_type) (tenv : Typing_env.t) (s_m : simple)
    (arms_m : list (Z * apply_cont))
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (dacc0 : DA.t)
    (l : list (SimplifyPort.decl.Target_ocaml_int.t
               * SimplifyPort.decl.Switch_arm.t))
    (l' : list (SimplifyPort.decl.Target_ocaml_int.t
                * (SimplifyPort.decl.Switch_arm.t * T.Typing_env.t))) :
  filtered_as (arm_kept_w R X S good tenv s_m dacc0 metadata_of) l l' ->
  (forall arm,
     In arm l ->
     arity_recorded_as X dacc0 (arm_continuation X S (snd arm))
       (metadata_of (arm_continuation X S (snd arm)))) ->
  forall rest seen p (s0 : ocaml_state),
    l' = seen ++ rest ->
    arm_shape dacc0 (snd p) ->
    arms_calls St (fun _ => R) X rest (fst p) (snd p) s0.
Proof.
  intros Hf Harity.
  induction rest as [ | e rest IH]; intros seen p s0 Heq Hinv;
    cbn [arms_calls]; [exact I | ].
  destruct e as [i [arm env]]. unfold arm_calls. split.
  - pose proof Hinv as (Har & (cue0 & fa0 & Hdt)).
    destruct p as [arms_c dacc_c]. cbn [fst snd] in *.
    assert (Hin' : In (i, (arm, env)) l')
      by (rewrite Heq; apply in_or_app; right; left; reflexivity).
    destruct (filtered_from _ l l' Hf i (arm, env) Hin')
      as (a & Hin & Ea & tenv_d & Henv & Hstarts & Hmemd & Hfits_d
          & Hkept_d & Hw & Hak & Hfmk).
    cbn [fst snd] in Ea, Henv, Hw, Hak, Hfmk. subst a.
    destruct (Harity (i, arm) Hin) as (kinds & Hkinds & Hmk & Hms).
    unfold arm_continuation in Hkinds, Hmk, Hms. cbn [snd] in Hkinds.
    destruct (ac_parts X (arm_action S arm)) as [[cont args0] trap]
      eqn:Hparts_ac.
    cbn [fst snd] in Hkinds, Hfmk.
    assert (Hkinds_c : arity_recorded X dacc_c cont kinds)
      by exact (arity_recorded_same X dacc0 dacc_c cont kinds Har Hkinds).
    pose proof Hkinds_c as (arity0 & Hfind0 & _).
    apply (lo_if _ _ _ _ _ _ (arm_get_action R X S W arm)).
    intros _ ac s1 Hac0. subst ac.
    apply (lo_if _ _ _ _ _ _ (rat_ret _ _ _ (text_da_denv X T dacc_c))).
    intros _ d0 s2 Hd0. cbv beta in Hd0. subst d0.
    apply (lo_if _ _ _ _ _ _
             (if_returns_conj _ _ _ (de_with_typing_env_text X T _ env)
                (de_with_typing_env_record X T _ env))).
    intros _ denv1 s3 [Hdenv1 Hdt1].
    apply (lo_if _ _ _ _ _ _
             (rat_ret _ _ _ (ac_get_args X A (arm_action S arm)))).
    intros _ a0 s4 Ha0. cbv beta in Ha0. rewrite Hparts_ac in Ha0.
    cbn in Ha0. subst a0.
    apply (lo_if _ _ _ _ _ _
             (if_returns_conj _ _ _ (da_with_denv_text R X S W dacc_c denv1)
                (da_with_denv_record R X S W dacc_c denv1))).
    intros _ dacc_u s5 ((Hcu & Hdu) & Hdut).
    unfold da_denv in Hdu.
    assert (Hra : run_accumulator X dacc0 dacc_u env).
    { exists denv1, cue0, fa0.
      split; [rewrite Hdt1, Hdt; reflexivity | ].
      split; [ | rewrite Hdut, Hdt; reflexivity].
      unfold arities in Har. rewrite <- Har. unfold cue_of. rewrite Hdt.
      reflexivity. }
    pose proof (Hfmk dacc_u Hra arity0
                  ltac:(rewrite Hcu, Hparts_ac; exact Hfind0))
      as Hsub.
    rewrite Hdu, Hdenv1, Hparts_ac in Hsub. cbn [fst snd] in Hsub.
    split.
    + intros tenv_d' Henv'. unfold simples_calls. apply Forall_forall.
      intros smp _.
      apply (simples_give_simple_calls R AC SM St _ HRs dacc_u smp
               SimplifyPort.decl.Name_mode.normal tenv_d' s5).
      apply (accumulator_reads_of_text R X T). unfold da_denv.
      rewrite Hdu, Hdenv1. exact Henv'.
    + apply (lo_if _ _ _ _ _ _ Hsub).
      intros _ [args tys] s6 Hsub6. cbn [SS.simple_tys] in Hsub6.
      assert (Huse : forall denv2 : DE.t,
                 denv_typing_env X denv2 = env ->
                 forall s7,
                   later_ok St s7 (arm_action S arm)
                     (AC.continuation (arm_action S arm))
                     (fun _ k s8 =>
                        record_use_calls St (fun _ => R) X dacc_c k denv2
                          tys s8)).
      { intros denv2 Hd2 s7.
        apply (lo_if _ _ _ _ _ _
                 (rat_ret _ _ _
                    (ac_get_continuation X A (arm_action S arm)))).
        intros _ k0 s8 Hk0. cbv beta in Hk0. rewrite Hparts_ac in Hk0.
        cbn in Hk0. subst k0.
        apply (record_use_from dacc_c cont denv2 tys arity0);
          [rewrite Hd2; exact Hw | exact Hfind0 | rewrite Hd2; exact Hsub6]. }
      apply lo_any. intros _ cold s7. destruct cold.
      * apply (lo_if _ _ _ _ _ _ (de_mark_as_cold_text R X S W denv1)).
        intros _ denv2 s8 Hdenv2. apply Huse.
        rewrite Hdenv2. exact Hdenv1.
      * apply Huse. exact Hdenv1.
  - destruct p as [arms_c dacc_c]. cbn [fst snd].
    apply (lo_if _ _ _ _ _ _
             (simplify_arm_shape dacc0 i (arm, env) (arms_c, dacc_c) Hinv)).
    intros _ p' s' Hinv'.
    exact (IH (seen ++ [(i, (arm, env))]) p' s'
             ltac:(rewrite Heq, <- app_assoc; reflexivity) Hinv').
Qed.

(* THE CALLS OF THE BRANCH OF ONE ARM, as the arm kept gives them. *)
Lemma one_arm_calls_all (good : good_type) (tenv : Typing_env.t)
    (s_m : simple) (dacc : DA.t)
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (i : SimplifyPort.decl.Target_ocaml_int.t)
    (arm : SimplifyPort.decl.Switch_arm.t) (env : T.Typing_env.t) :
  arm_kept_w R X S good tenv s_m dacc metadata_of i arm (Some (arm, env)) ->
  arity_recorded_as X dacc (arm_continuation X S arm)
    (metadata_of (arm_continuation X S arm)) ->
  forall s0 : ocaml_state, one_arm_calls St (fun _ => R) X dacc arm env s0.
Proof.
  intros (_ & tenv_d & Henv & _ & _ & _ & _ & Hw & _ & Hfmk) Har s0.
  destruct Har as (kinds & Hkinds & _ & _).
  unfold arm_continuation in Hkinds.
  destruct (ac_parts X (arm_action S arm)) as [[cont args0] trap]
    eqn:Hparts_ac.
  cbn [fst snd] in Hkinds, Hfmk.
  pose proof Hkinds as (arity0 & Hfind0 & _).
  apply (lo_if _ _ _ _ _ _ (rat_ret _ _ _ (text_da_denv X T dacc))).
  intros _ d0 s1 Hd0. cbv beta in Hd0. subst d0.
  apply (lo_if _ _ _ _ _ _
           (if_returns_conj _ _ _ (de_with_typing_env_text X T _ env)
              (de_with_typing_env_record X T _ env))).
  intros _ denv1 s2 [Hdenv1 Hdt1].
  apply (lo_if _ _ _ _ _ _
           (if_returns_conj _ _ _ (da_with_denv_text R X S W dacc denv1)
              (da_with_denv_record R X S W dacc denv1))).
  intros _ dacc1 s3 ((Hcue1 & Hdd1) & Hd1t).
  apply (lo_if _ _ _ _ _ _ (arm_get_action R X S W arm)).
  intros _ ac s4 Hac0. subst ac.
  apply (lo_if _ _ _ _ _ _
           (rat_ret _ _ _ (ac_get_args X A (arm_action S arm)))).
  intros _ a0 s5 Ha0. cbv beta in Ha0. rewrite Hparts_ac in Ha0.
  cbn in Ha0. subst a0.
  assert (Hra : run_accumulator X dacc dacc1 env).
  { exists denv1,
      (SimplifyPort.env.Downwards_acc.continuation_uses_env
         (da_text X dacc)),
      (SimplifyPort.env.Downwards_acc.flow_acc (da_text X dacc)).
    split; [exact Hdt1 | split; [reflexivity | ]].
    rewrite Hd1t. destruct (da_text X dacc); reflexivity. }
  pose proof (Hfmk dacc1 Hra arity0
                ltac:(rewrite Hcue1, Hparts_ac; exact Hfind0))
    as Hsub.
  rewrite Hparts_ac in Hsub. cbn [fst snd] in Hsub.
  split.
  - intros tenv_d' Henv'. unfold simples_calls. apply Forall_forall.
    intros smp _.
    apply (simples_give_simple_calls R AC SM St _ HRs dacc1 smp
             SimplifyPort.decl.Name_mode.normal tenv_d' s5).
    apply (accumulator_reads_of_text R X T). rewrite Hdd1, Hdenv1.
    exact Henv'.
  - apply (lo_if _ _ _ _ _ _ Hsub).
    intros _ [args tys] s6 Hsub6. cbn [SS.simple_tys] in Hsub6.
    apply (lo_if _ _ _ _ _ _ (rat_ret _ _ _ (text_da_denv X T dacc1))).
    intros _ d2 s7 Hd2. cbv beta in Hd2. subst d2.
    apply (lo_if _ _ _ _ _ _
             (rat_ret _ _ _ (ac_get_continuation X A (arm_action S arm)))).
    intros _ k0 s8 Hk0. cbv beta in Hk0. rewrite Hparts_ac in Hk0.
    cbn in Hk0. subst k0.
    assert (Hd2 :
              denv_typing_env X
                (SimplifyPort.env.Downwards_acc.denv (da_text X dacc1))
              = env).
    { change (SimplifyPort.env.Downwards_acc.denv (da_text X dacc1))
        with (da_denv X dacc1).
      rewrite Hdd1. exact Hdenv1. }
    apply (record_use_from dacc1 cont _ tys arity0);
      [rewrite Hd2; exact Hw | rewrite Hcue1; exact Hfind0 | exact Hsub6].
Qed.

End Bridge.

Theorem switch_groups_give_calls : switch_groups_give_calls_statement.
Proof.
  intros R X S name_of good T C A SI AC SM L W E Hval Hkept St dacc sw s_m
    arms_m tenv metadata_of kp Hwd Hacc Hfits Hnoext Hsw Hmem Hkind Hargs
    Harity Hrun HA s0.
  destruct (simples_give_two_claims R SM) as [Hnm Hfr].
  split; [ | split; [exact Hnm | exact Hfr]].
  unfold switch_reads in Hsw.
  destruct (switch_parts S sw) as [scr arms_map] eqn:Hparts_sw.
  destruct Hsw as (Hscr & Harms).
  cbn [snd] in Harity.
  pose proof (ti_sorted R X S W _ arms_map) as Hsorted.
  unfold arms_run_ok in Hrun. rewrite Hparts_sw in Hrun.
  cbn [fst snd] in Hrun.
  unfold switch_down_calls.
  apply (lo_if _ _ _ _ _ _ (sw_get_scrutinee R X S W sw)).
  intros _ scr0 s1 Hscr0. rewrite Hparts_sw in Hscr0. cbn in Hscr0.
  subst scr0.
  split;
    [exact (simples_give_simple_calls R AC SM St _ (fun _ => eq_refl) dacc
              scr SimplifyPort.decl.Name_mode.normal tenv s1 Hacc) | ].
  apply (lo_if _ _ _ _ _ _
           (if_returns_conj _ _ _
              (rat_if_returns _ _ _ _
                 (text_simplify_simple R X S W dacc scr
                    SimplifyPort.decl.Name_mode.normal)
                 (simplify_simple_correct R AC SM dacc scr
                    SimplifyPort.decl.Name_mode.normal tenv s_m Hacc Hscr
                    (mem_normal_mem_none tenv s_m Hmem)))
              Hrun)).
  intros _ [sty scr'] s2 ((ty_m & c_m & Hsty & Hscr' & Htsit & Hnorm) & Hrun1).
  cbn [fst snd] in *.
  rewrite Hnm in Htsit. cbn [name_mode_of] in Htsit.
  apply (lo_if _ _ _ _ _ _
           (if_returns_conj _ _ _
              (typing_env_of_accumulator R AC dacc tenv Hacc) Hrun1)).
  intros _ te s3 (Hte & Hrun2).
  apply (lo_if _ _ _ _ _ _ (sw_get_arms R X S W sw)).
  intros _ am s4 Ham. rewrite Hparts_sw in Ham. cbn in Ham. subst am.
  split; [exact (arms_meet_all R X name_of St E te sty _ s4) | ].
  assert (Hper :
            forall i a,
              In (i, a) (ti_bindings S _ arms_map) ->
              if_returns (switch_arm_meet te sty i a)
                (arm_kept_w R X S good tenv s_m dacc metadata_of i a)).
  { intros i a Hin. unfold switch_arm_meet.
      m_with (if_returns_conj _ _ _ (type_this_naked_immediate R X S W i)
                (Hrun2 (i, a) Hin))
        as shape (Hshape & Hrun3).
      eapply if_returns_bind;
        [exact (if_returns_conj _ _ _
                  (arm_meet_w R name_of (subkind_of X) good E Hval Hkept te
                     sty shape tenv s_m c_m ty_m (ti_value S i) Hte Hfits
                     Hnoext Hmem Hkind Htsit Hsty Hshape)
                  Hrun3) | ].
      intros r (Hr & Hr3). destruct r as [[mty env] | ]; m_ret; cbn.
      - split; [reflexivity | ].
        destruct Hr as (tenv_d & Henv & Hst & Hmd & Hfd & Hkd).
        exists tenv_d. cbn [snd] in Hr3.
        split; [exact Henv | split; [exact Hst | split; [exact Hmd | ]]].
        split; [exact Hfd | split; [exact Hkd | exact Hr3]].
      - exact Hr. }
  apply (lo_if _ _ _ _ _ _
           (ti_filter_map R X S W _ _ _ arms_map
              (arm_kept_w R X S good tenv s_m dacc metadata_of) Hper)).
  intros _ arms' s5 Hfilt. cbv beta in Hfilt.
  pose proof (filtered_sorted _ (fun i j => (ti_value S i < ti_value S j)%Z)
                _ _ Hfilt Hsorted) as Hsorted'.
  destruct (ti_bindings S _ arms') as [ | b1 [ | b2 l1]] eqn:Hb.
  - exact I.
  - destruct b1 as [i [arm env]].
    destruct (filtered_from _ _ _ Hfilt i (arm, env) (or_introl eq_refl))
      as (a & Hin & Hkw).
    destruct Hkw as [Ea Hkw']. cbn [fst] in Ea. subst a.
    apply (one_arm_calls_all R X S name_of St T A AC SM W E HA good tenv s_m
             dacc metadata_of i arm env (conj eq_refl Hkw')
             (Harity (i, arm) Hin)).
  - apply (arms_calls_all R X S name_of St T A AC SM W E HA good tenv s_m
             arms_m metadata_of dacc _ _ Hfilt Harity (b1 :: b2 :: l1) []
             (TI.Map.empty, dacc) s5 eq_refl).
    split; [reflexivity | ].
    exists (SimplifyPort.env.Downwards_acc.continuation_uses_env
              (da_text X dacc)),
      (SimplifyPort.env.Downwards_acc.flow_acc (da_text X dacc)).
    cbn [snd]. destruct (da_text X dacc); reflexivity.
Qed.
Print Assumptions switch_down_states_of_apply_cont.
Print Assumptions switch_groups_give_calls.

(* THE WALK, with the proof of the way down of an [Apply_cont]. *)
From SimplifyPortAgainstModel Require SimplifyApplyContDownCallsProofs.

Theorem switch_down_states : switch_down_states_statement.
Proof.
  exact (switch_down_states_of_apply_cont
           SimplifyApplyContDownCallsProofs.apply_cont_down_states).
Qed.
Print Assumptions switch_down_states.
