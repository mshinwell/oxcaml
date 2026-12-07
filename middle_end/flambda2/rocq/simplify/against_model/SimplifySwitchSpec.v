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


(* The theorem here, proved in SimplifySwitchProofs.v, is about the way
   down of a [Switch], [simplify_switch] (Simplify_switch_expr.v), in the
   form of the theorem about [simplify_apply_cont] (SimplifyApplyContSpec.v).
   README.md explains the terms reading, contract, accumulator, [if_returns],
   [good] and [exits_shown]. This file follows no file of the compiler.

   Let [tenv] be a reading of the accumulator [dacc] ([accumulator_reads]),
   [Switch s_m arms_m] a reading of the [Switch] [sw] ([switch_reads]), and
   [old k] a reading of the uses that [dacc] records for each continuation [k]
   ([uses_read]). For the continuation [k] of each arm, [dacc] records an
   arity whose components, if returned, have readings that give the kinds and
   subkinds of the parameters of [metadata_of k] ([arity_recorded_as]).
   Suppose that [Q] holds of what [down_to_up] returns, if it returns, for
   every accumulator in which the uses of each [k] have a reading
   [new ++ old k], where [new] shows the exits covered by [exits_shown] for
   the [Switch] and [cont_of X k], and for every simplified expression that
   describes the [Switch] under [tenv] ([switch_described]). Then [Q] holds
   of what [simplify_switch] returns, if it returns.

   The theorem assumes nine groups of contracts, including [switches]
   (SimplifySwitchContractsSpec.v). It also assumes that [tenv] satisfies
   [typing_env_fits] and [no_extensions], knows [s_m] and the arguments of
   every arm at the normal name mode, and gives [s_m] the kind of naked
   immediates. It assumes [arms_run_ok], and [good_meet_valued] and
   [good_kept_by_meets] of [good]. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind FlambdaContainerTypesSpec
  FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaBindingTime FlambdaTypingEnvRefinementSpec
  FlambdaTypingEnvKindedSpec FlambdaTypeMeaningSpec FlambdaMeetSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_switch_expr.
From Simplify.decl Require Continuation Continuation_uses_env Flambda
  Flambda2_types Flow Name Or_bottom Simplified_expr Simplify_common
  Target_system Simplify_simple.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env
  Simplify.env.Continuation_uses_env.
From SimplifyAgainstModel Require FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Export SimplifyApplyContSpec
  SimplifySwitchContractsSpec SimplifyTypingEnvContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What the simplified expression says                                   *)
(* ======================================================================== *)

(* Either [se] is a [Switch] whose scrutinee has as reading a canonical
   element of [s_m], with arms of [arms_m] under environments that follow
   the [Switch] into them ([arm_starts]), and every arm that it drops is not
   taken ([arm_not_taken]); or it is the [Apply_cont] of one arm under such
   an environment ([apply_cont_data]), and every other arm is not taken. *)
Definition switch_described (R : readings) (X : expr_readings)
    (S : switch_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop)
    (tenv : FlambdaTypingEnv.Typing_env.t) (s_m : FlambdaIdentifiers.simple)
    (arms_m : list (Z * FlambdaApplyContExpr.apply_cont))
    (se : Simplify.decl.Simplified_expr.t) : Prop :=
  (exists (data : Simplify.decl.Simplified_expr.simplified_switch_)
     (c_m : FlambdaIdentifiers.simple)
     (kept : list (Z * FlambdaApplyContExpr.apply_cont
                   * FlambdaTypingEnv.Typing_env.t)),
     is_simplified_switch X se data
     /\ switch_data_reads R X S tenv data c_m kept
     /\ FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv s_m c_m
     /\ (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont)
           (tenv_d : FlambdaTypingEnv.Typing_env.t),
           In (d, ac_m, tenv_d) kept ->
           FlambdaSemanticsSwitchSpec.find_arm d arms_m = Some ac_m
           /\ FlambdaModelExitsSpec.arm_starts good good tenv s_m d tenv_d)
     /\ (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
           FlambdaSemanticsSwitchSpec.find_arm d arms_m = Some ac_m ->
           (forall a e, ~ In (d, a, e) kept) ->
           FlambdaModelExitsSpec.arm_not_taken good tenv s_m d))
  \/ (exists (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont)
        (tenv_d : FlambdaTypingEnv.Typing_env.t),
        FlambdaSemanticsSwitchSpec.find_arm d arms_m = Some ac_m
        /\ FlambdaModelExitsSpec.arm_starts good good tenv s_m d tenv_d
        /\ (forall (d' : Z) (ac' : FlambdaApplyContExpr.apply_cont),
              FlambdaSemanticsSwitchSpec.find_arm d' arms_m = Some ac' ->
              d' <> d -> FlambdaModelExitsSpec.arm_not_taken good tenv s_m d')
        /\ apply_cont_data R X tenv_d ac_m se).

(* ======================================================================== *)
(* 2. The arms, and the statement                                           *)
(* ======================================================================== *)

(* The continuation of an arm of the compiler's [Switch]. *)
Definition arm_continuation (X : expr_readings) (S : switch_readings)
    (arm : Simplify.decl.Switch_arm.t)
    : Simplify.decl.Continuation.t :=
  fst (fst (ac_parts X (arm_action S arm))).

(* [dacc'] is [dacc] with [te'] as its typing environment, any uses of
   continuations with the same arities, and any flow. The steps of the run
   from the meet of an arm to the record of its use (DA.with_denv,
   DA.record_continuation_use, DA.map_flow_acc) change only these fields. *)
Definition run_accumulator (X : expr_readings) (dacc dacc' : DA.t)
    (te' : T.Typing_env.t) : Prop :=
  exists (denv' : Simplify.decl.Downwards_env.t)
    (cue : Simplify.decl.Continuation_uses_env.t)
    (fa : Simplify.decl.Flow.Acc.t),
    de_text X denv'
    = Simplify.env.Downwards_env.update_typing_env
        (de_text X (Simplify.env.Downwards_acc.denv (da_text X dacc))) te'
    /\ Simplify.env.Continuation_uses_env.continuation_arities
         (cue_text X cue)
       = Simplify.env.Continuation_uses_env.continuation_arities
           (cue_of X dacc)
    /\ da_text X dacc'
       = Simplify.env.Downwards_acc.update_denv
           (Simplify.env.Downwards_acc.update_flow_acc
              (Simplify.env.Downwards_acc.update_continuation_uses_env
                 (da_text X dacc) cue)
              fa)
           denv'.

(* Of the environment [te'] that the meet of an arm answers: if it returns a
   machine width, the width is 64 bits; for every reading of [te'] and of the
   arm's [Apply_cont], [args_of_kinds] holds for the parameters; and
   [fold_meets_keep] holds at every accumulator of [run_accumulator]. *)
Definition arm_answer_ok (R : readings) (X : expr_readings)
    (S : switch_readings) (dacc : DA.t)
    (metadata_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
    (arm : Simplify.decl.Switch_arm.t) (te' : T.Typing_env.t) : Prop :=
  (* CR-someday mshinwell: This conjunct leaves out runs whose machine width
     is not 64 bits. *)
  if_returns (T.Typing_env.machine_width te')
    (fun w =>
       w = Simplify.decl.Target_system.Machine_width.mk_Sixty_four)
  /\ (forall (tenv' : FlambdaTypingEnv.Typing_env.t)
        (ac_m : FlambdaApplyContExpr.apply_cont),
        env_reads R te' tenv' ->
        apply_cont_reads R X (arm_action S arm) ac_m ->
        args_of_kinds tenv' (FlambdaApplyContExpr.ac_args ac_m)
          (FlambdaTermLanguage.hm_params_kinds
             (metadata_of (arm_continuation X S arm))))
  /\ forall dacc' : DA.t,
       run_accumulator X dacc dacc' te' ->
       fold_meets_keep R X dacc' (arm_action S arm).

(* [arm_answer_ok] holds of every environment that the meet of an arm
   answers: the meet, in the typing environment of [dacc], of the type that
   [simplify_simple] gives the scrutinee with the type of the arm's number. *)
Definition arms_run_ok (R : readings) (X : expr_readings)
    (S : switch_readings) (dacc : DA.t)
    (sw : Simplify.decl.Flambda.Switch.t)
    (metadata_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
    : Prop :=
  if_returns
    (Simplify.decl.Simplify_simple.simplify_simple dacc
       (fst (switch_parts S sw)) Simplify.decl.Name_mode.normal)
    (fun p =>
       if_returns (DA.typing_env dacc)
         (fun te =>
            forall arm,
              In arm (ti_bindings S _ (snd (switch_parts S sw))) ->
              if_returns (T.this_naked_immediate (fst arm))
                (fun shape =>
                   if_returns (T.meet te (fst p) shape)
                     (fun r =>
                        match r with
                        | Simplify.decl.Or_bottom.Bottom => True
                        | Simplify.decl.Or_bottom.Ok (_, te') =>
                          arm_answer_ok R X S dacc metadata_of (snd arm) te'
                        end)))).

Definition simplify_switch_down_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings),
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    simples R -> library -> switches R X S ->
    forall name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name,
      environments R name_of (subkind_of X) ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop),
      good_meet_valued good -> good_kept_by_meets good ->
      forall (Q : Simplify.decl.Simplified_expr.t * DA.t -> Prop)
        (dacc : DA.t) (sw : Simplify.decl.Flambda.Switch.t)
        (s_m : FlambdaIdentifiers.simple)
        (arms_m : list (Z * FlambdaApplyContExpr.apply_cont))
        (tenv : FlambdaTypingEnv.Typing_env.t)
        (old : Simplify.decl.Continuation.t ->
               list (FlambdaTypingEnv.Typing_env.t
                     * list FlambdaIdentifiers.simple))
        (metadata_of :
           Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
        (down_to_up :
           Simplify.decl.Simplify_common.down_to_up
             Simplify.decl.Simplified_expr.t),
        accumulator_reads R dacc tenv ->
        FlambdaMeetSpec.typing_env_fits tenv ->
        (* CR-someday mshinwell: This premise leaves out environments in
           which a type has an extension with an equation. The contract
           [meet_kept] requires [no_extensions]. *)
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
        (forall k, uses_read R X dacc k (old k)) ->
        (forall arm,
           In arm (ti_bindings S _ (snd (switch_parts S sw))) ->
           arity_recorded_as X dacc (arm_continuation X S (snd arm))
             (metadata_of (arm_continuation X S (snd arm)))) ->
        arms_run_ok R X S dacc sw metadata_of ->
        (forall (dacc' : DA.t) (se : Simplify.decl.Simplified_expr.t),
           (forall k : Simplify.decl.Continuation.t,
              exists new,
                uses_read R X dacc' k (new ++ old k)
                /\ FlambdaModelExitsSpec.exits_shown good tenv
                     (FlambdaTermLanguage.Switch s_m arms_m) (cont_of X k)
                     (metadata_of k) new) ->
           switch_described R X S good tenv s_m arms_m se ->
           if_returns (down_to_up dacc' se) Q) ->
        if_returns
          (Simplify.Simplify_switch_expr.simplify_switch dacc sw
             down_to_up)
          Q.
