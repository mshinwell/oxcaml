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

(* The theorem here, proved in SimplifySwitchWithinProofs.v, is about the way
   down of a [Switch], [simplify_switch] (Simplify_switch_expr.v). README.md
   explains the terms reading, accumulator, the way down, asks, Rocq text of
   Simplify, [good] and [exits_shown]. This file follows no file of the
   compiler.

   The theorem has the conclusion and the premises of
   [simplify_switch_down_statement] (SimplifySwitchSpec.v), except that its
   premise on [down_to_up] is asked only at an accumulator [dacc'] and data
   [se] such that:
   - for each continuation [k], the uses of [k] in [dacc'] have the reading
     [new ++ old k] ([uses_read]) for a list [new] that shows the exits of
     the [Switch] by [k] at [within_all good outers] ([exits_shown_all],
     FlambdaModelExitsSpec.v), for every list [outers] of outer places, each
     a typing environment with a valuation, that [outers_known] admits;
   - the environment of each use of [new] keeps [tenv] ([uses_know]);
   - [kept dacc dacc'] holds;
   - [switch_described] holds of [se].
   It also takes six premises on a relation [kept] between accumulators.

   The model's rules for a [Let_cont] ask the exits of its body at
   [within good tenv vars] for every [vars], which
   [exits_shown_all_within_statement] gives from [exits_shown_all]. After the
   body of a [Let_cont], the Rocq text of Simplify uses the accumulator that
   the body hands on; [kept] says what a [Switch] keeps of it. *)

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
  Target_system Simplify_simple Continuation_use_kind Downwards_env
  Downwards_acc Are_lifting_conts.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env
  Simplify.env.Continuation_uses_env.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  SimplifyExprFormsSpec.
From SimplifyAgainstModel Require Export SimplifySwitchSpec.
Import ListNotations.

(* [kept] relates [dacc] to the accumulator that [DA.with_denv] gives when
   the environment of [dacc] is given the typing environment [te']. *)
Definition env_given_kept (dacc : DA.t) (te' : T.Typing_env.t)
    (kept : DA.t -> DA.t -> Prop) : Prop :=
  if_returns (Simplify.decl.Downwards_acc.denv dacc)
    (fun denv =>
       if_returns (Simplify.decl.Downwards_env.with_typing_env denv te')
         (fun denv' =>
            if_returns (Simplify.decl.Downwards_acc.with_denv dacc denv')
              (fun dacc' => kept dacc dacc'))).

(* As in [arms_run_ok] (SimplifySwitchSpec.v): at every typing environment
   [te'] that the meet of an arm answers, [env_given_kept] holds. The branch
   of a single arm gives [dacc] such an environment. *)
Definition arm_env_kept (R : readings) (X : expr_readings)
    (S : switch_readings) (dacc : DA.t)
    (sw : Simplify.decl.Flambda.Switch.t)
    (kept : DA.t -> DA.t -> Prop) : Prop :=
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
                          env_given_kept dacc te' kept
                        end)))).

(* [dacc'] is [dacc] with any continuation uses of the same arities and any
   flow. This includes the accumulator from which the run chooses whether to
   specialize, as the calls that record the uses of the arms change only
   those fields. *)
Definition choosing_accumulator (X : expr_readings) (dacc dacc' : DA.t)
    : Prop :=
  exists (cue : Simplify.decl.Continuation_uses_env.t)
    (fa : Simplify.decl.Flow.Acc.t),
    Simplify.env.Continuation_uses_env.continuation_arities
      (cue_text X cue)
    = Simplify.env.Continuation_uses_env.continuation_arities
        (cue_of X dacc)
    /\ da_text X dacc'
       = Simplify.env.Downwards_acc.update_flow_acc
           (Simplify.env.Downwards_acc.update_continuation_uses_env
              (da_text X dacc) cue)
           fa.

(* Where [decide_continuation_specialization] answers [Specialized] for [sw],
   the scrutinee from [simplify_simple] and a [choosing_accumulator], the three
   calls of that branch (lines 1729 to 1738) keep [kept] from any input. *)
Definition specialized_kept (R : readings) (X : expr_readings)
    (S : switch_readings) (dacc : DA.t)
    (sw : Simplify.decl.Flambda.Switch.t)
    (kept : DA.t -> DA.t -> Prop) : Prop :=
  if_returns
    (Simplify.decl.Simplify_simple.simplify_simple dacc
       (fst (switch_parts S sw)) Simplify.decl.Name_mode.normal)
    (fun p =>
       forall dacc' : DA.t,
         choosing_accumulator X dacc dacc' ->
         if_returns
           (Simplify.Simplify_switch_expr
              .decide_continuation_specialization dacc' sw (snd p))
           (fun r =>
              match r with
              | Simplify.Simplify_switch_expr.Specialized _ _ =>
                (forall (d : DA.t) (cost : int),
                   if_returns
                     (Simplify.decl.Downwards_acc
                        .decrease_continuation_lifting_budget d cost)
                     (fun d' => kept d d'))
                /\ (forall (d : DA.t)
                      (a : Simplify.decl.Are_lifting_conts.t),
                      if_returns
                        (Simplify.decl.Downwards_acc
                           .with_are_lifting_conts d a)
                        (fun d' => kept d d'))
                /\ (forall (d : DA.t)
                      (cont : Simplify.decl.Continuation.t),
                      if_returns
                        (Simplify.decl.Downwards_acc
                           .add_continuation_to_specialize d cont)
                        (fun d' => kept d d'))
              | _ => True
              end)).

(* [kept] is any relation between accumulators with the six premises that
   follow it; [fun _ _ => True] has them. *)
Definition simplify_switch_down_within_statement : Prop :=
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
           (f : Simplify.decl.Flow.Acc.t ->
                M Simplify.decl.Flow.Acc.t),
           if_returns (Simplify.decl.Downwards_acc.map_flow_acc d f)
             (fun d' => kept d d')) ->
        arm_env_kept R X S dacc sw kept ->
        (* CR-someday mshinwell: For the relation that the step of a
           [Let_cont] takes, this premise fails where the [Switch]
           specializes: there DA.with_are_lifting_conts changes the answer
           about lifting from [Analyzing] to [Lifting_out_of]
           (Simplify_switch_expr.v, lines 1476 to 1482 and 1733 to 1736;
           simplify/are_lifting_conts.ml, line 37). *)
        specialized_kept R X S dacc sw kept ->
        accumulator_reads R dacc tenv ->
        FlambdaMeetSpec.typing_env_fits tenv ->
        (* CR-someday mshinwell: This premise leaves out typing environments
           in which a type has an extension with an equation; no contract
           says what the meet of an arm keeps there ([meet_kept]). *)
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
                /\ FlambdaModelExitsSpec.exits_shown_all good tenv
                     (FlambdaTermLanguage.Switch s_m arms_m) (cont_of X k)
                     (metadata_of k) new
                /\ SimplifyExprFormsSpec.uses_know tenv new) ->
           kept dacc dacc' ->
           switch_described R X S good tenv s_m arms_m se ->
           if_returns (down_to_up dacc' se) Q) ->
        if_returns
          (Simplify.Simplify_switch_expr.simplify_switch dacc sw
             down_to_up)
          Q.
