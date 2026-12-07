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


(* CR mshinwell: [apply_cont_down_calls] asks four selected calls of
   the text of [simplify_apply_cont] (Simplify_apply_cont_expr.v 248,
   249, 257 and 258; simplify/simplify_apply_cont_expr.ml 178, 186
   and 185), in their order in that Rocq text: [AC.args], then
   [S.simplify_simples] on the arguments answered, then [DA.denv]
   and [AC.continuation]; and, from the state after, what
   [record_use_calls] (SimplifyRecordUseStatesSpec.v) asks of the
   record of the use (259; 184). The intervening call of
   [apply_cont_use_kind] (252; 181) is not asked by this nest.
   It is a predicate of these proofs (a nest of [later_ok]), and not
   a transcription of that text as a function (PROVENANCE.md has
   the row). This file has the MIT header of an original file: are
   more credits owed? *)

(* The theorem here, proved in SimplifyApplyContDownCallsProofs.v, is about
   [simplify_apply_cont] (Simplify_apply_cont_expr.v lines 243 to 277;
   simplify/simplify_apply_cont_expr.ml lines 176 to 199). README.md
   explains the terms reading, contract, model, Rocq text of Simplify and
   accumulator.

   [apply_cont_down_states_statement] is the statement of the lemma
   [simplify_apply_cont_core_kept_wide] (SimplifyApplyContCorrectProofs.v)
   in the form of the states of SimplifyStatesSpec.v. In
   [record_states starts], [ok] holds at each given start and at states
   reached from those starts by any sequence of listed calls on held inputs.
   It starts from a state [s0] that satisfies [ok] and
   holds ([held]) the accumulator and the [Apply_cont], with one reading [R]
   at every state. It assumes [apply_cont_down_calls] at [s0], and two
   fields of [simples] as [normal_mode_claim] and [fold_right_text_claim].
   It also assumes [fold_left_map2_text_claim],
   [list_rev_claim], [readings_follow], [cue_update_keeps] and
   [cue_parts_held].

   It concludes: if the rest [down_to_up] ends in [Q s0] from every state
   that comes after [s0] ([stays]) under the conditions given below, so does
   [simplify_apply_cont] from [s0], at every fuel: where the run returns,
   [Q s0] holds of the value and the state after. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaBindingTime FlambdaTypingEnvRefinementSpec
  FlambdaTypingEnvKindedSpec FlambdaTypeMeaningSpec FlambdaMeetSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_cont_expr.
From Simplify.decl Require Apply_cont_expr Continuation
  Continuation_use_kind Downwards_acc Downwards_env Flambda Flambda2_types
  Flow Simplified_expr Simplify_common Simplify_simple.
From SimplifyAgainstModel Require SimplifyApplyClausesSpec.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec.
From SimplifyAgainstModel Require Export SimplifyReadingsSpec
  SimplifyExprReadingsSpec SimplifyExprContractsSpec
  SimplifyAccumulatorContractsSpec SimplifyApplyContSpec SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec
  SimplifySimplesCallsPortSpec SimplifyFoldLeftMap2TextSpec
  SimplifyFoldMeetsStatesSpec SimplifyRecordUseStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The calls of the walk                                                 *)
(* ======================================================================== *)

(* A premise on the calls of [simplify_apply_cont], in the order of the
   text (Simplify_apply_cont_expr.v lines 246 to 260). Each [later_ok] asks
   its call from every state that satisfies [ok], holds the call's input and
   comes after its anchor: [s0] for [AC.args], and for each later call the
   state where the call before it returned. Where [AC.args] returns, the
   calls of [simplify_simple0] on the arguments are as [simples_calls] asks
   for [tenv]. Where [S.simplify_simples], [DA.denv] and [AC.continuation]
   return, the calls that record the use are as [record_use_calls] asks, of
   the types that [S.simplify_simples] returned. No statement of this folder
   gives this premise at a call of [simplify_apply_cont] in a run of the
   compiler. *)
Definition apply_cont_down_calls (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (dacc : Simplify.decl.Downwards_acc.t)
    (ac : Simplify.decl.Flambda.Apply_cont.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 ac (Simplify.decl.Flambda.Apply_cont.args ac)
    (fun _ args s1 =>
       simples_calls St Rs dacc args tenv s1
       /\ later_ok St s1 (dacc, args)
            (Simplify.decl.Simplify_simple.simplify_simples dacc args)
            (fun _ res s2 =>
               later_ok St s2 dacc (Simplify.decl.Downwards_acc.denv dacc)
                 (fun _ denv s3 =>
                    later_ok St s3 ac
                      (Simplify.decl.Flambda.Apply_cont.continuation ac)
                      (fun _ k s4 =>
                         record_use_calls St Rs X dacc k denv
                           (Simplify.decl.Simplify_simple.simple_tys res)
                           s4)))).

(* ======================================================================== *)
(* 2. The walk in the form of the states                                    *)
(* ======================================================================== *)

(* The theorem assumes that [kept], a relation between accumulators, is
   transitive and holds between the accumulator given to
   [DA.record_continuation_use] or [DA.map_flow_acc] and the one returned.

   It assumes that the rest [down_to_up] ends in [Q s0] from every state
   [s1] that satisfies [ok], comes after [s0] ([stays]; [s1] may be [s0])
   and holds [dacc'] and [se], under three conditions. First, a reading of
   the uses of [dacc'] adds to [old] one use of the continuation of the
   [Apply_cont], whose arguments [args_m'] are canonical in [tenv] for the
   arguments of [ac_m]; [meets_chain] relates [tenv] to the use's
   environment for [args_m'] and [kinds] ([meets_chain_is_met_chain] shows
   it equivalent to [met_chain] of the lemma). Second, [kept dacc dacc'] holds.
   Third, the call and arguments in [se] satisfy [apply_cont_described]
   with [ac_m]. *)
(* CR-someday mshinwell: [apply_cont_down_states_statement]: no [Apply_cont]
   case of the induction over a term in this folder is stated with its premises,
   as [simplify_switch_down_calls_statement] (SimplifySwitchDownCallsCaseSpec.v)
   is for a [Switch]. *)
Definition apply_cont_down_states_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop),
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    library ->
    normal_mode_claim -> fold_right_text_claim ->
    fold_left_map2_text_claim -> list_rev_claim ->
    readings_follow (record_states starts) (fun _ => R) ->
    good_meet_valued good -> good_kept_by_meets good ->
    cue_update_keeps (record_states starts) ->
    cue_parts_held (record_states starts) X ->
    forall (Q : ocaml_state ->
                Simplify.decl.Simplified_expr.t
                * Simplify.decl.Downwards_acc.t ->
                ocaml_state -> Prop)
      (dacc : Simplify.decl.Downwards_acc.t)
      (ac : Simplify.decl.Apply_cont_expr.t)
      (ac_m : FlambdaApplyContExpr.apply_cont) (tenv : FlambdaTypingEnv.Typing_env.t)
      (old : Simplify.decl.Continuation.t ->
             list (FlambdaTypingEnv.Typing_env.t * list FlambdaIdentifiers.simple))
      (kinds : list (FlambdaKind.flambda_kind
                     * FlambdaKind.param_subkind))
      (down_to_up :
         Simplify.decl.Simplify_common.down_to_up
           Simplify.decl.Simplified_expr.t)
      (kept : Simplify.decl.Downwards_acc.t ->
              Simplify.decl.Downwards_acc.t -> Prop),
      (forall d1 d2 d3 : Simplify.decl.Downwards_acc.t,
         kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
      (forall (d : Simplify.decl.Downwards_acc.t)
         (cont : Simplify.decl.Continuation.t)
         (kind : Simplify.decl.Continuation_use_kind.t)
         (denv : Simplify.decl.Downwards_env.t)
         (tys : list Simplify.decl.Flambda2_types.t),
         if_returns
           (Simplify.decl.Downwards_acc.record_continuation_use d cont
              kind denv tys)
           (fun r => kept d (fst r))) ->
      (forall (d : Simplify.decl.Downwards_acc.t)
         (f : Simplify.decl.Flow.Acc.t -> M Simplify.decl.Flow.Acc.t),
         if_returns (Simplify.decl.Downwards_acc.map_flow_acc d f)
           (fun d' => kept d d')) ->
      accumulator_reads R dacc tenv ->
      FlambdaMeetSpec.typing_env_fits tenv ->
      apply_cont_reads R X ac ac_m ->
      Forall
        (fun arg_m =>
           FlambdaTypingEnv.Typing_env.mem_simple
             (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
           = true)
        (FlambdaApplyContExpr.ac_args ac_m) ->
      (forall k, SimplifyApplyClausesSpec.uses_read_wide R X dacc k (old k)) ->
      arity_recorded X dacc (fst (fst (ac_parts X ac))) kinds ->
      args_of_kinds tenv (FlambdaApplyContExpr.ac_args ac_m) (map fst kinds) ->
      forall s0 : ocaml_state,
        ok (record_states starts) s0 ->
        held (record_states starts) s0 (dacc, ac) ->
        apply_cont_down_calls (record_states starts) (fun _ => R) X dacc ac
          tenv s0 ->
        (forall (s1 : ocaml_state)
           (dacc' : Simplify.decl.Downwards_acc.t)
           (se : Simplify.decl.Simplified_expr.t) (n : nat),
           ok (record_states starts) s1 ->
           stays (record_states starts) s0 s1 ->
           held (record_states starts) s1 (dacc', se) ->
           (forall k,
              exists new,
                SimplifyApplyClausesSpec.uses_read_wide R X dacc' k
                  (new ++ old k)
                /\ (k <> fst (fst (ac_parts X ac)) -> new = [])
                /\ (k = fst (fst (ac_parts X ac)) ->
                    exists tenv_u args_m',
                      new = [(tenv_u, args_m')]
                      /\ Forall2
                           (FlambdaTypingEnvRefinementSpec.canonical_in_terms
                              tenv)
                           (FlambdaApplyContExpr.ac_args ac_m) args_m'
                      /\ meets_chain good tenv tenv_u args_m' kinds)) ->
           kept dacc dacc' ->
           (exists ac' args id,
              is_simplified_apply_cont X se ac' args id
              /\ apply_cont_described R X tenv ac_m ac' args) ->
           wp (down_to_up dacc' se) (Q s0) any_exn n s1) ->
        forall n : nat,
          wp
            (Simplify.Simplify_apply_cont_expr.simplify_apply_cont dacc ac
               down_to_up)
            (Q s0) any_exn n s0.
