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


(* THE PROOF OF THE STATEMENT OF SimplifyApplyContDownCallsSpec.v: THE
   WALK OF [simplify_apply_cont] ON THE WAY DOWN, IN THE FORM OF THE
   STATES.

   [apply_cont_down_states]: the theorem of
   [apply_cont_down_states_statement]. THE PROOF WALKS THE TEXT CALL BY
   CALL, each call by a lemma that it keeps the states of record (the
   lemmas [k_ac_args] to [k_simplified_apply_cont] of
   SimplifyApplyContCorrectProofs.v: each call is of the list of
   record), with the tactics of the walk (SimplifyStatesProofs.v):
   - the arguments and [S.simplify_simples]: the nest
     [apply_cont_down_calls] gives [simples_calls] at the state of the
     call, and [simplify_simples_read_states]
     (SimplifySimplesReadStatesProofs.v) gives what the call returns,
     with the contract of text that the group [texts] gives
     ([texts_give_simplify_simples_text_claim]);
   - [apply_cont_use_kind]: kept ([k_use_kind]); nothing is asked of
     what it answers;
   - [DA.denv], the continuation and the record of the use: the nest
     gives [record_use_calls] at the state of the call, and
     [record_use_states] (SimplifyRecordUseStatesProofs.v) gives the
     uses after, with [readings_follow_type_env]
     (SimplifyStatesProofs.v);
   - [DA.map_flow_acc] and the five calls after it: kept; of them the
     proof takes what the landed walk takes ([da_map_flow_acc],
     [ac_with_debuginfo], [se_simplified_apply_cont]);
   - the end: [uses_after_wide] and the three facts that the rest
     [down_to_up] is given, as in the proof of
     [simplify_apply_cont_core_kept_wide]
     (SimplifyApplyContCorrectProofs.v).

   NOTHING IS ASSUMED BY THIS FILE: each premise is a premise of the
   statement. The theorem shows nothing of the compiler beyond it.
   The head of SimplifyApplyContDownCallsSpec.v lists the premises
   and what may not hold of the compiler, as far as it is known.

   WHERE THE TEXT IS FROM. The opening, the readings of the calls and
   the end follow the proof of [simplify_apply_cont_core_kept_wide].
   The walk of the calls follows the proof of [apply_cont_text_keeps],
   using its lemmas (both proofs are in
   SimplifyApplyContCorrectProofs.v). These parts are put in the form
   of the states. No function of the compiler is transcribed in this
   file. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaMeetSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env SimplifyPort.env.Continuation_uses
  SimplifyPort.env.One_continuation_use.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifySimpleSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyApplyContSpec SimplifyApplyContProofs
  FlambdaModelExitsSpec FlambdaModelExitsProofs
  SimplifyApplyContWithinSpec SimplifyApplyContWithinProofs
  SimplifyExprFormsSpec SimplifyApplyContCorrectProofs SimplifyStatesSpec
  SimplifyStatesProofs SimplifyCodesDecl SimplifyReachedSpec
  SimplifySimplesCallsPortSpec SimplifySimplesReadStatesSpec
  SimplifySimplesReadStatesProofs SimplifyFoldLeftMap2TextSpec
  SimplifyFoldMeetsStatesSpec SimplifyRecordUseStatesSpec
  SimplifyRecordUseStatesProofs SimplifyApplyContDownCallsSpec.
Import ListNotations.
From SimplifyPortAgainstModel Require SimplifyApplyClausesSpec.

Theorem apply_cont_down_states : apply_cont_down_states_statement.
Proof.
  intros starts R X good T C A S AC L NM FR MT2 LR RF Hsv Hkept CUK CPH Q
    dacc ac ac_m tenv old kinds down_to_up kept Htrans Hkrec Hkflow Hacc
    Hfits Hac Hmem Hold Harity Hak s0 Hok0 Hheld Hnest Hdown n.
  pose proof (ac_Lr starts) as Lr.
  held_split Lr.
  destruct Harity as (arity & Hcmap & Hkinds).
  pose proof (accumulator_text_env R X T dacc tenv s0 Hacc) as Henv.
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X ac) as [[cont args0] trap] eqn:Hparts.
  destruct Hac as (Hk & Hargs0 & Htrap).
  cbn [fst snd] in Hcmap, Hdown.
  unfold apply_cont_down_calls in Hnest.
  unfold SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont.
  walk2 Lr (k_ac_args starts ac)
    with (rat_ret _ _ _ (ac_get_args X A ac)) and Hnest as a s1 Ha Hn1.
  rewrite Hparts in Ha. cbn in Ha. subst a.
  destruct Hn1 as [Hsc Hn2]. cbv beta.
  walk2 Lr (k_simplify_simples starts dacc args0)
    with (simplify_simples_read_states starts (fun _ => R) RF NM FR
            (texts_give_simplify_simples_text_claim X T) dacc args0 tenv
            (map fst kinds))
    and Hn2 as res s2 Hres Hn3.
  destruct (Hres _ Hargs0 Hmem Hak)
    as (args_m' & Hargs & Hcan & Htys & Hfk & Hmemc).
  assert (Hok2 : ok (record_states starts) s2) by assumption.
  assert (Hhres : held (record_states starts) s2 res) by assumption.
  destruct (h_simples starts s2 res Hok2 Hhres) as [Hhargs Hhtys].
  pose proof (h_apply_cont_expr starts s2 Hok2) as Hctx.
  destruct res as [args tys].
  cbn [SimplifyPort.decl.Simplify_simple.simples
         SimplifyPort.decl.Simplify_simple.simple_tys] in *.
  cbv beta iota.
  walk Lr (k_use_kind starts
             SimplifyPort.decl.Simplify_common.Apply_cont_expr ac)
    as use_kind s3.
  cbv beta.
  walk2 Lr (k_denv starts dacc)
    with (rat_ret _ _ _ (text_da_denv X T dacc)) and Hn3 as denv s4 Hd Hn4.
  subst denv. cbv beta.
  walk2 Lr (k_ac_continuation starts ac)
    with (rat_ret _ _ _ (ac_get_continuation X A ac)) and Hn4
    as k0 s5 Hk0 Hruc.
  rewrite Hparts in Hk0. cbn in Hk0. subst k0. cbv beta.
  walk2 Lr (k_record_use starts dacc cont use_kind _ tys)
    with (record_use_states starts (fun _ => R) X good T C L
            (readings_follow_type_env _ _ RF) MT2 LR Hsv Hkept CUK CPH dacc
            cont use_kind _ tys tenv args_m' kinds)
    and (Hkrec dacc cont use_kind _ tys) as p s6 Hrec Hk1.
  destruct (Hrec Henv Hfits Htys Hfk Hmemc
              (ex_intro _ arity (conj Hcmap Hkinds)))
    as (Helse & cu' & u & tenv_u & Hhere & Huses & Hu & Hchain).
  destruct p as [dacc1 id]. held_split Lr. cbn [fst snd] in *.
  cbv beta iota zeta.
  walk2 Lr (k_map_flow starts dacc1 ac id args)
    with (da_map_flow_acc X T dacc1 _) and (Hkflow dacc1 _)
    as dacc2 s7 Hcu2 Hk2.
  cbv beta.
  walk Lr (k_ac_debuginfo starts ac) as dbg s8. cbv beta.
  walk Lr (k_denv starts dacc2) as denv2 s9. cbv beta.
  walk Lr (k_add_debuginfo starts denv2 dbg) as dbg2 s10. cbv beta.
  walk Lr (k_with_debuginfo starts ac dbg2)
    with (ac_with_debuginfo X A ac dbg2) as ac' s11 Hac'.
  cbv beta.
  walk Lr (k_simplified_apply_cont starts ac' args id)
    with (se_simplified_apply_cont X S ac' args id) as se s12 Hse.
  cbv beta.
  apply Hdown; [assumption | stays_chain Lr | held_solve Lr | | | ].
  - intros k.
    assert (Helse2 : forall k', k' <> cont ->
              cmap_find X _ (cuses X dacc2) k'
              = cmap_find X _ (cuses X dacc) k').
    { intros k' Hk'. rewrite Hcu2. exact (Helse k' Hk'). }
    rewrite <- Hcu2 in Hhere.
    destruct (uses_after_wide R X C dacc dacc2 cont cu' u (tenv_u, args_m')
                old Helse2 Hhere Huses Hu Hold k)
      as (new & Hnew & Hne & Heq).
    exists new. split; [exact Hnew | split; [exact Hne | ]].
    intros E. exists tenv_u, args_m'. split; [exact (Heq E) | ].
    split; [exact Hcan | exact Hchain].
  - exact (Htrans dacc dacc1 dacc2 Hk1 Hk2).
  - exists ac', args, id. split; [exact Hse | ].
    split.
    + unfold apply_cont_reads. rewrite Hac', Hparts. auto.
    + exists args_m'. auto.
Qed.
