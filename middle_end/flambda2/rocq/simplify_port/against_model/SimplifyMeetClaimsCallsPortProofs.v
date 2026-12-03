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


(* THE PROOFS OF THE STATEMENTS OF SimplifyMeetClaimsCallsPortSpec.v.

   - [port_meet_witness_calls_iff], [port_meet_bottom_calls_iff]:
     each instance of a form over a machine is the premise in the
     form of the states, by the law of SimplifyStatesProofs.v that
     says so of [later_ok]; the proofs repeat that of
     [port_meet_terms_calls_iff] (SimplifyTermsCallsPortProofs.v).
   - [meet_claims_give_calls]: the forms are opened ([later_ok],
     [wp]) and the cases of the run of the call are taken; at a
     return, the field of the group is used at the state of the call
     and at the readings given.
   - [meet_calls_give_claims]: the same steps the other way; a
     premise is taken at the state of the call itself, which stays
     to itself.

   No function of the compiler is transcribed in this file. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Flambda2_types Name Or_bottom.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Import SimplifyTypingEnvContractsSpec
  SimplifyReadingsSpec SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStatesProofs SimplifyMachineReadingsSpec
  SimplifyEnvironmentsMachineSpec SimplifyEnvironmentsPortSpec
  SimplifyMeetClaimsCallsSpec SimplifyMeetClaimsCallsPortSpec.

Theorem port_meet_witness_calls_iff : port_meet_witness_calls_iff_statement.
Proof.
  intros St Rs te ty1 ty2 s0. apply iff_sym.
  pose (cx := dcode_of (T.Typing_env.t * T.t * T.t)).
  exact
    (port_later_ok_iff St s0 cx _ (te, ty1, ty2) _ _ _
       (fun _ _ _ => iff_refl _)).
Qed.

Theorem port_meet_bottom_calls_iff : port_meet_bottom_calls_iff_statement.
Proof.
  intros St Rs te ty1 ty2 s0. apply iff_sym.
  pose (cx := dcode_of (T.Typing_env.t * T.t * T.t)).
  exact
    (port_later_ok_iff St s0 cx _ (te, ty1, ty2) _ _ _
       (fun _ _ _ => iff_refl _)).
Qed.

Theorem meet_claims_give_calls : meet_claims_give_calls_statement.
Proof.
  intros St Rs HM te ty1 ty2 s0. split.
  - unfold meet_witness_calls, later_ok, if_returns_okp.
    intros n s Hok _ Hheld.
    pose proof
      (fun tenv t1 t2 =>
         meet_witness_ok St Rs HM te ty1 ty2 tenv t1 t2 n s Hok Hheld) as W.
    unfold wp, ends in *.
    destruct (Port_monad.run (T.meet te ty1 ty2) n s) as [r s' | e s' | ];
      [ | exact I | exact I].
    intros tenv t1 t2 Hasked ty te' Ea. exact (W tenv t1 t2 Hasked ty te' Ea).
  - unfold meet_bottom_calls, later_ok, if_returns_okp.
    intros n s Hok _ Hheld.
    pose proof
      (fun tenv t1 t2 =>
         meet_bottom_ok St Rs HM te ty1 ty2 tenv t1 t2 n s Hok Hheld) as W.
    unfold wp, ends in *.
    destruct (Port_monad.run (T.meet te ty1 ty2) n s) as [r s' | e s' | ];
      [ | exact I | exact I].
    intros tenv t1 t2 Hasked Ea. exact (W tenv t1 t2 Hasked Ea).
Qed.

Theorem meet_calls_give_claims : meet_calls_give_claims_statement.
Proof.
  intros St Rs Hrefl H. constructor.
  - intros te ty1 ty2 tenv t1 t2 n s Hok Hheld.
    destruct (H te ty1 ty2 s) as (Hw & _).
    pose proof (Hw n s Hok (Hrefl s) Hheld) as W.
    unfold wp, ends in *.
    destruct (Port_monad.run (T.meet te ty1 ty2) n s) as [r s' | e s' | ];
      [ | exact I | exact I].
    intros Hasked ty te' Ea. exact (W tenv t1 t2 Hasked ty te' Ea).
  - intros te ty1 ty2 tenv t1 t2 n s Hok Hheld.
    destruct (H te ty1 ty2 s) as (_ & Hb).
    pose proof (Hb n s Hok (Hrefl s) Hheld) as W.
    unfold wp, ends in *.
    destruct (Port_monad.run (T.meet te ty1 ty2) n s) as [r s' | e s' | ];
      [ | exact I | exact I].
    intros Hasked Ea. exact (W tenv t1 t2 Hasked Ea).
Qed.

Print Assumptions port_meet_witness_calls_iff.
Print Assumptions port_meet_bottom_calls_iff.
Print Assumptions meet_claims_give_calls.
Print Assumptions meet_calls_give_claims.
