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


(* THE PROOFS OF THE STATEMENTS OF SimplifyAliasSubkindCallsPortSpec.v.

   - The two [_iff] statements: each instance of a form over a
     machine is the premise in the form of the states, by the law of
     SimplifyStatesProofs.v that says so of [later_ok]; the proofs
     repeat that of [port_meet_witness_calls_iff]
     (SimplifyMeetClaimsCallsPortProofs.v).
   - From a group to its premise: the forms are opened ([later_ok],
     [wp]) and the cases of the run of the call are taken; at a
     return, the field of the group is used at the state of the call.
   - The converses: the same steps the other way; a premise is taken
     at the state of the call itself, which stays to itself.

   No function of the compiler is transcribed in this file. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Alloc_mode Flambda2_types Flambda_kind Name
  Or_bottom Target_system.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Import SimplifyTypingEnvContractsSpec
  SimplifyReadingsSpec SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStatesProofs SimplifyMachineReadingsSpec
  SimplifyEnvironmentsMachineSpec SimplifyEnvironmentsPortSpec
  SimplifyAliasSubkindCallsSpec SimplifyAliasSubkindCallsPortSpec.

Theorem port_meet_alias_left_calls_iff : port_meet_alias_left_calls_iff_statement.
Proof.
  intros St Rs te ty1 ty2 s0. apply iff_sym.
  pose (cx := dcode_of (T.Typing_env.t * T.t * T.t)).
  exact
    (port_later_ok_iff St s0 cx _ (te, ty1, ty2) _ _ _
       (fun _ _ _ => iff_refl _)).
Qed.

Theorem port_subkind_type_witness_calls_iff : port_subkind_type_witness_calls_iff_statement.
Proof.
  intros St Rs subkind_of alloc_mode ks s0. apply iff_sym.
  pose
    (cx :=
       dcode_of
         (option SimplifyPort.decl.Alloc_mode.For_types.t
          * SimplifyPort.decl.Target_system.Machine_width.t
          * K.With_subkind.t)).
  exact
    (port_later_ok_iff St s0 cx _
       (alloc_mode,
        SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four, ks)
       _ _ _ (fun _ _ _ => iff_refl _)).
Qed.

Theorem meet_kept_claims_give_alias_left_calls : meet_kept_claims_give_alias_left_calls_statement.
Proof.
  intros St Rs HK te ty1 ty2 s0.
  unfold meet_alias_left_calls, later_ok, if_returns_okp.
  intros n s Hok _ Hheld.
  pose proof
    (fun tenv t1 t2 =>
       meet_alias_left_ok St Rs HK te ty1 ty2 tenv t1 t2 n s Hok Hheld) as W.
  unfold wp, ends in *.
  destruct (Port_monad.run (T.meet te ty1 ty2) n s) as [r s' | e s' | ];
    [ | exact I | exact I].
  intros tenv t1 t2 Hasked s_m ty te' Hal Hmem Ea.
  exact (W tenv t1 t2 Hasked s_m ty te' Hal Hmem Ea).
Qed.

Theorem meet_alias_left_calls_give_field : meet_alias_left_calls_give_field_statement.
Proof.
  intros St Rs Hrefl H te ty1 ty2 tenv t1 t2 n s Hok Hheld.
  pose proof (H te ty1 ty2 s n s Hok (Hrefl s) Hheld) as W.
  unfold wp, ends in *.
  destruct (Port_monad.run (T.meet te ty1 ty2) n s) as [r s' | e s' | ];
    [ | exact I | exact I].
  intros Hasked s_m ty te' Hal Hmem Ea.
  exact (W tenv t1 t2 Hasked s_m ty te' Hal Hmem Ea).
Qed.

Theorem subkind_claims_give_calls : subkind_claims_give_calls_statement.
Proof.
  intros St Rs subkind_of HS alloc_mode ks s0.
  unfold subkind_type_witness_calls, later_ok, if_returns_okp.
  intros n s Hok _ Hheld.
  pose proof
    (fun k sk Hks =>
       subkind_type_witness_ok St Rs subkind_of HS alloc_mode ks k sk Hks n s
         Hok Hheld) as W.
  unfold wp, ends in *.
  destruct
    (Port_monad.run
       (T.unknown_with_subkind alloc_mode
          SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four ks)
       n s)
    as [ty s' | e s' | ]; [ | exact I | exact I].
  intros k sk Hks. exact (W k sk Hks).
Qed.

Theorem subkind_calls_give_claims : subkind_calls_give_claims_statement.
Proof.
  intros St Rs subkind_of Hrefl H. constructor.
  intros alloc_mode ks k sk Hks n s Hok Hheld.
  pose proof (H alloc_mode ks s n s Hok (Hrefl s) Hheld) as W.
  unfold wp, ends in *.
  destruct
    (Port_monad.run
       (T.unknown_with_subkind alloc_mode
          SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four ks)
       n s)
    as [ty s' | e s' | ]; [ | exact I | exact I].
  exact (W k sk Hks).
Qed.

Print Assumptions port_meet_alias_left_calls_iff.
Print Assumptions port_subkind_type_witness_calls_iff.
Print Assumptions meet_kept_claims_give_alias_left_calls.
Print Assumptions meet_alias_left_calls_give_field.
Print Assumptions subkind_claims_give_calls.
Print Assumptions subkind_calls_give_claims.
