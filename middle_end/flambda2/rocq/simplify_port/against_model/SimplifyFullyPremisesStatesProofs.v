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


(* THE PROOFS OF THE STATEMENTS OF SimplifyFullyPremisesStatesSpec.v:
   - the claim on the free names of the term that a result keeps and
     the landed group ([result_names_ok_iff]);
   - the landed premise on what the caller keeps gives the premise
     anchored at the state of the call, for a relation that reads no
     state ([kept_by_add_variable_gives]);
   - the record of the uses of continuations has that premise
     ([uses_kept_by_binding_after]): [DA.add_variable] keeps the
     record of the uses at one reading, and the record of the uses
     of an accumulator held reads the same at a later state, by the
     two laws of texts;
   - each of the three premises at the machine of the text is the
     premise in the form of the states ([port_fully_premises_iff]);
   - what the result gives, read through the text, gives the landed
     [result_binds_fully] ([fully_gives_landed]).
   NOTHING HERE IS PROVED OF THE COMPILER: each theorem carries a claim
   from one way of writing it to another, or from a wider claim to a
   narrower one. NO THEOREM HERE SAYS WHAT A FUNCTION RETURNS.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env.
From SimplifyPort.decl Require Bound_name Bound_var Continuation_uses_env
  Downwards_acc Downwards_env Flambda Flambda2_types Flambda_kind Name
  Name_mode Or_invalid Simple Simplified_named Simplify_primitive_result
  Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyNamedBindsAsSpec SimplifyNamedBindsAsProofs SimplifyBindsFullySpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyStateLawsSpec SimplifyExprStateLawsSpec SimplifyMachineSpec
  SimplifyStateLawsMachineSpec SimplifyStateLawsMachineProofs
  SimplifyValueTextsStatesSpec SimplifyValueTextsStatesProofs
  SimplifyNameKindStatesSpec SimplifyNameKindStatesProofs
  SimplifyDefinitionsStatesSpec SimplifyDefinitionsStatesProofs
  SimplifyEquationClaimsPortSpec SimplifyEquationClaimsPortProofs
  SimplifyBindingStatesSpec SimplifyBindingStatesProofs
  SimplifyBindingFullyMachineSpec SimplifyBindingFullyStatesSpec
 SimplifyBindingFullyStatesProofs
  SimplifyFullyPremisesMachineSpec SimplifyFullyPremisesStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The free names of the term that a result keeps                        *)
(* ======================================================================== *)

Theorem result_names_ok_iff : result_names_ok_iff_statement.
Proof.
  intros R U. split.
  - intros HN St term try_reify dacc n s _ _.
    exact (names_of_create R U HN term try_reify dacc n s).
  - intro H. constructor. intros term try_reify dacc.
    pose (c := dcode_of (Named.t * bool * DA.t)).
    apply
      (okp_trivial_gives c _ (term, try_reify, dacc)
         (SPR.create term try_reify dacc)
         (fun r => result_names_fit R U r)).
    intros n s Hok _ Hheld.
    exact (H trivial_states term try_reify dacc n s Hok Hheld).
Qed.

(* ======================================================================== *)
(* 2. What the caller keeps                                                 *)
(* ======================================================================== *)

Theorem kept_by_add_variable_gives : kept_by_add_variable_gives_statement.
Proof.
  intros St kept dacc x s Hk ty n sb _ _ _.
  pose proof (Hk dacc x ty n sb) as H.
  unfold wp, Kit_laws.ends in H. unfold wp, Kit_laws.ends.
  destruct
    (Port_monad.run
       (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty) n sb)
    as [dacc' sb' | e sb' | ]; [ | exact I | exact I].
  intros s1 _. exact H.
Qed.

Theorem uses_kept_by_binding_after : uses_kept_by_binding_after_statement.
Proof.
  intros starts Xs dacc x s HHa HTs HFa HFc Hok Hd ty n sb Hokb Hst Hheld.
  pose proof (keeps_da_add_variable starts dacc x ty n sb Hokb Hheld) as Hc.
  pose proof (Lb starts) as L.
  unfold wp, Kit_laws.ends.
  destruct
    (Port_monad.run
       (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty) n sb)
    as [dacc' sb' | e sb' | ] eqn:E; [ | exact I | exact I].
  cbv beta iota.
  destruct (wp_returned _ _ _ n sb dacc' sb' Hc E)
    as (Hok' & Hheld' & _ & Hst').
  pose proof
    (wp_returned _ _ _ n sb dacc' sb'
       (add_variable_text_keeps_uses (Xs sb') (HTs sb') dacc x ty n sb) E)
    as Hu.
  cbv beta in Hu.
  intros s1 Hst1. unfold uses_kept_states.
  rewrite (uses_follow starts Xs HHa HFa HFc sb' s1 dacc' Hok' Hst1 Hheld').
  rewrite Hu.
  apply (uses_follow starts Xs HHa HFa HFc s sb' dacc Hok); [ | exact Hd].
  stays_chain L.
Qed.

(* ======================================================================== *)
(* 3. The instances at the machine of the text                              *)
(* ======================================================================== *)

Theorem port_fully_premises_iff : port_fully_premises_iff_statement.
Proof.
  pose (c_res := dcode_of (Named.t * bool * DA.t)).
  pose (c_add := dcode_of (DA.t * Bound_var.t * T.t)).
  split; [ | split].
  - intros St Rs Us.
    unfold port_result_names_ok, gresult_names_ok, result_names_ok.
    split; intros H term try_reify dacc.
    + exact
        (proj2
           (port_if_returns_ok_iff _ c_res _ (term, try_reify, dacc) _ _ _
              (fun _ _ _ => iff_refl _))
           (H term try_reify dacc)).
    + exact
        (proj1
           (port_if_returns_ok_iff _ c_res _ (term, try_reify, dacc) _ _ _
              (fun _ _ _ => iff_refl _))
           (H term try_reify dacc)).
  - intros St kept dacc x s.
    unfold port_kept_by_binding_after, gkept_by_binding_after,
      kept_by_binding_after.
    split; intros H ty.
    + exact
        (proj2
           (port_later_ok_iff _ s c_add _ (dacc, x, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H ty)).
    + exact
        (proj1
           (port_later_ok_iff _ s c_add _ (dacc, x, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H ty)).
  - intros St Rs Xs may_give dacc x s.
    unfold port_binding_keeps_given, gbinding_keeps_given,
      binding_keeps_given.
    split; intros H sb ty ty_m Hokb Hstb Hheldb Htyb Hmay.
    + exact
        (proj1 (port_binding_keeps_after_iff _ Rs Xs dacc x ty sb)
           (H sb ty ty_m Hokb Hstb Hheldb Htyb Hmay)).
    + exact
        (proj2 (port_binding_keeps_after_iff _ Rs Xs dacc x ty sb)
           (H sb ty ty_m Hokb Hstb Hheldb Htyb Hmay)).
Qed.

(* ======================================================================== *)
(* 4. What the result gives, and the landed form                            *)
(* ======================================================================== *)

Theorem fully_gives_landed : result_binds_fully_text_gives_landed_statement.
Proof.
  intros kept good good' St Rs Xs Us x_m kind tenv d dacc s r s' HV H.
  unfold result_binds_fully_text in H. unfold result_binds_fully.
  destruct r as [simplified | f]; [ | exact H].
  destruct (SPR.simplified_named simplified) as [sn | ].
  2: { exact (never_runs_no_value good tenv kind d H). }
  destruct H
    as ((d' & Hterm & Hruns & Hnames) & Hkept & tenv' & Henv & Hk & Ht & _
        & _ & Hstarts).
  split.
  { exists d'. split; [exact Hterm | ]. split; [ | exact Hnames].
    exact (runs_as_named_as good tenv kind d d' Hruns). }
  unfold binding_after. split; [exact Hkept | ].
  exists tenv'.
  split; [ | split; [exact Hk | split; [exact Ht | exact Hstarts]]].
  exact
    (text_env_gives_accumulator (Rs s') (Xs s') HV (SPR.dacc simplified)
       tenv' Henv).
Qed.
