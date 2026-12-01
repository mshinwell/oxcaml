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

(* The proofs of SimplifyTypesMeetPreservesSpec.v. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyTypingEnvContractsSpec
  FlambdaPortIntArithInvalidProofs SimplifyTypesMeetSoundSpec
  SimplifyTypesMeetPreservesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaMeetEnv FlambdaMeetEnvSpec FlambdaMeetEnvProofs FlambdaMeet
  FlambdaMeetSpec FlambdaMeetKeepsSpec FlambdaMeetKeepsProofs.

(* What [meet_to_prove] keeps, with a join that keeps. *)
Lemma meet_to_prove_preserves_well_formed (join : join_scoped_envs) (fuel : nat)
    (tenv tenv' : Typing_env.t) (t1 t2 t : flambda_type) :
  join_scoped_envs_keeps join ->
  meet_inputs_well_formed tenv t1 t2 ->
  meet_to_prove join fuel tenv t1 t2
  = Some (FlambdaTypeGrammar.Or_bottom.Ok (t, tenv')) ->
  typing_env_kept tenv tenv' /\ type_fits tenv' t /\ kind t = kind t1.
Proof.
  intros Hjoin (Hfits & Ht1 & Ht2 & _) Hmeet.
  pose proof (meet_expanded_head_repaired_keeps join fuel Hjoin) as Hkeeps.
  set (mh := Meet.meet_expanded_head join repaired_choices fuel) in *.
  unfold meet_to_prove, Meet.meet in Hmeet. fold mh in Hmeet.
  destruct (Typing_env.is_bottom tenv); [ discriminate Hmeet | ].
  destruct (Meet_env.meet_type (Meet_env.create tenv) t1 t2 mh)
    as [ [ r0 | r menv' ] | ] eqn:Htype; try discriminate Hmeet.
  cbv beta iota zeta in Hmeet.
  destruct (is_obviously_bottom (extract_value r t1 t2));
    [ discriminate Hmeet | ].
  cbn in Hmeet. injection Hmeet as <- <-.
  destruct (meet_type_keeps mh (Meet_env.create tenv) menv' t1 t2 r Hkeeps
              Hfits Ht1 Ht2 Htype)
    as (Hkept & Hanswer & Hkind).
  split; [ exact (typing_env_kept_of_meet_env tenv menv' Hkept) | ].
  split; assumption.
Qed.

Theorem types_meet_preserves_well_formed : types_meet_preserves_well_formed_statement.
Proof.
  intros R join te ty1 ty2 t1 t2 Hjoin Hty1 Hty2 Hfits Hmodel.
  unfold SimplifyTypingEnvContractsSpec.meet_keeps.
  apply (if_returns_weaken _ _ _ Hmodel).
  intros answer Hans ty te' tenv tenv' t1' t Hok Hte Hte' Hty1' Hty.
  subst answer.
  unfold type_reads in Hty1, Hty1'. rewrite Hty1 in Hty1'.
  injection Hty1' as <-.
  destruct (Hans tenv Hte) as [fuel Hm].
  exact (meet_to_prove_preserves_well_formed join fuel tenv tenv' t1 t2 t Hjoin
           (Hfits tenv Hte) (Hm tenv' t Hte' Hty)).
Qed.

Theorem types_meet_one_constant_preserves_well_formed : types_meet_one_constant_preserves_well_formed_statement.
Proof.
  intros R join te ty1 ty2 tenv t1 t2 Hjoin Hasked Hagrees.
  apply (if_returns_weaken _ _ _ Hagrees).
  intros answer Hans ty te' tenv' t Hok Hte' Hty _ _ _ _.
  subst answer.
  destruct Hasked as (Hte & _ & _ & Hwf).
  destruct (Hans tenv Hte) as [fuel Hm].
  exact (meet_to_prove_preserves_well_formed join fuel tenv tenv' t1 t2 t
           Hjoin Hwf
           (Hm tenv' t Hte' Hty)).
Qed.

Theorem types_meet_preserves_names : types_meet_preserves_names_statement.
Proof.
  intros R join te ty1 ty2 tenv t1 t2 Hjoin Hasked Hagrees.
  apply (if_returns_weaken _ _ _ Hagrees).
  intros answer Hans ty te' tenv' t Hok Hte' Hty.
  subst answer.
  destruct Hasked as (Hte & _ & _ & Hwf).
  destruct (Hans tenv Hte) as [fuel Hm].
  destruct (meet_to_prove_preserves_well_formed join fuel tenv tenv' t1 t2 t
              Hjoin Hwf
              (Hm tenv' t Hte' Hty))
    as ((_ & _ & _ & Hmem) & _).
  exact Hmem.
Qed.
