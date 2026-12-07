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

(* Proof of the statement of FlambdaModelCallsKnownAritySpec.v. Nothing
   here needs review. [direct_known_arity_shape]: where the direct
   call has a shape, the call of known arity with no list has it. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSemanticsLawsProofs.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaSimplifyApplySpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelCallsSpec FlambdaModelCallsKnownAritySpec.
Import ListNotations.

Lemma direct_known_arity_shape (statics : static_env) (v : value)
    (c : code_id) (vs : list value) (args_arity return_arity : arity) :
  (forall cd : code,
     lookup c (static_code statics) = Some cd ->
     code_is_tupled cd = false
     /\ args_arity <> []
     /\ length args_arity = length (code_params_arity cd)) ->
  shape_of_call statics v (Direct c) vs args_arity return_arity <> None ->
  shape_of_call statics v (Indirect_known_arity None) vs args_arity
    return_arity
  = shape_of_call statics v (Direct c) vs args_arity return_arity.
Proof.
  intros Hfull Hsome. cbn [shape_of_call] in *.
  unfold shape_of_closure_call in *.
  destruct (closure_of statics v) as [[called slots] | ];
    [ | contradiction Hsome; reflexivity ].
  destruct (Pos.eqb_spec called c) as [-> | Hne];
    [ | contradiction Hsome; reflexivity ].
  destruct (lookup c (static_code statics)) as [cd | ] eqn:Hcd;
    [ | destruct (code_ids_allow None c && known_arity_full statics c
                    args_arity)%bool; reflexivity ].
  destruct (Hfull cd eq_refl) as (Htupled & Hne & Hlen).
  assert (Hknown : known_arity_full statics c args_arity = true).
  { unfold known_arity_full. rewrite Hcd.
    destruct args_arity as [ | a rest]; [ contradiction Hne; reflexivity | ].
    rewrite Htupled, Hlen, Nat.eqb_refl. reflexivity. }
  rewrite Hknown. reflexivity.
Qed.

Theorem direct_as_known_arity : direct_as_known_arity_statement.
Proof.
  intros good tenv ap callee c Hcallee Hkind Hfull statics vars valuation hp
    rd Hstart Hdefined.
  destruct ap as [callee0 kind args k exn extra args_arity return_arity].
  cbn [ap_callee ap_call_kind ap_args_arity] in Hcallee, Hkind, Hfull.
  subst callee0 kind.
  unfold with_call_kind, alone in *.
  rewrite !step_apply in *. unfold exn_extra_simples in *.
  cbn [ap_callee ap_call_kind ap_args ap_continuation ap_exn_continuation
       ap_exn_extra_args ap_args_arity ap_return_arity]
    in *.
  destruct (eval_simple vars callee) as [v | ]; [ | reflexivity ].
  destruct (eval_simples vars args) as [vs | ]; [ | reflexivity ].
  destruct (eval_simples vars (map fst extra)) as [extras | ];
    [ | reflexivity ].
  unfold call_function in *.
  rewrite
    (direct_known_arity_shape statics v c vs args_arity return_arity
       (fun cd Hcd => Hfull statics vars valuation cd Hstart Hcd));
    [ reflexivity | ].
  intros Hnone. rewrite Hnone in Hdefined. contradiction Hdefined.
  reflexivity.
Qed.
