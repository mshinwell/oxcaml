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

(* Proofs of the statements of FlambdaModelCallsDirectEntrySpec.v.
   Nothing here needs review. A value of the type, not [Null], is a
   closure: [Provers.gen_value_to_meet] answers [Known_result] only
   where the head proves it, and the head that proves it is a head of
   closures ([known_entry_closure], by the model's
   FlambdaProversProofs.gen_value_to_meet_known_sound). Its code is
   then that of the function type ([meet_single_closures_entry_sound],
   [single_closures_entry_code]). [Null] has no shape
   ([null_no_shape]); a closure, as in
   FlambdaModelCallsProofs.call_as_direct. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaProvers FlambdaProversSpec FlambdaProversProofs
  FlambdaSimplifyApplySpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelExitsProofs FlambdaModelCallsSpec FlambdaModelCallsProofs
  FlambdaModelCallsDirectEntrySpec.
Import ListNotations.

(* A value of the type that is not [Null] is a closure. *)
Lemma known_entry_closure (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (ty : flambda_type)
    (x : function_slot * Alloc_mode.t * closures_entry * function_type)
    (v : value) :
  typing_env_satisfied_strictly statics valuation tenv ->
  type_satisfied statics valuation v ty ->
  v <> Value_const Null ->
  Provers.meet_single_closures_entry tenv ty
  = Some (Meet_shortcut.Known_result x) ->
  closures statics v.
Proof.
  intros Hsat Hv Hnot_null Hknown.
  apply (gen_value_to_meet_known_sound
           Provers.prove_single_closures_entry_generic_value
           (fun statics' _ _ v' => closures statics' v') statics valuation
           tenv ty x v);
    [ | exact Hsat | exact Hv | exact Hnot_null | exact Hknown ].
  intros head Hhead Hproved.
  destruct head; cbn in Hproved; try discriminate Hproved.
  cbn in Hhead. destruct Hhead as (slot & functions & value_slots & Hin & _).
  exists slot, functions, value_slots. exact Hin.
Qed.

Lemma values_of_entry : meet_single_closures_entry_values_statement.
Proof.
  intros statics valuation tenv ty slot mode entry fdt v Hsat Hin Hv Hknown.
  assert (Hdec : v = Value_const Null \/ v <> Value_const Null).
  { destruct v; try (right; discriminate).
    destruct c; try (right; discriminate). left. reflexivity. }
  destruct Hdec as [Hnull | Hnot_null]; [ left; exact Hnull | right ].
  pose proof
    (known_entry_closure statics valuation tenv ty (slot, mode, entry, fdt) v
       Hsat Hv Hnot_null Hknown) as Hclosure.
  pose proof meet_single_closures_entry_sound as Hsound.
  unfold meet_single_closures_entry_sound_statement, meet_shortcut_sound
    in Hsound.
  specialize (Hsound statics valuation tenv ty v Hsat Hin Hv Hclosure).
  rewrite Hknown in Hsound.
  pose proof single_closures_entry_code as Hcode.
  unfold single_closures_entry_code_statement in Hcode.
  exact (Hcode statics valuation slot mode entry fdt v Hsound).
Qed.

Theorem meet_single_closures_entry_values : meet_single_closures_entry_values_statement.
Proof. exact values_of_entry. Qed.

(* A call of [Null] has no shape. *)
Lemma null_no_shape (statics : static_env) (kind : call_kind)
    (vs : list value) (args_arity return_arity : arity) :
  shape_of_call statics (Value_const Null) kind vs args_arity return_arity
  = None.
Proof.
  rewrite (shape_of_call_closure statics (Value_const Null) kind vs
             args_arity return_arity) by reflexivity.
  reflexivity.
Qed.

Lemma direct_or_null : call_as_direct_or_null_statement.
Proof.
  intros good tenv ap callee c Hcallee Hclosure statics vars valuation hp rd
    Hstart Hdefined.
  destruct ap as [callee0 kind args k exn extra args_arity return_arity].
  cbn [ap_callee] in Hcallee. subst callee0.
  unfold with_call_kind, alone in *.
  rewrite !step_apply in *. unfold exn_extra_simples in *.
  cbn [ap_callee ap_call_kind ap_args ap_continuation ap_exn_continuation
       ap_exn_extra_args ap_args_arity ap_return_arity]
    in *.
  destruct (eval_simple vars callee) as [v | ] eqn:Hv; [ | reflexivity ].
  destruct (eval_simples vars args) as [vs | ]; [ | reflexivity ].
  destruct (eval_simples vars (map fst extra)) as [extras | ];
    [ | reflexivity ].
  unfold call_function in *.
  destruct (Hclosure statics vars valuation v Hstart Hv)
    as [-> | [slots Hslots]].
  - rewrite null_no_shape in Hdefined. contradiction Hdefined.
    reflexivity.
  - rewrite
      (shape_of_call_made_direct statics v kind vs args_arity return_arity c
         slots Hslots);
      [ reflexivity | ].
    intros Hnone. rewrite Hnone in Hdefined. contradiction Hdefined.
    reflexivity.
Qed.

Theorem call_as_direct_or_null : call_as_direct_or_null_statement.
Proof. exact direct_or_null. Qed.

Theorem call_as_direct_of_entry : call_as_direct_of_entry_statement.
Proof.
  intros good tenv ap callee ty slot mode entry fdt Hcallee Hty Hin Hknown.
  apply (direct_or_null good tenv ap callee (function_type_code_id fdt)
           Hcallee).
  intros statics vars valuation v Hstart Hv.
  pose proof starts_parts as Hparts. unfold starts_parts_statement in Hparts.
  destruct (proj1 (Hparts good tenv statics vars valuation) Hstart)
    as (_ & Hsat & _ & _).
  exact
    (values_of_entry statics valuation tenv ty slot mode entry fdt v Hsat Hin
       (Hty statics vars valuation v Hstart Hv) Hknown).
Qed.
