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

(* Proofs of the statements of FlambdaNoCalleeSpec.v. Nothing here
   needs review. *)

From Stdlib Require Import PArith ZArith List Bool Arith.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaNoCalleeSpec.
Import ListNotations.

Theorem no_callee_call_step : no_callee_call_step_statement.
Proof.
  intros ap named c vs extra vars conts statics hp rd Hcallee Hkind Hcode
    Htupled Hused Hvs Hextra.
  rewrite step_apply, Hcallee, Hvs, Hextra, Hkind.
  exact
    (call_no_callee_direct named c vs _ _ _ _ statics hp rd Hcode Htupled
       Hused).
Qed.

Theorem no_callee_call_defined : no_callee_call_defined_statement.
Proof.
  intros ap vars conts statics hp rd Hcallee.
  rewrite step_apply, Hcallee.
  destruct (eval_simples vars (ap_args ap)) as [vs | ] eqn:Hvs;
    [ | exact I ].
  destruct (eval_simples vars (exn_extra_simples ap)) as [extra | ]
    eqn:Hextra; [ | exact I ].
  apply call_no_callee_cases; [ exact I | ].
  intros named c Hkind Hcode Htupled Hused.
  destruct
    (call_code no_closure c vs (ap_args_arity ap) (ap_return_arity ap)
       (resolve (ap_continuation ap) conts)
       (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
       statics hp rd)
    as [s' | k vs0 hp0 rd0 | ] eqn:Hcall; [ | | exact I ].
  - apply call_code_step in Hcall
      as (callee_vars & _ & _ & _ & _ & Hbind & ->).
    rewrite Hused in Hbind. cbn [my_closure_bound] in Hbind.
    exists named, c, vs, extra, callee_vars. auto 10.
  - destruct
      (call_code_cases no_closure c vs (ap_args_arity ap)
         (ap_return_arity ap) statics hp rd)
      as [H | [callee_vars H]];
      rewrite H in Hcall; discriminate.
Qed.

(* Taking the callee away changes nothing else of a call. *)
Lemma erase_callee_parts (ap : apply_expr) :
  ap_callee (erase_callee ap) = None
  ∧ ap_call_kind (erase_callee ap) = ap_call_kind ap
  ∧ ap_args (erase_callee ap) = ap_args ap
  ∧ ap_continuation (erase_callee ap) = ap_continuation ap
  ∧ ap_exn_continuation (erase_callee ap) = ap_exn_continuation ap
  ∧ exn_extra_simples (erase_callee ap) = exn_extra_simples ap
  ∧ ap_args_arity (erase_callee ap) = ap_args_arity ap
  ∧ ap_return_arity (erase_callee ap) = ap_return_arity ap.
Proof. repeat split. Qed.

Theorem erase_callee_refines : erase_callee_refines_statement.
Proof.
  intros ap called c vars conts statics hp rd Hkind Hcode Htupled Hused Hfull.
  destruct (ap_callee ap) as [callee_simple | ] eqn:Hcallee.
  2: { (* the call has no callee already *)
       replace (erase_callee ap) with ap; [ apply refines_refl | ].
       destruct ap as [f kind args k exn extra args_arity return_arity].
       cbn [ap_callee] in Hcallee. subst f. reflexivity. }
  assert (Hsame :
    step (State (Apply ap) vars conts statics hp rd) = Undefined
    ∨ step (State (Apply ap) vars conts statics hp rd)
      = step (State (Apply (erase_callee ap)) vars conts statics hp rd)).
  { destruct (erase_callee_parts ap)
      as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
    rewrite !step_apply, E1, E2, E3, E4, E5, E6, E7, E8, Hcallee, Hkind.
    destruct (eval_simple vars callee_simple) as [callee | ];
      [ | left; reflexivity ].
    destruct (eval_simples vars (ap_args ap)) as [vs | ];
      [ | left; reflexivity ].
    destruct (eval_simples vars (exn_extra_simples ap)) as [extra | ];
      [ | left; reflexivity ].
    rewrite
      (call_no_callee_direct called c vs _ _ _ _ statics hp rd Hcode Htupled
         Hused).
    unfold call_function, shape_of_call, shape_of_closure_call.
    destruct (closure_of statics callee) as [[called' slots] | ];
      [ | left; reflexivity ].
    destruct (Pos.eqb_spec called' called) as [-> | _];
      [ | left; reflexivity ].
    rewrite Hcode. unfold arguments_for_code. rewrite Htupled.
    cbv beta iota zeta. unfold shape_of_code_call.
    rewrite Hfull, Nat.eqb_refl. cbn [run_call]. right.
    apply call_code_unused. exact Hused. }
  destruct Hsame as [Hundefined | Heq];
    [ apply step_undefined_refines, Hundefined
    | apply equivalent_refines, step_eq_equivalent, Heq ].
Qed.
