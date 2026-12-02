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


(* THE PROOFS OF THE STATEMENTS OF SimplifySimpleEqualCallsPortSpec.v.
   - The instance of the form over a machine is the premise in the
     form of the states, by the law of SimplifyStatesProofs.v that
     says so of [later_ok].
   - What the premise gives: the cases of the answer, with the
     definition of [is_own].
   - The two statements from the claim [simple_equal_is_equality]:
     each opens the form and takes the cases of the run of the call,
     with the claim at the reading that is the reading of each state.
   Nothing is assumed in this file: the readings, the claim and the
   premise are premises of the theorems, as the statements have them.

   WHERE THE TEXT IS FROM. The proof of the instance repeats the proof
   of [port_equation_keeps_calls_iff]
   (SimplifyEquationClaimsPortProofs.v) at this statement.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaModel.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Simple Variable_.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyReadingsSpec SimplifyExprInlineReadingsSpec
  SimplifyExprInlineContractsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyMachineReadingsSpec SimplifySimpleEqualCallsSpec
  SimplifySimpleEqualCallsPortSpec.

Theorem port_simple_equal_var_calls_iff : port_simple_equal_var_calls_iff_statement.
Proof.
  intros St Rs s1 s2 s0. apply iff_sym.
  pose
    (cx :=
       dcode_of (SimplifyPort.decl.Simple.t * SimplifyPort.decl.Simple.t)).
  exact
    (port_later_ok_iff St s0 cx _ (s1, s2) _ _ _ (fun _ _ _ => iff_refl _)).
Qed.

Theorem simple_equal_var_gives_own : simple_equal_var_gives_own_statement.
Proof.
  intros St Rs s1 s2 s0 H n s Hok Hst Hheld.
  eapply wp_weaken; [exact (H n s Hok Hst Hheld) | | intros ex s' He; exact He].
  intros e s' He a x Ha Hx. cbv beta in He.
  destruct (He a x Ha Hx) as [H1 H2].
  destruct e.
  - rewrite (H1 eq_refl). cbn. symmetry. apply Pos.eqb_refl.
  - destruct (is_own x a) eqn:E; [ | reflexivity].
    exfalso.
    assert (Ha' : a = FlambdaModel.Var x).
    { destruct a; cbn in E; try discriminate E.
      apply Pos.eqb_eq in E. subst. reflexivity. }
    discriminate (H2 Ha').
Qed.

Theorem simple_equal_is_equality_gives_var_calls : simple_equal_is_equality_gives_var_calls_statement.
Proof.
  intros R SE St Rs HR s1 s2 s0 n s Hok Hst Hheld.
  unfold wp, ends.
  destruct (run (SimplifyPort.decl.Simple.equal s1 s2) n s)
    as [e s' | ex s' | ] eqn:Hrun; [ | exact Logic.I | exact Logic.I].
  intros a x Ha Hx. rewrite (HR s) in Ha, Hx.
  (* What the simple given after reads as is taken from [Hx]. *)
  pose proof (SE s1 s2 a _ Ha Hx n s) as H.
  unfold wp, ends in H. rewrite Hrun in H. exact H.
Qed.

Theorem simple_equal_is_equality_gives_own_calls : simple_equal_is_equality_gives_own_calls_statement.
Proof.
  intros R SE St Rs HR arg v s0 n s Hok Hst Hheld.
  apply wp_any; [ | intros ex s'; exact Logic.I].
  intros t1 s1.
  exact (simple_equal_is_equality_gives_var_calls R SE St Rs HR arg t1 s1).
Qed.
