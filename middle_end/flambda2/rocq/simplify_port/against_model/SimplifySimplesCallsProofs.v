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


(* THE PROOFS OF THE STATEMENTS OF SimplifySimplesCallsSpec.v: the
   sentence of the typing of a simple at each state with [ok] gives
   the premise at each anchor, and the same of the coercion. Each
   proof opens the forms ([gif_returns_ok], [glater_ok], [gwp]); the
   one of the coercion takes the cases of the run of the call.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifySimplesCallsSpec.

Theorem gtype_simple_all_gives_calls : gtype_simple_all_gives_calls_statement.
Proof.
  intros O El_o O1 El_o1 MC St te_c mode_c ty_c smp_c Dacc BVar Rs mode_of
    type_simple H te mode smp s0 n s Hok _ Hheld.
  exact (H te mode smp n s Hok Hheld).
Qed.

Theorem gcoercion_all_gives_calls : gcoercion_all_gives_calls_statement.
Proof.
  intros O El_o O1 El_o1 MC St smp_c co_c Dacc Te Ty BVar Rs coercion is_id
    H smp s0 n s Hok _ Hheld.
  generalize (H smp n s Hok Hheld). unfold gwp.
  destruct (m_run MC _ (coercion smp) n s) as [co s1 | e s1 | ];
    [ | intros _; exact I | intros _; exact I].
  intros Hq c_m Hc n' s' Hok' _ Hheld'. exact (Hq c_m Hc n' s' Hok' Hheld').
Qed.

Print Assumptions gtype_simple_all_gives_calls.
Print Assumptions gcoercion_all_gives_calls.
