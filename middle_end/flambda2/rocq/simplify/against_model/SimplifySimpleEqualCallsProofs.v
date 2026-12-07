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


(* THE PROOF OF THE STATEMENT OF SimplifySimpleEqualCallsSpec.v: the
   sentence of each pair of simples that have a reading at the state of
   the call, at each state with [ok], gives the premise at each anchor.
   The proof
   opens the forms ([gif_returns_ok], [glater_ok], [gwp]) and takes
   the cases of the run of the call.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifySimpleEqualCallsSpec.

Theorem gsimple_equal_all_gives_calls : gsimple_equal_all_gives_calls_statement.
Proof.
  intros O El_o O1 El_o1 MC St smp_c Dacc Te Ty BVar Rs equal H s1 s2 s0 n s
    Hok _ Hheld.
  generalize (H s1 s2 n s Hok Hheld). unfold gwp.
  destruct (m_run MC _ (equal s1 s2) n s) as [e s' | ex s' | ];
    [ | intros _; exact I | intros _; exact I].
  intros Hq a x Ha Hx. exact (Hq a (FlambdaIdentifiers.Var x) Ha Hx).
Qed.

Print Assumptions gsimple_equal_all_gives_calls.
