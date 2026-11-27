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


(* The proof of the statement of SimplifyReifyKeepsSpec.v: the text of
   [try_to_reify] is stepped through, and each declared call is taken
   with what the premise [reify_keeps] says of what it returns. The
   two functions that the text gives [T.reify] are taken from the
   goal and are not written here: the first is shown to test whether
   a variable is defined at toplevel, the second to test a symbol
   projection. In the three cases that the premise leaves, the text
   returns the pair given. This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad.
Require SimplifyPort.lifting.Reification.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda2_types Flambda_kind Name Name_mode Option
  Or_invalid Simple Simplified_named Variable_.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyReifyKeepsSpec.

Theorem try_to_reify_keeps : try_to_reify_keeps_statement.
Proof.
  intros dacc dbg term x kind allow_lifting Hkeeps.
  unfold reify_keeps in Hkeeps.
  unfold SimplifyPort.lifting.Reification.try_to_reify.
  m_with Hkeeps as mode Hmode.
  m_with Hmode as v Hv.
  m_with Hv as denv Hdenv.
  m_assoc. m_with Hdenv as nm Hnm.
  m_assoc. m_with Hnm as te Hte.
  m_with Hte as ty Hty.
  m_with Hty as te' Hte'.
  (* The two functions of the text are taken from the goal. *)
  eapply if_returns_bind.
  { apply Hte'.
    - intros var Q HQ. exact HQ.
    - intros var Q HQ. eapply if_returns_bind; [exact HQ | ].
      intros found Hfound. exact Hfound. }
  intros answer Hanswer.
  destruct answer as [to_lift | s | | ]; cbn [answer_keeps] in Hanswer.
  - m_with Hanswer as normal Hnormal. rewrite Hnormal. m_ret. reflexivity.
  - m_with Hanswer as sv Hsv. m_with Hsv as same Hsame. rewrite Hsame.
    m_ret. reflexivity.
  - m_ret. reflexivity.
  - destruct Hanswer.
Qed.
