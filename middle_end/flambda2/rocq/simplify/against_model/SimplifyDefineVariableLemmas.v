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

(* THE TEXT OF THE DEFINITION OF A VARIABLE IN A DOWNWARDS ENVIRONMENT:
   one lemma about [define_variable0] (env/Downwards_env.v), for the
   Proofs files that step through a definition of a variable. It is no
   statement, and nothing here needs review. Nothing is assumed in this
   file. The text is not written out: the lemma unfolds it by its
   name. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_var Downwards_env
  Flambda2_types Flambda_kind.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics.

(* For any record, bound variable and kind, and for either value of the
   flag: the typing environment of the record that the text returns is
   one that [TE.add_definition] returned for the bound name of the
   variable. So what holds of every such environment holds of it. *)
Lemma define_variable0_typing_env (extra : bool)
    (t : SimplifyPort.env.Downwards_env.t)
    (x : SimplifyPort.decl.Bound_var.t)
    (k : SimplifyPort.decl.Flambda_kind.t)
    (Q : SimplifyPort.decl.Flambda2_types.Typing_env.t -> Prop) :
  if_returns (SimplifyPort.decl.Bound_name.create_var x)
    (fun the_name =>
       if_returns
         (SimplifyPort.decl.Flambda2_types.Typing_env.add_definition
            (SimplifyPort.env.Downwards_env.typing_env t) the_name k)
         Q) ->
  if_returns (SimplifyPort.env.Downwards_env.define_variable0 extra t x k)
    (fun t' => Q (SimplifyPort.env.Downwards_env.typing_env t')).
Proof.
  intros H. unfold SimplifyPort.env.Downwards_env.define_variable0.
  m_any replay_history. m_any defined_variables_by_scope.
  m_assoc. m_with H as the_name Hbn. m_with Hbn as te' Hte'.
  m_any variables_defined_at_toplevel. m_ret. exact Hte'.
Qed.
