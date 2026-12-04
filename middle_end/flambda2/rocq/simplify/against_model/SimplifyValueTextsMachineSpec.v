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


(* This file states, as the group [gvalue_text_claims] over a machine,
   two claims of text: the call for the environment of an accumulator,
   and the call for the typing environment of an environment, return the
   value that the text gives, at every fuel and from every state, and
   leave the state as it is. Each claim is of the text taken at any state
   [sx]. They are the fields [text_da_denv] and [text_de_typing_env] of
   [texts] (SimplifyExprContractsSpec.v) in the form [gruns_as_value]
   (SimplifyMachineSpec.v), stated once here for the groups that need
   them; SimplifyValueTextsStatesSpec.v gives the group at the machine of
   the text. The fields are unproved claims: at the Rocq text of Simplify,
   each assumes that the declared function is the projection that the
   text has for it, where a value of the declared type has the text's
   record as its reading, field for field. README.md explains the terms
   claim of text, over a machine, reading and Rocq text of Simplify. *)

From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyMachineSpec.

(* [da_text sx] gives the text of an accumulator at the state [sx],
   [text_denv] the environment of such a text, and [de_te sx] the typing
   environment of the text of an environment at [sx]. [da_denv] and
   [de_typing_env] are the two calls. *)
Record gvalue_text_claims (MC : machine) {Dacc DaccT Denv Te : Type}
    (da_text : m_state MC -> Dacc -> DaccT)
    (text_denv : DaccT -> Denv)
    (de_te : m_state MC -> Denv -> Te)
    (da_denv : Dacc -> m_comp MC Denv)
    (de_typing_env : Denv -> m_comp MC Te) : Prop := {
  (* The environment of an accumulator is the one that its text has
     ([text_da_denv]). *)
  g_text_da_denv :
    forall (sx : m_state MC) (dacc : Dacc),
      gruns_as_value MC (da_denv dacc) (text_denv (da_text sx dacc));
  (* The typing environment of an environment is the one that
     its text has ([text_de_typing_env]). *)
  g_text_de_typing_env :
    forall (sx : m_state MC) (denv : Denv),
      gruns_as_value MC (de_typing_env denv) (de_te sx denv)
}.
