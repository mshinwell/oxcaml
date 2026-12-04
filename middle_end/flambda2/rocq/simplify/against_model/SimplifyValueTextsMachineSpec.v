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


(* TWO CLAIMS OF TEXT OF A VALUE, OVER A MACHINE: the environment of an
   accumulator, and the typing environment of an environment. More
   than one group of claims of text stated them, each under its own
   name; THEY ARE STATED HERE ONCE ([gvalue_text_claims], 2 fields). A
   group that needs one of the two takes this group and states
   neither again. They are the fields [text_da_denv] and
   [text_de_typing_env] of the landed group [texts]
   (SimplifyExprContractsSpec.v), in the form [gruns_as_value] of
   SimplifyMachineSpec.v: a call of a machine runs as the return of a
   value. The landed group stays as it is.

   WHAT A CLAIM SAYS. With every fuel and from every state of the
   machine, the call ends as the return of the value ends: it returns
   that value and leaves the state. The value is given by a reading
   of the argument: the text of the accumulator read at a state [sx]
   ([da_text sx]) and the environment that this text has
   ([text_denv]); the typing environment that the text of an
   environment has, read at [sx] ([de_te sx]). EACH CLAIM IS OF EVERY
   FUEL AND EVERY STATE, AND OF THE TEXT READ AT ANY STATE [sx].

   WHAT IT ASSUMES, at the instance of Simplify's Rocq text: that the
   declared function is the projection that the text of the
   accumulator, or of the environment, has for it, where the declared
   type is read as the text's record field for field. It says nothing
   of what the value means in the model.

   NOTHING HERE IS PROVED OF THE COMPILER. No type here has a code:
   neither claim asks a value to be held. THE INSTANCE AT SIMPLIFY'S
   ROCQ TEXT is in SimplifyValueTextsStatesSpec.v.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec.

(* THE TWO CLAIMS, over a machine. [da_text] is the reading of an
   accumulator as its text, at a state; [text_denv] the environment
   that the text of an accumulator has; [de_te] the typing environment
   that the text of an environment has, read at a state. The calls:
   the environment of an accumulator; the typing environment of an
   environment. *)
Record gvalue_text_claims (MC : machine) {Dacc DaccT Denv Te : Type}
    (da_text : m_state MC -> Dacc -> DaccT)
    (text_denv : DaccT -> Denv)
    (de_te : m_state MC -> Denv -> Te)
    (da_denv : Dacc -> m_comp MC Denv)
    (de_typing_env : Denv -> m_comp MC Te) : Prop := {
  (* The environment of an accumulator is the one that its text has.
     The landed [text_da_denv]. *)
  g_text_da_denv :
    forall (sx : m_state MC) (dacc : Dacc),
      gruns_as_value MC (da_denv dacc) (text_denv (da_text sx dacc));
  (* The typing environment of an environment is the one that its
     text has. The landed [text_de_typing_env]. *)
  g_text_de_typing_env :
    forall (sx : m_state MC) (denv : Denv),
      gruns_as_value MC (de_typing_env denv) (de_te sx denv)
}.
