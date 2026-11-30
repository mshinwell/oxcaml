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


(* TWO CLAIMS OF TEXT OF A VALUE AT SIMPLIFY'S ROCQ TEXT: the group of
   SimplifyValueTextsMachineSpec.v, which is over a machine, said here
   of the declared calls and the declared types. THE TWO CLAIMS ARE
   STATED HERE ONCE, for every group of claims of text that needs one
   of them.

   WHAT IS HERE.
   1. THE GROUP AT A READING OF EXPRESSIONS ([value_text_claims]): the
      two claims, each in its landed form ([runs_as_text] of a call
      and the return of a value).
   2. THE INSTANCE OF THE GROUP OVER A MACHINE
      ([port_value_text_claims]): at the machine of the text, with
      the reading of expressions of each state.
   3. THE STATEMENTS, whose proofs are in
      SimplifyValueTextsStatesProofs.v: the instance holds exactly
      where the group holds at the reading of every state; the landed
      group [texts] gives the two claims; and WHAT THE TWO CLAIMS
      GIVE OF THE READING OF AN ACCUMULATOR, in two statements. WHERE
      THERE IS A STATE of the port, an accumulator that reads as an
      environment of the model has, as its text has it, a typing
      environment that reads as it. With no state asked, an
      accumulator whose typing environment, as its text has it, reads
      as an environment of the model reads as it.

   THE READING OF AN ACCUMULATOR ([accumulator_reads],
   SimplifyReadingsSpec.v) is two declared calls asked at every state
   and fuel. GIVEN A STATE OF THE PORT, under the two claims it is
   equivalent to the reading of [accumulator_typing_env X dacc]
   (SimplifyBindingSpec.v), which has no call. The two directions
   have different scopes: the statement from the reading of the
   accumulator is over a state ([s : ocaml_state]); the statement to
   the reading of the accumulator is over none. The two statements
   are the lemmas [accumulator_text_env] (SimplifyApplyContProofs.v)
   and [text_env_accumulator] (SimplifyBindingProofs.v) of the landed
   text, which take the whole group [texts], from the two claims.

   THE EVIDENCE. Each field has the evidence of the landed field. A
   CLAIM OF TEXT IS OF EVERY FUEL AND EVERY STATE. NOTHING HERE IS
   PROVED OF THE COMPILER.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Downwards_acc Downwards_env Flambda2_types.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Export SimplifyBindingSpec
  SimplifyMachineSpec SimplifyValueTextsMachineSpec.

(* THE TWO CLAIMS, at a reading of expressions, each in its landed
   form. THE CLAIMS ARE ASSUMED, NOT PROVED. *)
Record value_text_claims (X : expr_readings) : Prop := {
  (* ASSUMED. The evidence of [text_da_denv] of the group [texts]. *)
  reify_text_da_denv :
    forall dacc : SimplifyPort.decl.Downwards_acc.t,
      runs_as_text (SimplifyPort.decl.Downwards_acc.denv dacc) (fun d => d)
        (ret (SimplifyPort.env.Downwards_acc.denv (da_text X dacc)));
  (* ASSUMED. The evidence of [text_de_typing_env] of the group
     [texts]. *)
  reify_text_de_typing_env :
    forall denv : SimplifyPort.decl.Downwards_env.t,
      runs_as_text (SimplifyPort.decl.Downwards_env.typing_env denv)
        (fun te => te) (ret (denv_typing_env X denv))
}.

(* THE INSTANCE OF THE TWO CLAIMS OVER A MACHINE, at the declared
   calls and the texts, with the reading of expressions of each
   state. *)
Definition port_value_text_claims (Xs : ocaml_state -> expr_readings)
    : Prop :=
  gvalue_text_claims port_machine (fun s => da_text (Xs s))
    SimplifyPort.env.Downwards_acc.denv
    (fun s denv => denv_typing_env (Xs s) denv)
    SimplifyPort.decl.Downwards_acc.denv
    SimplifyPort.decl.Downwards_env.typing_env.

(* The instance is the group at the reading of every state. *)
Definition port_value_text_claims_iff_statement : Prop :=
  forall Xs : ocaml_state -> expr_readings,
    port_value_text_claims Xs
    <-> forall s : ocaml_state, value_text_claims (Xs s).

(* The landed group of text gives the two claims. *)
Definition texts_give_value_text_claims_statement : Prop :=
  forall X : expr_readings, texts X -> value_text_claims X.

(* An accumulator that reads as [tenv] has, as its text has it, a
   typing environment that reads as [tenv]. WHERE THERE IS A STATE:
   the reading of an accumulator is asked of the runs from every
   state, and says nothing where there is none. *)
Definition accumulator_gives_text_env_statement : Prop :=
  forall (R : readings) (X : expr_readings),
    value_text_claims X ->
    forall (dacc : SimplifyPort.decl.Downwards_acc.t) (tenv : Typing_env.t)
      (s : ocaml_state),
      accumulator_reads R dacc tenv ->
      env_reads R (accumulator_typing_env X dacc) tenv.

(* An accumulator whose typing environment, as its text has it, reads
   as [tenv], reads as [tenv]. *)
Definition text_env_gives_accumulator_statement : Prop :=
  forall (R : readings) (X : expr_readings),
    value_text_claims X ->
    forall (dacc : SimplifyPort.decl.Downwards_acc.t) (tenv : Typing_env.t),
      env_reads R (accumulator_typing_env X dacc) tenv ->
      accumulator_reads R dacc tenv.
