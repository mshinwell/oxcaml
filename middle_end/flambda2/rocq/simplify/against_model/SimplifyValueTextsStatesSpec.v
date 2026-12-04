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


(* Two claims about the Rocq text of Simplify, stated once for the groups
   that need them: [DA.denv] and [DE.typing_env] return the environment and
   the typing environment that the texts of their arguments have. They are
   the fields [text_da_denv] and [text_de_typing_env] of [texts]
   (SimplifyExprContractsSpec.v), and [gvalue_text_claims]
   (SimplifyValueTextsMachineSpec.v) at the machine of the text. The claims
   are unproved. README.md explains the terms reading, contract, claim of
   text and Rocq text of Simplify.

   The statements, proved in SimplifyValueTextsStatesProofs.v, relate the two
   forms of the claims, derive them from [texts], and show that under them,
   given a state, [accumulator_reads] is equivalent to a reading of
   [accumulator_typing_env], as the lemmas [accumulator_text_env]
   (SimplifyApplyContProofs.v) and [text_env_accumulator]
   (SimplifyBindingProofs.v) show from [texts]. This file follows no file of
   the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Downwards_acc Downwards_env Flambda2_types.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyAgainstModel Require Export SimplifyBindingSpec
  SimplifyMachineSpec SimplifyValueTextsMachineSpec.

(* The two claims at a reading of expressions [X], in the form
   [runs_as_text]. [da_text X] gives a declared accumulator as the record of
   its text. *)
Record value_text_claims (X : expr_readings) : Prop := {
  (* [DA.denv] returns the environment of the text of [dacc]. The evidence
     is that of [text_da_denv]. *)
  reify_text_da_denv :
    forall dacc : Simplify.decl.Downwards_acc.t,
      runs_as_text (Simplify.decl.Downwards_acc.denv dacc) (fun d => d)
        (ret (Simplify.env.Downwards_acc.denv (da_text X dacc)));
  (* [DE.typing_env] returns the typing environment of the text of [denv].
     The evidence is that of [text_de_typing_env]. *)
  reify_text_de_typing_env :
    forall denv : Simplify.decl.Downwards_env.t,
      runs_as_text (Simplify.decl.Downwards_env.typing_env denv)
        (fun te => te) (ret (denv_typing_env X denv))
}.

(* The group [gvalue_text_claims] at the machine of the text, the declared
   calls and their texts, with a reading of expressions [Xs s] at each
   state [s]. *)
Definition port_value_text_claims (Xs : ocaml_state -> expr_readings)
    : Prop :=
  gvalue_text_claims port_machine (fun s => da_text (Xs s))
    Simplify.env.Downwards_acc.denv
    (fun s denv => denv_typing_env (Xs s) denv)
    Simplify.decl.Downwards_acc.denv
    Simplify.decl.Downwards_env.typing_env.

(* The instance holds exactly when [value_text_claims] holds at the reading
   of expressions [Xs s] of every state [s]. *)
Definition port_value_text_claims_iff_statement : Prop :=
  forall Xs : ocaml_state -> expr_readings,
    port_value_text_claims Xs
    <-> forall s : ocaml_state, value_text_claims (Xs s).

(* The group [texts] gives the two claims. *)
Definition texts_give_value_text_claims_statement : Prop :=
  forall X : expr_readings, texts X -> value_text_claims X.

(* If [accumulator_reads R dacc tenv] holds, [tenv] is a reading of the
   typing environment of the text of [dacc]. The statement takes a state
   [s], since [accumulator_reads] constrains only the runs from states. *)
Definition accumulator_gives_text_env_statement : Prop :=
  forall (R : readings) (X : expr_readings),
    value_text_claims X ->
    forall (dacc : Simplify.decl.Downwards_acc.t) (tenv : Typing_env.t)
      (s : ocaml_state),
      accumulator_reads R dacc tenv ->
      env_reads R (accumulator_typing_env X dacc) tenv.

(* If [tenv] is a reading of the typing environment of the text of [dacc],
   [accumulator_reads R dacc tenv] holds. *)
Definition text_env_gives_accumulator_statement : Prop :=
  forall (R : readings) (X : expr_readings),
    value_text_claims X ->
    forall (dacc : Simplify.decl.Downwards_acc.t) (tenv : Typing_env.t),
      env_reads R (accumulator_typing_env X dacc) tenv ->
      accumulator_reads R dacc tenv.
