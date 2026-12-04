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

(* CR mshinwell: [gtagged_invalid_start] asks two calls, the typing
   environment of the accumulator and then the prover, in the order of
   the compiler's text. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)

(* This file defines, over a machine and over codes, the premises of the
   branch [Invalid] of [Unary_int_arith.simplify] (Simplify_unary_primitive.v)
   that are not groups of contracts. That function is the shared function of
   the Rocq text of Simplify for unary integer arithmetic.
   SimplifyUnaryArithInvalidJointExample.v gives the premises on a toy
   machine, and SimplifyUnaryArithInvalidStatesSpec.v takes them at the
   machine of the text. README.md explains the terms reading, contract, Rocq
   text of Simplify, codes, over a machine and nest of premises on calls.

   For any prover, the nest of premises on calls of the branch is
   [gneed_meet_answered] (SimplifyUnaryMachineSpec.v) at the answer
   [Invalid]. For the prover of tagged immediates, [gtagged_invalid_start] is
   the condition at the start state [s]: the argument's type has the reading
   [ty_m] at [s], and [tenv] and [ty_m] are a well-formed input of a prover of
   the model. From every state with [gok] after [s] that holds the
   accumulator, if [typing_env] returns an environment, it has the reading
   [tenv] at the state where it returns. From every state with [gok] after
   that one that holds the environment and the argument's type, if [prover]
   returns, it answers [invalid].

   This file follows no file of the compiler. *)

From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec.

Section Unary_arith_invalid_premises.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  (* The start condition for tagged immediates. It requires a reading of the
     environment that [typing_env] returns, because no contract gives one;
     [r_accumulator] is a separate reading. *)
  Definition gtagged_invalid_start (St : gstates) (dacc_c te_c ty_c : code)
      {Smp BVar Answer : Type}
      (Rs : m_state MC ->
            greadings (El dacc_c) (El te_c) (El ty_c) Smp BVar)
      (typing_env : El dacc_c -> m_comp MC (El te_c))
      (prover : El te_c -> El ty_c -> m_comp MC Answer)
      (invalid : Answer) (dacc : El dacc_c) (arg_ty : El ty_c)
      (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t)
      (ty_m : OxCamlFlambda2Types.FlambdaTypeGrammar.flambda_type)
      (s : m_state MC) : Prop :=
    r_type (Rs s) arg_ty = Some ty_m
    /\ OxCamlFlambda2Types.FlambdaProversSpec.well_formed_input tenv ty_m
    /\ glater_ok St s dacc (typing_env dacc)
         (fun _ te s1 =>
            r_env (Rs s1) te tenv
            /\ glater_ok St s1 (te, arg_ty) (prover te arg_ty)
                 (fun _ answer _ => answer = invalid)).

End Unary_arith_invalid_premises.
