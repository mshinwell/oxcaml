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

(* THE PREMISES OF THE BRANCH OF [Invalid] OF THE UNARY ARITHMETIC THAT
   ARE NOT GROUPS,
   OVER A MACHINE AND OVER CODES, so that its joint Example can give
   them on a toy (SimplifyUnaryArithInvalidJointExample.v):
   - THE NEST OF THE BRANCH OF [Invalid], for the function of any
     prover: it is the nest of the branch of [Need_meet]
     ([gneed_meet_answered] of SimplifyUnaryMachineSpec.v, whose answer
     is an argument) at the answer [Invalid]. No new definition.
   - [gtagged_invalid_start]: THE START CONDITION OF THE TAGGED
     INSTANCE, of the state [s] of the call of the text: the type of
     the argument reads as the type [ty_m] of the model there; [tenv]
     and [ty_m] are a well-formed input of a prover of the model; and
     THE NEST WITH THE READING OF THE ENVIRONMENT: the call of the
     typing environment from the states after [s], and AT THE STATE AT
     ITS END the environment that it answered reads as [tenv]; the
     prover from the states after that state, which answers [invalid].
     THE READING OF THE ENVIRONMENT IS A PREMISE, AT THE STATE AT THE
     END OF THE CALL: no claim of a group says what the environment
     that the accumulator answers reads as (the reading of an
     accumulator, [r_accumulator], is a reading of its own).
   Their instances at the machine of the text, and what ties them to
   the unit's premises, are in SimplifyUnaryArithInvalidStatesSpec.v.

   This file follows no file of the compiler. *)

From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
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
