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

(* THE PREMISES OF SimplifyUnaryArithBindsStatesSpec.v THAT ARE NOT
   GROUPS, OVER A MACHINE AND OVER CODES, so that its joint Example
   (SimplifyUnaryArithBindsJointExample.v) can give them on a toy:
   - [gunary_arith_start]: THE START CONDITION over a machine: AT EVERY
     STATE WITH [gok] THAT COMES AFTER [s] AND HOLDS THE ACCUMULATOR,
     the environment that [acc_te] gives of the accumulator there reads
     as [tenv] (at the instance of the text, the typing environment of
     the text of the accumulator: no call); [tenv] is not bottom; the
     accumulator has no type for the variable at [s]; and THE NEST
     [gneed_meet_answered] (SimplifyUnaryMachineSpec.v): the call of
     the typing environment from the states after [s], the prover from
     the states after the state at the end of that call, which answers
     [need_meet] where it returns;
   - [gprover_keeps]: THE PROVER KEEPS THE STATES, on every typing
     environment and type. At the machine of the text its instance is
     the unit's premise [prover_keeps] (an equivalence,
     [port_prover_keeps_iff]); a prover that is a call of the list of
     record has it ([prover_keeps_of_list]).
   Their instances at the machine of the text, and what ties them to
   the unit's premises, are in SimplifyUnaryArithBindsStatesSpec.v.

   This file follows no file of the compiler. *)

From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyUnaryMachineSpec.

Section Unary_arith_premises.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Definition gunary_arith_start (St : gstates)
      (dacc_c te_c ty_c bvar_c : code) {Smp Answer : Type}
      (Rs : m_state MC ->
            greadings (El dacc_c) (El te_c) (El ty_c) Smp (El bvar_c))
      (acc_te : m_state MC -> El dacc_c -> El te_c)
      (typing_env : El dacc_c -> m_comp MC (El te_c))
      (prover : El te_c -> El ty_c -> m_comp MC Answer)
      (need_meet : Answer) (dacc : El dacc_c) (arg_ty : El ty_c)
      (x : El bvar_c) (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t)
      (s : m_state MC) : Prop :=
    (forall s' : m_state MC,
       gok St s' -> gstays St s s' -> gheld St s' dacc ->
       r_env (Rs s') (acc_te s' dacc) tenv)
    /\ OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.is_bottom tenv = false
    /\ r_type_of_variable (Rs s) dacc x = None
    /\ gneed_meet_answered O El_o O1 El_o1 MC St dacc_c te_c ty_c typing_env
         prover need_meet dacc arg_ty s.

  Definition gprover_keeps (St : gstates) (te_c ty_c ans_c : code)
      (prover : El te_c -> El ty_c -> m_comp MC (El ans_c)) : Prop :=
    forall (te : El te_c) (ty : El ty_c),
      gcall_keeps St (te, ty) (prover te ty).

End Unary_arith_premises.
