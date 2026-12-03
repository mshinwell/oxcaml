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

(* THE PREMISES THAT THE PROOFS OF THE TWO UNITS OF THE UNARY
   ARITHMETIC USE, AND ONLY THOSE, OVER A MACHINE AND OVER CODES
   (SimplifyUnaryArithBindsStatesSpec.v, the branch of [Need_meet];
   SimplifyUnaryArithInvalidStatesSpec.v, the branch of [Invalid]).
   Each is a field of a larger group stated elsewhere, taken here
   alone, so that a theorem takes what its proof uses. The larger
   groups give each (SimplifyUnaryArithPremisesStatesProofs.v).
   - [gunary_arith_laws]: one of the laws of the states
     ([gstate_laws]): the type that an accumulator has for a variable
     follows the states.
   - [gunary_arith_claims]: the claim of [to_kind] (of
     [gkind_contracts]) and the claim of [create_unknown] (of
     [gunary_makers]), THE LATTER WITH THE ACCUMULATOR READ THROUGH
     [acc_te] (the environment that the group takes for an accumulator
     at a state; at the instance of the text, the typing environment of
     the text of the accumulator) in the place of [r_accumulator].
   - [ginvalid_maker]: the claim of [SPR.create_invalid] (of
     [gmakers_claims]).
   - [gtagged_invalid_prover]: the claim of the prover's answer
     [Invalid] (of [gprovers_claims]).
   Each field keeps the text of the field of which it is a copy, but
   the claim of [create_unknown], which reads the accumulator as said.

   This file follows no file of the compiler. *)

From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2 Require FlambdaKindModel.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec.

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

  (* ONE LAW OF THE STATES: [g_variable_follows] of [gstate_laws]. *)
  Record gunary_arith_laws (St : gstates)
      (dacc_c te_c ty_c smp_c bvar_c : code)
      (Rs : m_state MC ->
            greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
      : Prop := {
    gua_variable_follows :
      forall (s s' : m_state MC) (dacc : El dacc_c) (x : El bvar_c),
        gstays St s s' -> gheld St s (dacc, x) ->
        r_type_of_variable (Rs s') dacc x = r_type_of_variable (Rs s) dacc x
  }.

  (* TWO CLAIMS: [g_to_kind_int_or_float] of [gkind_contracts] and
     [g_unknown_ok] of [gunary_makers], the second with the accumulator
     read through [acc_te]. *)
  Record gunary_arith_claims (St : gstates)
      (siof_c ty_c dacc_c bvar_c named_c : code) {Te Smp Kind Res : Type}
      (Rs : m_state MC -> greadings (El dacc_c) Te (El ty_c) Smp (El bvar_c))
      (kind_reads : Kind -> FlambdaKindModel.flambda_kind)
      (kind_of_siof : El siof_c -> FlambdaKindModel.flambda_kind)
      (acc_te : m_state MC -> El dacc_c -> Te)
      (result_is : Res -> El named_c -> El dacc_c -> Prop)
      (to_kind : El siof_c -> m_comp MC Kind)
      (create_unknown :
         El dacc_c -> El bvar_c -> Kind -> El named_c -> m_comp MC Res)
      : Prop := {
    guc_to_kind :
      forall k : El siof_c,
        gif_returns_ok St k (to_kind k)
          (fun _ kind _ => kind_reads kind = kind_of_siof k);
    guc_unknown :
      forall (dacc : El dacc_c) (tenv : FlambdaTypingEnv.Typing_env.t)
        (x : El bvar_c) (k : Kind) (term : El named_c),
        gif_returns_ok St (dacc, x, term) (create_unknown dacc x k term)
          (fun s r s' =>
             r_env (Rs s) (acc_te s dacc) tenv ->
             FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
             r_type_of_variable (Rs s) dacc x = None ->
             exists (dacc' : El dacc_c) (ty : El ty_c),
               result_is r term dacc'
               /\ r_type_of_variable (Rs s') dacc' x = Some ty
               /\ r_type (Rs s') ty
                  = Some (FlambdaTypeGrammar.unknown (kind_reads k)))
  }.

  (* ONE CLAIM: [g_make_invalid] of [gmakers_claims]. *)
  Record ginvalid_maker (St : gstates) (dacc_c : code) {Res : Type}
      (result_invalid : Res -> Prop)
      (spr_create_invalid : El dacc_c -> m_comp MC Res) : Prop := {
    gim_make_invalid :
      forall dacc : El dacc_c,
        gif_returns_ok St dacc (spr_create_invalid dacc)
          (fun _ r _ => result_invalid r)
  }.

  (* ONE CLAIM: [g_prover_invalid] of [gprovers_claims]. *)
  Record gtagged_invalid_prover (St : gstates) (te_c ty_c : code)
      {Dacc Smp BVar Answer : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (invalid : Answer)
      (prover : El te_c -> El ty_c -> m_comp MC Answer) : Prop := {
    gtp_prover_invalid :
      forall (te : El te_c) (ty : El ty_c)
        (tenv : FlambdaTypingEnv.Typing_env.t)
        (ty_m : FlambdaTypeGrammar.flambda_type),
        gif_returns_ok St (te, ty) (prover te ty)
          (fun s answer _ =>
             r_env (Rs s) te tenv ->
             r_type (Rs s) ty = Some ty_m ->
             FlambdaProversSpec.well_formed_input tenv ty_m ->
             answer = invalid ->
             forall i : Z, ~ possible_tagged_immediate tenv ty_m i)
  }.

End Unary_arith_premises.
