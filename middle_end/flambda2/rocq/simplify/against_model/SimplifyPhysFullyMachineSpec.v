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


(* This file defines [gphys_fully_premise] over a machine
   (SimplifyMachineSpec.v) and with codes (SimplifyCodesSpec.v). At the
   machine of the text, it is the one premise of
   [phys_fully_machine_statement] (SimplifyPhysFullyStatesSpec.v), the form
   over a machine of the theorem [phys_equal_bound_fully] about
   [simplify_phys_equal]. README.md explains the terms reading, contract,
   model and Rocq text of Simplify.

   The conjunction is [gphys_bound_premise] (SimplifyPhysBoundMachineSpec.v)
   and the three premises of SimplifyFullyPremisesMachineSpec.v; it adds no
   law. [gresult_names_ok] is asked from every state with [gok] that holds
   the inputs of the maker of results; [gkept_by_binding_after] and
   [gbinding_keeps_given] are anchored at the state [s] of the call. This
   file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From OxCamlFlambda2Types Require FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPassSpec.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  SimplifyPhysEqualContractsSpec SimplifyBindingSpec SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyNameReadingsSpec
  SimplifyStateLawsMachineSpec SimplifyValueTextsMachineSpec
  SimplifyNameKindMachineSpec SimplifyDefinitionsMachineSpec
  SimplifyEquationClaimsSpec SimplifyBindingMachineSpec
  SimplifyBindingFullyMachineSpec SimplifyFullyPremisesMachineSpec
  SimplifyPhysBoundMachineSpec.
Import ListNotations.

Section Phys_fully_premise.

  Context (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine).

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Context (St : gstates).
  (* The codes of the types that the readings relate; of a kind; of the
     machine width, a set of numbers, a number, an answer of the prover
     and a term; and of the types that the binding adds: a name, a
     variable, a bound name, an environment, and the texts of an
     accumulator and of an environment. *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c mw_c bools_c imm_c proof_c named_c
       nm_c vr_c bname_c denv_c dat_c det_c : code).
  Context (ND Res Mode : Type).
  (* The readings at each state, and a view of the table of names. *)
  Context
    (Rs : m_state MC ->
          greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
    (tnm : gtable_view MC (El nm_c) ND) (nmr : ND -> name -> Prop)
    (Vs : m_state MC -> El vr_c -> variable)
    (kind_of : El kd_c -> flambda_kind).
  (* The normal name mode. *)
  Context (normal : Mode).
  (* The text of an accumulator and of an environment at a state; the
     environment of the text of an accumulator; and the typing environment
     of an environment at a state, through its text. *)
  Context (da_text : m_state MC -> El dacc_c -> El dat_c)
    (de_text : m_state MC -> El denv_c -> El det_c)
    (text_denv : El dat_c -> El denv_c)
    (de_te : m_state MC -> El denv_c -> El te_c).
  (* The answer Proved of the prover; the term of a simple; which term and
     accumulator a result is made of, and what its flag is; and when a
     term is the physical equality of two simples. *)
  Context (proved : bool -> El proof_c)
    (named_simple : El smp_c -> El named_c)
    (result_is : Res -> El named_c -> El dacc_c -> Prop)
    (flag_is : Res -> bool -> Prop)
    (prim_args : El named_c -> El smp_c -> El smp_c -> Prop).
  (* The calls that the claims of text are about: the environment of an
     accumulator, the typing environment of an environment, and the adding
     of a variable to an accumulator, to an environment and to the text of
     each. *)
  Context (da_denv : El dacc_c -> m_comp MC (El denv_c))
    (de_typing_env : El denv_c -> m_comp MC (El te_c))
    (da_add_variable :
       El dacc_c -> El bvar_c -> El ty_c -> m_comp MC (El dacc_c))
    (da_add_variable_text :
       El dat_c -> El bvar_c -> El ty_c -> m_comp MC (El dat_c))
    (de_add_variable :
       El denv_c -> El bvar_c -> El ty_c -> m_comp MC (El denv_c))
    (de_add_variable_text :
       El det_c -> El bvar_c -> El ty_c -> m_comp MC (El det_c)).
  (* The calls of [simplify_phys_equal] that its walk follows. *)
  Context (typing_env : El dacc_c -> m_comp MC (El te_c))
    (prove : El te_c -> El ty_c -> El ty_c -> m_comp MC (El proof_c))
    (untagged_const_bool : El mw_c -> bool -> m_comp MC (El smp_c))
    (all_bools : El mw_c -> m_comp MC (El bools_c))
    (these_naked_immediates : El bools_c -> m_comp MC (El ty_c))
    (bool_number : El mw_c -> bool -> m_comp MC (El imm_c))
    (type_of_number : El imm_c -> m_comp MC (El ty_c))
    (create_simple : El smp_c -> m_comp MC (El named_c))
    (spr_create : El named_c -> bool -> El dacc_c -> m_comp MC Res).
  (* The calls that the claims of the binding are about. *)
  Context (name_var : El vr_c -> m_comp MC (El nm_c))
    (type_kind : El ty_c -> m_comp MC (El kd_c))
    (bv_var : El bvar_c -> m_comp MC (El vr_c))
    (bv_name_mode : El bvar_c -> m_comp MC Mode)
    (create_var : El bvar_c -> m_comp MC (El bname_c))
    (add_definition :
       El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c))
    (add_equation : El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c)).


  (* The premise for the inputs of a call of [simplify_phys_equal] and its
     state [s]. [d] is the defining expression of the [Let]; [kept] relates
     accumulators at two states; [may_give] selects the types for which the
     nest of the binding is asked; [names_fit] is what a result says of its
     names at a state. *)
  Definition gphys_fully_premise
      (kept : m_state MC -> El dacc_c -> m_state MC -> El dacc_c -> Prop)
      (may_give : flambda_type -> Prop)
      (names_fit : m_state MC -> Res -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : El dacc_c) (term : El named_c) (arg1 : El smp_c)
      (arg1_ty : El ty_c) (arg2 : El smp_c) (arg2_ty : El ty_c)
      (x : El bvar_c) (tenv : Typing_env.t) (arg1_m : simple)
      (ty1_m : flambda_type) (arg2_m : simple) (ty2_m : flambda_type)
      (x_m : variable) (d : named) (s : m_state MC) : Prop :=
    gphys_bound_premise O El_o O1 El_o1 MC St dacc_c te_c ty_c smp_c bvar_c
      kd_c mw_c bools_c imm_c proof_c named_c nm_c vr_c bname_c denv_c dat_c
      det_c ND Res Mode Rs tnm nmr Vs kind_of normal da_text de_text
      text_denv de_te proved named_simple result_is flag_is prim_args da_denv
      de_typing_env da_add_variable da_add_variable_text de_add_variable
      de_add_variable_text typing_env prove untagged_const_bool all_bools
      these_naked_immediates bool_number type_of_number create_simple
      spr_create name_var type_kind bv_var bv_name_mode create_var
      add_definition add_equation good good' dacc term arg1 arg1_ty arg2
      arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m d s
    (* the free names of the term that a result keeps *)
    /\ gresult_names_ok O El_o O1 El_o1 MC St dacc_c named_c Res spr_create
         names_fit
    (* what the caller keeps *)
    /\ gkept_by_binding_after O El_o O1 El_o1 MC St dacc_c ty_c bvar_c
         da_add_variable kept dacc x s
    (* the nest of the binding, for the types that [may_give] selects *)
    /\ gbinding_keeps_given O El_o O1 El_o1 MC St dacc_c te_c ty_c smp_c
         bvar_c kd_c nm_c vr_c bname_c denv_c dat_c Rs da_text text_denv
         de_te name_var type_kind bv_var create_var add_definition
         add_equation may_give dacc x s.

End Phys_fully_premise.
