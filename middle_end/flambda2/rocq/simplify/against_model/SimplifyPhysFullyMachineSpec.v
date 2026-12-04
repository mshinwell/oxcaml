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


(* PHYSICAL EQUALITY WITH ITS RESULT BOUND, IN THE FORM THAT A [Let]
   TAKES: THE WHOLE PREMISE OF THE THEOREM, OVER A MACHINE AND OVER
   CODES, AS ONE CONJUNCTION. NOTHING IS PROVED HERE. The theorem
   ([phys_equal_bound_fully], SimplifyPhysFullyStatesSpec.v) is about
   the function of Simplify's Rocq text that simplifies the physical
   equality of two values. Its statement over a machine takes ONE
   PREMISE, [gphys_fully_premise] at the machine of the text.

   WHAT THE CONJUNCTION HAS: FOUR CONJUNCTS.
   1. THE WHOLE PREMISE OF THE THEOREM OF THE RESULT BOUND
      ([gphys_bound_premise], SimplifyPhysBoundMachineSpec.v), as it
      is there, with its fourteen conjuncts. Its head says what it
      has and what it does not ask.
   AND THREE MORE, each a definition of
   SimplifyFullyPremisesMachineSpec.v, used as it is there:
   2. THE FREE NAMES OF THE TERM THAT A RESULT KEEPS
      ([gresult_names_ok]): a claim on the maker of results, ASKED
      FROM EVERY STATE WITH [gok] THAT HOLDS THE THREE INPUTS OF THAT
      CALL. It is not anchored at the state of the call of the
      function.
   3. WHAT THE CALLER KEEPS ([gkept_by_binding_after]), ANCHORED AT THE
      STATE [s] OF THE CALL: asked of the adding of a variable from
      the states after [s].
   4. THE NEST OF THE BINDING FOR THE TYPES THAT THE FUNCTION MAY GIVE
      ([gbinding_keeps_given]), ANCHORED AT THE STATE [s] OF THE CALL
      too: asked at the states after [s].
   NO LAW IS ADDED: the laws are the five of the first conjunct.

   NOTHING HERE IS PROVED OF THE COMPILER. THE INSTANCE AT SIMPLIFY'S
   ROCQ TEXT is in SimplifyPhysFullyStatesSpec.v.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From OxCamlFlambda2Types Require FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPassSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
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
  (* The codes: those of the readings; a kind; the width of the
     machine, a set of booleans, a number, the answer of the prover
     and a term; and those that the binding adds (a name, a variable
     and a bound name; an environment; the texts of an accumulator
     and of an environment). *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c mw_c bools_c imm_c proof_c named_c
       nm_c vr_c bname_c denv_c dat_c det_c : code).
  Context (ND Res Mode : Type).
  (* The readings and the view of the names. *)
  Context
    (Rs : m_state MC ->
          greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
    (tnm : gtable_view MC (El nm_c) ND) (nmr : ND -> name -> Prop)
    (Vs : m_state MC -> El vr_c -> variable)
    (kind_of : El kd_c -> flambda_kind).
  (* The normal name mode. *)
  Context (normal : Mode).
  (* The texts: of an accumulator and of an environment, read at a
     state; the environment of the text of an accumulator; the typing
     environment of an environment, read through its text at a
     state. *)
  Context (da_text : m_state MC -> El dacc_c -> El dat_c)
    (de_text : m_state MC -> El denv_c -> El det_c)
    (text_denv : El dat_c -> El denv_c)
    (de_te : m_state MC -> El denv_c -> El te_c).
  (* The pieces of structure: the answer Proved of the prover; the
     term of a simple; what a result made of a term is, and what its
     flag is; what the term of a physical equality of two simples
     is. *)
  Context (proved : bool -> El proof_c)
    (named_simple : El smp_c -> El named_c)
    (result_is : Res -> El named_c -> El dacc_c -> Prop)
    (flag_is : Res -> bool -> Prop)
    (prim_args : El named_c -> El smp_c -> El smp_c -> Prop).
  (* The calls of the claims of text, and the two texts of the adding
     of a variable. *)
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
  (* The calls of the walk and of the ends. *)
  Context (typing_env : El dacc_c -> m_comp MC (El te_c))
    (prove : El te_c -> El ty_c -> El ty_c -> m_comp MC (El proof_c))
    (untagged_const_bool : El mw_c -> bool -> m_comp MC (El smp_c))
    (all_bools : El mw_c -> m_comp MC (El bools_c))
    (these_naked_immediates : El bools_c -> m_comp MC (El ty_c))
    (bool_number : El mw_c -> bool -> m_comp MC (El imm_c))
    (type_of_number : El imm_c -> m_comp MC (El ty_c))
    (create_simple : El smp_c -> m_comp MC (El named_c))
    (spr_create : El named_c -> bool -> El dacc_c -> m_comp MC Res).
  (* The calls of the claims of the binding. *)
  Context (name_var : El vr_c -> m_comp MC (El nm_c))
    (type_kind : El ty_c -> m_comp MC (El kd_c))
    (bv_var : El bvar_c -> m_comp MC (El vr_c))
    (bv_name_mode : El bvar_c -> m_comp MC Mode)
    (create_var : El bvar_c -> m_comp MC (El bname_c))
    (add_definition :
       El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c))
    (add_equation : El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c)).


  (* THE WHOLE PREMISE OF THE THEOREM, of the inputs of a call of the
     text and of the state [s] of that call: the whole premise of
     physical equality with its result bound, and three more. [d] is
     the defining expression of the [Let]: at the text, the model's
     physical equality of the two arguments. [kept] is the caller's
     relation; [may_give] has the types of the model that the function
     may give the variable; [names_fit] is what a result says of its
     names, read at a state. *)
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
    (* the nest, for every type that the function may give *)
    /\ gbinding_keeps_given O El_o O1 El_o1 MC St dacc_c te_c ty_c smp_c
         bvar_c kd_c nm_c vr_c bname_c denv_c dat_c Rs da_text text_denv
         de_te name_var type_kind bv_var create_var add_definition
         add_equation may_give dacc x s.

End Phys_fully_premise.
