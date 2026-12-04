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

(* THE FULL BINDING OF THE Need_meet UNIT, OVER A MACHINE AND OVER CODES:
   THE WHOLE PREMISE OF THE STATEMENT AS ONE DEFINITION
   ([gneed_meet_binds_premise]), of the inputs of a call of the text and of
   the state [s] of that call, so that the statement over a machine has it
   as its one premise and a joint Example can give it on a toy. Its instance
   at the machine of the text and the statement are in
   SimplifyUnaryArithBindsFullStatesSpec.v; it holds on a toy in
   SimplifyUnaryArithBindsFullJointExample.v.

   THE PARTS OF THE ONE CONJUNCTION.
   - THE LAWS: the two readings that follow ([gtype_env_follow]) and that
     the text of a value held is held, of an accumulator and of an
     environment ([creading_held]): those of the theorem of the binding
     ([gbinding_premise], SimplifyBindingMachineSpec.v).
   - THE CLAIMS OF TEXT: the two shared claims of text of a value
     ([gvalue_text_claims]) and the two of the binding
     ([gbinding_text_claims]).
   - THE CLAIMS ABOUT CALLS: those of the theorem of the binding
     ([gname_kind_claims], [gdefinition_joined], [gequation_claims]); and
     THE FOUR OF THE UNIT ([gneed_meet_binds_claims], below): the kind of
     [to_kind], the type of [unknown], that every property of what
     [unknown_then_add] answers holds of the accumulator of the result that
     [create_unknown] makes of the term (at the machine of the text,
     [port_unknown_then_add]: [T.unknown], then [DA.add_variable]), and that
     the flag of its result is false.
   - THE PROVER KEEPS ([gprover_keeps]).
   - THE MODEL'S VALUES: the nine of the theorem of the binding
     ([binding_model_premises]) AT THE TYPE OF THE MODEL THAT THE
     VARIABLE GETS, the unknown type of the kind of the module.
   - THE STATE OF THE CALL: [gok]; it holds the inputs; AT EVERY LATER
     STATE WITH [gok] THAT HOLDS THE ACCUMULATOR the typing environment
     of the text of the accumulator reads as [tenv]; AT EVERY LATER
     STATE WITH [gok] THAT HOLDS THE TERM the term reads as [d]
     ([term_reads]); the bound variable reads as [x_m] from the states
     after it, with the normal name mode ([gbound_variable_reads]); and
     the nest that answers [Need_meet] ([gneed_meet_answered]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Import SimplifyBindingSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyNameReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyValueTextsMachineSpec SimplifyNameKindMachineSpec
  SimplifyDefinitionsMachineSpec SimplifyEquationClaimsSpec
  SimplifyBindingMachineSpec SimplifyUnaryMachineSpec
  SimplifyUnaryArithBindsMachineSpec.
Import ListNotations.

Section Need_meet_binds_premise.

  Context (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine).

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Context (St : gstates).
  (* The codes of the theorem of the binding, and of the unit: of a term,
     of the kinds of the modules, of the answer of the prover. *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c nm_c vr_c bname_c denv_c dat_c
       det_c named_c siof_c ans_c : code).
  Context (ND Mode Res : Type).
  Context
    (Rs : m_state MC ->
          greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
    (tnm : gtable_view MC (El nm_c) ND) (nmr : ND -> name -> Prop)
    (Vs : m_state MC -> El vr_c -> variable)
    (kind_of : El kd_c -> flambda_kind).
  Context (normal : Mode).
  Context (da_text : m_state MC -> El dacc_c -> El dat_c)
    (de_text : m_state MC -> El denv_c -> El det_c)
    (text_denv : El dat_c -> El denv_c)
    (de_te : m_state MC -> El denv_c -> El te_c).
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
  Context (name_var : El vr_c -> m_comp MC (El nm_c))
    (type_kind : El ty_c -> m_comp MC (El kd_c))
    (bv_var : El bvar_c -> m_comp MC (El vr_c))
    (bv_name_mode : El bvar_c -> m_comp MC Mode)
    (create_var : El bvar_c -> m_comp MC (El bname_c))
    (add_definition :
       El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c))
    (add_equation : El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c)).
  (* The unit's: the readings of a kind and of the kind of a module, of
     a result and of a term; its calls. *)
  Context (kind_reads : El kd_c -> flambda_kind)
    (kind_of_siof : El siof_c -> flambda_kind)
    (result_is : Res -> El named_c -> El dacc_c -> Prop)
    (flag_is : Res -> bool -> Prop)
    (term_reads : m_state MC -> El named_c -> named -> Prop)
    (to_kind : El siof_c -> m_comp MC (El kd_c))
    (unknown : El kd_c -> m_comp MC (El ty_c))
    (unknown_then_add :
       El dacc_c -> El bvar_c -> El kd_c -> m_comp MC (El dacc_c))
    (create_unknown :
       El dacc_c -> El bvar_c -> El kd_c -> El named_c -> m_comp MC Res)
    (typing_env : El dacc_c -> m_comp MC (El te_c))
    (prover : El te_c -> El ty_c -> m_comp MC (El ans_c))
    (need_meet : El ans_c).

  (* THE FOUR CLAIMS OF THE UNIT: [g_to_kind_int_or_float] of
     [gkind_contracts], [g_type_unknown] and [g_create_unknown_adds] of
     [gunary_binders], and [g_flag_of_create_unknown] of
     [gresult_flags_claims], each in its text. *)
  Record gneed_meet_binds_claims : Prop := {
    gnb_to_kind :
      forall k : El siof_c,
        gif_returns_ok St k (to_kind k)
          (fun _ kind _ => kind_reads kind = kind_of_siof k);
    gnb_type_unknown :
      forall k : El kd_c,
        gif_returns_ok St k (unknown k)
          (fun _ ty s' =>
             r_type (Rs s') ty
             = Some (FlambdaTypeGrammar.unknown (kind_reads k)));
    gnb_create_unknown_adds :
      forall (dacc : El dacc_c) (x : El bvar_c) (k : El kd_c)
        (term : El named_c)
        (Q : m_state MC -> El dacc_c -> m_state MC -> Prop),
        gif_returns_ok St (dacc, x, k, term) (unknown_then_add dacc x k) Q ->
        gif_returns_ok St (dacc, x, k, term) (create_unknown dacc x k term)
          (fun s r s' =>
             exists dacc' : El dacc_c, result_is r term dacc' /\ Q s dacc' s');
    gnb_flag :
      forall (dacc : El dacc_c) (x : El bvar_c) (k : El kd_c)
        (term : El named_c),
        gif_returns_ok St (dacc, x, k, term) (create_unknown dacc x k term)
          (fun _ r _ => flag_is r false)
  }.

  (* THE WHOLE PREMISE OF THE STATEMENT, of the inputs of a call of the
     text and of the state [s] of the call. *)
  Definition gneed_meet_binds_premise
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : El dacc_c) (term : El named_c) (arg_ty : El ty_c)
      (x : El bvar_c) (kind : El siof_c) (tenv : Typing_env.t)
      (x_m : variable) (d : named) (s : m_state MC) : Prop :=
    (* the laws *)
    gtype_env_follow O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c St Rs
    /\ creading_held St dacc_c dat_c da_text
    /\ creading_held St denv_c det_c de_text
    (* the claims of text *)
    /\ gvalue_text_claims MC da_text text_denv de_te da_denv de_typing_env
    /\ gbinding_text_claims MC da_text de_text da_add_variable
         da_add_variable_text de_add_variable de_add_variable_text
    (* the claims about calls *)
    /\ gname_kind_claims O El_o O1 El_o1 MC St ty_c vr_c kd_c Rs tnm nmr Vs
         kind_of name_var type_kind
    /\ gdefinition_joined O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs
         Vs kind_of normal bv_var bv_name_mode create_var add_definition
         definition_holds
    /\ gequation_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tnm nmr
         add_equation
    /\ gneed_meet_binds_claims
    /\ gprover_keeps O El_o O1 El_o1 MC St te_c ty_c ans_c prover
    (* the model's values, at the type that the variable gets *)
    /\ binding_model_premises good good' tenv x_m
         (FlambdaTypeGrammar.unknown (kind_of_siof kind)) d
    (* the state of the call *)
    /\ gok St s
    /\ gheld St s (dacc, term, arg_ty, x, kind)
    /\ (forall s' : m_state MC,
          gok St s' -> gstays St s s' -> gheld St s' dacc ->
          r_env (Rs s')
            (gaccumulator_te O El_o O1 El_o1 MC dacc_c te_c denv_c dat_c
               da_text text_denv de_te s' dacc) tenv)
    /\ (forall s' : m_state MC,
          gok St s' -> gstays St s s' -> gheld St s' term ->
          term_reads s' term d)
    /\ gbound_variable_reads O El_o O1 El_o1 MC St bvar_c Vs normal bv_var
         bv_name_mode s x x_m
    /\ gneed_meet_answered O El_o O1 El_o1 MC St dacc_c te_c ty_c typing_env
         prover need_meet dacc arg_ty s.

End Need_meet_binds_premise.
