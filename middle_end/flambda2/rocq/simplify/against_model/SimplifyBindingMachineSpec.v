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


(* This file defines [gbinding_premise]: over a machine, the premise of
   the theorem about binding the variable of a result with
   [DA.add_variable], as one conjunction. SimplifyBindingStatesSpec.v
   states the theorem ([add_variable_starts_carried_statement]); there
   the instance of the conjunction at the machine of the text,
   [port_binding_premise], is the one premise of
   [add_variable_starts_machine_statement]. SimplifyBindingJointExample.v
   gives an instance at a toy machine.
   README.md explains the terms reading, contract, claim of text, held,
   over a machine and machine of the text.

   1. [gbinding_text_claims]: the claims of text of this file, that adding
      a variable to an accumulator, and to an environment, runs as its
      text.
   2. [binding_model_premises]: the nine premises of the theorem that
      speak of the model's values only.
   3. [gbinding_premise]: the whole premise, of the inputs of a call and
      of the state of the call.

   The laws and claims that [gbinding_premise] takes are unproved; the
   theorem assumes them.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import SimplifyBindingSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyNameReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyValueTextsMachineSpec SimplifyNameKindMachineSpec
  SimplifyDefinitionsMachineSpec SimplifyEquationClaimsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The unit's own two claims of text                                     *)
(* ======================================================================== *)

(* [da_text sx] and [de_text sx] give the text of an accumulator and of an
   environment at the state [sx]. *)
Record gbinding_text_claims (MC : machine)
    {Dacc DaccT Denv DenvT BVar Ty : Type}
    (da_text : m_state MC -> Dacc -> DaccT)
    (de_text : m_state MC -> Denv -> DenvT)
    (da_add_variable : Dacc -> BVar -> Ty -> m_comp MC Dacc)
    (da_add_variable_text : DaccT -> BVar -> Ty -> m_comp MC DaccT)
    (de_add_variable : Denv -> BVar -> Ty -> m_comp MC Denv)
    (de_add_variable_text : DenvT -> BVar -> Ty -> m_comp MC DenvT)
    : Prop := {
  (* Adding a variable to an accumulator runs as its text, for the text
     at any state [sx]: [text_da_add_variable] (SimplifyBindingSpec.v)
     over a machine. *)
  g_text_da_add_variable :
    forall (sx : m_state MC) (dacc : Dacc) (x : BVar) (ty : Ty),
      gruns_as_text MC (da_add_variable dacc x ty) (da_text sx)
        (da_add_variable_text (da_text sx dacc) x ty);
  (* Adding a variable to an environment runs as its text, for the text
     at any state [sx]: [text_de_add_variable] (SimplifyBindingSpec.v)
     over a machine. *)
  g_text_de_add_variable :
    forall (sx : m_state MC) (denv : Denv) (x : BVar) (ty : Ty),
      gruns_as_text MC (de_add_variable denv x ty) (de_text sx)
        (de_add_variable_text (de_text sx denv) x ty)
}.

(* ======================================================================== *)
(* 2. What is asked of the model's values alone                             *)
(* ======================================================================== *)

(* The nine premises of the theorem that speak only of the model's
   values: of the typing environment [tenv], the variable [x_m] that the
   [Let] binds, the type [ty_m] that Simplify gives it, and [d]. *)
Definition binding_model_premises
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (ty_m : flambda_type)
    (d : named) : Prop :=
  typing_env_well_formed tenv = true
  /\ Typing_env.mem None tenv (Name_var x_m) = false
  /\ typing_env_fits tenv
  /\ type_fits tenv ty_m
  /\ (forall y : variable,
        In y (free_variables ty_m) -> in_scope_in_terms tenv y)
  /\ runs_typed tenv d ty_m
  /\ good_valid good
  /\ type_tags_hold good tenv x_m d ty_m
  /\ good_kept_by_binding good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
       d.

(* ======================================================================== *)
(* 3. The whole premise of the theorem                                      *)
(* ======================================================================== *)

Section Binding_premise.

  Context (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine).

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Context (St : gstates).
  (* The codes: of the types that the readings interpret; of a kind, a
     name, a variable and a bound name; of an environment; of the texts
     of an accumulator and of an environment. *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c nm_c vr_c bname_c denv_c dat_c
       det_c : code).
  Context (ND Mode : Type).
  (* The readings at a state, the view of the table of names, and the
     readings of a variable and of a kind. *)
  Context
    (Rs : m_state MC ->
          greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
    (tnm : gtable_view MC (El nm_c) ND) (nmr : ND -> name -> Prop)
    (Vs : m_state MC -> El vr_c -> variable)
    (kind_of : El kd_c -> flambda_kind).
  (* The normal name mode. *)
  Context (normal : Mode).
  (* The texts at a state, the environment that the text of an
     accumulator has, and the typing environment that [de_te] gives an
     environment at a state. *)
  Context (da_text : m_state MC -> El dacc_c -> El dat_c)
    (de_text : m_state MC -> El denv_c -> El det_c)
    (text_denv : El dat_c -> El denv_c)
    (de_te : m_state MC -> El denv_c -> El te_c).
  (* The calls of the claims of text, and the texts of adding a
     variable. *)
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
  (* The calls of the claims about calls. *)
  Context (name_var : El vr_c -> m_comp MC (El nm_c))
    (type_kind : El ty_c -> m_comp MC (El kd_c))
    (bv_var : El bvar_c -> m_comp MC (El vr_c))
    (bv_name_mode : El bvar_c -> m_comp MC Mode)
    (create_var : El bvar_c -> m_comp MC (El bname_c))
    (add_definition :
       El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c))
    (add_equation : El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c)).

  (* The typing environment of an accumulator at the state [sx]: [de_te sx]
     of the environment of its text. It makes no call; no conjunct of
     [gbinding_premise] uses the field [r_accumulator] of the readings. *)
  Definition gaccumulator_te (sx : m_state MC) (dacc : El dacc_c)
      : El te_c :=
    de_te sx (text_denv (da_text sx dacc)).

  (* The whole premise of the theorem, of the inputs of a call and of its
     state [s]. Of the laws of the states it takes only [gtype_env_follow],
     and of the claims about definitions only [gdefinition_joined]. *)
  Definition gbinding_premise
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : El dacc_c) (x : El bvar_c) (ty : El ty_c)
      (tenv : Typing_env.t) (x_m : variable) (ty_m : flambda_type)
      (d : named) (s : m_state MC) : Prop :=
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
    (* the model's values *)
    /\ binding_model_premises good good' tenv x_m ty_m d
    (* the state of the call *)
    /\ gok St s
    /\ gheld St s (dacc, x, ty)
    /\ r_env (Rs s) (gaccumulator_te s dacc) tenv
    /\ r_type (Rs s) ty = Some ty_m
    /\ gbound_variable_reads O El_o O1 El_o1 MC St bvar_c Vs normal bv_var
         bv_name_mode s x x_m.

End Binding_premise.
