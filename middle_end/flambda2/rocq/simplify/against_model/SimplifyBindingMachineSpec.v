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


(* THE BINDING OF THE VARIABLE OF A RESULT, OVER A MACHINE: the two
   claims of text that are the unit's own, and THE WHOLE PREMISE OF
   THE THEOREM AS ONE CONJUNCTION ([gbinding_premise]). The theorem is
   [add_variable_starts_carried] of SimplifyBindingStatesSpec.v
   ([add_variable_starts_states], which concludes less, is a
   corollary of it); its statement over the machine of the text takes
   the instance of this conjunction as its one premise.

   WHAT IS HERE.
   1. THE UNIT'S OWN TWO CLAIMS OF TEXT ([gbinding_text_claims]): the
      adding of a variable to an accumulator, and to an environment,
      each runs as its text, in the form [gruns_as_text] of
      SimplifyMachineSpec.v. The text of a declared value is read at
      a state [sx]. EACH CLAIM IS OF EVERY FUEL AND EVERY STATE, AND
      OF THE TEXT READ AT ANY STATE [sx]. At the instance of
      Simplify's Rocq text the text is a function of that text; at a
      toy it is a computation of the toy.
      THE TWO CLAIMS OF TEXT OF A VALUE that the unit takes too (the
      environment of an accumulator, the typing environment of an
      environment) are not stated here: they are the group
      [gvalue_text_claims] of SimplifyValueTextsMachineSpec.v.
   2. WHAT IS ASKED OF THE MODEL'S VALUES ALONE
      ([binding_model_premises]): the nine premises of the theorem
      that are of no machine, no state and no reading.
   3. THE WHOLE PREMISE ([gbinding_premise]), of the inputs of a call
      and of the state [s] of that call:
      - TWO LAWS OF THE STATES, AND NOT THE FIFTEEN: the reading of a
        type and of an environment follows the states
        ([gtype_env_follow], SimplifyStateLawsMachineSpec.v), the two
        that the proof uses. The group of the fifteen laws
        ([gstate_laws]) gives them and is not taken;
      - THE TEXT OF A VALUE HELD IS HELD, of the two texts that the
        proof reads: the text of an accumulator and the text of an
        environment ([creading_held], the same file), each read at a
        state;
      - the two claims of text of a value and the unit's own two;
      - the claims about calls: the name of a variable and the kind
        of a type ([gname_kind_claims],
        SimplifyNameKindMachineSpec.v); THE DEFINITION, ITS JOINED
        FIELD ALONE ([gdefinition_joined],
        SimplifyDefinitionsMachineSpec.v): the group of the
        definitions has two fields, and the other one (a bound
        variable made reads as its variable) is not used by the proof
        and is not taken; the adding of an equation
        ([gequation_claims], SimplifyEquationClaimsSpec.v);
      - what is asked of the model's values alone;
      - of the state of the call: it has [gok], it holds the
        accumulator, the bound variable and the type, and THE START
        CONDITION: the typing environment of the text of the
        accumulator, read at that state, reads there as [tenv]; the
        type reads there as [ty_m]; the bound variable reads as [x_m]
        from the states after it ([gbound_variable_reads]).
      THE TYPING ENVIRONMENT OF AN ACCUMULATOR is the composition of
      the readings of the claims of text of a value: the typing
      environment of the text of the environment of the text of the
      accumulator. NO CALL IS IN THAT READING OF AN ACCUMULATOR, AND NO
      CONJUNCT NAMES THE FIELD [r_accumulator] OF THE READINGS. At the
      Rocq text that field is the landed reading of an accumulator,
      which is two declared calls asked at every fuel and from every
      state; the law that says that it follows the states is one of
      the fifteen and is not among the two that are taken. The record
      of readings that an instance gives still has the field; no
      conjunct reads it.

   NOTHING HERE IS PROVED OF THE COMPILER. THE INSTANCE AT SIMPLIFY'S
   ROCQ TEXT is in SimplifyBindingStatesSpec.v; an instance at a toy
   that has a maker is in SimplifyBindingJointExample.v.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import SimplifyBindingSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyNameReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyValueTextsMachineSpec SimplifyNameKindMachineSpec
  SimplifyDefinitionsMachineSpec SimplifyEquationClaimsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The unit's own two claims of text                                     *)
(* ======================================================================== *)

(* [da_text] and [de_text]: the text of an accumulator and of an
   environment, read at a state. Of each claim, a call and THE TEXT
   THAT IT RUNS AS. The calls: the adding of a variable to an
   accumulator; the adding of a variable to an environment. *)
Record gbinding_text_claims (MC : machine)
    {Dacc DaccT Denv DenvT BVar Ty : Type}
    (da_text : m_state MC -> Dacc -> DaccT)
    (de_text : m_state MC -> Denv -> DenvT)
    (da_add_variable : Dacc -> BVar -> Ty -> m_comp MC Dacc)
    (da_add_variable_text : DaccT -> BVar -> Ty -> m_comp MC DaccT)
    (de_add_variable : Denv -> BVar -> Ty -> m_comp MC Denv)
    (de_add_variable_text : DenvT -> BVar -> Ty -> m_comp MC DenvT)
    : Prop := {
  (* The adding of a variable to an accumulator runs as its text. The
     landed [text_da_add_variable]. *)
  g_text_da_add_variable :
    forall (sx : m_state MC) (dacc : Dacc) (x : BVar) (ty : Ty),
      gruns_as_text MC (da_add_variable dacc x ty) (da_text sx)
        (da_add_variable_text (da_text sx dacc) x ty);
  (* The adding of a variable to an environment runs as its text. The
     landed [text_de_add_variable]. *)
  g_text_de_add_variable :
    forall (sx : m_state MC) (denv : Denv) (x : BVar) (ty : Ty),
      gruns_as_text MC (de_add_variable denv x ty) (de_text sx)
        (de_add_variable_text (de_text sx denv) x ty)
}.

(* ======================================================================== *)
(* 2. What is asked of the model's values alone                             *)
(* ======================================================================== *)

(* The nine premises of the theorem that are of the model alone: of
   the environment [tenv] of the [Let], the variable [x_m] that it
   binds, the type [ty_m] that Simplify gives the variable, and the
   defining expression [d]. Each is a definition of
   SimplifyBindingSpec.v or of the model, used as it is. *)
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
  (* The codes: of the types of the readings; of a kind, a name, a
     variable and a bound name; of an environment; of the texts of an
     accumulator and of an environment. *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c nm_c vr_c bname_c denv_c dat_c
       det_c : code).
  Context (ND Mode : Type).
  (* The readings and the view of the names. *)
  Context
    (Rs : m_state MC ->
          greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
    (tnm : gtable_view MC (El nm_c) ND) (nmr : ND -> name -> Prop)
    (Vs : m_state MC -> El vr_c -> variable)
    (kind_of : El kd_c -> flambda_kind).
  (* The normal name mode. *)
  Context (normal : Mode).
  (* The texts. *)
  Context (da_text : m_state MC -> El dacc_c -> El dat_c)
    (de_text : m_state MC -> El denv_c -> El det_c)
    (text_denv : El dat_c -> El denv_c)
    (de_te : m_state MC -> El denv_c -> El te_c).
  (* The calls of the claims of text, and the two texts. *)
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

  (* THE TYPING ENVIRONMENT OF AN ACCUMULATOR, read at a state: the
     typing environment of the text of the environment of the text of
     the accumulator. *)
  Definition gaccumulator_te (sx : m_state MC) (dacc : El dacc_c)
      : El te_c :=
    de_te sx (text_denv (da_text sx dacc)).

  (* THE WHOLE PREMISE OF THE THEOREM, of the inputs of a call of the
     text and of the state [s] of that call. *)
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
