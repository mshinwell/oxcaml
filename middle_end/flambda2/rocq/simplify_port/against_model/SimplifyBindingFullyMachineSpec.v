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

(* CR mshinwell: [gbinding_keeps_after] asks the calls of the adding of
   a variable ([DA.add_variable]) in the order of the compiler's text.
   It is a predicate of these proofs, and not a transcription of that
   text as a function (PROVENANCE.md has the row). This file has the MIT
   header of an original file: are more credits owed? *)


(* THE BINDING OF THE VARIABLE OF A RESULT, IN THE FORM THAT A [Let]
   TAKES, OVER A MACHINE: THE WHOLE PREMISE OF THE THEOREM AS ONE
   CONJUNCTION ([gbinding_fully_premise]). The theorem is
   [keeps_terms_carried] of
   SimplifyBindingFullyStatesSpec.v; its statement over the machine of
   the text takes the instance of this conjunction as its one premise.

   THE CONJUNCTION IS THAT OF THE BINDING ([gbinding_premise],
   SimplifyBindingMachineSpec.v, fourteen conjuncts, taken as it is)
   AND THREE MORE.
   1. THE TEXT OF AN ACCUMULATOR FOLLOWS THE STATES: of an accumulator
      held, its text read at a later state is its text read at the
      earlier one ([creading_follows], SimplifyStateLawsMachineSpec.v).
   2. THE TEXT OF A RECORD OF USES FOLLOWS THE STATES, in the same
      form. The record of the uses of continuations of an accumulator
      is a part of its text ([text_cue]); what is compared is the
      text of that record ([cue_text]), read at a state
      ([gaccumulator_uses]).
      THE TWO ARE LAWS OF READINGS. They are asked for one conclusion
      only: the record of the uses of the accumulator answered, read
      at the state after, is that of the accumulator given, read at
      the state of the call.
   3. WHAT THE EQUATION ANSWERS KEEPS THE ENVIRONMENT THAT THE
      DEFINITION ANSWERED ([gbinding_keeps_after]), of the state [s0]
      of the call: A NEST over the six calls that the text of the
      adding of a variable makes, in their order: the kind of the
      type; the bound name; the definition, in the typing environment
      of the accumulator READ AT [s0]; the variable of the bound
      variable; its name; the equation. EACH CALL IS ASKED FROM THE
      STATES AFTER THE STATE WHERE THE ONE BEFORE ENDED ([glater_ok]),
      the first from the states after [s0], and from such a state
      that holds its inputs. Of the last: for every environment of
      the model that the typing environment given to the equation
      reads as at the state of that call, and every one that the
      typing environment answered reads as at the state after, the
      second keeps the first ([typing_env_kept],
      FlambdaMeetKeepsSpec.v).
      IT IS A PREMISE OF THE CALL THAT NO CLAIM GIVES, NOT A CLAIM ABOUT
      THE EQUATION: the like is false of some meets, so no group says
      it of every equation. IT IS THE LANDED PREMISE [binding_keeps]
      (SimplifyBindingSpec.v), asked from the states of record, AND
      THE DEBT THAT THE THEOREM OF THE BINDING LEFT TO A CALLER: that
      this equation keeps. IT DOES NOT SAY THAT A CALL RETURNS, and it
      is no record of one run: where a call of the nest does not
      return, nothing is asked after it.

   NOTHING HERE IS PROVED OF THE COMPILER. THE INSTANCE AT SIMPLIFY'S
   ROCQ TEXT is in SimplifyBindingFullyStatesSpec.v.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import SimplifyBindingSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyNameReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyValueTextsMachineSpec SimplifyNameKindMachineSpec
  SimplifyDefinitionsMachineSpec SimplifyEquationClaimsSpec
  SimplifyBindingMachineSpec.
Import ListNotations.

Section Binding_fully_premise.

  Context (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine).

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Context (St : gstates).
  (* The codes of [gbinding_premise], and the code of a record of
     uses. *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c nm_c vr_c bname_c denv_c dat_c
       det_c cue_c : code).
  Context (ND Mode CueT : Type).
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
  (* The record of the uses of the text of an accumulator, and the
     text of a record of uses, read at a state. *)
  Context (text_cue : El dat_c -> El cue_c)
    (cue_text : m_state MC -> El cue_c -> CueT).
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

  (* THE RECORD OF THE USES OF AN ACCUMULATOR, read at a state: the
     text of the record of uses of the text of the accumulator. *)
  Definition gaccumulator_uses (sx : m_state MC) (dacc : El dacc_c)
      : CueT :=
    cue_text sx (text_cue (da_text sx dacc)).

  (* WHAT THE EQUATION ANSWERS KEEPS THE ENVIRONMENT THAT THE DEFINITION
     ANSWERED, asked from the states after [s0], one call after
     another. The typing environment given to the definition is that
     of the accumulator read at [s0]. *)
  Definition gbinding_keeps_after (dacc : El dacc_c) (x : El bvar_c)
      (ty : El ty_c) (s0 : m_state MC) : Prop :=
    glater_ok St s0 (dacc, x, ty) (type_kind ty)
      (fun _ k s1 =>
         glater_ok St s1 x (create_var x)
           (fun _ the_name s2 =>
              glater_ok St s2
                (gaccumulator_te O El_o O1 El_o1 MC dacc_c te_c denv_c dat_c
                   da_text text_denv de_te s0 dacc,
                 the_name, k)
                (add_definition
                   (gaccumulator_te O El_o O1 El_o1 MC dacc_c te_c denv_c
                      dat_c da_text text_denv de_te s0 dacc)
                   the_name k)
                (fun _ te' s3 =>
                   glater_ok St s3 x (bv_var x)
                     (fun _ v s4 =>
                        glater_ok St s4 v (name_var v)
                          (fun _ nm s5 =>
                             glater_ok St s5 (te', nm, ty)
                               (add_equation te' nm ty)
                               (fun s te'' s' =>
                                  forall tenv tenv' : Typing_env.t,
                                    r_env (Rs s) te' tenv ->
                                    r_env (Rs s') te'' tenv' ->
                                    typing_env_kept tenv tenv')))))).

  (* THE WHOLE PREMISE OF THE THEOREM, of the inputs of a call of the
     text and of the state [s] of that call: the whole premise of the
     binding, and three more. *)
  Definition gbinding_fully_premise
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : El dacc_c) (x : El bvar_c) (ty : El ty_c)
      (tenv : Typing_env.t) (x_m : variable) (ty_m : flambda_type)
      (d : named) (s : m_state MC) : Prop :=
    gbinding_premise O El_o O1 El_o1 MC St dacc_c te_c ty_c smp_c bvar_c
      kd_c nm_c vr_c bname_c denv_c dat_c det_c ND Mode Rs tnm nmr Vs
      kind_of normal da_text de_text text_denv de_te da_denv de_typing_env
      da_add_variable da_add_variable_text de_add_variable
      de_add_variable_text name_var type_kind bv_var bv_name_mode create_var
      add_definition add_equation good good' dacc x ty tenv x_m ty_m d s
    (* the two laws of the texts, for the record of the uses *)
    /\ creading_follows St dacc_c da_text
    /\ creading_follows St cue_c cue_text
    (* the nest of the state of the call *)
    /\ gbinding_keeps_after dacc x ty s.

End Binding_fully_premise.
