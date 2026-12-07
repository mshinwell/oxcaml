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


(* This file defines [gbinding_fully_premise] over a machine: the whole
   premise, as one conjunction, of the theorem about binding a result
   variable with [DA.add_variable]. The form of that theorem at the machine
   of the text, [add_variable_keeps_terms_machine_statement]
   (SimplifyBindingFullyStatesSpec.v), takes the instance of this
   conjunction as its one premise. README.md explains the terms reading,
   over a machine and nest of premises on calls.

   The conjunction is [gbinding_premise] (SimplifyBindingMachineSpec.v),
   two laws of readings ([creading_follows]) and the nest
   [gbinding_keeps_after], a nest of premises that the caller must
   establish.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import SimplifyBindingSpec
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
  (* The codes of [gbinding_premise], and the code of a record of the
     uses of continuations. *)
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
  (* The texts of accumulators and environments, read at a state. *)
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

  (* The record of the uses of continuations of an accumulator at a state:
     the text of the record of uses in the text of the accumulator. *)
  Definition gaccumulator_uses (sx : m_state MC) (dacc : El dacc_c)
      : CueT :=
    cue_text sx (text_cue (da_text sx dacc)).

  (* The nest of premises on the six calls that [DA.add_variable] makes, in
     order, each asked by [glater_ok] from the states after the end of the
     call before, or after [s0] for the first. [add_definition] takes the
     typing environment of [dacc] at [s0]. Every reading of what
     [add_equation] answers, at the state where it returns, keeps every
     reading of its input at the state of that call ([typing_env_kept]).
     It is the counterpart of [binding_keeps] (SimplifyBindingSpec.v) in
     the form of the states. *)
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

  (* The whole premise of the theorem, for the inputs of a call of
     [da_add_variable] and the state [s] of the call. *)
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
    (* A held accumulator has the same text at later states, and so does a
       held record of uses. They serve one conclusion: the accumulator
       answered, at return, has the record of uses of the one given. *)
    /\ creading_follows St dacc_c da_text
    /\ creading_follows St cue_c cue_text
    (* The nest at the state of the call. *)
    /\ gbinding_keeps_after dacc x ty s.

End Binding_fully_premise.
