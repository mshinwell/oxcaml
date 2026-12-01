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


(* THE THREE PREMISES THAT A STATEMENT IN THE FORM THAT A [Let] TAKES
   ADDS TO THE STATEMENT OF A RESULT BOUND, OVER A MACHINE AND OVER
   CODES. NOTHING IS PROVED HERE. This file names no function of the
   Rocq text of Simplify. The three in the form of the states, and
   their instances at the machine of the text, are in
   SimplifyFullyPremisesStatesSpec.v.

   WHAT THIS FILE IS FOR. A statement in the form with more is about
   a function that gives the variable of a result its type and then
   makes the result. Over a machine, the whole premise of such a
   theorem is the whole premise of the theorem of its result bound
   with THREE PREMISES MORE AND NO LAW MORE. The three name the maker
   of results, the adding of a variable and the calls of the binding,
   and no other call of one function: so they are stated ONCE, here,
   and the conjunction of a unit takes them as they are.

   THE THREE.
   1. THE FREE NAMES OF THE TERM THAT A RESULT KEEPS
      ([gresult_names_ok]): one claim on the maker of results. What
      it says ([names_fit], a piece of structure) is read at the
      state after the call. IT IS ASKED FROM EVERY STATE WITH [gok]
      THAT HOLDS THE THREE INPUTS OF THE CALL, as each claim on a call
      is: IT IS NOT ANCHORED AT THE STATE OF A CALL OF THE FUNCTION.
   2. WHAT THE CALLER KEEPS ([gkept_by_binding_after]): ANCHORED AT THE
      STATE [s] OF THE CALL of the function. [kept] is a relation of
      an accumulator at a state and an accumulator at a state. Of
      the accumulator and the variable of the call, and of every
      type: from a state after [s] that holds the three, if the
      adding of the variable returns, [kept] holds from the
      accumulator given at [s] to the accumulator answered at every
      state after the one where the adding ended.
   3. THE NEST OF THE BINDING, FOR EVERY TYPE THAT THE FUNCTION MAY GIVE
      THE VARIABLE ([gbinding_keeps_given]): ANCHORED AT THE STATE [s]
      OF THE CALL too. It is [gbinding_keeps_after]
      (SimplifyBindingFullyMachineSpec.v) at every state after [s]
      that holds the accumulator, the variable and a type, where the
      type reads there as a type of the model that [may_give] has.
      NO CLAIM GIVES IT (the head of that file says why). It does not
      say that a call returns.
   SO, OF THE THREE: THE FIRST IS ASKED AT EVERY STATE WITH [gok] THAT
   HOLDS ITS INPUTS; ONLY THE OTHER TWO ARE ANCHORED, and they are
   asked from the states after the state of the call.

   EACH OF THE THREE IS A PREMISE: ASSUMED BY A THEOREM THAT TAKES IT,
   NOT PROVED. NOTHING HERE IS PROVED OF THE COMPILER.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyPortAgainstModel Require Import SimplifyBindingSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyNameReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyValueTextsMachineSpec SimplifyNameKindMachineSpec
  SimplifyDefinitionsMachineSpec SimplifyEquationClaimsSpec
  SimplifyBindingMachineSpec SimplifyBindingFullyMachineSpec.
Import ListNotations.

Section Fully_premises.

  Context (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine).

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Context (St : gstates).
  (* The codes: those of the readings; a kind, a term, a name, a
     variable and a bound name; an environment and the text of an
     accumulator. *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c named_c nm_c vr_c bname_c denv_c
       dat_c : code).
  (* The type of a result. *)
  Context (Res : Type).
  (* The readings. *)
  Context
    (Rs : m_state MC ->
          greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c)).
  (* The texts: of an accumulator, read at a state; the environment
     of the text of an accumulator; the typing environment of an
     environment, read through its text at a state. *)
  Context (da_text : m_state MC -> El dacc_c -> El dat_c)
    (text_denv : El dat_c -> El denv_c)
    (de_te : m_state MC -> El denv_c -> El te_c).
  (* The adding of a variable and the maker of results. *)
  Context
    (da_add_variable :
       El dacc_c -> El bvar_c -> El ty_c -> m_comp MC (El dacc_c))
    (spr_create : El named_c -> bool -> El dacc_c -> m_comp MC Res).
  (* The calls of the claims of the binding. *)
  Context (name_var : El vr_c -> m_comp MC (El nm_c))
    (type_kind : El ty_c -> m_comp MC (El kd_c))
    (bv_var : El bvar_c -> m_comp MC (El vr_c))
    (create_var : El bvar_c -> m_comp MC (El bname_c))
    (add_definition :
       El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c))
    (add_equation : El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c)).

  (* THE FREE NAMES OF THE TERM THAT A RESULT KEEPS. The piece of
     structure: what a result says of its names, read at a state
     ([names_fit]). The call: the maker of results. From every state
     with [gok] that holds the term, the flag and the accumulator, if
     the maker returns, the result has [names_fit] at the state
     after. *)
  Definition gresult_names_ok (names_fit : m_state MC -> Res -> Prop)
      : Prop :=
    forall (term : El named_c) (try_reify : bool) (dacc : El dacc_c),
      gif_returns_ok St (term, try_reify, dacc)
        (spr_create term try_reify dacc) (fun _ r s' => names_fit s' r).

  (* WHAT THE CALLER KEEPS, of the state [s] of the call: from a state
     after [s] that holds the accumulator, the variable and a type,
     if the adding of the variable returns, [kept] holds from the
     accumulator at [s] to the accumulator answered at every state
     after the one where the call ended. *)
  Definition gkept_by_binding_after
      (kept : m_state MC -> El dacc_c -> m_state MC -> El dacc_c -> Prop)
      (dacc : El dacc_c) (x : El bvar_c) (s : m_state MC) : Prop :=
    forall ty : El ty_c,
      glater_ok St s (dacc, x, ty) (da_add_variable dacc x ty)
        (fun _ dacc' sb' =>
           forall s1 : m_state MC, gstays St sb' s1 -> kept s dacc s1 dacc').

  (* THE NEST OF THE BINDING, FOR EVERY TYPE THAT THE FUNCTION MAY GIVE,
     of the state [s] of the call: at every state [sb] after [s] that
     holds the accumulator, the variable and a type, where the type
     reads as a type of the model that [may_give] has. *)
  Definition gbinding_keeps_given (may_give : flambda_type -> Prop)
      (dacc : El dacc_c) (x : El bvar_c) (s : m_state MC) : Prop :=
    forall (sb : m_state MC) (ty : El ty_c) (ty_m : flambda_type),
      gok St sb -> gstays St s sb -> gheld St sb (dacc, x, ty) ->
      r_type (Rs sb) ty = Some ty_m -> may_give ty_m ->
      gbinding_keeps_after O El_o O1 El_o1 MC St dacc_c te_c ty_c smp_c
        bvar_c kd_c nm_c vr_c bname_c denv_c dat_c Rs da_text text_denv de_te
        name_var type_kind bv_var create_var add_definition add_equation dacc
        x ty sb.

End Fully_premises.
