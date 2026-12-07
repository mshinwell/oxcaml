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


(* This file defines, over a machine (SimplifyMachineSpec.v) and with codes
   for the types of values (SimplifyCodesSpec.v), the three premises that a
   theorem concluding [result_binds_fully_text] adds to the premise of the
   theorem about the same function with its result variable bound. Such a
   function gives the result variable its type and then makes the result.
   The three name only the maker of results, the adding of a variable and
   the calls of the binding, so they are stated once, here. Nothing is
   proved in this file. [result_binds_fully_text], the forms of the three
   over the states of the Rocq text of Simplify and their instances at its
   machine are in SimplifyFullyPremisesStatesSpec.v. README.md explains
   the terms reading, contract, model and Rocq text of Simplify.

   [gresult_names_ok] is a claim on the maker of results, asked from every
   state that satisfies the condition [gok] of [St] and holds the inputs of
   the call ([gheld], SimplifyCodesSpec.v). The other two are asked only
   from the states after the state [s] of the call of the function
   ([gstays]): [gkept_by_binding_after], about the adding of a variable,
   and [gbinding_keeps_given], which asks [gbinding_keeps_after]
   (SimplifyBindingFullyMachineSpec.v) for the types that [may_give]
   selects. No contract gives the last; the head of
   SimplifyBindingFullyMachineSpec.v says why. The theorems that take the
   three assume them.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyAgainstModel Require Import SimplifyBindingSpec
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
  (* The codes of the types that the readings relate; of a kind, a term,
     a name, a variable and a bound name; and of an environment and the
     text of an accumulator. *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c named_c nm_c vr_c bname_c denv_c
       dat_c : code).
  (* The type of a result. *)
  Context (Res : Type).
  (* The readings at each state. *)
  Context
    (Rs : m_state MC ->
          greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c)).
  (* The text of an accumulator at a state; the environment of such a
     text; and the typing environment of an environment at a state,
     through its text. *)
  Context (da_text : m_state MC -> El dacc_c -> El dat_c)
    (text_denv : El dat_c -> El denv_c)
    (de_te : m_state MC -> El denv_c -> El te_c).
  (* The adding of a variable and the maker of results. *)
  Context
    (da_add_variable :
       El dacc_c -> El bvar_c -> El ty_c -> m_comp MC (El dacc_c))
    (spr_create : El named_c -> bool -> El dacc_c -> m_comp MC Res).
  (* The six calls whose returns [gbinding_keeps_after] constrains. *)
  Context (name_var : El vr_c -> m_comp MC (El nm_c))
    (type_kind : El ty_c -> m_comp MC (El kd_c))
    (bv_var : El bvar_c -> m_comp MC (El vr_c))
    (create_var : El bvar_c -> m_comp MC (El bname_c))
    (add_definition :
       El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c))
    (add_equation : El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c)).

  (* From every state with [gok] that holds the term, the flag and the
     accumulator, if the maker of results returns, its result satisfies
     [names_fit] at the state after the call. *)
  Definition gresult_names_ok (names_fit : m_state MC -> Res -> Prop)
      : Prop :=
    forall (term : El named_c) (try_reify : bool) (dacc : El dacc_c),
      gif_returns_ok St (term, try_reify, dacc)
        (spr_create term try_reify dacc) (fun _ r s' => names_fit s' r).

  (* For every type and every state with [gok] after the call's state [s]:
     if that state holds the accumulator, the variable and the type, and
     the adding of the variable returns from it, [kept] relates the
     accumulator at [s] to the one returned, at every state after the one
     where the adding ended. *)
  Definition gkept_by_binding_after
      (kept : m_state MC -> El dacc_c -> m_state MC -> El dacc_c -> Prop)
      (dacc : El dacc_c) (x : El bvar_c) (s : m_state MC) : Prop :=
    forall ty : El ty_c,
      glater_ok St s (dacc, x, ty) (da_add_variable dacc x ty)
        (fun _ dacc' sb' =>
           forall s1 : m_state MC, gstays St sb' s1 -> kept s dacc s1 dacc').

  (* [gbinding_keeps_after] holds at every state [sb] with [gok] after the
     call's state [s], if [sb] holds the accumulator, the variable and a
     type [ty], and [ty] has at [sb] a reading that [may_give] selects. *)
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
