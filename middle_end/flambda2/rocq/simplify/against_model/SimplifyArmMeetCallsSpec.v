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


(* This file states, over a machine, a premise on one call of the meet
   [T.meet] in a run, and a theorem that derives it from the claims of the
   meet. README.md explains the terms reading, contract, over a machine, the
   form of the states, anchored, [ok], held and [stays].

   The contract [meet_kept] of the group [environments]
   (SimplifyTypingEnvContractsSpec.v) is stated at one reading for all
   states. Suppose that the inputs have readings [tenv], [t1] and [t2] such
   that [typing_env_fits] holds of [tenv] and both types fit [tenv] and have
   one kind ([meet_asked]); that no type bound in [tenv] and neither input
   type has an extension with an equation; and that one input type is an
   alias of a constant. Then, if the meet returns a type and an environment,
   for every pair of readings [t] and [tenv'] of these, [tenv'] keeps [tenv]
   ([typing_env_kept]), [t] fits [tenv'] and [t] has the kind of [t1].

   [gmeet_kept_calls] says the same of one call, anchored at a state, with
   the readings [Rs s] of the state [s] of the call for the inputs and
   [Rs s'] of the state [s'] after it for the outputs.
   [gmeet_all_give_kept_calls_statement] derives it from the claims of each
   reading; it is proved in SimplifyArmMeetCallsProofs.v.
   SimplifyArmMeetCallsPortSpec.v states the premise at the machine of the
   Rocq text of Simplify. The definitions and the statement follow those of
   SimplifyTermsCallsSpec.v for [meet_terms]. No function of the compiler is
   transcribed here. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From Simplify.decl Require Or_bottom.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyTypingEnvContractsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEnvironmentsMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premise on a call of the meet                                     *)
(* ======================================================================== *)

(* This is the sentence of [meet_kept] for one return of the meet from [s]
   to [s'], with [Rs s] for the inputs and [Rs s'] for the outputs. It is the
   body of [gok_answers] at the predicate of [ge_meet_kept]. *)
Definition gmeet_kept_guarded {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine} (te_c ty_c : code O O1)
    {Dacc Smp BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
    (s : m_state MC)
    (answer :
       Simplify.decl.Or_bottom.t
         (El El_o El_o1 ty_c * El El_o El_o1 te_c))
    (s' : m_state MC) : Prop :=
  forall (tenv : Typing_env.t) (t1 t2 : flambda_type),
    gmeet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
    forall (ty : El El_o El_o1 ty_c) (te' : El El_o El_o1 te_c)
      (tenv' : Typing_env.t) (t : flambda_type),
      answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
      r_env (Rs s') te' tenv' ->
      r_type (Rs s') ty = Some t ->
      no_extensions tenv ->
      equation_names_with_kinds t1 = [] ->
      equation_names_with_kinds t2 = [] ->
      one_constant t1 \/ one_constant t2 ->
      typing_env_kept tenv tenv' /\ type_fits tenv' t
      /\ FlambdaTypeGrammar.kind t = FlambdaTypeGrammar.kind t1.

(* At every fuel and every state with [ok] that comes after [s0] and holds
   [te], [ty1] and [ty2], if [meet te ty1 ty2] returns, [gmeet_kept_guarded]
   holds of the return. It is a premise of statements, not a contract. *)
Definition gmeet_kept_calls (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c ty_c : code O O1)
    {Dacc Smp BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (meet :
       El El_o El_o1 te_c -> El El_o El_o1 ty_c -> El El_o El_o1 ty_c ->
       m_comp MC
         (Simplify.decl.Or_bottom.t
            (El El_o El_o1 ty_c * El El_o El_o1 te_c)))
    (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
    (s0 : m_state MC) : Prop :=
  glater_ok St s0 (te, ty1, ty2) (meet te ty1 ty2)
    (gmeet_kept_guarded te_c ty_c Rs te ty1 ty2).

(* ======================================================================== *)
(* 2. What is proved of the premise                                         *)
(* ======================================================================== *)

(* The claims of each reading ([gmeet_every_claims], through its field
   [ge_meet_kept]) give the premise [gmeet_kept_calls] at every [s0]. *)
Definition gmeet_all_give_kept_calls_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c ty_c : code O O1)
    (Dacc Smp BVar : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (meet :
       El El_o El_o1 te_c -> El El_o El_o1 ty_c -> El El_o El_o1 ty_c ->
       m_comp MC
         (Simplify.decl.Or_bottom.t
            (El El_o El_o1 ty_c * El El_o El_o1 te_c))),
    gmeet_every_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet ->
    forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
      (s0 : m_state MC),
      gmeet_kept_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1 ty2
        s0.
