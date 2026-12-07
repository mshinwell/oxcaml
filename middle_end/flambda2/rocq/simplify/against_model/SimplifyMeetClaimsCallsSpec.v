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


(* The group [gmeet_claims] (SimplifyEnvironmentsMachineSpec.v) has two
   fields, [g_meet_ok] and [g_meet_bottom], each a claim about every call of
   the meet. This file states each field as a premise on one call, in the
   form over a machine. README.md explains the terms reading, over a machine,
   [ok], held, [stays] and anchored.

   [gmeet_witness_calls] and [gmeet_bottom_calls] are anchored premises
   ([glater_ok]) on the call of [meet] on [te], [ty1] and [ty2]: they ask from
   the states that come after [s0], have [ok] and hold the inputs. Both take
   the inputs at a reading of the state of the call; only
   [gmeet_witness_calls] takes the answer at a reading of the state after.

   The two statements, proved in SimplifyMeetClaimsCallsProofs.v:
   - [gmeet_claims_give_calls_statement]: the group gives both premises.
   - [gmeet_calls_give_claims_statement]: where [gstays] is reflexive, both
     premises, for every call and every [s0], give the group.
   SimplifyMeetClaimsCallsPortSpec.v states the same at the machine of the
   Rocq text of Simplify. The comment on the field [meet_witness_ok] of
   [meet_claims] (SimplifyEnvironmentsPortSpec.v) says what is known of
   [g_meet_ok] at the model's meet.

   The bodies of [gmeet_witness_guarded] and [gmeet_bottom_guarded] repeat
   those of [g_meet_ok] and [g_meet_bottom], with [gok_answers_one] and
   [gmeet_answers] written out. The definitions and statements follow
   [gmeet_terms_kept], [gmeet_terms_calls] and
   [gmeet_all_give_terms_calls_statement] (SimplifyTermsCallsSpec.v). *)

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
(* 1. The two premises on a call of the meet                                *)
(* ======================================================================== *)

(* What [g_meet_ok] says of one return of the meet from [s] to [s']: for each
   reading at [s] of the inputs with [gmeet_asked], if the answer is a type and
   an environment, it has one reading at [s'] such that each valuation with
   [meet_valued] and each value of both input types give a valuation
   [extended_from] the first, which satisfies the answer's environment
   strictly, gives the value the answer's type, and has [tags_of_blocks] and
   [type_tags_of_blocks] of the answer. *)
Definition gmeet_witness_guarded {O : Type} {El_o : O -> Type} {O1 : Type}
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
    forall (ty : El El_o El_o1 ty_c) (te' : El El_o El_o1 te_c),
      answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
      exists (tenv' : Typing_env.t) (t : flambda_type),
        r_env (Rs s') te' tenv'
        /\ r_type (Rs s') ty = Some t
        /\ forall (statics : static_env) (valuation : env) (v : value),
             meet_valued statics valuation tenv t1 t2 ->
             type_satisfied statics valuation v t1 ->
             type_satisfied statics valuation v t2 ->
             exists valuation' : env,
               extended_from tenv valuation valuation'
               /\ typing_env_satisfied_strictly statics valuation' tenv'
               /\ type_satisfied statics valuation' v t
               /\ tags_of_blocks valuation' tenv'
               /\ type_tags_of_blocks valuation' t.

(* The premise [gmeet_witness_guarded] on this call of the meet, asked from
   the states that come after [s0]. It is a premise on one call, not a field
   of a group. *)
Definition gmeet_witness_calls (O : Type) (El_o : O -> Type) (O1 : Type)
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
    (gmeet_witness_guarded te_c ty_c Rs te ty1 ty2).

(* What [g_meet_bottom] says of one return of the meet from [s]: for each
   reading at [s] of the inputs with [gmeet_asked], if the answer is [Bottom],
   no value has both input types under a valuation with [meet_valued]. It uses
   only the readings at [s]. *)
Definition gmeet_bottom_guarded {O : Type} {El_o : O -> Type} {O1 : Type}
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
    answer = Simplify.decl.Or_bottom.Bottom ->
    forall (statics : static_env) (valuation : env) (v : value),
      meet_valued statics valuation tenv t1 t2 ->
      ~ (type_satisfied statics valuation v t1
         /\ type_satisfied statics valuation v t2).

(* The premise that, where this call of the meet answers [Bottom], no value
   has both types: [gmeet_bottom_guarded], asked from the states that come
   after [s0]. It is a premise on one call, not a field of a group. *)
Definition gmeet_bottom_calls (O : Type) (El_o : O -> Type) (O1 : Type)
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
    (gmeet_bottom_guarded te_c ty_c Rs te ty1 ty2).

(* ======================================================================== *)
(* 2. What is proved of the premises                                        *)
(* ======================================================================== *)

(* The group [gmeet_claims] gives both premises, for every call and every
   [s0]. *)
Definition gmeet_claims_give_calls_statement : Prop :=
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
    gmeet_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet ->
    forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
      (s0 : m_state MC),
      gmeet_witness_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1
        ty2 s0
      /\ gmeet_bottom_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1
           ty2 s0.

(* The converse, where [gstays] is reflexive: both premises, for every call
   and every [s0], give the group. *)
Definition gmeet_calls_give_claims_statement : Prop :=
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
    (forall s : m_state MC, gstays St s s) ->
    (forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
       (s0 : m_state MC),
       gmeet_witness_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1
         ty2 s0
       /\ gmeet_bottom_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1
            ty2 s0) ->
    gmeet_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet.
