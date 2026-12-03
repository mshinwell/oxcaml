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


(* THE TWO CLAIMS OF A MEET, EACH ASKED AT ONE CALL OF A RUN: the form
   over a machine.

   WHAT IT ANSWERS. The group [gmeet_claims]
   (SimplifyEnvironmentsMachineSpec.v) has two fields, [g_meet_ok]
   and [g_meet_bottom]. EACH IS OF EACH CALL OF THE MEET, at each
   state with [ok] that holds the inputs. A statement that takes the
   group for ONE meet of the text takes it of each other meet too:
   where a field is false of one call, the group is false and such a
   statement says nothing.

   WHAT IS HERE. The sentence of each field AS A PREMISE ON ONE CALL,
   in the form of a call after another ([glater_ok]), with the
   reading of the state of the call for what is given and of the
   state after for what is answered, as [gmeet_terms_calls]
   (SimplifyTermsCallsSpec.v) is for the field [ge_meet_terms].
   - [gmeet_witness_guarded], [gmeet_witness_calls]: of [g_meet_ok].
   - [gmeet_bottom_guarded], [gmeet_bottom_calls]: of [g_meet_bottom].
   - [gmeet_claims_give_calls_statement]: the group gives the two
     premises, of each call and at each [s0].
   - [gmeet_calls_give_claims_statement]: THE CONVERSE, WHERE THE
     RELATION OF THE STATES IS REFLEXIVE ([gstays St s s] at each
     [s]): the two premises, of each call and at each [s0], give the
     group. So, there, the premises taken of each call are the group,
     and each body is the sentence of its field: no more, no less.
   The two statements are proved in SimplifyMeetClaimsCallsProofs.v.
   The form at the machine of Simplify's Rocq text is in
   SimplifyMeetClaimsCallsPortSpec.v.

   WHAT THE PREMISES SAY OF A RUN, IN THE WORDS OF THEIR DEFINITIONS.
   Each is of THIS call of the meet, on the environment [te] and the
   types [ty1] and [ty2]. At each fuel and at each state [s] with
   [ok] that holds the three and that the state [s0] stays to
   ([gstays St s0 s]): WHERE THE RUN OF THE CALL FROM [s] RETURNS an
   answer at a state [s'], for each reading AT [s] of the three as an
   environment and two types of the model that are inputs of which
   the claims of a meet speak ([gmeet_asked]):
   - [gmeet_witness_calls]: where the answer is a type and an
     environment, THERE IS ONE reading of the two AT [s'] such that
     each valuation of which the claims speak ([meet_valued]) and
     each value that has both types under it give a valuation that
     agrees with the one given on what the environment given knew
     ([extended_from]), that satisfies the environment read strictly,
     under which the value has the type read, and in which no name
     under a [Get_tag] relation of the environment read or of the
     type read holds an immediate ([tags_of_blocks],
     [type_tags_of_blocks]).
   - [gmeet_bottom_calls]: where the answer is [Bottom], no value has
     both types under a valuation of which the claims speak.
   NOTHING IS ASKED where the run raises or is out of fuel, nor where
   a reading asked is not there. [gmeet_witness_calls] asks nothing
   where the answer is [Bottom]; [gmeet_bottom_calls] asks nothing
   where it is a type and an environment.
   [s0] IS A STATE THAT THE USER OF THE PREMISE GIVES: in a nest of
   calls it is the state at which the call before returned. [gstays]
   is the relation of the record of states [St]; the premises do not
   say that [s] is another state than [s0].

   WHAT MAY NOT HOLD OF A CALL OF THE COMPILER, as far as it is known.
   - THE MEET IS ASSUMED. Each premise is the sentence of a field of
     the group at one call, with the guards of that field, and is
     taken as given. What is known of the sentence of [g_meet_ok] at
     the model's meet is said once, at the field [meet_witness_ok]
     of [meet_claims] (SimplifyEnvironmentsPortSpec.v), at the words
     A CASE IS KNOWN; it is not said again here.
   - THE TAGS OF THE ANSWER, the last part of [gmeet_witness_calls]:
     the field records no evidence for that part.
   - A reading that does not follow the tables of a state: the
     premises ask nothing of the readings but the three readings of
     the inputs, and [gmeet_witness_calls] that one reading of the
     answer is there.

   TESTED: NOT YET, of the premises as they are stated here.

   THE LIMITS.
   1. A PREMISE IS NOT A FACT. Nothing here shows a premise of a call
      of the compiler.
   2. THE PREMISES ARE OF EACH STATE WITH [ok] THAT [s0] STAYS TO AND
      THAT HOLDS THE INPUTS, AND NOT OF THE STATES OF A RUN ONLY.
   3. WHAT IS GAINED IS ONLY THIS: a premise on a call is false where
      it is false OF THAT CALL, at such a state. It does not ask the
      other calls of the meet.
   4. THE CONVERSE IS STATED ONLY WHERE [gstays] IS REFLEXIVE. The
      group asks each state with [ok] that holds the inputs, and a
      premise asks the states that [s0] stays to: where a state does
      not stay to itself, it is not stated that the two premises, of
      each call and at each [s0], give the group.
   5. NOTHING HERE CHANGES A STATEMENT THAT TAKES THE GROUP.
   6. THIS FILE STATES HELPERS, NOT A CASE OF THE INDUCTION OVER A
      TERM. The helper statements that take a definition of this
      file: those of this file, those of
      SimplifyMeetClaimsCallsPortSpec.v and that of
      SimplifyArmMeetAtCallSpec.v.

   WHERE THE TEXT IS FROM. The body of [gmeet_witness_guarded]
   repeats the body of the field [g_meet_ok] of [gmeet_claims]
   (SimplifyEnvironmentsMachineSpec.v), with [gok_answers_one] and
   [gmeet_answers] of that file written out; the body of
   [gmeet_bottom_guarded] repeats the body of the field
   [g_meet_bottom] in the same way. The form of the definitions and
   of the statement follows [gmeet_terms_kept], [gmeet_terms_calls]
   and [gmeet_all_give_terms_calls_statement]
   (SimplifyTermsCallsSpec.v).
   No function of the compiler is transcribed in this file. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Or_bottom.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyTypingEnvContractsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEnvironmentsMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The two premises on a call of the meet                                *)
(* ======================================================================== *)

(* OF ONE RETURN OF THE MEET, from [s] to [s']: on what is asked of a
   meet at [s], where it answers a type and an environment, ONE
   reading of the two at [s'] has what the field [g_meet_ok] says. *)
Definition gmeet_witness_guarded {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine} (te_c ty_c : code O O1)
    {Dacc Smp BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
    (s : m_state MC)
    (answer :
       SimplifyPort.decl.Or_bottom.t
         (El El_o El_o1 ty_c * El El_o El_o1 te_c))
    (s' : m_state MC) : Prop :=
  forall (tenv : Typing_env.t) (t1 t2 : flambda_type),
    gmeet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
    forall (ty : El El_o El_o1 ty_c) (te' : El El_o El_o1 te_c),
      answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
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

(* THE PREMISE "THIS MEET LOSES NO VALUE": asked from the states that
   [s0] stays to. A PREMISE ON THE CALLS OF A STATEMENT, AND NO CLAIM
   OF A GROUP. *)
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
         (SimplifyPort.decl.Or_bottom.t
            (El El_o El_o1 ty_c * El El_o El_o1 te_c)))
    (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
    (s0 : m_state MC) : Prop :=
  glater_ok St s0 (te, ty1, ty2) (meet te ty1 ty2)
    (gmeet_witness_guarded te_c ty_c Rs te ty1 ty2).

(* OF ONE RETURN OF THE MEET, from [s]: on what is asked of a meet at
   [s], where it answers [Bottom], what the field [g_meet_bottom]
   says. It reads the inputs only. *)
Definition gmeet_bottom_guarded {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine} (te_c ty_c : code O O1)
    {Dacc Smp BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
    (s : m_state MC)
    (answer :
       SimplifyPort.decl.Or_bottom.t
         (El El_o El_o1 ty_c * El El_o El_o1 te_c))
    (s' : m_state MC) : Prop :=
  forall (tenv : Typing_env.t) (t1 t2 : flambda_type),
    gmeet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
    answer = SimplifyPort.decl.Or_bottom.Bottom ->
    forall (statics : static_env) (valuation : env) (v : value),
      meet_valued statics valuation tenv t1 t2 ->
      ~ (type_satisfied statics valuation v t1
         /\ type_satisfied statics valuation v t2).

(* THE PREMISE "WHERE THIS MEET ANSWERS [Bottom], NO VALUE HAS BOTH
   TYPES": asked from the states that [s0] stays to. A PREMISE ON THE
   CALLS OF A STATEMENT, AND NO CLAIM OF A GROUP. *)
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
         (SimplifyPort.decl.Or_bottom.t
            (El El_o El_o1 ty_c * El El_o El_o1 te_c)))
    (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
    (s0 : m_state MC) : Prop :=
  glater_ok St s0 (te, ty1, ty2) (meet te ty1 ty2)
    (gmeet_bottom_guarded te_c ty_c Rs te ty1 ty2).

(* ======================================================================== *)
(* 2. What is proved of the premises                                        *)
(* ======================================================================== *)

(* THE GROUP [gmeet_claims] GIVES THE TWO PREMISES, of each call and
   at each [s0]. *)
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
         (SimplifyPort.decl.Or_bottom.t
            (El El_o El_o1 ty_c * El El_o El_o1 te_c))),
    gmeet_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet ->
    forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
      (s0 : m_state MC),
      gmeet_witness_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1
        ty2 s0
      /\ gmeet_bottom_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1
           ty2 s0.

(* THE CONVERSE, WHERE THE RELATION OF THE STATES IS REFLEXIVE: the
   two premises, of each call and at each [s0], give the group. *)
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
         (SimplifyPort.decl.Or_bottom.t
            (El El_o El_o1 ty_c * El El_o El_o1 te_c))),
    (forall s : m_state MC, gstays St s s) ->
    (forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
       (s0 : m_state MC),
       gmeet_witness_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1
         ty2 s0
       /\ gmeet_bottom_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1
            ty2 s0) ->
    gmeet_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet.
