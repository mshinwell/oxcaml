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


(* WHAT A MEET KEEPS WHERE ONE OF THE TWO TYPES IS THE TYPE OF ONE
   CONSTANT, ASKED AT ONE CALL OF A RUN: the form over a machine.

   WHAT IT ANSWERS. The field [meet_kept] of the group [environments]
   (SimplifyTypingEnvContractsSpec.v) says of [T.meet], AT ALL STATES
   AND FOR ONE READING THAT NO STATE INDEXES: on inputs of which the
   claims of a meet speak ([meet_asked]), where the meet answers a
   type and an environment, where no type of the environment given
   and neither type met has an extension and one of the two types is
   the type of one constant, EACH reading of the two has: the
   environment answered keeps the one given ([typing_env_kept]), the
   type answered fits it, and is of the kind of the types met. The
   proofs of the way down of a [Switch] take that field at the meet
   of the type of the scrutinee with the type of the discriminant of
   an arm ([arm_meet_w], SimplifySwitchWithinProofs.v; [arm_meet],
   SimplifySwitchProofs.v).

   WHAT IS HERE. The sentence AS A PREMISE ON ONE CALL, in the form
   of a call after another ([glater_ok]), WITH THE READING OF THE
   STATE OF THE CALL for what is given and each reading of the state
   after for what is answered, as [gmeet_terms_calls]
   (SimplifyTermsCallsSpec.v) is for the field [meet_terms].
   - [gmeet_kept_guarded], [gmeet_kept_calls]: the premise.
   The statement is proved in SimplifyArmMeetCallsProofs.v. The form
   at the machine of Simplify's Rocq text and what the premise gives
   at the meet of an arm are in SimplifyArmMeetCallsPortSpec.v.

   WHAT THE PREMISE SAYS OF A RUN, IN THE WORDS OF ITS DEFINITION.
   [gmeet_kept_calls St ... te ty1 ty2 s0] is of THIS call of the
   meet, on the environment [te] and the types [ty1] and [ty2]. At
   each fuel and at each state [s] with [ok] that holds the three and
   that the state [s0] stays to ([gstays St s0 s]): WHERE THE RUN OF
   THE CALL FROM [s] RETURNS an answer at a state [s'], for each
   reading AT [s] of the three as an environment and two types of the
   model that are inputs of which the claims of a meet speak
   ([gmeet_asked]), where the answer is a type and an environment,
   for each reading of the two AT [s'], where no type of the
   environment given and neither type met has an extension and one
   of the two types is the type of one constant: the environment
   answered keeps the one given, the type answered fits it, and has
   the kind of what [ty1] reads as.
   NOTHING IS ASKED where the run raises or is out of fuel, where the
   answer is [Bottom], where a reading asked is not there, nor where
   a type has an extension or neither type is the type of one
   constant.
   [s0] IS A STATE THAT THE USER OF THE PREMISE GIVES: in a nest of
   calls it is the state at which the call before returned. [gstays]
   is the relation of the record of states [St]; the premise does not
   say that [s] is another state than [s0].

   WHAT MAY NOT HOLD OF A CALL OF THE COMPILER, as far as it is known.
   - THE PREMISE IS OF EACH READING of the answer at the state after,
     as the field is. A reading that reads the environment answered
     as an environment that does not keep the one given makes it
     false. Nothing here says which readings a statement is used at.
   - WITHOUT THE CONDITIONS THE SENTENCE IS KNOWN FALSE: of a type of
     several cases and where a type has an extension (the comment at
     the field [meet_kept] and the head of
     SimplifyTypingEnvContractsSpec.v, 2). The premise asks nothing
     there.
   - WITH THE CONDITIONS: no case is recorded in README.md (the
     section CLAIMS THAT DO NOT HOLD OF THE COMPILER) against the
     field [meet_kept]; the comment at the field says "NOT KNOWN FALSE
     with the premises; NOT PROVED", and what was tested of it.

   TESTED: NOT YET, of the premise as it is stated here. What the
   comment at the field says was tested is of meets in environments
   made for the test, and not of the calls of a run of Simplify. At
   the meet of an arm of a [Switch], the head of
   SimplifyArmMeetCallsPortSpec.v says what a count on runs found,
   and that it is not of this premise.

   THE LIMITS.
   1. A PREMISE IS NOT A FACT. Nothing here shows the premise of a
      call of the compiler.
   2. THE PREMISE IS OF EACH STATE WITH [ok] THAT [s0] STAYS TO AND
      THAT HOLDS THE INPUTS, AND NOT OF THE STATES OF A RUN ONLY.
   3. NOTHING HERE CHANGES A STATEMENT THAT TAKES THE FIELD. The
      landed statements take the group [environments] at ONE reading,
      the same at all states, as they did.
   4. THIS FILE STATES HELPERS, NOT A CASE OF THE INDUCTION. The
      helper statements that take a definition of this file: that
      of this file and those of
      SimplifyArmMeetCallsPortSpec.v.

   WHERE THE TEXT IS FROM. The body of [gmeet_kept_guarded] repeats
   the body of [gok_answers] at the predicate of the field
   [ge_meet_kept] of [gmeet_every_claims]
   (SimplifyEnvironmentsMachineSpec.v), which is the field
   [meet_kept] over a machine. The form of the two definitions and of
   the statement follows [gmeet_terms_kept], [gmeet_terms_calls] and
   [gmeet_all_give_terms_calls_statement] (SimplifyTermsCallsSpec.v).
   Of the same field, [gmeet_every_gives_kept]
   (SimplifyEnvironmentsMachineProofs.v) says that
   [gmeet_every_claims] gives the claims of one reading
   ([gmeet_kept_claims]); no statement goes the other way, and the
   premise here is of each reading.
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
(* 1. The premise on a call of the meet                                     *)
(* ======================================================================== *)

(* OF ONE RETURN OF THE MEET, from [s] to [s']: on what is asked of a
   meet at [s], where it answers a type and an environment, each
   reading at [s'] of the two has what the field [meet_kept] says,
   under the conditions of that field. The body of [gok_answers] at
   the predicate of [ge_meet_kept]. *)
Definition gmeet_kept_guarded {O : Type} {El_o : O -> Type} {O1 : Type}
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
    forall (ty : El El_o El_o1 ty_c) (te' : El El_o El_o1 te_c)
      (tenv' : Typing_env.t) (t : flambda_type),
      answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
      r_env (Rs s') te' tenv' ->
      r_type (Rs s') ty = Some t ->
      no_extensions tenv ->
      equation_names_with_kinds t1 = [] ->
      equation_names_with_kinds t2 = [] ->
      one_constant t1 \/ one_constant t2 ->
      typing_env_kept tenv tenv' /\ type_fits tenv' t
      /\ FlambdaTypeGrammar.kind t = FlambdaTypeGrammar.kind t1.

(* THE PREMISE "THIS MEET KEEPS THE ENVIRONMENT, WHERE NO TYPE HAS AN
   EXTENSION AND ONE OF THE TWO IS THE TYPE OF ONE CONSTANT": asked
   from the states that [s0] stays to. A PREMISE ON THE CALLS OF A
   STATEMENT, AND NO CLAIM OF A GROUP. *)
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
         (SimplifyPort.decl.Or_bottom.t
            (El El_o El_o1 ty_c * El El_o El_o1 te_c)))
    (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
    (s0 : m_state MC) : Prop :=
  glater_ok St s0 (te, ty1, ty2) (meet te ty1 ty2)
    (gmeet_kept_guarded te_c ty_c Rs te ty1 ty2).

(* ======================================================================== *)
(* 2. What is proved of the premise                                         *)
(* ======================================================================== *)

(* THE CLAIMS OF EACH READING ([gmeet_every_claims], by its field
   [ge_meet_kept]) GIVE THE PREMISE AT EACH [s0]. *)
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
         (SimplifyPort.decl.Or_bottom.t
            (El El_o El_o1 ty_c * El El_o El_o1 te_c))),
    gmeet_every_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet ->
    forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
      (s0 : m_state MC),
      gmeet_kept_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1 ty2
        s0.
