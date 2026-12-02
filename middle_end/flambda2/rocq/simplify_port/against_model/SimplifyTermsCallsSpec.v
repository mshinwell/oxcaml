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


(* THE SIMPLES AT THE NORMAL MODE, ASKED AT ONE CALL OF A RUN: the
   form over a machine.

   WHAT IT ANSWERS. Two fields of the group [environments]
   (SimplifyTypingEnvContractsSpec.v), [equation_terms] and
   [meet_terms], say of [T.Typing_env.add_equation] and of [T.meet],
   AT ALL STATES AND FOR ALL INPUTS that read and fit, that the
   environment answered has the simples of the environment given at
   the normal name mode, and no other. THEY ARE RECORDED AS NOT
   HOLDING OF THE COMPILER (README.md, the section CLAIMS THAT DO NOT
   HOLD OF THE COMPILER, the entry AN EQUATION OR A MEET AFTER THE
   CURRENT UNIT CHANGES): where the current compilation unit is not
   the unit of a variable, the variable goes to the name mode of
   types. The claim of an equation in the form of the states has the
   same sentence at each state with [ok] that holds the inputs, for
   ONE reading of the environment answered: the third part of
   [g_equation_ok] (SimplifyEquationClaimsSpec.v). The claim of a
   meet in that form ([g_meet_ok], SimplifyEnvironmentsMachineSpec.v)
   had it as its second part, and has it no more: [gmeet_one_terms]
   of this file is that part, under a name.

   WHAT IS HERE. The sentence AS A PREMISE ON ONE CALL, in the form of
   a call after another ([glater_ok]), as [gequation_keeps_calls]
   (SimplifyEquationClaimsSpec.v) and [gmeet_keeps_calls]
   (SimplifyJoinEquationsMachineSpec.v) are; and the claim of the
   equation without the sentence.
   - [same_terms], [equation_loses_none]: the two parts of
     [g_equation_ok] after the reading, each under a name.
   - [gequation_terms_kept], [gequation_terms_calls]: the premise on a
     call of the adding of an equation.
   - [gmeet_terms_kept], [gmeet_terms_calls]: the premise on a call of
     the meet.
   - [gequation_sound_claims]: the group of one field,
     [g_equation_sound]: [g_equation_ok] WITHOUT ITS THIRD PART.
   - [gmeet_one_terms]: the sentence of a meet at each state with
     [ok], of ONE reading: the second part that [g_meet_ok] had. It
     is no field of a group; a statement that takes it says so.
   The statements are proved in SimplifyTermsCallsProofs.v. The form
   at the machine of Simplify's Rocq text is in
   SimplifyTermsCallsPortSpec.v.

   WHAT THE PREMISE SAYS OF A RUN, IN PLAIN WORDS. At THIS call of the
   adding of an equation (or THIS meet) of the text, at each state
   with [ok] that stays from the anchor and holds the inputs, WHERE
   THE CALL RETURNS (and, for a meet, answers an environment), and
   where the inputs read as the field asks (below), no simple that
   was a member of the environment given at the normal name mode is
   lost, and none is added: each reading of the environment answered,
   at the state after, has the members of each reading of the
   environment given.
   THE ANCHOR is a state [s0]: in a nest of calls it is the state
   that the call before returned.
   WHAT IS ASKED OF THE INPUTS. For a meet, [gmeet_asked], as the
   field [ge_meet_terms] has it: the environment and the two types
   read, and they are inputs of which the model's contract of a meet
   speaks; and the type answered reads. For an equation: the
   environment and the type read, the environment fits and the type
   fits it. THE NAME IS NOT ASKED TO READ: the premise takes no view
   of the names, so a nest takes it with the arguments that it gives
   to [gequation_keeps_calls]. The field [equation_terms] asks the
   name to read; this premise is asked at the calls whose name does
   not read too.
   EACH READING, NOT ONE. [g_equation_sound] gives ONE reading of the
   environment answered. A proof that takes that reading has the
   members of it from a premise OF EACH READING, and not from a
   premise of one, which may be of another reading. The premises
   [gequation_keeps_calls] and [gmeet_keeps_calls] are of each
   reading in the same way.

   WHAT IS PROVED OF THE TWO FORMS.
   - [gequation_claims_give_sound_statement]: the claim with three
     parts gives the claim with two.
   - [gequation_sound_at_call_statement]: AT AN ANCHOR, the claim with
     two parts and the premise give what [g_equation_ok] says of the
     call from that anchor: one reading that loses no valuation and
     has the members. So a proof that took [g_equation_ok] at a call
     of a nest takes these two.
   - [gequation_terms_all_give_calls_statement],
     [gmeet_all_give_terms_calls_statement]: the sentence at each
     state with [ok], OF EACH READING, gives the premise at each
     anchor. For the meet that is the field [ge_meet_terms] of
     [gmeet_every_claims].
   - [gequation_claims_give_terms_calls_statement],
     [gmeet_one_terms_gives_calls_statement]: THE SENTENCE OF ONE
     READING DOES NOT GIVE THE PREMISE BY ITSELF. It gives it where
     two readings of one environment at one state have the same
     members at the normal mode ([same_terms] of the two; true of a
     reading that is a function) and, for an equation, where the
     name reads at the states that stay from the anchor. For an
     equation the sentence is the third part of the claim; for a
     meet it is [gmeet_one_terms]. So a caller at one reading, or an
     example at a small machine, has the premise of a meet from the
     sentence of one reading.

   THE LIMITS.
   1. A PREMISE IS NOT A FACT. Nothing here shows the premise of a
      call of the compiler. The entry of README.md named above has a
      state and inputs at which the sentence does not hold; that a
      run of the compiler reaches them is not shown there, and that
      it does not is not shown here.
      A COUNT ON RUNS WAS MADE AT SOME CALLS, outside this tree: at
      the four calls of the compiler's loop of the equations of the
      parameters (one meet and three addings of an equation). What
      it found, and what it does not show, is said once, in the head
      of SimplifyJoinEquationsMachineSpec.v, at the words WHAT A
      COUNT ON RUNS FOUND AT THE CALLS OF THE LOOP. A COUNT AT THE
      CALLS OF SOME PROGRAMS IS NOT THE PREMISE: 2, below, says why.
      Of a call at another place of the text, the file of the
      statement that takes the premise there says what was counted,
      if a count was made.
   2. THE PREMISE IS OF MORE STATES THAN A RUN HAS, AND OF EACH
      READING. [glater_ok] asks the call at EACH state with [ok] that
      stays from the anchor and holds the inputs, at each fuel; and
      the premise is of each reading of the environment given, at
      the state of the call, and of each reading of the environment
      answered, at the state after. A count on runs of the compiler
      is of the states at which those runs made the call. Where it
      asks the membership as the compiler answers it, it is not of a
      reading. Where it asks the membership in a reading, it is of
      ONE reading, or of two forms of one, and not of each.
   3. NOTHING HERE REPAIRS A STATEMENT THAT TAKES THE GROUP
      [environments] WHOLE. Such a statement is in the form of all
      states ([if_returns]), with one reading that no state indexes:
      a premise on one call in that form is of all states again. By a
      search on names, 72 statements of 29 files take the group
      whole:
      - the ways down of an [Apply_cont] (SimplifyApplyContSpec.v,
        SimplifyApplyContWithinSpec.v, SimplifyApplyContCorrectSpec.v)
        and of a [Switch] (SimplifySwitchSpec.v,
        SimplifySwitchWithinSpec.v, SimplifySwitchCorrectSpec.v), one
        statement each;
      - the binding of the variable of a result
        (SimplifyBindingSpec.v, SimplifyBindingFullySpec.v,
        SimplifyBindingTermsSpec.v), one each;
      - the binary primitives for the [Let]
        (SimplifyBinaryBindsFullySpec.v, four;
        SimplifyNamedBinaryBindsFullySpec.v, two; and one each of
        SimplifyBinaryPrimitiveBindsSpec.v,
        SimplifyIntArithTaggedBindsSpec.v,
        SimplifyIntCompTaggedBindsSpec.v,
        SimplifyPhysEqualBindsSpec.v, SimplifyNamedBinaryBindsSpec.v,
        SimplifyPrimitiveBinaryBindsSpec.v) and the way down of a
        [Let] (SimplifyLetDownSpec.v, one);
      - the unary primitives for the [Let], through
        [unary_binds_groups] (SimplifyUnaryBindsSpec.v, 39);
      - reification, the load marked mutable and the store to a field
        of a block (SimplifyReifyBindsSpec.v,
        SimplifyMutableBlockLoadSpec.v, SimplifyBlockSetSpec.v), one
        each;
      - the statements of the join in the form of all states
        (SimplifyJoinEquationsSpec.v; SimplifyJoinUseEnvSpec.v, two;
        SimplifyJoinUnknownTypesSpec.v, SimplifyJoinHandlerJoinSpec.v,
        SimplifyJoinHandlerNoJoinSpec.v,
        SimplifyJoinHandlerOneUseSpec.v,
        SimplifyJoinHandlerOneUseMadeSpec.v).
   4. THIS FILE CHANGES NO NEST AND NO GROUP. The nests of the
      equations ([gloop_asks_calls],
      SimplifyJoinEquationsMachineSpec.v) and the groups that take
      [gequation_claims] and [gmeet_claims] are of other files.

   WHERE THE TEXT IS FROM. [g_equation_sound] repeats the field
   [g_equation_ok] of SimplifyEquationClaimsSpec.v without its third
   part, and [equation_loses_none] and [same_terms] are its second
   and third parts. [same_terms] has the body of [terms_same] of
   SimplifyJoinEquationsProofs.v, a file of proofs that this file
   does not import: one predicate under two names. [gmeet_terms_kept]
   repeats the body of [gok_answers] of
   SimplifyEnvironmentsMachineSpec.v at the predicate of its field
   [ge_meet_terms]. [gmeet_one_terms] repeats the second part that
   the field [g_meet_ok] of SimplifyEnvironmentsMachineSpec.v had,
   with the form [gok_answers_one] of that file written out. The
   binders of the two premises follow [gequation_keeps_calls] and
   [gmeet_keeps_calls].
   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Or_bottom.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyEquationClaimsSpec SimplifyEnvironmentsMachineSpec.

(* ======================================================================== *)
(* 1. The two parts of the claim of an equation after the reading           *)
(* ======================================================================== *)

(* The second environment has the simples of the other at the normal
   name mode, and no other. *)
Definition same_terms (tenv tenv' : Typing_env.t) : Prop :=
  forall x : simple,
    Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv' x
    = Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv
        x.

(* The second environment loses no valuation of the other in which
   the name has a value of the type. IN FULL: with valid statics, a
   valuation that satisfies the other strictly, in which the name has
   a value of the type and no name under a [Get_tag] relation of that
   environment or of the type holds an immediate, gives a valuation
   that agrees with it on what that environment knew, satisfies the
   second environment strictly, AND IN WHICH NO NAME UNDER A [Get_tag]
   RELATION OF THE SECOND ENVIRONMENT HOLDS AN IMMEDIATE. THE TREE HAS
   NO EVIDENCE FOR THAT LAST PART: the comment at the landed field of
   the same claim at one reading ([equation_ok] of [environments],
   SimplifyTypingEnvContractsSpec.v), whose last clause it is, says
   "NONE for the last clause". *)
Definition equation_loses_none (tenv : Typing_env.t) (n : name)
    (t : flambda_type) (tenv' : Typing_env.t) : Prop :=
  forall (statics : static_env) (valuation : env) (w : value),
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation tenv ->
    tags_of_blocks valuation tenv ->
    type_tags_of_blocks valuation t ->
    value_of_name valuation n = Some w ->
    type_satisfied statics valuation w t ->
    exists valuation' : env,
      extended_from tenv valuation valuation'
      /\ typing_env_satisfied_strictly statics valuation' tenv'
      /\ tags_of_blocks valuation' tenv'.

(* ======================================================================== *)
(* 2. The premise on one call                                               *)
(* ======================================================================== *)

(* OF ONE RETURN OF THE ADDING OF AN EQUATION, from the state [s] to
   the state [s']: where the environment given and the type read at
   [s], the environment fits and the type fits it, each reading at
   [s'] of the environment answered has the members of each reading
   of the environment given. *)
Definition gequation_terms_kept {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine} (te_c ty_c : code O O1)
    {Dacc Smp BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (te : El El_o El_o1 te_c) (ty : El El_o El_o1 ty_c) (s : m_state MC)
    (te' : El El_o El_o1 te_c) (s' : m_state MC) : Prop :=
  forall (tenv tenv' : Typing_env.t) (t : flambda_type),
    r_env (Rs s) te tenv ->
    r_type (Rs s) ty = Some t ->
    typing_env_fits tenv ->
    type_fits tenv t ->
    r_env (Rs s') te' tenv' ->
    same_terms tenv tenv'.

(* THE PREMISE "THIS EQUATION KEEPS THE SIMPLES AT THE NORMAL MODE":
   asked from the states that stay from [s0]. A PREMISE ON THE CALLS
   OF A STATEMENT, AND NO CLAIM OF A GROUP. Its arguments are those
   of [gequation_keeps_calls]. *)
Definition gequation_terms_calls (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c nm_c ty_c : code O O1)
    {Dacc Smp BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (add_equation :
       El El_o El_o1 te_c -> El El_o El_o1 nm_c -> El El_o El_o1 ty_c ->
       m_comp MC (El El_o El_o1 te_c))
    (te : El El_o El_o1 te_c) (nm : El El_o El_o1 nm_c)
    (ty : El El_o El_o1 ty_c) (s0 : m_state MC) : Prop :=
  glater_ok St s0 (te, nm, ty) (add_equation te nm ty)
    (gequation_terms_kept te_c ty_c Rs te ty).

(* OF ONE RETURN OF THE MEET, from [s] to [s']: on what is asked of a
   meet at [s], where it answers a type and an environment, each
   reading at [s'] of the two has the members of the environment
   given. The body of [gok_answers] at the predicate of
   [ge_meet_terms]. *)
Definition gmeet_terms_kept {O : Type} {El_o : O -> Type} {O1 : Type}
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
      same_terms tenv tenv'.

(* THE PREMISE "THIS MEET KEEPS THE SIMPLES AT THE NORMAL MODE": asked
   from the states that stay from [s0]. A PREMISE ON THE CALLS OF A
   STATEMENT, AND NO CLAIM OF A GROUP. *)
Definition gmeet_terms_calls (O : Type) (El_o : O -> Type) (O1 : Type)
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
    (gmeet_terms_kept te_c ty_c Rs te ty1 ty2).

(* ======================================================================== *)
(* 3. The claim of an equation without the simples                          *)
(* ======================================================================== *)

(* THE CLAIM IS ASSUMED, NOT PROVED. *)
Record gequation_sound_claims (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c nm_c ty_c : code O O1)
    {Dacc Smp BVar D : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (tn : gtable_view MC (El El_o El_o1 nm_c) D) (nr : D -> name -> Prop)
    (add_equation :
       El El_o El_o1 te_c -> El El_o El_o1 nm_c -> El El_o El_o1 ty_c ->
       m_comp MC (El El_o El_o1 te_c))
    : Prop := {
  (* ONE CLAIM ON THE ADDING OF AN EQUATION. On what is asked of an
     equation at the state of the call ([gequation_asked]), THERE IS
     an environment of the model that the environment answered reads
     as, at the state after, that loses no valuation in which the
     name has a value of the type ([equation_loses_none], ALL OF IT:
     the valuation given back agrees with the one given on what the
     environment given knew, satisfies the environment answered
     strictly, AND HAS NO IMMEDIATE UNDER A [Get_tag] RELATION OF THE
     ENVIRONMENT ANSWERED; the comment at that Definition says the
     guards, and that the tree has no evidence for the last part).
     NOTHING OF THE SIMPLES AT THE NORMAL MODE: that is
     [gequation_terms_calls], a premise on a call. *)
  (* ASSUMED. The evidence of the field [g_equation_ok] of
     SimplifyEquationClaimsSpec.v, which says this and one part
     more. *)
  g_equation_sound :
    forall (te : El El_o El_o1 te_c) (nm : El El_o El_o1 nm_c)
      (ty : El El_o El_o1 ty_c) (tenv : Typing_env.t) (n : name)
      (t : flambda_type),
      gif_returns_ok St (te, nm, ty) (add_equation te nm ty)
        (fun s te' s' =>
           gequation_asked Rs tn nr s te nm ty tenv n t ->
           exists tenv' : Typing_env.t,
             r_env (Rs s') te' tenv' /\ equation_loses_none tenv n t tenv')
}.

(* ======================================================================== *)
(* 4. What is proved of the two forms                                       *)
(* ======================================================================== *)

(* THE CLAIM WITH THREE PARTS GIVES THE CLAIM WITH TWO. *)
Definition gequation_claims_give_sound_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c nm_c ty_c : code O O1)
    (Dacc Smp BVar D : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (tn : gtable_view MC (El El_o El_o1 nm_c) D) (nr : D -> name -> Prop)
    (add_equation :
       El El_o El_o1 te_c -> El El_o El_o1 nm_c -> El El_o El_o1 ty_c ->
       m_comp MC (El El_o El_o1 te_c)),
    gequation_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tn nr
      add_equation ->
    gequation_sound_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tn nr
      add_equation.

(* AT AN ANCHOR, THE CLAIM WITH TWO PARTS AND THE PREMISE GIVE WHAT
   [g_equation_ok] SAYS OF THE CALL: from the states that stay from
   [s0], on what is asked of the equation, there is one reading of
   the environment answered that loses no valuation and has the
   members of the environment given. *)
Definition gequation_sound_at_call_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c nm_c ty_c : code O O1)
    (Dacc Smp BVar D : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (tn : gtable_view MC (El El_o El_o1 nm_c) D) (nr : D -> name -> Prop)
    (add_equation :
       El El_o El_o1 te_c -> El El_o El_o1 nm_c -> El El_o El_o1 ty_c ->
       m_comp MC (El El_o El_o1 te_c)),
    gequation_sound_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tn nr
      add_equation ->
    forall (te : El El_o El_o1 te_c) (nm : El El_o El_o1 nm_c)
      (ty : El El_o El_o1 ty_c) (tenv : Typing_env.t) (n : name)
      (t : flambda_type) (s0 : m_state MC),
      gequation_terms_calls O El_o O1 El_o1 MC St te_c nm_c ty_c Rs
        add_equation te nm ty s0 ->
      glater_ok St s0 (te, nm, ty) (add_equation te nm ty)
        (fun s te' s' =>
           gequation_asked Rs tn nr s te nm ty tenv n t ->
           exists tenv' : Typing_env.t,
             r_env (Rs s') te' tenv'
             /\ equation_loses_none tenv n t tenv'
             /\ same_terms tenv tenv').

(* THE SENTENCE OF AN EQUATION AT EACH STATE WITH [ok], OF EACH
   READING, GIVES THE PREMISE AT EACH ANCHOR. *)
Definition gequation_terms_all_give_calls_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c nm_c ty_c : code O O1)
    (Dacc Smp BVar : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (add_equation :
       El El_o El_o1 te_c -> El El_o El_o1 nm_c -> El El_o El_o1 ty_c ->
       m_comp MC (El El_o El_o1 te_c)),
    (forall (te : El El_o El_o1 te_c) (nm : El El_o El_o1 nm_c)
       (ty : El El_o El_o1 ty_c),
       gif_returns_ok St (te, nm, ty) (add_equation te nm ty)
         (gequation_terms_kept te_c ty_c Rs te ty)) ->
    forall (te : El El_o El_o1 te_c) (nm : El El_o El_o1 nm_c)
      (ty : El El_o El_o1 ty_c) (s0 : m_state MC),
      gequation_terms_calls O El_o O1 El_o1 MC St te_c nm_c ty_c Rs
        add_equation te nm ty s0.

(* THE SAME OF A MEET: the claims of each reading
   ([gmeet_every_claims], by its field [ge_meet_terms]) give the
   premise at each anchor. *)
Definition gmeet_all_give_terms_calls_statement : Prop :=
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
      gmeet_terms_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1 ty2
        s0.

(* TWO READINGS OF ONE ENVIRONMENT AT ONE STATE HAVE THE SAME MEMBERS
   AT THE NORMAL MODE. A condition on the readings, for the two
   statements below; true of a reading of environments that is a
   function. *)
Definition greadings_same_terms {MC : machine} {Dacc Te Ty Smp BVar : Type}
    (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar) : Prop :=
  forall (s : m_state MC) (te : Te) (tenv1 tenv2 : Typing_env.t),
    r_env (Rs s) te tenv1 -> r_env (Rs s) te tenv2 ->
    same_terms tenv1 tenv2.

(* THE CLAIM WITH THREE PARTS GIVES THE PREMISE AT AN ANCHOR UNDER TWO
   CONDITIONS: [greadings_same_terms], and the name reads at the
   states that stay from the anchor. *)
Definition gequation_claims_give_terms_calls_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c nm_c ty_c : code O O1)
    (Dacc Smp BVar D : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (tn : gtable_view MC (El El_o El_o1 nm_c) D) (nr : D -> name -> Prop)
    (add_equation :
       El El_o El_o1 te_c -> El El_o El_o1 nm_c -> El El_o El_o1 ty_c ->
       m_comp MC (El El_o El_o1 te_c)),
    gequation_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tn nr
      add_equation ->
    greadings_same_terms Rs ->
    forall (te : El El_o El_o1 te_c) (nm : El El_o El_o1 nm_c)
      (ty : El El_o El_o1 ty_c) (s0 : m_state MC),
      (forall s : m_state MC,
         gstays St s0 s -> exists n : name, greads_at tn nr s nm n) ->
      gequation_terms_calls O El_o O1 El_o1 MC St te_c nm_c ty_c Rs
        add_equation te nm ty s0.

(* THE SENTENCE "ONE READING OF WHAT A MEET ANSWERS HAS THE SAME
   SIMPLES", AT EACH STATE WITH [ok]: on what is asked of a meet at
   the state of the call, where the meet answers a type and an
   environment, ONE reading of the two at the state after has the
   simples of the environment given at the normal name mode, and no
   other. IT IS THE SECOND PART THAT THE FIELD [g_meet_ok] OF
   [gmeet_claims] (SimplifyEnvironmentsMachineSpec.v) HAD, under a
   name; that field has it no more. It says of one reading what the
   field [meet_terms] of the group [environments] says of each
   reading that is given, and THE README RECORDS THAT FIELD AS NOT
   HOLDING OF THE COMPILER (README.md, the section CLAIMS THAT DO NOT
   HOLD OF THE COMPILER, the entry AN EQUATION OR A MEET AFTER THE
   CURRENT UNIT CHANGES). NO FIELD OF A GROUP: a statement that takes
   it has it as a premise, written in the statement. *)
Definition gmeet_one_terms (O : Type) (El_o : O -> Type) (O1 : Type)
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
    : Prop :=
  forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
    (tenv : Typing_env.t) (t1 t2 : flambda_type),
    gif_returns_ok St (te, ty1, ty2) (meet te ty1 ty2)
      (fun s answer s' =>
         gmeet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
         forall (ty : El El_o El_o1 ty_c) (te' : El El_o El_o1 te_c),
           answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
           exists (tenv' : Typing_env.t) (t : flambda_type),
             r_env (Rs s') te' tenv'
             /\ r_type (Rs s') ty = Some t
             /\ same_terms tenv tenv').

(* THE SENTENCE OF ONE READING ([gmeet_one_terms]) GIVES THE PREMISE AT
   EACH ANCHOR UNDER [greadings_same_terms]. *)
Definition gmeet_one_terms_gives_calls_statement : Prop :=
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
    gmeet_one_terms O El_o O1 El_o1 MC St te_c ty_c Rs meet ->
    greadings_same_terms Rs ->
    forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
      (s0 : m_state MC),
      gmeet_terms_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1 ty2
        s0.
