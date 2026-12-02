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

(* CR mshinwell: [gloop_asks_calls] and [gloop_adds_no_name_calls] ask
   the calls of the loop of [add_equations_on_params] in the order of
   the compiler's text. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)


(* A DRAFT, ON THE KIT OF CODES: MACHINE FORMS; NOTHING IS PROVED IN
   THIS FILE. WHAT THE TWO STATEMENTS OF THE EQUATIONS ON THE
   PARAMETERS OF A CONTINUATION ASK OF THE CALLS OF THE LOOP, OVER A
   MACHINE AND OVER CODES: the premises [loop_asks_ok] and
   [loop_adds_no_name_ok] of the sealed unit equations-states-4
   (its files SimplifyJoinEquationsStatesSpec.v d9de8158...98b4 and
   SimplifyJoinNamesStatesSpec.v e839ad90...2205, on the kit before
   the codes) stated again UNDER NEW NAMES, as NESTS: [gloop_asks_calls]
   and [gloop_adds_no_name_calls]. Their instances at the machine of
   Simplify's Rocq text are in the file
   SimplifyJoinEquationsStatesSpec.v beside this one (not the bytes
   of the sealed unit's file of that name). The two statements are in
   SimplifyJoinEquationsStatementsSpec.v, and they are proved from
   the nests in the form of the states
   (SimplifyJoinEquationsStatementsProofs.v): that is where it is
   shown that these forms are enough for them.

   THE FORM OF A NEST. Each call is asked by [glater_ok]
   (SimplifyCodesSpec.v) from the states with [gok] that FOLLOW THE
   STATE AFTER THE CALL BEFORE ([gstays]) and hold its inputs; the
   first call of the loop from the states that follow [s0].
   [glater_ok St s0 x m Q] is, by definition,
   [gif_returns_okp St (fun s => gstays St s0 s) x m Q].
   - THE ANCHORS, in the order of the text (Join_points.v 389 to 437
     of Simplify's Rocq text; the OCaml original:
     simplify/join_points.ml 267 to 301; the order was taken from
     the nests of the sealed unit and not certified again against
     the compiler's text). For a parameter and the type of its
     argument: the name of the parameter after [s0]; its kind with a
     subkind after the state after that; whether the subkind says
     something, after the state after that. Where it does: the kind
     of the subkind, the machine width of the environment, the
     unknown type of the subkind, the meet, each after the state
     after the call before; where the meet answers [Bottom], the
     bottom type of the kind after the state after the meet; then
     the equation, after the state after the last of those. Where
     the subkind says nothing: the equation after the state after
     that test. THE REST OF THE LOOP IS ASKED AFTER THE STATE AFTER
     THE EQUATION, on the environment that the equation answered.
   - WHAT IS ASKED AT A CALL. Of the machine width: that it is the
     64-bit one ([mw64]). Of the meet and of the equation: what each
     keeps ([gmeet_keeps_calls], [gequation_keeps_calls]) AND THAT
     IT KEEPS THE SIMPLES AT THE NORMAL NAME MODE
     ([gmeet_terms_calls], [gequation_terms_calls],
     SimplifyTermsCallsSpec.v), or, in the second nest, that it adds
     no name ([gmeet_adds_no_name_calls],
     [gequation_adds_no_name_calls]):
     OF EVERY READING OF THE ENVIRONMENT GIVEN AT THE STATE OF THE
     CALL AND OF EVERY READING OF THE ANSWER AT THE STATE AFTER.
     AT WHICH STATES: NOT AT EVERY STATE. Each of the six is a
     [glater_ok]: asked, where the call returns, from the states
     with [gok] that follow the anchor of its level and hold the
     inputs of the call, of the readings of that state and of the
     state after. The anchor of the meet is the state after the
     unknown type of the subkind was answered. The anchor of the
     equation is the state after the meet (where it answered [Ok]),
     the state after the bottom type (where the meet answered
     [Bottom]), or the state after the test of the subkind (where
     the subkind says nothing).
     Those are PREMISES, NOT CLAIMS OF A GROUP, AND THE ONE WITNESS
     OF A GROUP DOES NOT GIVE THEM (a field in the one-witness form
     speaks of ONE reading of an answer, and says other things of
     it; these are asked of EVERY reading): where a reading after
     does not keep, or adds a name, the premise is not met and a
     statement that takes the nest says nothing. What the second
     nest asks of a meet is KNOWN FALSE OF SOME MEETS (the head of
     SimplifyTypingEnvContractsSpec.v, 2, (d)).
     THE TWO PREMISES OF THE SIMPLES, IN THE FIRST NEST. They were a
     part of what the statements took as claims, at every state
     with [gok]: [g_meet_ok] (SimplifyEnvironmentsMachineSpec.v) had
     it of one reading and has it no more; [g_equation_ok]
     (SimplifyEquationClaimsSpec.v) has it of one reading, and the
     statements take [gequation_sound_claims]
     (SimplifyTermsCallsSpec.v), which is without it, in its place.
     Here they are asked of the calls of this nest only, of every
     reading. README.md (the section "Claims
     that do not hold of the compiler", the entry AN EQUATION OR A
     MEET AFTER THE CURRENT UNIT CHANGES) records an equation and a
     meet, at a state in which the current unit is not the unit of
     a variable, that return with that variable at the name mode of
     types: under a reading of that entry's coverage, which gives
     the variable its modes, a premise of the simples is not met at
     such a call. NOTHING SHOWS
     THEM OF THE CALLS OF THE LOOP IN A RUN OF THE COMPILER.
     Tested: not yet.
     [gequation_keeps_calls] IS NOT DEFINED HERE: it is the
     definition of SimplifyEquationClaimsSpec.v (the heap owner's
     file, taken by its bytes), THE ONE HOME of the premise, which
     the unit of the reification that binds takes too.
   - WHAT THE FORM BEFORE THE CODES ASKED AND THIS ONE DOES NOT. There
     every call but the first was asked from EVERY state with [ok]
     that holds its inputs: also from a state that has nothing to do
     with the run of the calls before it. Here nothing is asked of a
     call from a state that does not follow its anchor.
   - WHAT A NEST DOES NOT SAY: that the state after a call follows
     the state of the call. Over an arbitrary record of states the
     bare nest does not give it: a return could go to a state that
     the state of the call does not come before. AT THE STATES OF
     RECORD THE KEEPING OF EACH CALL OF THE LIST GIVES IT; with that,
     and with [gstays] reflexive and transitive, every state asked
     along a nested path follows [s0]. A proof that takes a nest
     uses those facts where it needs them, and none is assumed here.
   - "FOLLOWS" IS NOT "IS": each call is asked from EVERY state with
     [gok] that follows its anchor and holds its inputs, not only
     from the state after the call before. The text may make other
     calls between two calls of the nest. A NEST IS NO RECORD OF ONE
     RUN, and it does not say that a call returns.
   - A NEST IS A CONDITION OF THE STATE [s0]: in a statement it is a
     conjunct of what is asked at the state of the call of the text,
     beside the readings asked there, with [s0] that state. The
     first call of the text of the function (the list of the
     parameters) is not in the nest: nothing is asked of it but its
     claim; at the states of record the state after it follows [s0].

   THE CODES. Every type of an input of a call of the nests is [El]
   of a code that the nests take (a typing environment, a type, a
   parameter, a name, a kind with a subkind, a kind, the machine
   width, an allocation mode), or an option or a pair of those.
   What the meet answers (a declared sum of a pair) is taken apart
   as a value and is not asked to be held here. No call of the nests
   takes a function.

   NO CLAIM OF TEXT IS IN THIS FILE: the proofs of the two statements
   of the sealed unit use none (the loop is a fixpoint of the text;
   their walk binds eleven declared calls of the first order and the
   taking apart of an answer of the meet).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Or_bottom.
From SimplifyPortAgainstModel Require Import SimplifyJoinUseEnvSpec.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyTermsCallsSpec.
Import ListNotations.

Section Loop_nests.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Variable St : gstates.
  Variables te_c ty_c bp_c nm_c ks_c kd_c mw_c am_c : code.
  Variables Dacc Smp BVar : Type.
  Variable Rs :
    m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar.
  Variable name : El bp_c -> m_comp MC (El nm_c).
  Variable kind : El bp_c -> m_comp MC (El ks_c).
  Variable has_useful_subkind_info : El ks_c -> m_comp MC bool.
  Variable kind_of_subkind : El ks_c -> m_comp MC (El kd_c).
  Variable machine_width : El te_c -> m_comp MC (El mw_c).
  Variable mw64 : El mw_c.
  Variable unknown_with_subkind :
    option (El am_c) -> El mw_c -> El ks_c -> m_comp MC (El ty_c).
  Variable meet :
    El te_c -> El ty_c -> El ty_c ->
    m_comp MC (SimplifyPort.decl.Or_bottom.t (El ty_c * El te_c)).
  Variable bottom : El kd_c -> m_comp MC (El ty_c).
  Variable add_equation :
    El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c).

  (* ====================================================================== *)
  (* 1. What a meet and an equation keep                                    *)
  (* ====================================================================== *)

  (* What this meet answers keeps what it was given: asked from the
     states that follow [s0] and hold the three inputs, the inputs
     read at the state of the call and the answer at the state after.
     A PREMISE, OF EVERY READING BEFORE AND OF EVERY READING AFTER. *)
  Definition gmeet_keeps_calls (te : El te_c) (ty1 ty2 : El ty_c)
      (s0 : m_state MC) : Prop :=
    glater_ok St s0 (te, ty1, ty2) (meet te ty1 ty2)
      (fun s answer s' =>
         forall (ty : El ty_c) (te' : El te_c) (tenv tenv' : Typing_env.t)
           (t1 t : flambda_type),
           answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
           r_env (Rs s) te tenv ->
           r_env (Rs s') te' tenv' ->
           r_type (Rs s) ty1 = Some t1 ->
           r_type (Rs s') ty = Some t ->
           typing_env_kept tenv tenv' /\ type_fits tenv' t
           /\ FlambdaTypeGrammar.kind t = FlambdaTypeGrammar.kind t1).

  (* The same of what an equation answers is [gequation_keeps_calls]
     of SimplifyEquationClaimsSpec.v. That a meet and an equation
     keep the simples at the normal name mode: [gmeet_terms_calls]
     and [gequation_terms_calls] of SimplifyTermsCallsSpec.v. *)

  (* ====================================================================== *)
  (* 2. The nest of the first statement                                     *)
  (* ====================================================================== *)

  (* WHAT IS ASKED OF THE CALLS OF THE LOOP, from the states that
     follow [s0]. For a parameter whose subkind says something: the
     environment answers the 64-bit width; the meet of the unknown
     type of the subkind with the type of the argument keeps; then
     the equation on the name of the parameter (of the type answered,
     or of the bottom type where the meet is [Bottom]) keeps. For
     another parameter, the equation of the type of the argument
     keeps. EACH MEET AND EACH EQUATION THAT IS ASKED TO KEEP IS
     ALSO ASKED TO KEEP THE SIMPLES AT THE NORMAL NAME MODE
     ([gmeet_terms_calls], [gequation_terms_calls]). And so on, from
     the environment that the equation answers, after the state
     after the equation. *)
  Fixpoint gloop_asks_calls (te : El te_c) (params : list (El bp_c))
      (tys : list (El ty_c)) (s0 : m_state MC) {struct params} : Prop :=
    match params, tys with
    | param :: params, ty :: tys =>
      let step :=
        fun (te1 : El te_c) (nm : El nm_c) (ty1 : El ty_c)
          (sa : m_state MC) =>
          gequation_keeps_calls O El_o O1 El_o1 MC St te_c nm_c ty_c Rs
            add_equation te1 nm ty1 sa
          /\ gequation_terms_calls O El_o O1 El_o1 MC St te_c nm_c ty_c Rs
               add_equation te1 nm ty1 sa
          /\ glater_ok St sa (te1, nm, ty1) (add_equation te1 nm ty1)
               (fun _ te' sb => gloop_asks_calls te' params tys sb)
      in
      glater_ok St s0 param (name param)
        (fun _ nm s1 =>
           glater_ok St s1 param (kind param)
             (fun _ ks s2 =>
                glater_ok St s2 ks (has_useful_subkind_info ks)
                  (fun _ useful s3 =>
                     if useful
                     then
                       glater_ok St s3 ks (kind_of_subkind ks)
                         (fun _ raw_kind s4 =>
                            glater_ok St s4 te (machine_width te)
                              (fun _ width s5 =>
                                 width = mw64
                                 /\ glater_ok St s5
                                      (@None (El am_c), width, ks)
                                      (unknown_with_subkind None width ks)
                                      (fun _ ty_kind s6 =>
                                         gmeet_keeps_calls te ty_kind ty s6
                                         /\ gmeet_terms_calls O El_o O1
                                              El_o1 MC St te_c ty_c Rs meet
                                              te ty_kind ty s6
                                         /\ glater_ok St s6 (te, ty_kind, ty)
                                              (meet te ty_kind ty)
                                              (fun _ answer s7 =>
                                                 match answer with
                                                 | SimplifyPort.decl.Or_bottom
                                                   .Bottom =>
                                                   glater_ok St s7 raw_kind
                                                     (bottom raw_kind)
                                                     (fun _ ty_bottom s8 =>
                                                        step te nm ty_bottom
                                                          s8)
                                                 | SimplifyPort.decl.Or_bottom
                                                   .Ok (meet_ty, te1) =>
                                                   step te1 nm meet_ty s7
                                                 end))))
                     else step te nm ty s3)))
    | _, _ => True
    end.

  (* ====================================================================== *)
  (* 3. The nest of the second statement: no name is added                  *)
  (* ====================================================================== *)

  (* What this meet answers knows no name that the environment given
     did not: asked from the states that follow [s0] and hold the
     three inputs. A PREMISE, of every reading before and of every
     reading after. KNOWN FALSE OF SOME MEETS. *)
  Definition gmeet_adds_no_name_calls (te : El te_c) (ty1 ty2 : El ty_c)
      (s0 : m_state MC) : Prop :=
    glater_ok St s0 (te, ty1, ty2) (meet te ty1 ty2)
      (fun s answer s' =>
         forall (ty : El ty_c) (te' : El te_c) (tenv tenv' : Typing_env.t),
           answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
           r_env (Rs s) te tenv ->
           r_env (Rs s') te' tenv' ->
           no_new_name tenv tenv').

  (* The same of what this equation answers. *)
  Definition gequation_adds_no_name_calls (te : El te_c) (nm : El nm_c)
      (ty : El ty_c) (s0 : m_state MC) : Prop :=
    glater_ok St s0 (te, nm, ty) (add_equation te nm ty)
      (fun s te' s' =>
         forall tenv tenv' : Typing_env.t,
           r_env (Rs s) te tenv ->
           r_env (Rs s') te' tenv' ->
           no_new_name tenv tenv').

  (* WHAT IS ASKED OF THE CALLS OF THE LOOP, ONE THING MORE, from the
     states that follow [s0]: the calls of [gloop_asks_calls] in the
     same order and at the same anchors, the meet and the equation
     asked that they add no name. The width is not asked here. *)
  Fixpoint gloop_adds_no_name_calls (te : El te_c)
      (params : list (El bp_c)) (tys : list (El ty_c)) (s0 : m_state MC)
      {struct params} : Prop :=
    match params, tys with
    | param :: params, ty :: tys =>
      let step :=
        fun (te1 : El te_c) (nm : El nm_c) (ty1 : El ty_c)
          (sa : m_state MC) =>
          gequation_adds_no_name_calls te1 nm ty1 sa
          /\ glater_ok St sa (te1, nm, ty1) (add_equation te1 nm ty1)
               (fun _ te' sb => gloop_adds_no_name_calls te' params tys sb)
      in
      glater_ok St s0 param (name param)
        (fun _ nm s1 =>
           glater_ok St s1 param (kind param)
             (fun _ ks s2 =>
                glater_ok St s2 ks (has_useful_subkind_info ks)
                  (fun _ useful s3 =>
                     if useful
                     then
                       glater_ok St s3 ks (kind_of_subkind ks)
                         (fun _ raw_kind s4 =>
                            glater_ok St s4 te (machine_width te)
                              (fun _ width s5 =>
                                 glater_ok St s5
                                   (@None (El am_c), width, ks)
                                   (unknown_with_subkind None width ks)
                                   (fun _ ty_kind s6 =>
                                      gmeet_adds_no_name_calls te ty_kind ty
                                        s6
                                      /\ glater_ok St s6 (te, ty_kind, ty)
                                           (meet te ty_kind ty)
                                           (fun _ answer s7 =>
                                              match answer with
                                              | SimplifyPort.decl.Or_bottom
                                                .Bottom =>
                                                glater_ok St s7 raw_kind
                                                  (bottom raw_kind)
                                                  (fun _ ty_bottom s8 =>
                                                     step te nm ty_bottom s8)
                                              | SimplifyPort.decl.Or_bottom
                                                .Ok (meet_ty, te1) =>
                                                step te1 nm meet_ty s7
                                              end))))
                     else step te nm ty s3)))
    | _, _ => True
    end.

End Loop_nests.
