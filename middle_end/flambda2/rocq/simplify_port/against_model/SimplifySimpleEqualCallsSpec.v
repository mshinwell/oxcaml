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


(* THE EQUALITY OF A SIMPLE AND A SIMPLE THAT READS AS A VARIABLE,
   ASKED AT ONE CALL OF A RUN: the form over a machine.

   WHAT IT ANSWERS. The claim [simple_equal_is_equality]
   (SimplifyExprInlineContractsSpec.v) says of
   [Simple.equal], AT ALL STATES AND FOR ONE READING THAT NO STATE
   INDEXES, of EACH PAIR of simples that read: the answer is [true]
   exactly where the two read as one simple of the model. IT IS
   RECORDED AS NOT HOLDING OF THE COMPILER (README.md, the section
   CLAIMS THAT DO NOT HOLD OF THE COMPILER, the entry THE EQUALITY OF
   SIMPLES THAT READ AS POISON): two poisons of the kind of values
   made with different strings have different identifiers, the
   compiler answers [false], and a reading that covers both reads
   them as one constant of the model.

   WHAT IS HERE. The sentence AS A PREMISE ON ONE CALL, in the form
   of a call after another ([glater_ok]), WITH THE READING OF THE
   STATE OF THE CALL, and OF THE PAIRS THAT THE ONE PROOF THAT USES
   THE CLAIM GIVES IT: the second simple reads as a VARIABLE.
   - [gsimple_equal_var_decides], [gsimple_equal_var_calls]: the
     premise.
   The statement is proved in SimplifySimpleEqualCallsProofs.v. The
   form at the machine of Simplify's Rocq text, the call of the text
   with the call before it, and what the premise gives are in
   SimplifySimpleEqualCallsPortSpec.v.

   WHAT THE PREMISE SAYS OF A RUN, IN PLAIN WORDS. At THIS call of
   the equality of two simples, at each state with [ok] that stays
   from the anchor and holds the two, WHERE THE CALL RETURNS, where
   the one given before reads AT THAT STATE as a simple of the model
   and the one given after reads AT THAT STATE as a variable of the
   model: the answer is [true] exactly where the simple given before
   reads as that variable.
   THE ANCHOR is a state [s0]: in a nest of calls it is the state
   that the call before returned.

   WHAT MAY NOT HOLD OF A CALL OF THE COMPILER, as far as it is known.
   - TWO SIMPLES THAT DIFFER AND READ AS THE ONE VARIABLE at the
     state of the call: two variables of the compiler that read as
     one, or a simple with a coercion under a reading that leaves the
     coercion out (the claim says so of itself: "MAY FAIL IF").
   - THE TWO POISONS OF THE ENTRY ARE NOT A PAIR OF THIS PREMISE: the
     reading of the entry reads each of them as a constant of the
     model, so nothing is asked where the simple given after is one
     of them; and where the one given before is one of them and the
     other reads as a variable, the premise asks the answer [false].

   TESTED: NOT YET, of the premise as it is stated here. What is
   known is of the claim and is written at it
   (SimplifyExprInlineContractsSpec.v): pairs on the compiler's side
   and pairs under the tests' converter, none against it, and a
   control (a reading that leaves the coercion out) that goes against
   it. WHAT A COUNT COULD BE: on runs of the compiler, at the call of
   [Simple.equal] of [inline_linearly_used_continuation]
   (simplify/simplify_apply_cont_expr.ml 48), the answer against
   whether the argument, read by the tests' converter, is the
   variable of the parameter. Such a count is of the states at which
   those runs made the call.

   THE LIMITS.
   1. A PREMISE IS NOT A FACT. Nothing here shows the premise of a
      call of the compiler.
   2. THE PREMISE IS OF EACH STATE THAT STAYS FROM THE ANCHOR, AND NOT
      OF THE STATES OF A RUN ONLY. [glater_ok] asks the call at EACH
      state with [ok] that stays from the anchor and holds the inputs,
      at each fuel.
   3. NOTHING HERE CHANGES A STATEMENT THAT TAKES THE CLAIM. By a
      search on names, the claim is used at one place of the proofs
      (the lemma [inline_core], SimplifyApplyContInlineProofs.v),
      which three proofs take: those of [rebuild_apply_cont_inlined],
      of [rebuild_ac_dropped_inlined] and of the way up of an
      [Apply_cont]. Each of the three statements takes the claim by
      its name, of each pair of simples and at ONE reading, the same
      at all states; the two former are in the form of all states
      ([if_returns]).
   4. NOT YET USED BY A CASE. No case of the induction over a term
      (no way down and no way up of a term) takes a definition of
      this file yet. The statements that take one are helpers: that
      of this file and those of SimplifySimpleEqualCallsPortSpec.v.
      The premise is what the way up of an [Apply_cont] is to take in
      the place of the claim at the later stage where the ways up are
      stated again in the form of the states.

   WHERE THE TEXT IS FROM. The body of [gsimple_equal_var_decides]
   repeats the claim [simple_equal_is_equality] of
   SimplifyExprInlineContractsSpec.v at a second simple that reads as
   a variable, with the reading at the state of the call. The binders
   follow [gmeet_keeps_calls] (SimplifyJoinEquationsMachineSpec.v).
   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaModel.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec.

(* ======================================================================== *)
(* 1. The premise on a call of the equality of two simples                  *)
(* ======================================================================== *)

(* OF ONE RETURN OF THE EQUALITY OF TWO SIMPLES, from the state [s]:
   where [s1] reads at [s] as [a] and [s2] reads at [s] as the
   variable [x], the answer is [true] exactly where [a] is that
   variable. *)
Definition gsimple_equal_var_decides {O : Type} {El_o : O -> Type}
    {O1 : Type} {El_o1 : O1 -> Type -> Type} {MC : machine}
    (smp_c : code O O1) {Dacc Te Ty BVar : Type}
    (Rs : m_state MC -> greadings Dacc Te Ty (El El_o El_o1 smp_c) BVar)
    (s1 s2 : El El_o El_o1 smp_c) (s : m_state MC) (e : bool)
    (s' : m_state MC) : Prop :=
  forall (a : FlambdaModel.simple) (x : FlambdaModel.variable),
    r_simple (Rs s) s1 = Some a ->
    r_simple (Rs s) s2 = Some (FlambdaModel.Var x) ->
    (e = true <-> a = FlambdaModel.Var x).

(* THE PREMISE "THIS CALL DECIDES WHETHER THE SIMPLE IS THE VARIABLE":
   asked from the states that stay from [s0]. A PREMISE ON THE CALLS
   OF A STATEMENT, AND NO CLAIM OF A GROUP. *)
Definition gsimple_equal_var_calls (O : Type) (El_o : O -> Type)
    (O1 : Type) (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (smp_c : code O O1)
    {Dacc Te Ty BVar : Type}
    (Rs : m_state MC -> greadings Dacc Te Ty (El El_o El_o1 smp_c) BVar)
    (equal :
       El El_o El_o1 smp_c -> El El_o El_o1 smp_c -> m_comp MC bool)
    (s1 s2 : El El_o El_o1 smp_c) (s0 : m_state MC) : Prop :=
  glater_ok St s0 (s1, s2) (equal s1 s2)
    (gsimple_equal_var_decides smp_c Rs s1 s2).

(* ======================================================================== *)
(* 2. What is proved of the premise                                         *)
(* ======================================================================== *)

(* THE SENTENCE OF EACH PAIR OF SIMPLES that read at the state of the
   call, AT EACH STATE WITH [ok], GIVES THE PREMISE AT EACH ANCHOR. *)
Definition gsimple_equal_all_gives_calls_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (smp_c : code O O1)
    (Dacc Te Ty BVar : Type)
    (Rs : m_state MC -> greadings Dacc Te Ty (El El_o El_o1 smp_c) BVar)
    (equal :
       El El_o El_o1 smp_c -> El El_o El_o1 smp_c -> m_comp MC bool),
    (forall s1 s2 : El El_o El_o1 smp_c,
       gif_returns_ok St (s1, s2) (equal s1 s2)
         (fun s e _ =>
            forall a b : FlambdaModel.simple,
              r_simple (Rs s) s1 = Some a ->
              r_simple (Rs s) s2 = Some b -> (e = true <-> a = b))) ->
    forall (s1 s2 : El El_o El_o1 smp_c) (s0 : m_state MC),
      gsimple_equal_var_calls O El_o O1 El_o1 MC St smp_c Rs equal s1 s2 s0.
