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


(* This file states a premise on one call of an equality of two simples,
   the second of which has a variable as its reading, and a theorem that
   gives it; both are over a machine. README.md explains the terms reading,
   contract, model, over a machine, anchored, [ok] and held.

   [gsimple_equal_var_calls] is a premise on a call [equal s1 s2] of an
   equality of simples such as [Simple.equal]. It asks, at every fuel and
   from every state with [ok] that comes after the anchor [s0] and holds
   [s1] and [s2], that if the call returns [e], and at the state where it
   starts [s1] has the reading [a] and [s2] the reading [Var x], then [e] is
   [true] exactly when [a] is [Var x]. In a nest of premises on calls, [s0]
   is the state that the call before returned.
   SimplifySimpleEqualCallsPortSpec.v states it at the machine of the Rocq
   text of Simplify.

   The theorem [gsimple_equal_all_gives_calls_statement] assumes that a
   call of [equal] that returns, from a state with [ok] that holds both
   simples, answers [true] exactly when their readings at that state agree,
   wherever both have readings. From this,
   SimplifySimpleEqualCallsProofs.v proves the premise at every anchor.

   In [inline_linearly_used_continuation]
   (simplify/simplify_apply_cont_expr.ml, line 48), [Simple.equal] compares
   an argument with the variable of its parameter. The binders follow
   [gmeet_keeps_calls] (SimplifyJoinEquationsMachineSpec.v). *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec.

(* ======================================================================== *)
(* 1. The premise on a call of the equality of two simples                  *)
(* ======================================================================== *)

(* Of a call from [s] that answers [e]: if at [s] the simple [s1] has the
   reading [a] and [s2] the reading [Var x], then [e] is [true] exactly when
   [a] is [Var x]. *)
Definition gsimple_equal_var_decides {O : Type} {El_o : O -> Type}
    {O1 : Type} {El_o1 : O1 -> Type -> Type} {MC : machine}
    (smp_c : code O O1) {Dacc Te Ty BVar : Type}
    (Rs : m_state MC -> greadings Dacc Te Ty (El El_o El_o1 smp_c) BVar)
    (s1 s2 : El El_o El_o1 smp_c) (s : m_state MC) (e : bool)
    (s' : m_state MC) : Prop :=
  forall (a : FlambdaIdentifiers.simple) (x : FlambdaIdentifiers.variable),
    r_simple (Rs s) s1 = Some a ->
    r_simple (Rs s) s2 = Some (FlambdaIdentifiers.Var x) ->
    (e = true <-> a = FlambdaIdentifiers.Var x).

(* [gsimple_equal_var_calls] asks, of the states with [ok] that come after
   [s0] and hold both simples ([glater_ok]), that the call [equal s1 s2]
   decide whether the reading of [s1] is the variable that [s2] has as
   reading. *)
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

(* Assume that on return from a state with [ok] that holds both simples, if
   both have readings there, the answer is [true] exactly when they agree.
   Then [gsimple_equal_var_calls] holds for every pair and anchor. *)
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
            forall a b : FlambdaIdentifiers.simple,
              r_simple (Rs s) s1 = Some a ->
              r_simple (Rs s) s2 = Some b -> (e = true <-> a = b))) ->
    forall (s1 s2 : El El_o El_o1 smp_c) (s0 : m_state MC),
      gsimple_equal_var_calls O El_o O1 El_o1 MC St smp_c Rs equal s1 s2 s0.
