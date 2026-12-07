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


(* CR mshinwell: [own_argument_calls] asks two calls of the text of
   [inline_linearly_used_continuation] (Simplify_apply_cont_expr.v 77
   and 78; simplify/simplify_apply_cont_expr.ml 48) one after another,
   in the order of that text: [Simple.var] on the variable of a
   parameter, then [Simple.equal] on the argument and what that call
   answered. It is a predicate of these proofs (a nest of [later_ok]),
   and not a transcription of that text as a function (PROVENANCE.md
   has the row). This file has the MIT header of an original file:
   are more credits owed? *)

(* A premise on one call of [Simple.equal], in the form of the states, for
   the case where the second simple has a variable of the model as a
   reading, with four theorems about it (proofs in
   SimplifySimpleEqualCallsPortProofs.v). README.md explains the terms
   reading, anchored, the form of the states and the machine of the text.
   [port_simple_equal_var_calls] is the premise in the form over a machine
   (SimplifySimpleEqualCallsSpec.v). [own_argument_calls] asks it at the call
   of [Simple.equal] in [inline_linearly_used_continuation], after the call
   of [Simple.var] on the variable of a parameter (Simplify_apply_cont_expr.v
   77 and 78; simplify/simplify_apply_cont_expr.ml 48).

   Two theorems derive the premise and [own_argument_calls] from the claim
   [simple_equal_is_equality] (SimplifyExprInlineContractsSpec.v), at a
   reading that is the same at every state. The other two identify
   [port_simple_equal_var_calls] with the premise and show that the answer
   is [is_own], whether the first reading is the variable. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Simple Variable_.
From SimplifyAgainstModel Require Export SimplifyExprInlineReadingsSpec
  SimplifyExprInlineContractsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyMachineReadingsSpec
  SimplifySimpleEqualCallsSpec.

(* ======================================================================== *)
(* 1. The premise on a call of the equality of two simples                  *)
(* ======================================================================== *)

(* Anchored at [s0]: if the call returns and, at its state, [s1] and [s2]
   have the readings [a] and [Var x], the answer is [true] exactly when [a]
   is [Var x]. This repeats the condition of [simple_equal_is_equality]. No
   statement of this folder gives this premise of a call of the compiler;
   [simple_equal_is_equality_gives_var_calls_statement] gives it from
   [simple_equal_is_equality] at one reading for all states. *)
Definition simple_equal_var_calls (St : states)
    (Rs : ocaml_state -> readings) (s1 s2 : Simplify.decl.Simple.t)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 (s1, s2) (Simplify.decl.Simple.equal s1 s2)
    (fun s e _ =>
       forall (a : FlambdaIdentifiers.simple) (x : FlambdaIdentifiers.variable),
         simple_reads (Rs s) s1 a ->
         simple_reads (Rs s) s2 (FlambdaIdentifiers.Var x) ->
         (e = true <-> a = FlambdaIdentifiers.Var x)).

(* [gsimple_equal_var_calls] at the machine of the text and the declared
   [Simple.equal]. *)
Definition port_simple_equal_var_calls (St : states)
    (Rs : ocaml_state -> readings) (s1 s2 : Simplify.decl.Simple.t)
    (s0 : ocaml_state) : Prop :=
  gsimple_equal_var_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Simple.t) (fun s => port_readings (Rs s))
    Simplify.decl.Simple.equal s1 s2 s0.

(* [port_simple_equal_var_calls] is equivalent to the premise. *)
Definition port_simple_equal_var_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (s1 s2 : Simplify.decl.Simple.t) (s0 : ocaml_state),
    port_simple_equal_var_calls St Rs s1 s2 s0
    <-> simple_equal_var_calls St Rs s1 s2 s0.

(* ======================================================================== *)
(* 2. The call of the text, with the call before it                         *)
(* ======================================================================== *)

(* From each state after [s0] with [ok] that holds [v], if [Simple.var v]
   returns [t1], the return state anchors [simple_equal_var_calls] on [arg]
   and [t1]. Its form follows [invalid_answered_calls]. *)
Definition own_argument_calls (St : states) (Rs : ocaml_state -> readings)
    (arg : Simplify.decl.Simple.t) (v : Simplify.decl.Variable_.t)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 v (Simplify.decl.Simple.var v)
    (fun _ t1 s1 => simple_equal_var_calls St Rs arg t1 s1).

(* ======================================================================== *)
(* 3. What the premise gives                                                *)
(* ======================================================================== *)

(* Under the premise, the answer is [is_own x a], that is, whether [a] is
   [Var x], where [a] and [Var x] are readings of the two simples at the
   state of the call (SimplifyExprInlineReadingsSpec.v). *)
Definition simple_equal_var_gives_own_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (s1 s2 : Simplify.decl.Simple.t) (s0 : ocaml_state),
    simple_equal_var_calls St Rs s1 s2 s0 ->
    later_ok St s0 (s1, s2) (Simplify.decl.Simple.equal s1 s2)
      (fun s e _ =>
         forall (a : FlambdaIdentifiers.simple) (x : FlambdaIdentifiers.variable),
           simple_reads (Rs s) s1 a ->
           simple_reads (Rs s) s2 (FlambdaIdentifiers.Var x) ->
           e = is_own x a).

(* ======================================================================== *)
(* 4. From the claim [simple_equal_is_equality], at a reading that is the   *)
(*    same at each state                                                    *)
(* ======================================================================== *)

(* The claim gives the premise at every anchor, when the reading at each
   state is the reading [R] of the claim. *)
Definition simple_equal_is_equality_gives_var_calls_statement : Prop :=
  forall R : readings,
    simple_equal_is_equality R ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (s1 s2 : Simplify.decl.Simple.t) (s0 : ocaml_state),
        simple_equal_var_calls St Rs s1 s2 s0.

(* The claim gives [own_argument_calls] in the same way. *)
Definition simple_equal_is_equality_gives_own_calls_statement : Prop :=
  forall R : readings,
    simple_equal_is_equality R ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (arg : Simplify.decl.Simple.t)
        (v : Simplify.decl.Variable_.t) (s0 : ocaml_state),
        own_argument_calls St Rs arg v s0.
