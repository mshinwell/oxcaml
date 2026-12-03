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

(* THE EQUALITY OF A SIMPLE AND A SIMPLE THAT READS AS A VARIABLE,
   ASKED AT ONE CALL OF A RUN, AT THE MACHINE OF SIMPLIFY'S ROCQ TEXT.

   WHAT IS HERE.
   - [simple_equal_var_calls], [port_simple_equal_var_calls]: the
     premise on a call of [Simple.equal], with its instance of the
     form over a machine (SimplifySimpleEqualCallsSpec.v) and the
     statement that the two are one.
   - [own_argument_calls]: THE CALL OF THE TEXT WITH THE CALL BEFORE
     IT. In [inline_linearly_used_continuation]
     (Simplify_apply_cont_expr.v 77 and 78;
     simplify/simplify_apply_cont_expr.ml 48) the text calls
     [Simple.var] on the variable of a parameter and then
     [Simple.equal] on the argument and what that call answered.
   - [simple_equal_var_gives_own_statement]: at an anchor, the premise
     gives what the one proof that uses the claim takes of the call:
     the answer is [is_own] of the variable and of what the argument
     reads as (SimplifyExprInlineReadingsSpec.v).
   - Two statements FROM THE CLAIM [simple_equal_is_equality]
     (SimplifyExprInlineContractsSpec.v): at a reading that is the
     same at each state, the claim gives the premise and the calls at
     each anchor.
   The statements are proved in SimplifySimpleEqualCallsPortProofs.v.

   WHAT THE PREMISE SAYS OF THE COMPILER AT THE CALL, IN PLAIN WORDS.
   At THIS call of [Simple.equal], at each state with [ok] that stays
   from the anchor and holds the two simples, WHERE THE CALL RETURNS,
   where the simple given before reads AT THAT STATE as a simple of
   the model and the one given after reads AT THAT STATE as a
   variable of the model: the compiler answers [true] exactly where
   the simple given before reads as that variable.

   WHAT MAY NOT HOLD OF A CALL OF THE COMPILER, as far as it is known
   (in full: the head of SimplifySimpleEqualCallsSpec.v): two simples
   that differ and read as the one variable at the state of the call
   (two variables that read as one; a coercion that the reading
   leaves out). THE CLAIM [simple_equal_is_equality] IS RECORDED AS
   NOT HOLDING OF THE COMPILER (README.md, the section CLAIMS THAT DO
   NOT HOLD OF THE COMPILER, the entry THE EQUALITY OF SIMPLES THAT
   READ AS POISON);
   the two poisons of that entry are not a pair of this premise: the
   reading of the entry reads each of them as a constant of the
   model.

   TESTED: NOT YET, of the premise as it is stated here. What is
   known is of the claim and is written at it. WHAT A COUNT COULD BE:
   on runs of the compiler, at the call of line 48 of
   simplify/simplify_apply_cont_expr.ml, the answer against whether
   the argument, read by the tests' converter, is the variable of the
   parameter.

   THE LIMITS (in full: the head of SimplifySimpleEqualCallsSpec.v).
   1. A premise is not a fact: nothing here shows it of a call of the
      compiler.
   2. [later_ok] asks the call at EACH state with [ok] that stays from
      the anchor and holds the inputs.
   3. NOTHING HERE CHANGES A STATEMENT THAT TAKES THE CLAIM: the three
      statements over the lemma that uses it take it by its name, of
      each pair of simples and at one reading, the same at all
      states.
   4. THE STATEMENTS FROM THE CLAIM are of a reading that is the same
      at each state ([forall s, Rs s = R]).
   5. ONE CASE STANDS ON THIS FILE. The nest [own_arguments_calls]
      (SimplifyApplyContInlineAtCallsSpec.v) asks [own_argument_calls]
      of each pair; the two statements of the walk of that file take
      the nest or the premise [inlined_use_own_calls] over it. A WAY
      UP TAKES THAT PREMISE: [simplify_apply_cont_up_at_calls_statement]
      (SimplifyApplyContUpAtCallsSpec.v). No way down, and no other
      way up, stands on a definition of this file.

   WHERE THE TEXT IS FROM. [simple_equal_var_calls] repeats the claim
   [simple_equal_is_equality] of SimplifyExprInlineContractsSpec.v at
   a second simple that reads as a variable, with the reading at the
   state of
   the call. The form of [own_argument_calls] follows
   [invalid_answered_calls] (SimplifyUnaryArithInvalidStatesSpec.v).
   No function of the compiler is transcribed in this file.
   [own_argument_calls] asks the two calls of the text in their order,
   as the CR above says. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaModel.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Simple Variable_.
From SimplifyPortAgainstModel Require Export SimplifyExprInlineReadingsSpec
  SimplifyExprInlineContractsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyMachineReadingsSpec
  SimplifySimpleEqualCallsSpec.

(* ======================================================================== *)
(* 1. The premise on a call of the equality of two simples                  *)
(* ======================================================================== *)

(* THE PREMISE "THIS CALL DECIDES WHETHER THE SIMPLE IS THE VARIABLE",
   for a unit that takes it: asked from the states that stay from
   [s0]. The two simples are read at the state of the call. A
   PREMISE. Tested: not yet (the head of this file). *)
Definition simple_equal_var_calls (St : states)
    (Rs : ocaml_state -> readings) (s1 s2 : SimplifyPort.decl.Simple.t)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 (s1, s2) (SimplifyPort.decl.Simple.equal s1 s2)
    (fun s e _ =>
       forall (a : FlambdaModel.simple) (x : FlambdaModel.variable),
         simple_reads (Rs s) s1 a ->
         simple_reads (Rs s) s2 (FlambdaModel.Var x) ->
         (e = true <-> a = FlambdaModel.Var x)).

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared call. *)
Definition port_simple_equal_var_calls (St : states)
    (Rs : ocaml_state -> readings) (s1 s2 : SimplifyPort.decl.Simple.t)
    (s0 : ocaml_state) : Prop :=
  gsimple_equal_var_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Simple.t) (fun s => port_readings (Rs s))
    SimplifyPort.decl.Simple.equal s1 s2 s0.

(* THE INSTANCE IS THE PREMISE IN THE FORM OF THE STATES. *)
Definition port_simple_equal_var_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (s1 s2 : SimplifyPort.decl.Simple.t) (s0 : ocaml_state),
    port_simple_equal_var_calls St Rs s1 s2 s0
    <-> simple_equal_var_calls St Rs s1 s2 s0.

(* ======================================================================== *)
(* 2. The call of the text, with the call before it                         *)
(* ======================================================================== *)

(* THE CALLS OF THE TEXT FROM THE STATE [s0], of an argument [arg] and
   the variable [v] of a parameter: where [Simple.var v] returns, the
   call of [Simple.equal] on [arg] and what it answered is, from the
   state after, as [simple_equal_var_calls] asks. A PREMISE ON THE
   CALLS OF A STATEMENT. *)
Definition own_argument_calls (St : states) (Rs : ocaml_state -> readings)
    (arg : SimplifyPort.decl.Simple.t) (v : SimplifyPort.decl.Variable_.t)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 v (SimplifyPort.decl.Simple.var v)
    (fun _ t1 s1 => simple_equal_var_calls St Rs arg t1 s1).

(* ======================================================================== *)
(* 3. What the premise gives                                                *)
(* ======================================================================== *)

(* AT AN ANCHOR, THE PREMISE GIVES THAT THE ANSWER IS [is_own]: where
   the two simples read at the state of the call, the one given after
   as the variable [x], the answer is whether the one given before
   reads as [x]. *)
Definition simple_equal_var_gives_own_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (s1 s2 : SimplifyPort.decl.Simple.t) (s0 : ocaml_state),
    simple_equal_var_calls St Rs s1 s2 s0 ->
    later_ok St s0 (s1, s2) (SimplifyPort.decl.Simple.equal s1 s2)
      (fun s e _ =>
         forall (a : FlambdaModel.simple) (x : FlambdaModel.variable),
           simple_reads (Rs s) s1 a ->
           simple_reads (Rs s) s2 (FlambdaModel.Var x) ->
           e = is_own x a).

(* ======================================================================== *)
(* 4. From the claim [simple_equal_is_equality], at a reading that is the   *)
(*    same at each state                                                    *)
(* ======================================================================== *)

(* THE CLAIM GIVES THE PREMISE AT EACH ANCHOR, where the reading of
   each state is the reading of the claim. *)
Definition simple_equal_is_equality_gives_var_calls_statement : Prop :=
  forall R : readings,
    simple_equal_is_equality R ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (s1 s2 : SimplifyPort.decl.Simple.t) (s0 : ocaml_state),
        simple_equal_var_calls St Rs s1 s2 s0.

(* THE SAME OF THE CALLS OF THE TEXT. *)
Definition simple_equal_is_equality_gives_own_calls_statement : Prop :=
  forall R : readings,
    simple_equal_is_equality R ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (arg : SimplifyPort.decl.Simple.t)
        (v : SimplifyPort.decl.Variable_.t) (s0 : ocaml_state),
        own_argument_calls St Rs arg v s0.
