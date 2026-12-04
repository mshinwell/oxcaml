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


(* REIFICATION KEEPS THE TERM AND THE ACCUMULATOR, IN THREE CASES: one
   statement of the function [try_to_reify] of the Rocq text of
   Simplify (lifting/Reification.v), ABOUT THAT TEXT ALONE. The
   declared function of that name is the one that [simplify_named]
   calls on the result of a primitive that asks for reification (the
   flag [try_reify] of the result).

   REACH: reach not shown. Counted on runs of the compiler's
   Simplify, on 27 November 2026, outside this tree, by a compiler
   that logs what [T.reify] answers at each call of [try_to_reify]:
   at 2482 of 6295 calls at the default flags, and at 2651 of 6597
   at -O3, the answer in that run was one of those that the premise
   lets through. FOR THOSE THE STATEMENT GIVES A RESULT UNDER ITS
   PREMISE ONLY. THE PREMISE IS OF EVERY FUEL AND EVERY STATE, AND OF
   EVERY TWO FUNCTIONS THAT HAVE ITS TWO PREDICATES, WHICH A RUN DOES
   NOT DECIDE: IT WAS CHECKED AT NO CALL.
   THE COUNT. The units: the 1021 of the tree's tests that are files
   .fl, of which Simplify returned on 975 (of the 46 others: a fatal
   error on 29, the parser refuses 11, another exception on 6). No
   input was built by
   hand. At the default flags, 6295 calls. [T.reify] answered
   [Cannot_reify] at 2238 and a Simple of which [Simple.equal]
   answered true with the simple of the variable at 244: those 2482
   are the answers that the premise lets through. It
   answered a [Lift] where a constant was then lifted at 925, and
   another Simple at 2888: those 3813 it shuts out. It answered a
   [Lift] where nothing was lifted at none, and Invalid at none. At
   -O3, 6597 calls: 2339 and 312 (2651), 926 and 3020 (3946), none
   and none.
   WHAT THAT COUNT IS: what [T.reify] answered at each call, in the
   state of that run, with the two functions of the text. IT IS NOT
   THE PREMISE OF THE STATEMENT, and the other calls of the premise
   were not looked at. LIMITS: those units only; no program in OCaml
   source, and nothing of the standard library.

   WHAT THE TEXT DOES (lifting/Reification.v 281 to 333). It takes the
   name mode and the variable of the bound variable given, and the
   type that the typing environment of the accumulator has for that
   variable, and asks the declared [T.reify] about that type. By the
   answer:
   - [Cannot_reify]: it returns the term and the accumulator given.
   - [Lift]: where the name mode is the normal one and lifting is
     allowed, it calls the two functions of that file that make a
     static constant and lift it, and returns what the second
     returns. Otherwise it returns the term and the accumulator
     given.
   - [Simple]: where [Simple.equal] answers true of the simple and
     the variable, it returns the term and the accumulator given.
     Otherwise it returns a term that it makes of the simple, and an
     accumulator that it makes with an equation on the variable.
   - [Invalid_]: it returns Invalid.
   THE STATEMENT IS OF THE BRANCHES THAT RETURN THE PAIR GIVEN. Of the
   others it says nothing: not that what they return is another pair.

   THE STATEMENT ([try_to_reify_keeps_statement]): under the premise
   [reify_keeps], IF THE TEXT RETURNS, it returns the pair of the term
   given, as a result that is Ok, and of the accumulator given. The
   conclusion is an equality of that pair.

   IT IS ABOUT THE TEXT OF SIMPLIFY ALONE. No group of contracts is
   assumed, there is no reading, and nothing of the model is in it.
   So it does not say that the term given is right. It says that this
   step changes neither the term nor the accumulator: what a theorem
   says of the two before the step, it says of the two after it.

   THE PREMISE [reify_keeps] IS A NEST ON THE DECLARED CALLS OF THE
   TEXT, in the order of the text, each with the arguments that the
   text gives it. THE TWO FUNCTIONS THAT THE TEXT GIVES [T.reify] ARE
   NOT WRITTEN: EACH IS SAID BY WHAT IT RETURNS. The first returns,
   of a variable, only what the declared [DE.is_defined_at_toplevel]
   returns of it in the environment of the accumulator
   ([tests_defined_at_toplevel]). The second returns, of a variable,
   only what the declared [Option.is_some] returns of what the
   declared [DE.find_symbol_projection] returns of it in that
   environment ([tests_symbol_projection]). [T.reify] IS ASKED WITH
   EVERY TWO FUNCTIONS OF WHICH THAT IS TRUE. The proof shows that it
   is true of the two of the text. SO THE PREMISE ASKS MORE THAN OF
   THE TWO OF THE TEXT. THE TWO PREDICATES ARE OF ONE DIRECTION, AND
   OF WHAT IS RETURNED ONLY: a function that has one returns nothing
   that the declared calls do not return; it may return at fewer
   places, or nowhere, and nothing is said of the state after it. So
   a function that has a predicate need not run as the function of
   the text runs, nor answer wherever it answers. Nothing here says
   what the declared [T.reify] answers with one such function and
   with another.
   IT HAS NO PREMISE THAT [T.reify] ANSWERS ONE THING. What is asked
   of its answer is [answer_keeps]. Of what the calls before it
   return (the name mode, the variable, the environment of the
   accumulator, the name of the variable, the typing environment, the
   type that it has for the name, the typing environment again), and
   of what [T.reify] returns at that call:
   - [Cannot_reify]: nothing is asked;
   - [Lift]: of what [Name_mode.is_normal] returns of the name mode,
     that it and the permission to lift are not both true;
   - [Simple]: of what [Simple.var] returns of the variable and then
     [Simple.equal] of the two simples, that it is true;
   - [Invalid_]: False. THE STATEMENT DOES NOT COVER AN ANSWER THAT IS
     INVALID, and the premise shuts it out.
   Each call is asked wherever it returns, at every fuel and from
   every state: IT IS NO RECORD OF ONE RUN, and it does not say that a
   call returns. Its form is that of two premises of other files of
   this folder: [loop_asks] (SimplifyJoinEquationsSpec.v) and
   [pattern_binds] (SimplifyNamedBinaryBindsSpec.v).

   IT IS OF THE TEXT, NOT OF THE DECLARED FUNCTION. [simplify_named]
   calls the declared [try_to_reify] (decl/Reification.v). That the
   declared function runs as this text is a claim of text. IT IS NOT
   MADE HERE: a statement of [simplify_named] that applies this one
   has to assume it.

   NOT COVERED: the three cases that the premise shuts out. In each
   the text goes through one of its other branches (above: which
   calls it makes there), and of what such a branch returns this
   file says nothing. Each needs a statement about the model, and
   this file has none.
   - A CONSTANT IS LIFTED (the answer [Lift], at the normal name mode,
     with lifting allowed). The text there calls the two functions
     of its file that make a static constant and lift it; what they
     do to the accumulator is not said here. The model's file of
     reification says, in the comment before
     [FlambdaReifySpec.reification_holds], that nothing there says
     that lifting is right.
   - THE TERM BECOMES ANOTHER SIMPLE. The model's statement of
     reification ([FlambdaReifySpec.reify_sound_statement]) is of a
     valuation that satisfies strictly the environment that
     reification is given. Here that is the environment of the
     accumulator of the result of the primitive, the environment
     AFTER the binding. So a statement that covers this case has to
     be of the runs from a start, after the defining expression has
     run. It is not written here.
   - INVALID. The same: what the model has is of a valuation of that
     environment.

   NOT SAID: that [try_to_reify] returns; what [T.reify] answers; that
   an answer of [T.reify] is right; what the caller does with the
   pair.

   The proof is in SimplifyReifyKeepsProofs.v. This file follows no
   file of the compiler; [reify_keeps] names, in their order, the
   declared calls of [try_to_reify] in the Rocq text of Simplify, and
   [tests_defined_at_toplevel] and [tests_symbol_projection] the
   declared calls of the two functions that the text gives [T.reify]
   (lifting/Reification.v 281 to 333; the OCaml original:
   simplify/lifting/reification.ml 156 to 199). *)

From SimplifyPort Require Import Port_monad.
Require SimplifyPort.lifting.Reification.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda2_types Flambda_kind Name Name_mode Option
  Or_invalid Simple Simplified_named Variable_.
From SimplifyPortAgainstModel Require Export
  FlambdaPortIntArithInvalidSpec.

(* ======================================================================== *)
(* 1. The premise on what the calls return                                  *)
(* ======================================================================== *)

(* WHAT IS ASKED OF THE ANSWER OF [T.reify], where [mode] and [v] are
   the name mode and the variable that the calls before it returned. *)
Definition answer_keeps (mode : SimplifyPort.decl.Name_mode.t)
    (v : SimplifyPort.decl.Variable_.t) (allow_lifting : bool)
    (answer : T.reification_result) : Prop :=
  match answer with
  | T.Cannot_reify => True
  | T.Lift _ =>
    if_returns (SimplifyPort.decl.Name_mode.is_normal mode)
      (fun normal => normal && allow_lifting = false)
  | T.Simple s =>
    if_returns (SimplifyPort.decl.Simple.var v)
      (fun sv =>
         if_returns (SimplifyPort.decl.Simple.equal s sv)
           (fun same => same = true))
  | T.Invalid_ => False
  end.

(* THE TWO FUNCTIONS THAT [T.reify] IS GIVEN, EACH SAID BY WHAT IT
   RETURNS, and not written.
   [f] tests whether a variable is defined at toplevel in [denv] when,
   of each variable, it returns only what the declared
   [DE.is_defined_at_toplevel] returns of the variable in [denv]:
   whatever holds of every such answer holds of what [f] returns of
   the variable.
   [g] tests a symbol projection in [denv] when, of each variable, it
   returns only what the declared [Option.is_some] returns of what
   the declared [DE.find_symbol_projection] returns of the variable in
   [denv]. *)
Definition tests_defined_at_toplevel (denv : DE.t)
    (f : SimplifyPort.decl.Variable_.t -> M bool) : Prop :=
  forall (var : SimplifyPort.decl.Variable_.t) (Q : bool -> Prop),
    if_returns (DE.is_defined_at_toplevel denv var) Q ->
    if_returns (f var) Q.

Definition tests_symbol_projection (denv : DE.t)
    (g : SimplifyPort.decl.Variable_.t -> M bool) : Prop :=
  forall (var : SimplifyPort.decl.Variable_.t) (Q : bool -> Prop),
    if_returns (DE.find_symbol_projection denv var)
      (fun found =>
         if_returns (SimplifyPort.decl.Option.is_some found) Q) ->
    if_returns (g var) Q.

(* WHAT IS ASKED OF THE DECLARED CALLS OF [try_to_reify], in the order
   of the text. Each [if_returns] is of one call, at every fuel and
   from every state, and what follows is asked of whatever that call
   returns. The last call is [T.reify]: it is asked WITH EVERY TWO
   FUNCTIONS of which the first tests whether a variable is defined
   at toplevel in the environment and the second tests a symbol
   projection in it. *)
Definition reify_keeps (dacc : DA.t) (x : SimplifyPort.decl.Bound_var.t)
    (kind : K.t) (allow_lifting : bool) : Prop :=
  if_returns (SimplifyPort.decl.Bound_var.name_mode x)
    (fun mode =>
     if_returns (SimplifyPort.decl.Bound_var.var x)
       (fun v =>
        if_returns (DA.denv dacc)
          (fun denv =>
           if_returns (SimplifyPort.decl.Name.var v)
             (fun nm =>
              if_returns (DE.typing_env denv)
                (fun te =>
                 if_returns (T.Typing_env.find te nm (Some kind))
                   (fun ty =>
                    if_returns (DE.typing_env denv)
                      (fun te' =>
                       forall f g : SimplifyPort.decl.Variable_.t -> M bool,
                         tests_defined_at_toplevel denv f ->
                         tests_symbol_projection denv g ->
                         if_returns (T.reify te' f g te' ty)
                           (answer_keeps mode v allow_lifting)))))))).

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* IF THE TEXT RETURNS, it returns the term given, as a result that is
   Ok, and the accumulator given. *)
Definition try_to_reify_keeps_statement : Prop :=
  forall (dacc : DA.t) (dbg : SimplifyPort.decl.Debuginfo.t)
    (term : SimplifyPort.decl.Simplified_named.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind : K.t)
    (allow_lifting : bool),
    reify_keeps dacc x kind allow_lifting ->
    if_returns
      (SimplifyPort.lifting.Reification.try_to_reify dacc dbg term x kind
         allow_lifting)
      (fun out => out = (SimplifyPort.decl.Or_invalid.Ok term, dacc)).
