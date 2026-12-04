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


(* The theorem here, proved in SimplifyReifyKeepsProofs.v, is about the
   function [try_to_reify] of the Rocq text of Simplify (lifting/Reification.v
   lines 281 to 333, which follow simplify/lifting/reification.ml lines 156
   to 199). [simplify_named] calls the declared function of that name only on
   a result of a primitive that is Ok and has the flag [try_reify] true.
   README.md explains the terms Rocq text of Simplify, declared function,
   contract, reading, model, [if_returns] and claim of text.

   The function asks the declared [T.reify] about the type that the typing
   environment of the accumulator gives the bound variable. The theorem
   states that, under the premise [reify_keeps], if the function returns, it
   returns the term given, as a result that is Ok, and the accumulator given.
   [reify_keeps] allows the answer [Cannot_reify] of [T.reify] and rules out
   [Invalid_]. For a [Lift], if [Name_mode.is_normal] returns true, lifting
   must not be allowed. For a [Simple], if the calls that make and compare the
   simple of the variable return, the comparison must be true.

   The theorem is about the text alone: it assumes no contract, and it has no
   reading and nothing of the model. That the declared [try_to_reify] runs as
   this text is a claim of text, which a statement of [simplify_named] that
   uses this theorem must assume. *)

From Simplify Require Import Port_monad.
Require Simplify.lifting.Reification.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda2_types Flambda_kind Name Name_mode Option
  Or_invalid Simple Simplified_named Variable_.
From SimplifyAgainstModel Require Export
  FlambdaPortIntArithInvalidSpec.

(* ======================================================================== *)
(* 1. The premise on what the calls return                                  *)
(* ======================================================================== *)

(* What [reify_keeps] asks of the answer of [T.reify], where [mode] and [v]
   are the name mode and the variable that the calls before it return. *)
Definition answer_keeps (mode : Simplify.decl.Name_mode.t)
    (v : Simplify.decl.Variable_.t) (allow_lifting : bool)
    (answer : T.reification_result) : Prop :=
  match answer with
  | T.Cannot_reify => True
  (* CR-someday mshinwell: These three arms leave out the runs in which
     [try_to_reify] lifts a constant, gives another simple as the term, or
     returns Invalid. This file does not state what the text returns there. *)
  | T.Lift _ =>
    if_returns (Simplify.decl.Name_mode.is_normal mode)
      (fun normal => normal && allow_lifting = false)
  | T.Simple s =>
    if_returns (Simplify.decl.Simple.var v)
      (fun sv =>
         if_returns (Simplify.decl.Simple.equal s sv)
           (fun same => same = true))
  | T.Invalid_ => False
  end.

(* [f] returns, of each variable, only what the declared
   [DE.is_defined_at_toplevel] returns of it in [denv]. This describes the
   first function that the text gives [T.reify], without writing it. *)
Definition tests_defined_at_toplevel (denv : DE.t)
    (f : Simplify.decl.Variable_.t -> M bool) : Prop :=
  forall (var : Simplify.decl.Variable_.t) (Q : bool -> Prop),
    if_returns (DE.is_defined_at_toplevel denv var) Q ->
    if_returns (f var) Q.

(* [g] returns, of each variable, only what the declared [Option.is_some]
   returns of the answer of [DE.find_symbol_projection] for the variable in
   [denv]. This describes the second function that the text gives [T.reify]. *)
Definition tests_symbol_projection (denv : DE.t)
    (g : Simplify.decl.Variable_.t -> M bool) : Prop :=
  forall (var : Simplify.decl.Variable_.t) (Q : bool -> Prop),
    if_returns (DE.find_symbol_projection denv var)
      (fun found =>
         if_returns (Simplify.decl.Option.is_some found) Q) ->
    if_returns (g var) Q.

(* The premise on the declared calls of [try_to_reify], in the order of the
   text. It asks [answer_keeps] of [T.reify] with every [f] and [g] that
   satisfy [tests_defined_at_toplevel] and [tests_symbol_projection]. *)
Definition reify_keeps (dacc : DA.t) (x : Simplify.decl.Bound_var.t)
    (kind : K.t) (allow_lifting : bool) : Prop :=
  if_returns (Simplify.decl.Bound_var.name_mode x)
    (fun mode =>
     if_returns (Simplify.decl.Bound_var.var x)
       (fun v =>
        if_returns (DA.denv dacc)
          (fun denv =>
           if_returns (Simplify.decl.Name.var v)
             (fun nm =>
              if_returns (DE.typing_env denv)
                (fun te =>
                 if_returns (T.Typing_env.find te nm (Some kind))
                   (fun ty =>
                    if_returns (DE.typing_env denv)
                      (fun te' =>
                       forall f g : Simplify.decl.Variable_.t -> M bool,
                         tests_defined_at_toplevel denv f ->
                         tests_symbol_projection denv g ->
                         if_returns (T.reify te' f g te' ty)
                           (answer_keeps mode v allow_lifting)))))))).

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

Definition try_to_reify_keeps_statement : Prop :=
  forall (dacc : DA.t) (dbg : Simplify.decl.Debuginfo.t)
    (term : Simplify.decl.Simplified_named.t)
    (x : Simplify.decl.Bound_var.t) (kind : K.t)
    (allow_lifting : bool),
    reify_keeps dacc x kind allow_lifting ->
    if_returns
      (Simplify.lifting.Reification.try_to_reify dacc dbg term x kind
         allow_lifting)
      (fun out => out = (Simplify.decl.Or_invalid.Ok term, dacc)).
