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

(* The theorem here, [reify_keeps_term_states], proved in
   SimplifyReifyKeepsTermStatesProofs.v, is about the function [try_to_reify]
   of the Rocq text of Simplify (lifting/Reification.v lines 281 to 333, which
   follow simplify/lifting/reification.ml lines 156 to 199). README.md
   explains the terms Rocq text of Simplify, declared function, states of
   record, held, [ok], nest of premises on calls, machine and claim of text.

   Its statement, [try_to_reify_keeps_term_states_statement], says: from a
   state of record that has [ok] and holds the accumulator, the bound variable
   and the kind, if the text returns, it returns the term given, as a result
   that is Ok, and the accumulator given. This is the conclusion of
   [try_to_reify_keeps_statement] (SimplifyReifyKeepsSpec.v), at the states of
   record. The theorem assumes the nest [reify_keeps_term_calls] at the state
   of the call: a premise on what the eight declared calls of the text down to
   [T.reify] return, and on the answer of [T.reify]. For a [Lift] or [Simple]
   answer, the nest constrains what the tests that follow may return. The
   theorem assumes no contract, no reading and nothing of the model. That the
   declared [try_to_reify] runs as this text is a claim of text, not made here.

   Section 3 writes the nest, the premise and the statement at the machine of
   the text; section 4 states five bridges between definitions, proved in the
   file of proofs. [answer_keeps_term_calls] follows [answer_keeps]
   (SimplifyReifyKeepsSpec.v 188 to 202), with [later_ok] for [if_returns].
   Parts of the nest, the statement and section 3 are lines of
   SimplifyReifyBindsStatesSpec.v. *)

From Stdlib Require Import Bool.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.lifting.Reification.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda2_types Flambda_kind Name Name_mode Or_invalid
  Simple Simplified_named Variable_.
From SimplifyAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyReachedSpec SimplifyTextCallsSpec SimplifyReifyBindsMachineSpec
  SimplifyReifyBindsStatesSpec SimplifyReifyKeepsTermMachineSpec.
From SimplifyAgainstModel Require SimplifyReifyKeepsSpec.

(* ======================================================================== *)
(* 1. The nest                                                              *)
(* ======================================================================== *)

(* What the nest asks of the answer of [T.reify], from the states that come
   after [s0], the state after [T.reify]. [mode] and [v] are the name mode and
   the variable that the calls before it return. *)
Definition answer_keeps_term_calls (St : states)
    (mode : Simplify.decl.Name_mode.t)
    (v : Simplify.decl.Variable_.t) (allow_lifting : bool)
    (answer : T.reification_result) (s0 : ocaml_state) : Prop :=
  match answer with
  | T.Cannot_reify => True
  (* CR-someday mshinwell: This arm and the next two leave out the runs in
     which [T.reify] answers [Lift], [Name_mode.is_normal] returns true and
     lifting is allowed; answers [Simple] and [Simple.equal] returns false; or
     answers [Invalid_]. [try_to_reify_binds_states_statement]
     (SimplifyReifyBindsStatesSpec.v) covers the second case under its own
     premises. *)
  | T.Lift _ =>
    later_ok St s0 mode (Simplify.decl.Name_mode.is_normal mode)
      (fun _ normal _ => normal && allow_lifting = false)
  | T.Simple s =>
    later_ok St s0 v (Simplify.decl.Simple.var v)
      (fun _ sv s1 =>
         later_ok St s1 (s, sv) (Simplify.decl.Simple.equal s sv)
           (fun _ same _ => same = true))
  | T.Invalid_ => False
  end.

(* The nest: by [later_ok], the eight declared calls of the text in its order
   and with its arguments, down to the call of [T.reify] that the text makes
   ([reify_with_tests]), then [answer_keeps_term_calls] of its answer. *)
Definition reify_keeps_term_calls (St : states) (dacc : DA.t)
    (x : Simplify.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 x (Simplify.decl.Bound_var.name_mode x)
    (fun _ mode s1 =>
     later_ok St s1 x (Simplify.decl.Bound_var.var x)
       (fun _ v s2 =>
        later_ok St s2 dacc (DA.denv dacc)
          (fun _ denv s3 =>
           later_ok St s3 v (Simplify.decl.Name.var v)
             (fun _ nm s4 =>
              later_ok St s4 denv (DE.typing_env denv)
                (fun _ te s5 =>
                 later_ok St s5 (te, nm, Some kind)
                   (T.Typing_env.find te nm (Some kind))
                   (fun _ ty s6 =>
                    later_ok St s6 denv (DE.typing_env denv)
                      (fun _ te' s7 =>
                       later_ok St s7 (denv, te', ty)
                         (reify_with_tests denv te' ty)
                         (fun _ answer s8 =>
                            answer_keeps_term_calls St mode v
                              allow_lifting answer s8)))))))).

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* From every state of record that has [ok], at which [reify_keeps_term_calls]
   holds, and that holds [dacc], [x] and [kind_c], if [try_to_reify] returns,
   it returns [term], as a result that is Ok, and [dacc]. *)
Definition try_to_reify_keeps_term_states_statement : Prop :=
  forall (starts : run_start -> Prop) (dacc : DA.t)
    (dbg : Simplify.decl.Debuginfo.t)
    (term : Simplify.decl.Simplified_named.t)
    (x : Simplify.decl.Bound_var.t) (kind_c : K.t) (allow_lifting : bool),
    if_returns_okp (record_states starts)
      (fun s =>
         reify_keeps_term_calls (record_states starts) dacc x kind_c
           allow_lifting s)
      (dacc, x, kind_c)
      (Simplify.lifting.Reification.try_to_reify dacc dbg term x kind_c
         allow_lifting)
      (fun _ out _ => out = (Simplify.decl.Or_invalid.Ok term, dacc)).

(* ======================================================================== *)
(* 3. The form over a machine, at the machine of the text                   *)
(* ======================================================================== *)

(* This is the nest, written as the instance of [greify_keeps_term_calls] at
   the machine of the text, the declared calls and the codes of the declared
   types. *)
Definition port_reify_keeps_term_calls (St : states) (dacc : DA.t)
    (x : Simplify.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (s0 : ocaml_state) : Prop :=
  greify_keeps_term_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result)
    (dcode_of Simplify.decl.Name_mode.t) answer_case
    Simplify.decl.Bound_var.name_mode Simplify.decl.Bound_var.var
    DA.denv Simplify.decl.Name.var DE.typing_env
    (fun te nm k => T.Typing_env.find te nm k) reify_with_tests
    Simplify.decl.Name_mode.is_normal Simplify.decl.Simple.var
    Simplify.decl.Simple.equal dacc x kind allow_lifting s0.

(* This is the whole premise of the statement, written as the instance of
   [greify_keeps_term_premise] at the machine of the text. *)
Definition port_reify_keeps_term_premise (St : states) (dacc : DA.t)
    (x : Simplify.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (s : ocaml_state) : Prop :=
  greify_keeps_term_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result)
    (dcode_of Simplify.decl.Name_mode.t) answer_case
    Simplify.decl.Bound_var.name_mode Simplify.decl.Bound_var.var
    DA.denv Simplify.decl.Name.var DE.typing_env
    (fun te nm k => T.Typing_env.find te nm k) reify_with_tests
    Simplify.decl.Name_mode.is_normal Simplify.decl.Simple.var
    Simplify.decl.Simple.equal dacc x kind allow_lifting s.

(* The statement with [port_reify_keeps_term_premise] as its one premise; no
   premise is in a form over [M]. Its theorem is [reify_keeps_term_machine]. *)
Definition try_to_reify_keeps_term_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (dacc : DA.t)
    (dbg : Simplify.decl.Debuginfo.t)
    (term : Simplify.decl.Simplified_named.t)
    (x : Simplify.decl.Bound_var.t) (kind_c : K.t) (allow_lifting : bool)
    (n : nat) (s : ocaml_state),
    port_reify_keeps_term_premise (record_states starts) dacc x kind_c
      allow_lifting s ->
    wp
      (Simplify.lifting.Reification.try_to_reify dacc dbg term x kind_c
         allow_lifting)
      (fun out _ => out = (Simplify.decl.Or_invalid.Ok term, dacc))
      any_exn n s.

(* ======================================================================== *)
(* 4. The bridges                                                           *)
(* ======================================================================== *)

(* At the machine of the text, the instance of the nest is the nest. *)
Definition port_reify_keeps_term_calls_iff_statement : Prop :=
  forall (St : states) (dacc : DA.t) (x : Simplify.decl.Bound_var.t)
    (kind : K.t) (allow_lifting : bool) (s0 : ocaml_state),
    port_reify_keeps_term_calls St dacc x kind allow_lifting s0
    <-> reify_keeps_term_calls St dacc x kind allow_lifting s0.

(* The nest gives, at the same state, the nest [reify_does_not_lift_calls]
   (SimplifyReifyBindsStatesSpec.v) of
   [try_to_reify_keeps_states_statement]. *)
Definition keeps_term_calls_do_not_lift_statement : Prop :=
  forall (St : states) (dacc : DA.t) (x : Simplify.decl.Bound_var.t)
    (kind : K.t) (allow_lifting : bool) (s0 : ocaml_state),
    reify_keeps_term_calls St dacc x kind allow_lifting s0 ->
    reify_does_not_lift_calls St dacc x kind allow_lifting s0.

(* The premise [reify_keeps] of SimplifyReifyKeepsSpec.v, which asks each
   call at every fuel and from every state, gives the nest at every record of
   states and from every state. *)
Definition landed_reify_keeps_gives_term_calls_statement : Prop :=
  forall (St : states) (dacc : DA.t) (x : Simplify.decl.Bound_var.t)
    (kind : K.t) (allow_lifting : bool) (s0 : ocaml_state),
    SimplifyReifyKeepsSpec.reify_keeps dacc x kind allow_lifting ->
    reify_keeps_term_calls St dacc x kind allow_lifting s0.

(* Where [stays] has its laws, the nest after a state holds after every later
   state. *)
Definition keeps_term_calls_later_statement : Prop :=
  forall (St : states) (dacc : DA.t) (x : Simplify.decl.Bound_var.t)
    (kind : K.t) (allow_lifting : bool) (s0 s1 : ocaml_state),
    stays_laws St -> stays St s0 s1 ->
    reify_keeps_term_calls St dacc x kind allow_lifting s0 ->
    reify_keeps_term_calls St dacc x kind allow_lifting s1.

(* The statement over the machine and the statement of section 2 are
   equivalent. *)
Definition try_to_reify_keeps_term_machine_iff_statement : Prop :=
  try_to_reify_keeps_term_machine_statement
  <-> try_to_reify_keeps_term_states_statement.
