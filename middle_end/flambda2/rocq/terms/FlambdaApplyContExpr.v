(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*                                                                        *)
(*   Copyright 2013--2019 OCamlPro SAS                                    *)
(*   Copyright 2014--2019 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* The application of a continuation, [Apply_cont_expr.t], with the trap
   actions that it carries, after terms/trap_action.ml and
   terms/apply_cont_expr.ml of the compiler. In this order:
   - [raise_kind], [Trap_action.Raise_kind.t]: whether a raise records a
     backtrace;
   - [trap_action], [Trap_action.t]: what an [Apply_cont] does to the
     stack of exception handlers before it applies its continuation: it
     installs one ([Push]) or removes the one installed last ([Pop]);
   - [apply_cont], the record of an [Apply_cont]: the continuation that
     it applies, its arguments, and its trap action if it has one;
   - [trap_action_handler], [apply_cont_continuations], [no_trap_action]
     and [is_raise]: the continuation that a trap action names, the
     continuations that an [Apply_cont] names, whether it has no trap
     action, and whether it is a raise ([Apply_cont_expr.is_raise]).
   [Apply_cont] is a form of [expr] (FlambdaTermLanguage.v), and the arm
   of a [Switch] is an [apply_cont] too. The machine of the model does
   not execute trap actions; the machine of wellformed/FlambdaTrapSpec.v
   does.
   Where its parts come from: PROVENANCE.md of this folder. The README.md
   of middle_end/flambda2/rocq/ explains the term machine. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaIdentifiers.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* [Trap_action.Raise_kind.t]: whether a raise records a backtrace. *)
Inductive raise_kind : Type :=
  | Regular
  | Reraise
  | No_trace.

(* [Trap_action.t]: what an [Apply_cont] does to the stack of exception
   handlers installed, before it applies its continuation. [Push] installs
   a handler. [Pop] removes the one installed last, which the compiler
   expects to be the one named. *)
Inductive trap_action : Type :=
  | Push (exn_handler : continuation)
  | Pop (exn_handler : continuation) (raise_kind : option raise_kind).

(* [Apply_cont_expr.t]. An [Apply_cont] whose trap action pops the
   continuation that it applies is a raise ([Apply_cont_expr.is_raise]):
   the exception is its first argument. *)
Record apply_cont : Type := Apply_cont_expr {
  ac_continuation : continuation;
  ac_args : list simple;
  ac_trap_action : option trap_action
}.

(* The continuation that a trap action names. *)
Definition trap_action_handler (action : trap_action) : continuation :=
  match action with
  | Push exn_handler | Pop exn_handler _ => exn_handler
  end.

(* The continuations that an [Apply_cont] names: the one it applies, and
   the one of its trap action if it has one. *)
Definition apply_cont_continuations (ac : apply_cont) : list continuation :=
  ac_continuation ac
  :: match ac_trap_action ac with
     | Some action => [trap_action_handler action]
     | None => []
     end.

Definition no_trap_action (ac : apply_cont) : bool :=
  match ac_trap_action ac with
  | None => true
  | Some _ => false
  end.

(* [Apply_cont_expr.is_raise]. *)
Definition is_raise (ac : apply_cont) : bool :=
  match ac_trap_action ac with
  | Some (Pop exn_handler _) => Pos.eqb (ac_continuation ac) exn_handler
  | Some (Push _) | None => false
  end.
