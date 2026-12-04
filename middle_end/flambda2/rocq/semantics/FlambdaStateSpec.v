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

(* The state of the abstract machine: environments, what the name of a
   continuation stands for, the state, and the result of a step.

   In this order: [env], the values of the variables, a finite map of
   FlambdaMapSpec.v; [cont_value], what the name of a continuation stands
   for: the closure of a handler ([Closure]), a way out of the term
   ([Outer]), a continuation given extra arguments ([Extra_args]), where
   the full call of an over-application returns ([Over_application]), and
   what the return continuation of code stands for while a call runs it
   ([Return_at]); [cont_env]; [state], a record of the expression, the two
   environments, the static environment, the heap and the read record; and
   [step_result]: another state ([Step]), a way out of the unit ([Exit]),
   or no step ([Undefined]). The compiler has no machine: these are the
   model's own.

   Every definition of this file was moved here, with its comments and
   unchanged, from FlambdaSemanticsSpec.v as it was before the split, and
   the header above is retained from that file. The account of the whole
   machine is README.md of this folder, section "The machine". The three
   definitions that are written after files of the compiler,
   [tuple_access], [tuple_fields_from] and [detuple], and the attribution
   account that names them are in FlambdaCallSpec.v.

   Read before this file: FlambdaValueSpec.v, FlambdaPrimitiveSpec.v,
   FlambdaHeapSpec.v and FlambdaSubkindSpec.v. Read after it:
   FlambdaEvalSpec.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
From OxCamlFlambda2 Require Import FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
Import ListNotations.

(* ======================================================================== *)
(* Environments                                                             *)
(* ======================================================================== *)

(* An environment is a finite map of FlambdaMapSpec.v: an association
   list, of which [lookup] finds the first binding of a name. *)
Definition env : Type := list (variable * value).

(* What a continuation is. [Closure] is a continuation handler with the
   environments of its definition. For a handler of a recursive
   [Let_cont], [recursive] is all the handlers of that [Let_cont], which
   are in scope in the handler; it is empty for a non-recursive one.
   [Outer] is a way out of the whole term, by the continuation named.
   [Extra_args] is a continuation that is to be given, after the arguments
   it is applied to, the values kept here: it is what a call with extra
   arguments for its exception continuation gives its callee to raise
   to.
   [Over_application] is where the full call inside a call with more
   arguments than the function has parameters returns to: its result is
   to be called with the arguments that remain ([remaining], given at
   [remaining_arity]), for a result of [return_arity], with the two
   continuations of the whole call.
   [Return_at] is what the return continuation of code stands for
   while a call runs the code: the continuation that the call returns
   to ([return_to]), to be applied to values of the kinds kept
   ([kinds]) and to no others. The kinds are those of the return arity
   of the call, unarized ([call_code]). *)
#[local] Set Warnings "-register-all".
Inductive cont_value : Type :=
  | Closure (h : continuation_handler) (vars : env)
      (conts : list (continuation * cont_value))
      (recursive : list (continuation * continuation_handler))
  | Outer (k : continuation)
  | Extra_args (c : cont_value) (extra : list value)
  | Over_application (remaining : list value)
      (remaining_arity return_arity : arity) (return_to exn_to : cont_value)
  | Return_at (kinds : list flambda_kind) (return_to : cont_value).

Definition cont_env : Type := list (continuation * cont_value).

(* ======================================================================== *)
(* Steps                                                                    *)
(* ======================================================================== *)

(* A state of the machine: the expression to run, the values of its
   variables, what its continuations stand for, and the static
   environment. It is a record, so that a property of a state can name the
   components it is about ([state_statics s]) and say nothing of the
   others. *)
Record state : Type := State {
  state_expr : expr;
  state_vars : env;
  state_conts : cont_env;
  state_statics : static_env;
  state_heap : heap;
  state_reads : read_record
}.

(* What one step of a state, or a bounded run, comes to: another state, the
   application of an unbound continuation, or undefined behaviour. *)
Inductive step_result : Type :=
  | Step (s : state)
  | Exit (k : continuation) (vs : list value) (hp : heap)
      (rd : read_record)
  | Undefined.
