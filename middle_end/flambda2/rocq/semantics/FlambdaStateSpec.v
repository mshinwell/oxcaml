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

(* This file defines machine states and step results for Flambda 2.
   It also defines environments and what the names of continuations stand
   for. The compiler has no such machine: these definitions are the model's
   own. The README.md of middle_end/flambda2/rocq/ explains the terms state,
   step and way out. *)

(* Every definition of this file was moved here, with its comments and
   unchanged, from FlambdaSemanticsSpec.v as it was before the split, and
   the header above is retained from that file. The three
   definitions that are written after files of the compiler,
   [tuple_access], [tuple_fields_from] and [detuple], and the attribution
   account that names them are in FlambdaCallSpec.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
From OxCamlFlambda2 Require Import FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
Import ListNotations.

(* ======================================================================== *)
(* Environments                                                             *)
(* ======================================================================== *)

(* An environment gives values to variables. It is a finite map of
   FlambdaMapSpec.v: an association list, in which [lookup] finds the first
   binding of a name. *)
Definition env : Type := list (variable * value).

(* A [cont_value] is what the name of a continuation stands for. *)
#[local] Set Warnings "-register-all".
Inductive cont_value : Type :=
  (* A handler captures its variable and continuation environments. In a
     recursive [Let_cont], all handlers of the group are in scope in each
     handler; [recursive] holds the group. Otherwise [recursive] is empty. *)
  | Closure (h : continuation_handler) (vars : env)
      (conts : list (continuation * cont_value))
      (recursive : list (continuation * continuation_handler))
  (* Applying [Outer k] exits through [k]. *)
  | Outer (k : continuation)
  (* A call can give its callee an exception continuation with extra
     arguments. Applying it appends [extra] to the arguments passed to [c]. *)
  | Extra_args (c : cont_value) (extra : list value)
  (* An over-application supplies more arguments than the function has
     parameters. If the full call returns a single value, the machine tries
     to call it with the remaining arguments and the original continuations. *)
  | Over_application (remaining : list value)
      (remaining_arity return_arity : arity) (return_to exn_to : cont_value)
  (* [call_code] flattens the return arity of the call into [kinds]. On
     return, the machine applies [return_to] only if the kinds of the values
     form that list in order. *)
  | Return_at (kinds : list flambda_kind) (return_to : cont_value).

Definition cont_env : Type := list (continuation * cont_value).

(* ======================================================================== *)
(* Steps                                                                    *)
(* ======================================================================== *)

(* A state of the machine holds the expression to run, the values of its
   variables, what its continuations stand for, the static environment,
   the heap and the read record. *)
Record state : Type := State {
  state_expr : expr;
  state_vars : env;
  state_conts : cont_env;
  state_statics : static_env;
  state_heap : heap;
  state_reads : read_record
}.

(* A step of a state, or a run of bounded length, comes to another state,
   to an exit through [Outer] with values, a heap and a read record, or to
   undefined behaviour. *)
Inductive step_result : Type :=
  | Step (s : state)
  | Exit (k : continuation) (vs : list value) (hp : heap)
      (rd : read_record)
  | Undefined.
