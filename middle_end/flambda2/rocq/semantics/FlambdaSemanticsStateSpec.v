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

(* The state of the machine of Flambda 2, and the values of simples: what
   every rule of the machine reads and writes. The compiler has no
   machine; what is here is the model's own. In this order:
   - [env], the values of the variables, a finite map of
     FlambdaMapSpec.v;
   - [cont_value], what the name of a continuation stands for: a handler
     with the environments where it is defined ([Closure]), a way out of
     the unit ([Outer]), or one of the three forms that a call leaves on
     the way back ([Extra_args], [Over_application], [Return_at]); and
     [cont_env], the map of continuations to those;
   - [state], a record of the expression to run, the two environments,
     the static environment, the heap and the read record;
   - [step_result], what a step comes to: another state ([Step]), a way
     out of the unit ([Exit]) or no step ([Undefined]);
   - [eval_simple] and [eval_simples], the values of simples in an
     environment, and [bind_params], parameters bound to values;
   - [binding_binds], [binds_statics] and [handlers_bind_statics],
     whether a term binds anything static, which a call of code tests.
   The rules come next, one file for each form of term, and
   FlambdaSemanticsStepSpec.v puts them together. Why this file carries
   the header above: PROVENANCE.md of this folder. The README.md of
   middle_end/flambda2/rocq/ explains the terms machine, step, state,
   undefined, exit, way out, static environment and read record. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
From OxCamlFlambda2 Require Import FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* An environment gives values to variables. It is a finite map of
   FlambdaMapSpec.v: an association list, in which [lookup] finds the first
   binding of a name. *)
Definition env : Type := list (variable * value).

(* A [cont_value] is what the name of a continuation stands for. *)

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

Definition eval_simple (vars : env) (s : simple) : option value :=
  match s with
  | Var x => lookup x vars
  | Symbol sym => Some (Value_symbol sym)
  | Const c => Some (Value_const c)
  end.

Fixpoint eval_simples (vars : env) (args : list simple)
    : option (list value) :=
  match args with
  | [] => Some []
  | s :: args =>
    let* v := eval_simple vars s in
    let* vs := eval_simples vars args in
    Some (v :: vs)
  end.

(* Binds parameters to arguments; there must be as many of each. *)
Fixpoint bind_params (params : list variable) (vs : list value) (vars : env)
    : option env :=
  match params, vs with
  | [], [] => Some vars
  | x :: params, v :: vs => bind_params params vs ((x, v) :: vars)
  | _, _ => None
  end.

(* CR mshinwell: a call of code whose body binds something static is
   undefined, and so is a recursive [Let_cont] one of whose handlers does
   ([call_code] and [step], by [binds_statics]). For a binding of a
   symbol this follows the compiler, which stops on one that is not at
   toplevel. For a group that binds only code the compiler has no such
   check (simplify/simplify_named.ml, the case [Static_consts]). So if a
   pass leaves code bound inside a function or a loop, the model calls
   undefined a term that the compiler runs. Discrepancy C0-3; no decision
   yet. *)

(* Whether a static binding binds a name: deleted code binds none. *)
Definition binding_binds (binding : static_binding) : bool :=
  match binding with
  | Bind_deleted_code _ => false
  | Bind_code _ _ | Bind_symbol _ _ => true
  end.

(* Whether an expression has a [Let_static] that binds something, in its
   body or in a handler. The code that a [Let_static] binds is not looked
   into: it is checked when it is called. *)
Fixpoint binds_statics (e : expr) : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => binds_statics body
  | Let_static bindings body =>
    existsb binding_binds bindings || binds_statics body
  | Let_cont_non_recursive _ h body =>
    handler_binds_statics h || binds_statics body
  | Let_cont_recursive handlers body =>
    existsb (fun '(_, h) => handler_binds_statics h) handlers
    || binds_statics body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => false
  end
with handler_binds_statics (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => binds_statics handler
  end.

(* Whether one of the handlers binds something static. *)
Definition handlers_bind_statics
    (handlers : list (continuation * continuation_handler)) : bool :=
  existsb (fun '(_, h) => handler_binds_statics h) handlers.
