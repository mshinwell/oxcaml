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

(* The rule of [Apply], the form of a call. In this order:
   - [with_extra_args], the exception continuation that a call gives its
     callee: the exception continuation of the call, applied to the
     exception and then to the extra arguments that the call names;
   - [eval_callee], the value of the callee, where the call names one;
   - [call_function], a call of a callee: what [shape_of_call] says it
     is runs, and a partial application is given to the return
     continuation of the call;
   - [call_no_callee], a call that names no callee, which runs as the
     full call of the code that its call kind names, where that code
     does not use [my_closure];
   - [rule_apply], the arm of [step]: the callee, the arguments and the
     extra arguments of the exception continuation are evaluated, the two
     continuations resolved, and then the call runs.
   What a call is, by its kind and its arity, and how it runs, are
   FlambdaSemanticsCallSpec.v. A call of which [shape_of_call] finds no
   shape is undefined. The review comments of this file say which cases
   are open. Why this file carries the header above: PROVENANCE.md of
   this folder. The README.md of middle_end/flambda2/rocq/ explains the
   terms step and undefined. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2 Require Import FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require Import FlambdaSemanticsStateSpec
  FlambdaSemanticsLetSpec FlambdaSemanticsLetContSpec FlambdaSemanticsCallSpec
  FlambdaSemanticsApplyContSpec.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* The exception continuation that a call gives its callee: the caller's,
   applied to the exception followed by the extra arguments of the call,
   or the caller's itself where there are none. *)
(* CR mshinwell: Extra arguments given to a way out of the term are not
   undefined: the exit has the exception followed by them, as a way out
   takes any number of values, whatever applies it. The exception
   continuation of a unit, or of code, takes the exception alone, and
   Simplify stops on a call that gives it more. Well-formedness refuses
   such a call ([FlambdaWellFormedSpec.ways_out_well_formed]); the
   machine has no test, as a way out has no arity to test against.
   Discrepancy C5-5. *)
Definition with_extra_args (c : cont_value) (extra : list value)
    : cont_value :=
  match extra with
  | [] => c
  | _ :: _ => Extra_args c extra
  end.

(* The value of the callee of a call, where the call names one. *)
Definition eval_callee (vars : env) (ap : apply_expr) : option value :=
  match ap_callee ap with
  | Some callee => eval_simple vars callee
  | None => None
  end.

(* A call of [callee]: [shape_of_call] gives the shape of the call and
   [run_call] runs it, passing a partial application to the return
   continuation [return_to]. *)
Definition call_function (callee : value) (kind : call_kind)
    (vs : list value) (args_arity return_arity : arity)
    (return_to exn_to : cont_value) (statics : static_env)
      (hp : heap) (rd : read_record) : step_result :=
  run_call (fun partial => apply_cont_value return_to [partial] statics hp rd)
    (shape_of_call statics callee kind vs args_arity return_arity)
    return_arity return_to exn_to statics hp rd.

(* A call with no callee: [shape_of_no_callee_call] gives the shape of the
   call, never a partial application, and [run_call] runs it. *)
Definition call_no_callee (kind : call_kind) (vs : list value)
    (args_arity return_arity : arity) (return_to exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record) : step_result :=
  run_call (fun _ => Undefined)
    (shape_of_no_callee_call statics kind vs args_arity) return_arity
    return_to exn_to statics hp rd.

(* The rule of [Apply]: it evaluates the arguments, the extra arguments of
   the exception continuation and the callee, if there is one. If all have
   values, it resolves both continuations and makes the call. *)
Definition rule_apply (ap : apply_expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) : step_result :=
  match ap_callee ap with
  | Some callee_simple =>
    match
      eval_simple vars callee_simple, eval_simples vars (ap_args ap),
      eval_simples vars (exn_extra_simples ap)
    with
    | Some callee, Some vs, Some extra =>
      call_function callee (ap_call_kind ap) vs (ap_args_arity ap)
        (ap_return_arity ap) (resolve (ap_continuation ap) conts)
        (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
        statics hp rd
    | _, _, _ => Undefined
    end
  | None =>
    match
      eval_simples vars (ap_args ap),
      eval_simples vars (exn_extra_simples ap)
    with
    | Some vs, Some extra =>
      call_no_callee (ap_call_kind ap) vs (ap_args_arity ap)
        (ap_return_arity ap) (resolve (ap_continuation ap) conts)
        (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
        statics hp rd
    | _, _ => Undefined
    end
  end.
