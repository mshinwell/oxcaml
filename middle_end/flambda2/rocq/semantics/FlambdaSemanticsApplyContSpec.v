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

(* The rule of [Apply_cont], the form that applies a continuation to
   values. In this order:
   - [resolve], what the name of a continuation stands for in a state:
     its binding in the map of continuations, or a way out of the unit
     where it has none;
   - [apply_cont_value], a continuation applied to values: a handler
     runs with its parameters bound, a way out of the unit ends the run,
     and the forms that a call leaves on the way back each do what that
     call asked;
   - [apply_continuation], the same from the name of a continuation;
   - [rule_apply_cont], the arm of [step].
   An exception handler is a continuation, and a raise is an
   [Apply_cont] of it with the exception as its first argument. A trap
   action, the installing or the removing of an exception handler that
   the compiler records on an [Apply_cont], is not executed: the machine
   has no stack of handlers (wellformed/FlambdaTrapSpec.v has a machine
   with one). Values of other kinds than those of the parameters make
   the step undefined. Why this file carries the header above:
   PROVENANCE.md of this folder. The README.md of middle_end/flambda2/rocq/
   explains the terms machine, step, state, undefined and way out. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2 Require Import FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require Import FlambdaSemanticsStateSpec
  FlambdaSemanticsLetSpec FlambdaSemanticsLetContSpec
  FlambdaSemanticsCallSpec.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* What a continuation name stands for: a continuation with no binding is
   a way out of the term. *)
Definition resolve (k : continuation) (conts : cont_env) : cont_value :=
  match lookup k conts with
  | Some c => c
  | None => Outer k
  end.

(* This applies the continuation value [c] to the values [vs]. A way out
   ends the run, whatever the values. *)
Fixpoint apply_cont_value (c : cont_value) (vs : list value)
    (statics : static_env) (hp : heap) (rd : read_record)
      {struct c} : step_result :=
  match c with
  | Outer k => Exit k vs hp rd
  (* A handler runs under the variables and continuations of its closure,
     with its parameters bound and its group in scope again; the values must
     have its parameters' kinds and pass [values_of_subkinds] (decision D25). *)
  | Closure (Handler params metadata handler) def_vars def_conts recursive =>
    if kinds_eqb (map kind_of_value vs) (hm_params_kinds metadata)
    then
      if values_of_subkinds statics vs (hm_params_subkinds metadata)
      then
        match bind_params params vs def_vars with
        | Some handler_vars =>
          Step (State handler handler_vars
            (rec_closures recursive def_vars def_conts ++ def_conts) statics
              hp rd)
        | None => Undefined
        end
      else Undefined
    else Undefined
  (* The extra arguments come after [vs]. *)
  | Extra_args c extra => apply_cont_value c (vs ++ extra) statics hp rd
  (* The one result of the full call is called indirectly with the arguments
     that remain and the exception continuation of the over-application. Its
     kind is not tested: a value that can be called is of kind [Value]. *)
  | Over_application remaining remaining_arity return_arity return_to exn_to =>
    match vs with
    | [v] =>
      run_call
        (fun partial => apply_cont_value return_to [partial] statics hp rd)
        (shape_of_call statics v Indirect_unknown_arity remaining
           remaining_arity return_arity)
        return_arity return_to exn_to statics hp rd
    | _ => Undefined
    end
  (* The values must have the kinds [kinds], one for one and in order; a call
     takes them from its return arity (decision D81). *)
  | Return_at kinds return_to =>
    if kinds_eqb (map kind_of_value vs) kinds
    then apply_cont_value return_to vs statics hp rd
    else Undefined
  end.

Definition apply_continuation (k : continuation) (vs : list value)
    (conts : cont_env) (statics : static_env) (hp : heap)
      (rd : read_record) : step_result :=
  apply_cont_value (resolve k conts) vs statics hp rd.

(* An [Apply_cont] applies what its continuation stands for to the values
   of its arguments ([apply_continuation]). Its trap action is not
   executed. *)
Definition rule_apply_cont (ac : apply_cont) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) : step_result :=
  match eval_simples vars (ac_args ac) with
  | Some vs => apply_continuation (ac_continuation ac) vs conts statics hp rd
  | None => Undefined
  end.
