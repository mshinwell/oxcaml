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

(* The machine's rules for [Let_cont], [Apply_cont] and [Switch]. An
   exception handler is a continuation, a raise is an application of one,
   and a trap action is not executed. The file defines [resolve],
   [rec_closures], [find_arm], [naked_immediate_of_value], [apply_cont_value],
   [apply_continuation] and the arms of [step] for these forms. The compiler
   has no such machine: these rules are the model's own.

   Every definition of this file but the four rules at its end was moved
   here, with its comments and unchanged, from FlambdaSemanticsSpec.v as it
   was before the split, and
   the header above is retained from that file.
   The three
   definitions that are written after files of the compiler,
   [tuple_access], [tuple_fields_from] and [detuple], and the attribution
   account that names them are in FlambdaCallSpec.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
From OxCamlFlambda2 Require Import FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require Export FlambdaStateSpec FlambdaEvalSpec
  FlambdaCallSpec.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* What a continuation name stands for: a continuation with no binding is
   a way out of the term. *)
Definition resolve (k : continuation) (conts : cont_env) : cont_value :=
  match lookup k conts with
  | Some c => c
  | None => Outer k
  end.

(* The closures of the handlers of a recursive [Let_cont] defined under
   [vars] and [conts]. *)
Definition rec_closures
    (handlers : list (continuation * continuation_handler)) (vars : env)
    (conts : cont_env) : cont_env :=
  map (fun '(k, h) => (k, Closure h vars conts handlers)) handlers.

Fixpoint find_arm (i : Z) (arms : list (Z * apply_cont)) : option apply_cont :=
  match arms with
  | [] => None
  | (discriminant, ac) :: arms =>
    if Z.eqb i discriminant then Some ac else find_arm i arms
  end.

(* The number that a [Switch] tests: its scrutinee must be a naked
   immediate. *)
Definition naked_immediate_of_value (v : value) : option Z :=
  match v with
  | Value_const (Naked_immediate i) => Some i
  | _ => None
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

(* ======================================================================== *)
(* The rules of [Let_cont], [Apply_cont] and [Switch]                       *)
(* ======================================================================== *)

(* These are the arms of [step] for these forms. *)

(* A non-recursive [Let_cont]: the body runs with [k] bound to the closure
   of [h] under the current environments. *)
Definition rule_let_cont_non_recursive (k : continuation)
    (h : continuation_handler) (body : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) : step_result :=
  Step (State body vars ((k, Closure h vars conts []) :: conts) statics hp rd).

(* A recursive [Let_cont]: the body runs with each continuation of the group
   bound to the closure of its handler ([rec_closures]). It is undefined if a
   handler binds something static ([handlers_bind_statics]). *)
Definition rule_let_cont_recursive
    (handlers : list (continuation * continuation_handler)) (body : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) : step_result :=
  if handlers_bind_statics handlers then Undefined
  else
    Step
      (State body vars (rec_closures handlers vars conts ++ conts) statics hp
         rd).

(* An [Apply_cont] applies what its continuation stands for to the values
   of its arguments ([apply_continuation]). Its trap action is not
   executed. *)
Definition rule_apply_cont (ac : apply_cont) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) : step_result :=
  match eval_simples vars (ac_args ac) with
  | Some vs => apply_continuation (ac_continuation ac) vs conts statics hp rd
  | None => Undefined
  end.

(* A [Switch] takes the arm for the value of its scrutinee, which must be
   a naked immediate, and runs it as an [Apply_cont]. It is undefined where
   no arm has that value. *)
Definition rule_switch (scrutinee : simple) (arms : list (Z * apply_cont))
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) : step_result :=
  match eval_simple vars scrutinee with
  | Some v =>
    match naked_immediate_of_value v with
    | Some i =>
      match find_arm i arms with
      | Some ac => Step (State (Apply_cont ac) vars conts statics hp rd)
      | None => Undefined
      end
    | None => Undefined
    end
  | None => Undefined
  end.
