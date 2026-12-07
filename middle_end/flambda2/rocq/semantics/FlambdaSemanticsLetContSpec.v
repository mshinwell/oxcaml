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

(* The rules of [Let_cont], the form that binds continuations to
   handlers. In this order:
   - [rec_closures], the closures of the handlers of a recursive
     [Let_cont], each with the whole group in scope;
   - [rule_let_cont_non_recursive]: the continuation is bound to the
     closure of its handler under the environments of the [Let_cont],
     and the body runs;
   - [rule_let_cont_recursive]: each continuation of the group is bound
     to the closure of its handler, and the body runs.
   A handler is not run here. It runs when an [Apply_cont], an arm of a
   [Switch] or the return of a call applies its continuation
   (FlambdaSemanticsApplyContSpec.v). The closure keeps the environments
   where the handler is defined, so a handler sees the variables and the
   continuations of its definition and not those of the place that
   applies it. The compiler's [Let_cont] also says whether its handler
   is cold and how it is applied; those flags do not change what a term
   does, and the model has none of them (README.md of terms/). Why this
   file carries the header above: PROVENANCE.md of this folder. The
   README.md of middle_end/flambda2/rocq/ explains the term undefined. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2 Require Import FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require Import FlambdaSemanticsStateSpec
  FlambdaSemanticsLetSpec.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* The closures of the handlers of a recursive [Let_cont] defined under
   [vars] and [conts]. *)
Definition rec_closures
    (handlers : list (continuation * continuation_handler)) (vars : env)
    (conts : cont_env) : cont_env :=
  map (fun '(k, h) => (k, Closure h vars conts handlers)) handlers.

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
