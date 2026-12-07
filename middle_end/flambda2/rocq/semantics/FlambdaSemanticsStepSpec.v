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

(* One step of the machine: [step], with one arm for each form of [expr].
   Each arm is the rule of its form, from the file of that form:
   - [Let], [Let_set_of_closures] and [Let_static]:
     FlambdaSemanticsLetSpec.v;
   - [Let_cont], non-recursive and recursive:
     FlambdaSemanticsLetContSpec.v;
   - [Apply]: FlambdaSemanticsApplySpec.v, with the calls of
     FlambdaSemanticsCallSpec.v;
   - [Apply_cont]: FlambdaSemanticsApplyContSpec.v;
   - [Switch]: FlambdaSemanticsSwitchSpec.v;
   - [Invalid]: FlambdaSemanticsInvalidSpec.v.
   A step reads the state (FlambdaSemanticsStateSpec.v) and gives
   another state, a way out of the unit, or no step where execution is
   undefined. The machine is deterministic: a state has one step at
   most. A bounded run, the behaviours of a state and the relations
   between terms are FlambdaSemanticsSpec.v, which exports this file and
   those it requires. Why this file carries the header above:
   PROVENANCE.md of this folder. The README.md of middle_end/flambda2/rocq/
   explains the terms machine, step, state, undefined, behaviour and way
   out. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2 Require Import FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require Import FlambdaSemanticsStateSpec
  FlambdaSemanticsLetSpec FlambdaSemanticsLetContSpec FlambdaSemanticsCallSpec
  FlambdaSemanticsApplyContSpec FlambdaSemanticsApplySpec
  FlambdaSemanticsSwitchSpec FlambdaSemanticsInvalidSpec.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* One step of the machine: the rule for the form of the state's expression,
   which comes to [Step], [Exit] or [Undefined]. There is no call stack. A
   raise applies the exception continuation; trap actions are not executed. *)
Definition step (s : state) : step_result :=
  match s with
  | State (Let x kind defining_expr body) vars conts statics hp rd =>
    rule_let x kind defining_expr body vars conts statics hp rd
  | State (Let_set_of_closures bound_vars function_decls value_slots body)
      vars conts statics hp rd =>
    rule_let_set_of_closures bound_vars function_decls value_slots body vars
      conts statics hp rd
  | State (Let_static bindings body) vars conts statics hp rd =>
    rule_let_static bindings body vars conts statics hp rd
  | State (Let_cont_non_recursive k h body) vars conts statics hp rd =>
    rule_let_cont_non_recursive k h body vars conts statics hp rd
  | State (Let_cont_recursive handlers body) vars conts statics hp rd =>
    rule_let_cont_recursive handlers body vars conts statics hp rd
  | State (Apply ap) vars conts statics hp rd =>
    rule_apply ap vars conts statics hp rd
  | State (Apply_cont ac) vars conts statics hp rd =>
    rule_apply_cont ac vars conts statics hp rd
  | State (Switch scrutinee arms) vars conts statics hp rd =>
    rule_switch scrutinee arms vars conts statics hp rd
  | State Invalid _ _ _ _ _ => rule_invalid
  end.
