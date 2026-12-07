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

(* The rule of [Switch], the form that chooses an arm by a number. In
   this order:
   - [find_arm], the arm for a number: the first arm of the list that
     has it, since the arms are an association list here where the
     compiler has a map of numbers;
   - [naked_immediate_of_value], the number that a value gives, where it
     is a naked immediate: what a [Switch] may be on;
   - [rule_switch], the arm of [step].
   The scrutinee must have a value in the environment, and that value
   must be a naked immediate; otherwise the step is undefined. The arm of
   its number is taken as an [Apply_cont]: the step gives the state that
   runs that [Apply_cont], with the same environments, heap and read
   record, so the arm runs by the rule of
   FlambdaSemanticsApplyContSpec.v. Where no arm has the number, the
   [Switch] is undefined. An arm is an [Apply_cont] and no other term, as
   in the compiler, so a [Switch] binds nothing. Why this file carries
   the header above: PROVENANCE.md of this folder. The README.md of
   middle_end/flambda2/rocq/ explains the terms step, undefined and read
   record. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2 Require Import FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require Import FlambdaSemanticsStateSpec
  FlambdaSemanticsLetSpec FlambdaSemanticsLetContSpec FlambdaSemanticsCallSpec
  FlambdaSemanticsApplyContSpec FlambdaSemanticsApplySpec.
Import ListNotations.

#[local] Set Warnings "-register-all".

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
