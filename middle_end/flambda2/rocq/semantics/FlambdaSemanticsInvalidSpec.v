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

(* The rule of [Invalid]: it has no step. [rule_invalid] is
   [Undefined], and [step] (FlambdaSemanticsStepSpec.v) gives it for a
   state whose expression is [Invalid].
   The compiler writes [Invalid] where it has found that a point of the
   program is never reached. Reaching it is undefined behaviour, so a
   transformation may put [Invalid] in the place of a term that never
   runs, and may assume that a term that reaches [Invalid] is never
   run. A refinement (FlambdaSemanticsSpec.refines) asks nothing of a
   target whose source is undefined.
   The compiler's [Invalid] carries the reason why the point is not
   reached; the reason does not change what a term does, and the model's
   [Invalid] has none.
   The file has one definition so that each form of [expr] has its rule
   in a file of its own, named after the form, and the arms of [step]
   are each a rule of one of those files. Why this file carries the
   header above: PROVENANCE.md of this folder. The README.md of
   middle_end/flambda2/rocq/ explains the terms step, state, undefined, has
   no step, behaviour and refinement. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2 Require Import FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require Import FlambdaSemanticsStateSpec
  FlambdaSemanticsLetSpec FlambdaSemanticsLetContSpec FlambdaSemanticsCallSpec
  FlambdaSemanticsApplyContSpec FlambdaSemanticsApplySpec
  FlambdaSemanticsSwitchSpec.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* [Invalid] has no step: reaching it is undefined behaviour. *)
Definition rule_invalid : step_result := Undefined.
