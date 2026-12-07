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

(* The semantics of Flambda 2: how a term runs, and what it means for two
   terms to behave alike. This file exports the machine. Its files, in the
   order in which each requires the ones before it:
   - FlambdaValueSpec.v: values and the static environment;
   - FlambdaPrimitiveSpec.v: what a primitive computes;
   - FlambdaHeapSpec.v: the heap, and what its primitives do;
   - FlambdaSubkindSpec.v: subkinds;
   - FlambdaSemanticsStateSpec.v: the state of the machine;
   - one file for each form of term: FlambdaSemanticsLetSpec.v ([Let],
     [Let_set_of_closures], [Let_static]), FlambdaSemanticsLetContSpec.v,
     FlambdaSemanticsCallSpec.v (calls, which [Apply] and [Apply_cont]
     use), FlambdaSemanticsApplyContSpec.v, FlambdaSemanticsApplySpec.v,
     FlambdaSemanticsSwitchSpec.v and FlambdaSemanticsInvalidSpec.v;
   - FlambdaSemanticsStepSpec.v: [step].
   This file holds [run], at most a given number of steps; [behaviour] and
   [behaves]; [equivalent] and [refines], and the same of two expressions
   under every environment ([expr_equivalent], [expr_refines]).
   [refines] is the statement of correctness of a transformation, which
   may do anything to a term whose execution is undefined; [equivalent]
   is the stronger, symmetric one. README.md of this folder, section "The
   machine", has the whole account. Why this file carries the header
   above: PROVENANCE.md of this folder. The README.md of
   middle_end/flambda2/rocq/ explains the terms machine, step, state,
   undefined, behaviour, refinement, equivalent, under all environments and
   static environment. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2 Require Export FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require Export FlambdaSemanticsStateSpec
  FlambdaSemanticsLetSpec FlambdaSemanticsLetContSpec FlambdaSemanticsCallSpec
  FlambdaSemanticsApplyContSpec FlambdaSemanticsApplySpec
  FlambdaSemanticsSwitchSpec FlambdaSemanticsInvalidSpec
  FlambdaSemanticsStepSpec.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* At most [fuel] steps: the state reached, or how execution ended. *)
Fixpoint run (fuel : nat) (s : state) : step_result :=
  match fuel with
  | O => Step s
  | S fuel =>
    match step s with
    | Step s' => run fuel s'
    | result => result
    end
  end.

(* ======================================================================== *)
(* Behaviours                                                               *)
(* ======================================================================== *)

(* What a run of a state comes to: an exit through a continuation, with
   values and a heap; going wrong; or divergence. *)
Inductive behaviour : Type :=
  | Exits (k : continuation) (vs : list value) (hp : heap)
  | Goes_wrong
  | Diverges.

(* For [Exits], some run of [s] ends in an exit with the given continuation,
   values and heap, whatever its read record. For [Goes_wrong], some run ends
   in [Undefined]. For [Diverges], [run] reaches a state at every fuel. *)
Definition behaves (s : state) (b : behaviour) : Prop :=
  match b with
  | Exits k vs hp =>
    ∃ (fuel : nat) (rd : read_record), run fuel s = Exit k vs hp rd
  | Goes_wrong => ∃ fuel : nat, run fuel s = Undefined
  | Diverges => ∀ fuel : nat, ∃ s' : state, run fuel s = Step s'
  end.

(* Two states are equivalent when they have the same behaviours. *)
Definition equivalent (s s' : state) : Prop :=
  ∀ b : behaviour, behaves s b <-> behaves s' b.

(* Every exit of the source is an exit of the target with the same
   continuation, values and heap. If the target exits or goes wrong, the
   source has that behaviour or goes wrong. [refines] implies
   [refines_up_to_locations], the relation of decision D40. *)
(* CR mshinwell: An exit does not carry the static environment of the
   state that exits, and a symbol is a value whether it is bound or
   not. So a target may exit with a symbol that it never binds, and
   refine a source that binds it:
   FlambdaExitBoundSpec.refined_exit_unbound_statement has such a
   pair. Of a unit run from its imports and the empty heap, what says
   that the symbols at its exit are bound is three tests of the unit
   (FlambdaExitBoundSpec.unit_refines_exits_bound_statement joins them
   to a refinement of two such units), and they do not say what a
   symbol is bound to. The comparison that is intended is of exits
   that carry their static environments, with a symbol followed to
   what it is bound to. The relation of decision D40
   (FlambdaUpToLocationsSpec.refines_up_to_locations) is not that
   comparison: it follows no symbol and reads no static environment.
   Decision D57. *)
Definition refines (source target : state) : Prop :=
  (∀ (k : continuation) (vs : list value) (hp : heap),
    behaves source (Exits k vs hp) -> behaves target (Exits k vs hp))
  ∧ (∀ b : behaviour,
      b <> Diverges ->
      behaves target b -> behaves source b ∨ behaves source Goes_wrong).

(* [equivalent] of two expressions, under all environments. *)
Definition expr_equivalent (e e' : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    equivalent (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

(* [refines] of two expressions, under all environments. *)
Definition expr_refines (source target : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    refines (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).
