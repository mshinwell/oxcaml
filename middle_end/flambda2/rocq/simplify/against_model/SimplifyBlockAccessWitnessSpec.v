(******************************************************************************
 *                                  OxCaml                                    *
 * -------------------------------------------------------------------------- *
 *                               MIT License                                  *
 *                                                                            *
 * Copyright (c) 2026 Jane Street Group LLC                                   *
 * opensource-contacts@janestreet.com                                         *
 *                                                                            *
 * Permission is hereby granted, free of charge, to any person obtaining a    *
 * copy of this software and associated documentation files (the "Software"), *
 * to deal in the Software without restriction, including without limitation  *
 * the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
 * and/or sell copies of the Software, and to permit persons to whom the      *
 * Software is furnished to do so, subject to the following conditions:       *
 *                                                                            *
 * The above copyright notice and this permission notice shall be included    *
 * in all copies or substantial portions of the Software.                     *
 *                                                                            *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
 * THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
 * FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
 * DEALINGS IN THE SOFTWARE.                                                  *
 ******************************************************************************)


(* A WITNESS THAT THE PREMISES ABOUT A RUN CAN HOLD TOGETHER, for the
   two theorems on a field of a block (SimplifyMutableBlockLoadSpec.v,
   SimplifyBlockSetSpec.v). What those theorems conclude of an Ok
   result (a result with a term) is said of runs: [runs_as] is of
   every state that satisfies the environment strictly, and
   [let_starts] is of a start, a run in range of the defining
   expression to a value, and the kind of the value. A premise that
   nothing can satisfy makes a conclusion that says nothing. This file
   shows, of TWO CLOSED INSTANCES, that those premises hold TOGETHER:
   a load that runs, and a store that runs. It is no theorem about
   Simplify and no claim about the compiler: every statement here is
   about the model alone, and is proved
   (SimplifyBlockAccessWitnessProofs.v).

   THE INSTANCE. The environment in which ONE VARIABLE is defined, of
   the kind of the values and at the normal name mode
   ([block_bound_env]). The machine binds the variable to a location,
   and the heap binds that location to a block made [Mutable], of tag
   0, with the one field 7. No symbol is bound. The property of the
   valuation is [valid_and_tagged]: the static environment is valid,
   and no name under a [Get_tag] relation of the environment holds an
   immediate; it has what [binds_premises] asks of a property of the
   start ([good_valid]).

   OF THE LOAD ([load_runs_from_a_start]), field 0 of the variable,
   marked [Mutable]:
   - a start exists under the environment, with the property;
   - the state satisfies the environment strictly;
   - the load runs to the tagged immediate 7, and leaves the heap and
     the record as they came;
   - the run is in range ([named_run_in_range]);
   - the value is of the kind of the values.
   OF THE STORE ([store_runs_from_a_start]), of the tagged immediate 9
   to field 0 of the variable, marked as an assignment: the same five,
   with the value unit and, for the heap after, the location bound in
   front to the block with the field 9.

   WHAT THIS DOES NOT SHOW. That the premises hold of an environment
   that Simplify builds. That the premises on the calls hold
   ([binding_keeps]; that the variable of the result reads): what can
   hold of a declared call is seen in calls of the compiler's
   functions that a test makes ON STATES THAT IT BUILDS BY HAND. Such
   a call shows one state, not a premise that is of every state; and
   it is no run of Simplify on a term, so it does not show the
   premises of a theorem together. That the environment of the
   instance fits
   ([typing_env_fits]) and the other conjuncts of [binds_premises]
   that are about the model. An instance where the block is a field
   of another block, or where the environment has an equation, is not
   here.

   THE PROPERTY OF THE INSTANCE ([valid_and_tagged]) is the property
   of the instances of the witness of the premises on the binding
   (SimplifyBindsWitnessSpec.v, [valid_with_tags]), under another
   name; the plan of the instance (a start under the environment that
   knows nothing, then one variable defined) is that file's. That
   file is not imported: it is built on files that this one is not
   built on.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaPrimitiveModel FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyPortAgainstModel Require Export
  SimplifyBlockAccessContractsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* The variable of the environment, which the machine binds to a
   location. *)
Definition block_variable : variable := 1%positive.

(* The environment in which the one variable is defined, of the kind
   of the values and at the normal name mode. *)
Definition block_bound_env : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create block_variable Value
    FlambdaBindingTime.Name_mode.normal.

(* The variables of the machine: the one variable, bound to the
   location of the cell of [one_cell_heap]
   (FlambdaModelBlockLoadRunsSpec.v). *)
Definition block_bound_vars : env :=
  [(block_variable, Value_location 1%positive)].

(* The static environment is valid, and no name under a [Get_tag]
   relation of the environment holds an immediate. *)
Definition valid_and_tagged : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    statics_valid statics /\ tags_of_blocks valuation tenv.

(* The load of field 0 of the variable, marked [Mutable]. *)
Definition the_load : named :=
  block_load any_value_field Mutable 0 (Var block_variable).

(* The store of the tagged immediate 9 to field 0 of the variable. *)
Definition the_store : named :=
  block_set any_value_field Assignment 0 (Var block_variable)
    (Const (Tagged_immediate 9)).

Definition load_runs_from_a_start_statement : Prop :=
  let v := Value_const (Tagged_immediate 7) in
  good_valid valid_and_tagged
  /\ (exists valuation : env,
        starts valid_and_tagged block_bound_env empty_static_env
          block_bound_vars valuation)
  /\ env_satisfies_strictly block_bound_env empty_static_env
       block_bound_vars
  /\ exec_named empty_static_env one_cell_heap no_reads block_bound_vars
       the_load
     = Some (v, one_cell_heap, no_reads)
  /\ named_run_in_range block_bound_vars empty_static_env one_cell_heap v
       one_cell_heap
  /\ kind_of_value v = Value.

Definition store_runs_from_a_start_statement : Prop :=
  let after := [cell_with_field 9; cell_with_field 7] in
  good_valid valid_and_tagged
  /\ (exists valuation : env,
        starts valid_and_tagged block_bound_env empty_static_env
          block_bound_vars valuation)
  /\ env_satisfies_strictly block_bound_env empty_static_env
       block_bound_vars
  /\ exec_named empty_static_env [cell_with_field 7] no_reads
       block_bound_vars the_store
     = Some (unit_value, after, no_reads)
  /\ named_run_in_range block_bound_vars empty_static_env
       [cell_with_field 7] unit_value after
  /\ kind_of_value unit_value = Value.
