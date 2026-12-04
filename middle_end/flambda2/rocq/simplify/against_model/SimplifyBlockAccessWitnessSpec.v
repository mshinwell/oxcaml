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


(* SimplifyMutableBlockLoadSpec.v and SimplifyBlockSetSpec.v give conclusions
   for a result with a term. Those conclusions are about runs: [runs_as]
   about the states that strictly satisfy the environment, and [let_starts]
   about a start, a run in range and a value of the [Let]'s kind. This file
   gives a run in the model for each access, a load and a store, that meets
   those run conditions. Its two statements, about closed instances of the
   model alone, assume nothing and are proved in
   SimplifyBlockAccessWitnessProofs.v. README.md explains the terms model and
   strictly satisfies.

   In both instances the environment [block_bound_env] defines one variable
   of kind [Value], the machine binds it to a location, and the heap binds
   that location to a mutable block of tag 0 whose one field is 7.
   [load_runs_from_a_start_statement], for the load of field 0, and
   [store_runs_from_a_start_statement], for the store of the tagged immediate
   9 to field 0, each state six facts. [good_valid] holds of the property
   [valid_and_tagged]: under it the static environment is valid and no name
   under a [Get_tag] relation holds an immediate. A start ([starts]) with
   that property exists. The machine's state strictly satisfies the
   environment. The access runs in range ([named_run_in_range]). Its value
   has kind [Value]. The load gives 7 and leaves the heap and the read record
   unchanged. The store gives unit and adds, in front of the old binding, a
   binding of the location to the block with the field 9. [valid_and_tagged]
   is [valid_with_tags] of SimplifyBindsWitnessSpec.v under another name.
   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaPrimitiveModel FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyAgainstModel Require Export
  SimplifyBlockAccessContractsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* The variable of the environment, which the machine binds to a
   location. *)
Definition block_variable : variable := 1%positive.

(* The environment that defines the one variable, of kind [Value], at the
   normal name mode. *)
Definition block_bound_env : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create block_variable Value
    FlambdaBindingTime.Name_mode.normal.

(* The machine's variables: the one variable, bound to the location of
   the cell of [one_cell_heap] (FlambdaModelBlockLoadRunsSpec.v). *)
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
