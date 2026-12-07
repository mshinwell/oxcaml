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

(* The run of a unit whose numbers are in range stays in range.

   This file is to be reviewed: [state_in_range] and what it is made of,
   and the statements.

   [numbers_in_range] (FlambdaWellFormedSpec.v) checks the numbers of a
   term, and the section "Numbers in range" of FlambdaPrimitiveLawsSpec.v
   says when a value is in range ([value_in_range]). A state is in range
   ([state_in_range]) when its term passes the check, and the values of its
   variables, what its continuations stand for, its static environment and
   the cells of its heap are in range. The statements:
   - [exec_prim_in_range_statement]: where a primitive has a value, and its
     own numbers, its arguments, what its symbol arguments are bound to and
     the heap are in range, the value and the heap after are in range;
   - [step_in_range_statement]: a step keeps a state in range;
   - [run_in_range_statement], [run_exit_in_range_statement]: when a unit
     that passes the check runs on its own, every state it reaches is in
     range, and so are the values it exits with, if it exits;
   - [well_formed_in_range_statement]: the run of a well-formed unit, run
     on its own, stays in range;
   - [blocks_in_range_statement], [integers_in_range_statement]: a block or
     an integer constant that a variable of a state in range holds is in range;
   - [numbers_in_range_renamed_statement]: renaming leaves the check as is;
   - three examples: a unit that passes the check and two that it refuses.

   The README.md of middle_end/flambda2/rocq/ explains the terms in range,
   run on its own and exit. The proofs are in FlambdaRangeProofs.v, which
   needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaWellFormedSpec FlambdaNominalSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* States in range                                                          *)
(* ======================================================================== *)

(* Every value of the environment is in range, including those that are
   shadowed. *)
Definition env_in_range (vars : env) : Prop :=
  ∀ (x : variable) (v : value), (x, v) ∈ vars -> value_in_range v = true.

(* What a continuation stands for is in range when the handlers, the values
   and the continuations that it keeps are in range. *)
Inductive cont_in_range : cont_value -> Prop :=
  | Outer_in_range (k : continuation) : cont_in_range (Outer k)
  | Extra_args_in_range (c : cont_value) (extra : list value) :
    cont_in_range c ->
    forallb value_in_range extra = true ->
    cont_in_range (Extra_args c extra)
  | Closure_in_range (h : continuation_handler) (vars : env)
      (conts : list (continuation * cont_value))
      (recursive : list (continuation * continuation_handler)) :
    handler_numbers_in_range h = true ->
    env_in_range vars ->
    (∀ (k : continuation) (c : cont_value),
      (k, c) ∈ conts -> cont_in_range c) ->
    (∀ (k : continuation) (h' : continuation_handler),
      (k, h') ∈ recursive -> handler_numbers_in_range h' = true) ->
    cont_in_range (Closure h vars conts recursive)
  | Over_application_in_range (remaining : list value)
      (remaining_arity return_arity : arity)
      (return_to exn_to : cont_value) :
    forallb value_in_range remaining = true ->
    cont_in_range return_to ->
    cont_in_range exn_to ->
    cont_in_range
      (Over_application remaining remaining_arity return_arity return_to
         exn_to)
  | Return_at_in_range (kinds : list flambda_kind) (return_to : cont_value) :
    cont_in_range return_to ->
    cont_in_range (Return_at kinds return_to).

Definition conts_in_range (conts : cont_env) : Prop :=
  ∀ (k : continuation) (c : cont_value), (k, c) ∈ conts -> cont_in_range c.

(* The code bound to code ids and what the symbols are bound to are in
   range. *)
Definition statics_in_range (statics : static_env) : Prop :=
  (∀ (id : code_id) (c : code),
    (id, c) ∈ static_code statics -> code_numbers_in_range c = true)
  ∧ (∀ (s : symbol) (allocated : statically_allocated_value),
      (s, allocated) ∈ static_values statics ->
      allocated_in_range allocated = true).

(* A cell is in range when its fields or its elements are in range and, for
   a block, so is its tag. *)
Definition cell_in_range (c : cell) : bool :=
  match c with
  | Cell_block _ tag fields =>
    tag_in_range tag && forallb value_in_range fields
  | Cell_array _ elements => forallb value_in_range elements
  end.

(* Every cell of the heap is in range, including those that a later write
   hides. *)
Definition heap_in_range (h : heap) : Prop :=
  ∀ (l : location) (c : cell), (l, c) ∈ h -> cell_in_range c = true.

Definition state_in_range (s : state) : Prop :=
  numbers_in_range (state_expr s) = true
  ∧ env_in_range (state_vars s)
  ∧ conts_in_range (state_conts s)
  ∧ statics_in_range (state_statics s)
  ∧ heap_in_range (state_heap s).

(* ======================================================================== *)
(* A primitive on a heap in range                                           *)
(* ======================================================================== *)

(* Like [eval_prim_in_range_statement] (FlambdaPrimitiveLawsSpec.v), with a
   heap: if the primitive, its arguments, what its symbol arguments are bound
   to and the heap are in range, any value and heap it returns are in range. *)
Definition exec_prim_in_range_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (p : prim) (vs : list value)
    (v : value),
    prim_in_range p = true ->
    (∀ (s : symbol) (allocated : statically_allocated_value),
      Value_symbol s ∈ vs ->
      lookup s (static_values statics) = Some allocated ->
      allocated_in_range allocated = true) ->
    (∀ arg : value, arg ∈ vs -> value_in_range arg = true) ->
    heap_in_range h ->
    exec_prim statics h p vs = Some (v, h') ->
    value_in_range v = true ∧ heap_in_range h'.

(* ======================================================================== *)
(* A run keeps a state in range                                             *)
(* ======================================================================== *)

Definition step_in_range_statement : Prop :=
  ∀ s s' : state, state_in_range s -> step s = Step s' -> state_in_range s'.

(* Every state of the run of a unit that passes the check, run on its own, is
   in range. *)
Definition run_in_range_statement : Prop :=
  ∀ (e : expr) (n : nat) (s : state),
    numbers_in_range e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    state_in_range s.

Definition run_exit_in_range_statement : Prop :=
  ∀ (e : expr) (n : nat) (k : continuation) (vs : list value) (hp : heap)
    (rd : read_record),
    numbers_in_range e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Exit k vs hp rd
      ->
    ∀ v : value, v ∈ vs -> value_in_range v = true.

(* Every state of the run of a well-formed unit, run on its own, is in
   range. *)
Definition well_formed_in_range_statement : Prop :=
  ∀ (u : unit_interface) (e : expr) (n : nat) (s : state),
    well_formed_unit u e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    state_in_range s.

(* ======================================================================== *)
(* What a state in range holds                                              *)
(* ======================================================================== *)

(* A block that a variable holds, made by a primitive or bound to a symbol,
   has a tag in range and fields in range. The machine does not test the tag
   where it makes a block; in a state in range it need not. *)
Definition blocks_in_range_statement : Prop :=
  ∀ (s : state) (x : variable) (v : value) (tag : Z) (fields : list value),
    state_in_range s ->
    lookup x (state_vars s) = Some v ->
    block_of (state_statics s) v = Some (tag, fields) ->
    tag_in_range tag = true
    ∧ ∀ field : value, field ∈ fields -> value_in_range field = true.

(* A constant of an integer kind that a variable holds is an integer of that
   kind. The arithmetic, the comparisons, tagging and untagging have no value
   on a constant out of the range of its kind ([int_of_value]). *)
Definition integers_in_range_statement : Prop :=
  ∀ (s : state) (x : variable) (kind : standard_int) (i : Z),
    state_in_range s ->
    lookup x (state_vars s) = Some (Value_const (const_of_int kind i)) ->
    int_of_value kind (Value_const (const_of_int kind i)) = Some i.

(* ======================================================================== *)
(* Renaming                                                                 *)
(* ======================================================================== *)

Definition numbers_in_range_renamed_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    numbers_in_range (rename_expr r e) = numbers_in_range e.

(* ======================================================================== *)
(* Examples                                                                 *)
(* ======================================================================== *)

Section Examples.

Local Open Scope positive_scope.

Definition done : continuation := 1.
Definition x : variable := 1.
Definition y : variable := 2.

Definition int8_add (a b : Z) : named :=
  Prim (Binary (Int_arith Standard_naked_int8 Add))
    [Const (Naked_int8 a); Const (Naked_int8 b)].

(* This unit passes the check: it adds 1 to the greatest int8 and makes a
   block with the greatest tag. It exits with the block and the int8 -128. *)
Definition in_range_unit : expr :=
  Let x (Naked_number Kind_naked_int8) (int8_add 127 1)
    (Let y Value
       (Prim (Variadic (Make_block (Block_kind_values 250)))
          [Const (Tagged_immediate 1)])
       (Apply_cont (Apply_cont_expr done [Var y; Var x] None))).

Definition in_range_runs_statement : Prop :=
  numbers_in_range in_range_unit = true
  ∧ behaves (State in_range_unit [] [] empty_static_env empty_heap no_reads)
      (Exits done
         [Value_block 250 [Value_const (Tagged_immediate 1)];
          Value_const (Naked_int8 (-128))] empty_heap).

(* This unit makes a block of tag 300, which no block of the compiler has.
   The check refuses it, and the machine runs it to an exit with the block. *)
Definition tag_out_of_range_unit : expr :=
  Let x Value (Prim (Variadic (Make_block (Block_kind_values 300))) [])
    (Apply_cont (Apply_cont_expr done [Var x] None)).

Definition tag_out_of_range_statement : Prop :=
  numbers_in_range tag_out_of_range_unit = false
  ∧ behaves
    (State tag_out_of_range_unit [] [] empty_static_env empty_heap no_reads)
      (Exits done [Value_block 300 []] empty_heap).

(* This unit adds 0 to an int8 of 200. The check refuses it, and its run
   goes wrong, as the addition has no value on that constant. *)
Definition constant_out_of_range_unit : expr :=
  Let x (Naked_number Kind_naked_int8) (int8_add 200 0)
    (Apply_cont (Apply_cont_expr done [Var x] None)).

Definition constant_out_of_range_statement : Prop :=
  numbers_in_range constant_out_of_range_unit = false
  ∧ behaves
    (State constant_out_of_range_unit [] [] empty_static_env empty_heap
       no_reads)
      Goes_wrong.

End Examples.
