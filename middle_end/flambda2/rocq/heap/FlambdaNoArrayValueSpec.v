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

(* Terms that make no array value, and states that hold none.

   An array value is a [Value_immutable_array] (FlambdaValueSpec.v), an
   immutable array of values made as the term runs. Only the primitive
   [Make_immutable_array] (FlambdaPrimitiveSpec.v) makes one. A static
   immutable array, which a symbol is bound to, is not an array value.

   The file defines [no_array_value] of a value, and the same of what a
   symbol is bound to, of a cell, of an environment and of a heap;
   [makes_array] of a term; and [state_free_of_arrays] of a state. It
   states:
   - that the primitives other than [Make_immutable_array] make no array
     value from arguments, a static environment and a heap that hold none,
     that a step and a run keep a state free of arrays, and that renaming
     changes neither [makes_array] nor [state_free_of_arrays];
   - what [array_of] answers of a value that is not an array value;
   - how [value_lifted] (FlambdaLiftSpec.v) relates array values, and that,
     of a unit that makes no array, the first conclusion of
     [lift_simulates_statement] holds with the rules of [value_lifted]
     other than its two rules for arrays ([value_lifted_no_array]).

   The README.md of this folder has a longer account. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaPrimitive FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaEquivarianceSpec FlambdaNormaliseSpec FlambdaHeapSpec
  FlambdaLiftSpec
  FlambdaWellFormedSpec FlambdaMyClosureSpec FlambdaClosuresSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* What holds no array value                                                *)
(* ======================================================================== *)

Definition is_array_value (v : value) : bool :=
  match v with
  | Value_immutable_array _ => true
  | _ => false
  end.

(* The value holds no array value, at any depth. *)
Fixpoint no_array_value (v : value) : bool :=
  match v with
  | Value_immutable_array _ => false
  | Value_const _ | Value_symbol _ | Value_boxed_number _
  | Value_location _ => true
  | Value_closure _ slots | Value_closure_of_set _ _ slots =>
    forallb (fun slot => no_array_value (snd slot)) slots
  | Value_block _ fields => forallb no_array_value fields
  | Value_partial_application callee args _ =>
    no_array_value callee && forallb no_array_value args
  end.

(* What a symbol is bound to holds no array value: none of its values
   ([values_of_static], FlambdaHeapLawsSpec.v) holds one. *)
Definition static_no_array_value (a : statically_allocated_value) : bool :=
  forallb no_array_value (values_of_static a).

(* A cell of the heap holds no array value. *)
Definition cell_no_array_value (c : cell) : bool :=
  forallb no_array_value (values_of_cell c).

(* An environment, a static environment and a heap hold no array value,
   including in the bindings that are shadowed. *)
Definition env_no_array_value (vars : env) : Prop :=
  ∀ (x : variable) (v : value), (x, v) ∈ vars -> no_array_value v = true.

Definition statics_no_array_value (statics : static_env) : Prop :=
  ∀ (s : symbol) (a : statically_allocated_value),
    (s, a) ∈ static_values statics -> static_no_array_value a = true.

Definition heap_no_array_value (h : heap) : Prop :=
  ∀ (l : location) (c : cell), (l, c) ∈ h -> cell_no_array_value c = true.

(* ======================================================================== *)
(* What makes no array                                                      *)
(* ======================================================================== *)

Definition prim_makes_array (p : prim) : bool :=
  match p with
  | Variadic (Make_immutable_array _) => true
  | _ => false
  end.

Definition named_makes_array (d : named) : bool :=
  match d with
  | Prim p _ => prim_makes_array p
  | _ => false
  end.

(* [makes_array] says whether [Make_immutable_array] is somewhere in the
   expression, including its handlers and the code that a [Let_static]
   binds. *)
Fixpoint makes_array (e : expr) : bool :=
  match e with
  | Let _ _ d body => named_makes_array d || makes_array body
  | Let_set_of_closures _ _ _ body => makes_array body
  | Let_static bindings body =>
    existsb binding_makes_array bindings || makes_array body
  | Let_cont_non_recursive _ h body =>
    handler_makes_array h || makes_array body
  | Let_cont_recursive handlers body =>
    existsb (fun '(_, h) => handler_makes_array h) handlers
    || makes_array body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => false
  end
with handler_makes_array (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => makes_array handler
  end
with binding_makes_array (binding : static_binding) : bool :=
  match binding with
  | Bind_code _ c => code_makes_array c
  | Bind_deleted_code _ | Bind_symbol _ _ => false
  end
with code_makes_array (c : code) : bool :=
  match c with
  | Code _ _ _ _ _ body => makes_array body
  end.

(* ======================================================================== *)
(* A state free of arrays                                                   *)
(* ======================================================================== *)

(* What a continuation stands for is free of arrays: the values that it
   keeps hold no array value, the handlers that it keeps make no array,
   and the continuations that it keeps are free of arrays. *)
Inductive cont_free_of_arrays : cont_value -> Prop :=
  | Outer_free_of_arrays (k : continuation) :
    cont_free_of_arrays (Outer k)
  | Extra_args_free_of_arrays (c : cont_value) (extra : list value) :
    cont_free_of_arrays c ->
    forallb no_array_value extra = true ->
    cont_free_of_arrays (Extra_args c extra)
  | Closure_free_of_arrays (h : continuation_handler) (vars : env)
      (conts : list (continuation * cont_value))
      (recursive : list (continuation * continuation_handler)) :
    handler_makes_array h = false ->
    env_no_array_value vars ->
    (∀ (k : continuation) (c : cont_value),
      (k, c) ∈ conts -> cont_free_of_arrays c) ->
    (∀ (k : continuation) (h' : continuation_handler),
      (k, h') ∈ recursive -> handler_makes_array h' = false) ->
    cont_free_of_arrays (Closure h vars conts recursive)
  | Over_application_free_of_arrays (remaining : list value)
      (remaining_arity return_arity : arity)
      (return_to exn_to : cont_value) :
    forallb no_array_value remaining = true ->
    cont_free_of_arrays return_to ->
    cont_free_of_arrays exn_to ->
    cont_free_of_arrays
      (Over_application remaining remaining_arity return_arity return_to
         exn_to)
  | Return_at_free_of_arrays (kinds : list flambda_kind)
      (return_to : cont_value) :
    cont_free_of_arrays return_to ->
    cont_free_of_arrays (Return_at kinds return_to).

Definition conts_free_of_arrays (conts : cont_env) : Prop :=
  ∀ (k : continuation) (c : cont_value),
    (k, c) ∈ conts -> cont_free_of_arrays c.

(* No code that the static environment binds makes an array. *)
Definition code_makes_no_array (statics : static_env) : Prop :=
  ∀ (id : code_id) (c : code),
    (id, c) ∈ static_code statics -> code_makes_array c = false.

Definition state_free_of_arrays (s : state) : Prop :=
  makes_array (state_expr s) = false
  ∧ env_no_array_value (state_vars s)
  ∧ conts_free_of_arrays (state_conts s)
  ∧ code_makes_no_array (state_statics s)
  ∧ statics_no_array_value (state_statics s)
  ∧ heap_no_array_value (state_heap s).

(* ======================================================================== *)
(* Invariance                                                               *)
(* ======================================================================== *)

(* A primitive other than [Make_immutable_array] makes no array value
   from arguments and a static environment that hold none. *)
Definition eval_prim_no_array_value_statement : Prop :=
  ∀ (statics : static_env) (p : prim) (vs : list value) (v : value),
    prim_makes_array p = false ->
    statics_no_array_value statics ->
    (∀ arg : value, arg ∈ vs -> no_array_value arg = true) ->
    eval_prim statics p vs = Some v ->
    no_array_value v = true.

(* The same with a heap that holds no array value: neither the value nor
   the heap after holds one. *)
Definition exec_prim_no_array_value_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (p : prim) (vs : list value)
    (v : value),
    prim_makes_array p = false ->
    statics_no_array_value statics ->
    heap_no_array_value h ->
    (∀ arg : value, arg ∈ vs -> no_array_value arg = true) ->
    exec_prim statics h p vs = Some (v, h') ->
    no_array_value v = true ∧ heap_no_array_value h'.

(* If the step of a state free of arrays is defined, it comes to a state
   free of arrays, or to an exit whose values and heap hold no array
   value. *)
Definition step_free_of_arrays_statement : Prop :=
  ∀ s : state,
    state_free_of_arrays s ->
    match step s with
    | Step s' => state_free_of_arrays s'
    | Exit _ vs hp rd =>
      (∀ v : value, v ∈ vs -> no_array_value v = true)
      ∧ heap_no_array_value hp
    | Undefined => True
    end.

(* The same of a run: if it does not reach [Undefined], it comes to a
   state free of arrays or to such an exit. A unit that makes no array,
   run on its own, starts in a state free of arrays. *)
Definition run_free_of_arrays_statement : Prop :=
  ∀ (n : nat) (s : state),
    state_free_of_arrays s ->
    match run n s with
    | Step s' => state_free_of_arrays s'
    | Exit _ vs hp rd =>
      (∀ v : value, v ∈ vs -> no_array_value v = true)
      ∧ heap_no_array_value hp
    | Undefined => True
    end.

(* Renaming the variables and the continuations changes neither
   whether a term makes an array nor whether a state is free of arrays. *)
Definition makes_array_renamed_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    makes_array (rename_expr r e) = makes_array e.

Definition state_free_of_arrays_renamed_statement : Prop :=
  ∀ (r : renaming) (s : state),
    state_free_of_arrays (rename_state r s) <-> state_free_of_arrays s.

(* ======================================================================== *)
(* The observation                                                          *)
(* ======================================================================== *)

(* Of a value that is not an array value, [array_of] has an answer
   exactly when the value is a symbol bound to a static immutable array,
   and the answer is the elements of that array. *)
Definition array_of_no_array_value_statement : Prop :=
  ∀ (statics : static_env) (v : value) (elements : list value),
    is_array_value v = false ->
    (array_of statics v = Some elements
     <-> ∃ s : symbol,
           v = Value_symbol s
           ∧ lookup s (static_values statics)
             = Some (Static_immutable_array elements)).

(* ======================================================================== *)
(* The relation of the lifting                                              *)
(* ======================================================================== *)

(* An array value is lifted only to an array value of its elements
   lifted, or to a symbol bound to a static immutable array of its
   elements lifted. *)
Definition value_lifted_array_statement : Prop :=
  ∀ (statics' : static_env) (elements : list value) (v' : value),
    value_lifted statics' (Value_immutable_array elements) v' ->
    ∃ elements' : list value,
      Forall2 (value_lifted statics') elements elements'
      ∧ (v' = Value_immutable_array elements'
         ∨ ∃ s : symbol,
             v' = Value_symbol s
             ∧ lookup s (static_values statics')
               = Some (Static_immutable_array elements')).

(* Only an array value is lifted to an array value, element by
   element. *)
Definition value_lifted_to_array_statement : Prop :=
  ∀ (statics' : static_env) (v : value) (elements' : list value),
    value_lifted statics' v (Value_immutable_array elements') ->
    ∃ elements : list value,
      v = Value_immutable_array elements
      ∧ Forall2 (value_lifted statics') elements elements'.

(* A value that holds no array value is lifted only to values that hold
   none. *)
Definition value_lifted_no_array_value_statement : Prop :=
  ∀ (statics' : static_env) (v v' : value),
    value_lifted statics' v v' ->
    no_array_value v = true ->
    no_array_value v' = true.

(* What a symbol is bound to is a static immutable array. *)
Definition is_static_array (a : statically_allocated_value) : bool :=
  match a with
  | Static_immutable_array _ => true
  | _ => false
  end.

(* A static environment without its bindings of symbols to static
   immutable arrays. *)
Definition without_static_arrays (statics : static_env) : static_env :=
  Static_env (static_code statics)
    (filter (fun binding => negb (is_static_array (snd binding)))
       (static_values statics)).

(* Under that environment no array value is lifted to a symbol: the
   rule [Lifted_to_array] relates nothing there. *)
Definition no_array_lifted_to_symbol_statement : Prop :=
  ∀ (statics' : static_env) (elements : list value) (s : symbol),
    ~ value_lifted (without_static_arrays statics')
        (Value_immutable_array elements) (Value_symbol s).

(* Two related values, the first of which holds no array value, are
   related under that environment too: the derivation needs no binding
   of a symbol to a static immutable array. *)
Definition value_lifted_reads_no_static_array_statement : Prop :=
  ∀ (statics' : static_env) (v v' : value),
    value_lifted statics' v v' ->
    no_array_value v = true ->
    value_lifted (without_static_arrays statics') v v'.

(* Of a unit that makes no array, under the premises of
   [lift_simulates_statement] (FlambdaLiftSpec.v): the values and the heap
   of an exit of the unit hold no array value, and the first conclusion of
   [lift_simulates_statement] holds with [value_lifted] taken under the
   static environment of the last state without its static arrays. *)
Definition lift_simulates_free_of_arrays_statement : Prop :=
  ∀ (u : unit_interface) (lets : list (path * lift_to))
    (known : list (code_id * symbol)) (e : expr),
    let lifted := bind_my_closures known (lift_expr lets root e) in
    well_formed_unit u lifted = true ->
    only_closures_of known lifted = true ->
    makes_array e = false ->
    ∀ (k : continuation) (vs : list value) (hp : heap),
      behaves (State e [] [] empty_static_env empty_heap no_reads)
        (Exits k vs hp) ->
      (∀ v : value, v ∈ vs -> no_array_value v = true)
      ∧ heap_no_array_value hp
      ∧ ∃ (n : nat) (last : state) (vs' : list value) (hp' : heap)
          (rd : read_record),
          run n (State lifted [] [] empty_static_env empty_heap no_reads)
            = Step last
          ∧ step last = Exit k vs' hp' rd
          ∧ Forall2
              (value_lifted (without_static_arrays (state_statics last)))
              vs vs'
          ∧ heap_alike
              (value_lifted (without_static_arrays (state_statics last)))
              hp hp'.

(* [value_lifted_no_array] has the rules of [value_lifted] other than
   [Lifted_array] and [Lifted_to_array], each as it is there, under the
   same static environment. *)
(* The warning silenced is about induction schemes through the lists. *)
#[local] Set Warnings "-register-all".
Inductive value_lifted_no_array (statics' : static_env)
    : value -> value -> Prop :=
  | No_array_const (c : const) :
    value_lifted_no_array statics' (Value_const c) (Value_const c)
  | No_array_symbol (s : symbol) :
    value_lifted_no_array statics' (Value_symbol s) (Value_symbol s)
  | No_array_boxed_number (c : const) :
    value_lifted_no_array statics' (Value_boxed_number c)
      (Value_boxed_number c)
  | No_array_block (tag : Z) (fields fields' : list value) :
    Forall2 (value_lifted_no_array statics') fields fields' ->
    value_lifted_no_array statics' (Value_block tag fields)
      (Value_block tag fields')
  | No_array_closure (code : code_id)
      (value_slots value_slots' : list (value_slot * value)) :
    Forall2 (slot_lifted (value_lifted_no_array statics')) value_slots
      value_slots' ->
    value_lifted_no_array statics' (Value_closure code value_slots)
      (Value_closure code value_slots')
  | No_array_closure_of_set (slot : function_slot)
      (function_decls : list (function_slot * code_id))
      (value_slots value_slots' : list (value_slot * value)) :
    Forall2 (slot_lifted (value_lifted_no_array statics')) value_slots
      value_slots' ->
    value_lifted_no_array statics'
      (Value_closure_of_set slot function_decls value_slots)
      (Value_closure_of_set slot function_decls value_slots')
  | No_array_partial_application (callee callee' : value)
      (args args' : list value) (args_arity : arity) :
    value_lifted_no_array statics' callee callee' ->
    Forall2 (value_lifted_no_array statics') args args' ->
    value_lifted_no_array statics'
      (Value_partial_application callee args args_arity)
      (Value_partial_application callee' args' args_arity)
  | No_array_to_boxed_number (c : const) (s : symbol) :
    lookup s (static_values statics')
    = Some (Static_boxed_number (Value_const c)) ->
    value_lifted_no_array statics' (Value_boxed_number c) (Value_symbol s)
  | No_array_to_block (tag : Z) (fields fields' : list value) (s : symbol) :
    lookup s (static_values statics') = Some (Static_block tag fields') ->
    Forall2 (value_lifted_no_array statics') fields fields' ->
    value_lifted_no_array statics' (Value_block tag fields) (Value_symbol s)
  | No_array_to_closure (slot : function_slot)
      (function_decls : list (function_slot * code_id))
      (value_slots value_slots' : list (value_slot * value)) (s : symbol)
      (closure_symbols : list (function_slot * symbol)) :
    lookup slot closure_symbols = Some s ->
    map fst closure_symbols = map fst function_decls ->
    static_set_bound statics' closure_symbols function_decls value_slots' ->
    Forall2 (slot_lifted (value_lifted_no_array statics')) value_slots
      value_slots' ->
    value_lifted_no_array statics'
      (Value_closure_of_set slot function_decls value_slots)
      (Value_symbol s)
  | No_array_to_unnamed_closure (code : code_id)
      (value_slots value_slots' : list (value_slot * value)) (s : symbol) :
    lookup s (static_values statics')
    = Some (Static_closure code value_slots') ->
    Forall2 (slot_lifted (value_lifted_no_array statics')) value_slots
      value_slots' ->
    value_lifted_no_array statics' (Value_closure code value_slots)
      (Value_symbol s)
  | No_array_location (l : location) :
    value_lifted_no_array statics' (Value_location l) (Value_location l).

(* These rules relate exactly the pairs that [value_lifted] relates
   whose first value holds no array value, under the same static
   environment, whatever it is. *)
Definition value_lifted_no_array_exact_statement : Prop :=
  ∀ (statics' : static_env) (v v' : value),
    value_lifted_no_array statics' v v'
    <-> value_lifted statics' v v' ∧ no_array_value v = true.

(* Of a unit that makes no array, the first conclusion of
   [lift_simulates_statement] holds with [value_lifted_no_array] in the
   place of [value_lifted]. *)
Definition lift_simulates_no_array_statement : Prop :=
  ∀ (u : unit_interface) (lets : list (path * lift_to))
    (known : list (code_id * symbol)) (e : expr),
    let lifted := bind_my_closures known (lift_expr lets root e) in
    well_formed_unit u lifted = true ->
    only_closures_of known lifted = true ->
    makes_array e = false ->
    ∀ (k : continuation) (vs : list value) (hp : heap),
      behaves (State e [] [] empty_static_env empty_heap no_reads)
        (Exits k vs hp) ->
      ∃ (n : nat) (last : state) (vs' : list value) (hp' : heap)
        (rd : read_record),
        run n (State lifted [] [] empty_static_env empty_heap no_reads)
          = Step last
        ∧ step last = Exit k vs' hp' rd
        ∧ Forall2 (value_lifted_no_array (state_statics last)) vs vs'
        ∧ heap_alike (value_lifted_no_array (state_statics last)) hp hp'.
