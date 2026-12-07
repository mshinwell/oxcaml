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

(* Laws of the machine: statements about [step] and what it is made of.
   That is FlambdaSemanticsSpec.v and the files that it exports. The
   proofs are in FlambdaSemanticsLawsProofs.v. The README.md of
   middle_end/flambda2/rocq/ explains the terms behaviour, refinement,
   equivalent, way out and read record. The file has five parts:
   - closures: what [closure_of], [closure_in_set] and the projections of
     slots give of a closure made by a [Let] or statically;
   - a [Let] and the heap: how [exec_named] and [step] depend on the
     static environment and change the heap, and under which premises a
     primitive keeps a property of values;
   - the read record: no step looks at it or adds to it; what the memory
     may become ([memory_evolves]); a stable primitive ([stable_prim])
     that has run runs again with the same value;
   - where a state holds values ([state_values_all]), and under which
     premises a property holds of the values of the next state or of the
     arguments of an exit;
   - behaviours: a state has at most one, what [refines] comes to, and a
     step does not change the behaviour. *)

(* The header above is retained from FlambdaSemanticsSpec.v, from which
   every definition of this file was moved with its comments unchanged:
   it is the header of middle_end/flambda2/simplify/simplify_common.ml.
   The attribution account that FlambdaSemanticsSpec.v keeps counts these
   definitions in "the rest of the file", which is not a transcription;
   the three definitions that it names are in FlambdaSemanticsCallSpec.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2 Require Import FlambdaSemanticsSpec FlambdaHeapSpec
  FlambdaPrimitiveLawsSpec FlambdaHeapLawsSpec.
Import ListNotations.
#[local] Set Warnings "-register-all".

(* [closure_of] and [closure_in_set] see the same closures: the code of a
   closure is the code of the function slot it is at. *)
Definition closure_in_set_of_statement : Prop :=
  ∀ (statics : static_env) (v : value) (code : code_id)
    (value_slots : list (value_slot * value)),
    closure_of statics v = Some (code, value_slots)
    <-> ∃ (slot : function_slot)
          (function_decls : list (function_slot * code_id)),
          closure_in_set statics v = Some (slot, function_decls, value_slots)
          ∧ lookup slot function_decls = Some code.

(* A closure is at one of the function slots of its set. *)
Definition closure_in_set_slot_statement : Prop :=
  ∀ (statics : static_env) (v : value) (slot : function_slot)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * value)),
    closure_in_set statics v = Some (slot, function_decls, value_slots) ->
    is_bound slot function_decls = true.

(* A value slot is projected only from a closure at [project_from], and is
   then the value of the slot. *)
Definition project_value_slot_defined_statement : Prop :=
  ∀ (statics : static_env) (project_from : function_slot)
    (slot : value_slot) (v w : value),
    project_value_slot statics project_from slot v = Some w
    <-> ∃ (function_decls : list (function_slot * code_id))
          (value_slots : list (value_slot * value)),
          closure_in_set statics v
          = Some (project_from, function_decls, value_slots)
          ∧ lookup slot value_slots = Some w.

(* A function slot is projected only from a closure at [move_from] of a
   set that has [move_to]. These conditions are necessary: from a symbol
   bound to a [Static_closure_of_set], the set must also name a symbol for
   [move_to]. *)
Definition project_function_slot_defined_statement : Prop :=
  ∀ (statics : static_env) (move_from move_to : function_slot)
    (v w : value),
    project_function_slot statics move_from move_to v = Some w ->
    ∃ (function_decls : list (function_slot * code_id))
      (value_slots : list (value_slot * value)) (code code' : code_id),
      closure_in_set statics v = Some (move_from, function_decls, value_slots)
      ∧ lookup move_from function_decls = Some code
      ∧ lookup move_to function_decls = Some code'.

(* If both slots are in the set, projecting from a closure made by a [Let]
   at [move_from] gives the closure of the same set at [move_to]. *)
Definition project_function_slot_of_set_statement : Prop :=
  ∀ (statics : static_env) (move_from move_to : function_slot)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * value)) (code code' : code_id),
    lookup move_from function_decls = Some code ->
    lookup move_to function_decls = Some code' ->
    project_function_slot statics move_from move_to
      (Value_closure_of_set move_from function_decls value_slots)
    = Some (Value_closure_of_set move_to function_decls value_slots).

(* A closure made by a [Let] at a function slot of a set is a closure at
   that slot of that set, with the values of its value slots. So no
   closure is made at a slot that its set does not have. *)
Definition closure_of_set_made_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (slot : function_slot)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (v : value),
    eval_named statics vars (Closure_of_set slot function_decls value_slots)
    = Some v ->
    ∃ slot_values : list (value_slot * value),
      eval_value_slots vars value_slots = Some slot_values
      ∧ closure_in_set statics v = Some (slot, function_decls, slot_values).

(* The same holds of a set of closures made statically: a symbol bound to
   it is a closure at that slot of that set. *)
Definition static_closure_of_set_made_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (slot : function_slot)
    (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (s : symbol)
    (allocated : statically_allocated_value),
    eval_static_const vars
      (Static_const_closure_of_set slot closure_symbols function_decls
         value_slots)
    = Some allocated ->
    lookup s (static_values statics) = Some allocated ->
    ∃ slot_values : list (value_slot * value),
      eval_value_slots vars value_slots = Some slot_values
      ∧ closure_in_set statics (Value_symbol s)
        = Some (slot, function_decls, slot_values).

(* ======================================================================== *)
(* A [Let] and the heap                                                     *)
(* ======================================================================== *)

(* These statements say what [exec_named] does without saying what the
   primitives of the heap do. [exec_named] runs a primitive by
   FlambdaHeapSpec.exec_prim. *)

(* A named expression that is not a primitive does not look at the heap:
   it has the value that [eval_named] gives it, and the heap and the read
   record are as they came. *)
Definition exec_named_not_prim_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (d : named),
    (∀ (p : prim) (args : list simple), d <> Prim p args) ->
    exec_named statics hp rd vars d
    = let* v := eval_named statics vars d in
      Some (v, hp, rd).

(* A primitive is run on the values of its arguments: two lists of
   arguments that have the same values, each under its environment, give
   the same result. *)
Definition exec_named_args_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars vars' : env)
    (p : prim)
    (args args' : list simple),
    eval_simples vars' args' = eval_simples vars args ->
    exec_named statics hp rd vars' (Prim p args')
    = exec_named statics hp rd vars (Prim p args).

(* A primitive has no value when one of its arguments has none. *)
Definition exec_named_no_args_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (p : prim)
    (args : list simple),
    eval_simples vars args = None ->
    exec_named statics hp rd vars (Prim p args) = None.

(* A primitive depends on the static environment only through what the
   symbols among the values of its arguments are bound to. This is
   FlambdaHeapLawsSpec.exec_prim_static_values_statement for [exec_named]. *)
Definition exec_named_static_values_statement : Prop :=
  ∀ (statics statics' : static_env) (hp : heap) (rd : read_record) (vars : env)
    (p : prim)
    (args : list simple),
    (∀ (vs : list value) (s : symbol),
      eval_simples vars args = Some vs ->
      Value_symbol s ∈ vs ->
      lookup s (static_values statics) = lookup s (static_values statics')) ->
    exec_named statics hp rd vars (Prim p args)
    = exec_named statics' hp rd vars (Prim p args).

(* A primitive that has a value keeps it, with the same heap and record,
   when the static environment grows: when each symbol among the values of
   its arguments that is bound stays bound to the same thing. This is
   FlambdaHeapLawsSpec.exec_prim_statics_extend_statement for
   [exec_named]. *)
Definition exec_named_statics_extend_statement : Prop :=
  ∀ (statics statics' : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (p : prim)
    (args : list simple) (v : value),
    (∀ (vs : list value) (s : symbol)
       (allocated : statically_allocated_value),
      eval_simples vars args = Some vs ->
      Value_symbol s ∈ vs ->
      lookup s (static_values statics) = Some allocated ->
      lookup s (static_values statics') = Some allocated) ->
    exec_named statics hp rd vars (Prim p args) = Some (v, hp', rd') ->
    exec_named statics' hp rd vars (Prim p args) = Some (v, hp', rd').

(* Only a primitive of the heap, a [Prim (Heap q) args], changes the
   heap. *)
Definition exec_named_heap_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record) (vars : env)
    (d : named)
    (v : value),
    (∀ (q : heap_primitive) (args : list simple), d <> Prim (Heap q) args) ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    hp' = hp.

(* A primitive that does not read the heap ([prim_reads_heap],
   FlambdaHeapLawsSpec.v) and that has a value has it by [eval_named], and
   leaves the heap and the read record as they came. *)
Definition exec_named_eval_named_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record) (vars : env)
    (p : prim)
    (args : list simple) (v : value),
    prim_reads_heap p = false ->
    exec_named statics hp rd vars (Prim p args) = Some (v, hp', rd') ->
    eval_named statics vars (Prim p args) = Some v ∧ hp' = hp ∧ rd' = rd.

(* Such a primitive has the value that [eval_named] gives it, and leaves
   the heap and the record as they came, when the locations among the
   values of its arguments are bound in the heap. *)
Definition eval_named_exec_named_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (p : prim)
    (args : list simple) (vs : list value) (v : value),
    prim_reads_heap p = false ->
    eval_simples vars args = Some vs ->
    (∀ l : location, Value_location l ∈ vs -> is_bound l hp = true) ->
    eval_named statics vars (Prim p args) = Some v ->
    exec_named statics hp rd vars (Prim p args) = Some (v, hp, rd).

(* A primitive that is not of the heap, with no location among the values
   of its arguments, gives what [eval_named] gives and leaves the heap and
   the record as they came. A read of a block that is a value, or that a
   symbol is bound to, is such a primitive. *)
Definition exec_named_no_location_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (p : prim)
    (args : list simple) (vs : list value),
    (∀ q : heap_primitive, p <> Heap q) ->
    eval_simples vars args = Some vs ->
    (∀ l : location, Value_location l ∉ vs) ->
    exec_named statics hp rd vars (Prim p args)
    = let* v := eval_named statics vars (Prim p args) in
      Some (v, hp, rd).

(* The heap after a named expression is one that the heap before evolves
   to ([heap_evolves], FlambdaHeapLawsSpec.v): what is bound stays bound,
   and what is not mutable stays as it is. *)
Definition exec_named_evolves_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record) (vars : env)
    (d : named)
    (v : value),
    exec_named statics hp rd vars d = Some (v, hp', rd') -> heap_evolves hp hp'.

(* The heap of a state evolves in the same way at each step. *)
Definition step_evolves_statement : Prop :=
  ∀ s s' : state,
    step s = Step s' -> heap_evolves (state_heap s) (state_heap s').

(* After a step the heap is the heap before, or the state is at a [Let]
   and the heap and the read record after are those that [exec_named]
   leaves of its defining expression. *)
Definition step_heap_statement : Prop :=
  ∀ s s' : state,
    step s = Step s' ->
    state_heap s' = state_heap s
    ∨ ∃ (x : variable) (kind : flambda_kind) (d : named) (body : expr)
        (v : value),
        state_expr s = Let x kind d body
        ∧ exec_named (state_statics s) (state_heap s) (state_reads s)
          (state_vars s) d
          = Some (v, state_heap s', state_reads s').

(* An exit carries the heap of the state that exits: the steps that can
   exit are a call and the application of a continuation, and neither
   changes the heap. *)
Definition step_exit_heap_statement : Prop :=
  ∀ (s : state) (k : continuation) (vs : list value) (hp : heap)
    (rd : read_record),
    step s = Exit k vs hp rd -> hp = state_heap s.

(* A stable named expression ([named_stable], FlambdaHeapLawsSpec.v) that
   has a value has the same value, and changes nothing, in every heap that
   the heap evolves to and under every read record. *)
Definition exec_named_stable_statement : Prop :=
  ∀ (statics : static_env) (hp hp' later : heap) (rd rd' rd_later : read_record)
    (vars : env) (d : named)
    (v : value),
    named_stable d = true ->
    heap_evolves hp later ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    exec_named statics later rd_later vars d = Some (v, later, rd_later).

(* A property [P] that holds of the arguments of a primitive and of the
   values of the heap holds of its value and of the values of the heap
   after, under the premises on numbers, blocks, arrays, locations and
   symbols (FlambdaHeapLawsSpec.exec_prim_preserves_statement). *)
Definition exec_named_preserves_statement : Prop :=
  ∀ (P : value -> Prop) (statics : static_env) (hp hp' : heap)
    (rd rd' : read_record) (vars : env)
    (p : prim) (args : list simple) (v : value),
    holds_of_numbers P ->
    holds_of_blocks P ->
    holds_of_arrays P ->
    holds_in_static_blocks statics P ->
    holds_in_static_arrays statics P ->
    (∀ l : location, P (Value_location l)) ->
    (∀ vs : list value,
      eval_simples vars args = Some vs -> ∀ arg : value, arg ∈ vs -> P arg) ->
    heap_values_all P hp ->
    exec_named statics hp rd vars (Prim p args) = Some (v, hp', rd') ->
    P v ∧ heap_values_all P hp'.

(* ======================================================================== *)
(* The read record does nothing yet                                         *)
(* ======================================================================== *)

(* The machine carries the read record and does not use it: nothing looks
   at it and nothing adds to it. The read record is for decisions D49 and
   D52. *)

(* The state [s] with the read record [rd]. *)
Definition with_reads (rd : read_record) (s : state) : state :=
  State (state_expr s) (state_vars s) (state_conts s) (state_statics s)
    (state_heap s) rd.

(* The result of a step with the read record [rd]: that of its state, or
   that of its exit. *)
Definition result_with_reads (rd : read_record) (result : step_result)
    : step_result :=
  match result with
  | Step s => Step (with_reads rd s)
  | Exit k vs hp _ => Exit k vs hp rd
  | Undefined => Undefined
  end.

(* Nothing looks at the record: with another record, [exec_named] gives
   the same value and heap, or fails as well, and gives back that record. *)
Definition exec_named_ignores_reads_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd1 rd2 : read_record) (vars : env)
    (d : named),
    exec_named statics hp rd2 vars d
    = match exec_named statics hp rd1 vars d with
      | Some (v, hp', _) => Some (v, hp', rd2)
      | None => None
      end.

(* A step of a state with another record comes to what the step of the
   state comes to, with that record. *)
Definition step_ignores_reads_statement : Prop :=
  ∀ (rd : read_record) (s : state),
    step (with_reads rd s) = result_with_reads rd (step s).

(* Nothing adds to the record: [exec_named] gives back the record that it
   was given. *)
Definition exec_named_keeps_reads_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (d : named) (v : value),
    exec_named statics hp rd vars d = Some (v, hp', rd') -> rd' = rd.

(* A step leaves the record of the state as it is. *)
Definition step_keeps_reads_statement : Prop :=
  ∀ s : state, result_with_reads (state_reads s) (step s) = step s.

(* What the heap and the record of a state may become: the heap evolves
   ([heap_evolves], FlambdaHeapLawsSpec.v) and the record stays. *)
Definition memory_evolves (hp : heap) (rd : read_record) (hp' : heap)
    (rd' : read_record) : Prop :=
  heap_evolves hp hp' ∧ rd' = rd.

Definition memory_evolves_refl_statement : Prop :=
  ∀ (hp : heap) (rd : read_record), memory_evolves hp rd hp rd.

Definition memory_evolves_trans_statement : Prop :=
  ∀ (hp1 hp2 hp3 : heap) (rd1 rd2 rd3 : read_record),
    memory_evolves hp1 rd1 hp2 rd2 ->
    memory_evolves hp2 rd2 hp3 rd3 ->
    memory_evolves hp1 rd1 hp3 rd3.

(* The heap and the record after [exec_named] are related to those before
   by [memory_evolves]. *)
Definition exec_named_memory_evolves_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (d : named) (v : value),
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    memory_evolves hp rd hp' rd'.

(* The heap and the record after a step are related to those before by
   [memory_evolves]. *)
Definition step_memory_evolves_statement : Prop :=
  ∀ s s' : state,
    step s = Step s' ->
    memory_evolves (state_heap s) (state_reads s) (state_heap s')
      (state_reads s').

(* A stable primitive ([stable_prim], FlambdaHeapLawsSpec.v) that has run
   runs again on the heap and the record that it left, with the same
   value, and changes neither. *)
Definition stable_prim_again_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (p : prim) (args : list simple) (v : value),
    stable_prim p = true ->
    exec_named statics hp rd vars (Prim p args) = Some (v, hp', rd') ->
    exec_named statics hp' rd' vars (Prim p args) = Some (v, hp', rd').

(* A stable primitive that runs and changes nothing does the same, with
   the same value, on every heap and record that those may become. *)
Definition stable_prim_stays_statement : Prop :=
  ∀ (statics : static_env) (hp hp2 : heap) (rd rd2 : read_record)
    (vars : env) (p : prim) (args : list simple) (v : value),
    stable_prim p = true ->
    exec_named statics hp rd vars (Prim p args) = Some (v, hp, rd) ->
    memory_evolves hp rd hp2 rd2 ->
    exec_named statics hp2 rd2 vars (Prim p args) = Some (v, hp2, rd2).

(* ======================================================================== *)
(* Where a state holds values                                               *)
(* ======================================================================== *)

(* The definitions below say where a state holds values, for invariants
   about values such as that the symbols in them are bound.
   [env_values_all P vars] asks [P] of every value that [vars] binds,
   shadowed bindings included. *)
Definition env_values_all (P : value -> Prop) (vars : env) : Prop :=
  Forall (fun binding => P (snd binding)) vars.

(* A closure holds the values of its environment and what the
   continuations that it keeps hold; a way out holds none. [Extra_args]
   and [Over_application] hold the values that they carry, and every form
   holds what the continuations inside it hold. *)
Fixpoint cont_values_all (P : value -> Prop) (c : cont_value) : Prop :=
  match c with
  | Outer _ => True
  | Closure _ vars conts _ =>
    env_values_all P vars
    ∧ fold_right
        (fun binding rest => cont_values_all P (snd binding) ∧ rest) True
        conts
  | Extra_args c extra => Forall P extra ∧ cont_values_all P c
  | Over_application remaining _ _ return_to exn_to =>
    Forall P remaining
    ∧ cont_values_all P return_to
    ∧ cont_values_all P exn_to
  | Return_at _ return_to => cont_values_all P return_to
  end.

Definition conts_values_all (P : value -> Prop) (conts : cont_env) : Prop :=
  fold_right (fun binding rest => cont_values_all P (snd binding) ∧ rest)
    True conts.

(* A state holds values in its variables, in its continuations, in its
   static environment and in the cells of its heap. [P] is asked of the
   values of the variables, of the continuations and of the heap
   ([heap_values_all]), and [Q] of what each symbol is bound to; [Q] says
   what is to hold of the values inside a statically allocated value.
   Both may depend on the static environment of the state. *)
Definition state_values_all (P : static_env -> value -> Prop)
    (Q : static_env -> statically_allocated_value -> Prop) (s : state)
    : Prop :=
  env_values_all (P (state_statics s)) (state_vars s)
  ∧ conts_values_all (P (state_statics s)) (state_conts s)
  ∧ Forall (fun binding => Q (state_statics s) (snd binding))
      (static_values (state_statics s))
  ∧ heap_values_all (P (state_statics s)) (state_heap s).

(* The same as [state_values_all], without the cells of the heap. *)
Definition state_values_all_but_cells (P : static_env -> value -> Prop)
    (Q : static_env -> statically_allocated_value -> Prop) (s : state)
    : Prop :=
  env_values_all (P (state_statics s)) (state_vars s)
  ∧ conts_values_all (P (state_statics s)) (state_conts s)
  ∧ Forall (fun binding => Q (state_statics s) (snd binding))
      (static_values (state_statics s)).

(* On a state whose heap is empty the two say the same: the empty heap
   holds no value. The state that a unit starts in, run on its own or
   from its imports, is such a state. *)
Definition state_values_all_empty_heap_statement : Prop :=
  ∀ (P : static_env -> value -> Prop)
    (Q : static_env -> statically_allocated_value -> Prop) (s : state),
    state_heap s = empty_heap ->
    (state_values_all P Q s <-> state_values_all_but_cells P Q s).

(* A step keeps [state_values_all P Q], and the arguments of an exit
   satisfy [P], under these premises:
   - in every static environment, a partial application satisfies [P] if
     and only if its callee and all its arguments satisfy [P];
   - in the static environment of this state, if a tuple satisfies [P],
     so do all its fields;
   - at a [Let], [P] holds of the value of the defining expression and of
     the values of the heap after ([exec_named_preserves_statement] gives
     both for a primitive, under its own premises);
   - at a [Let_set_of_closures] whose value slots evaluate, [P] holds of
     the closures that it binds;
   - at a [Let_static] whose bindings evaluate, the static environment
     that results keeps [P], and [Q] holds of what each symbol in it is
     bound to;
   - at an [Apply] or an [Apply_cont], [P] holds of the values of the
     callee, where the call names one, of the arguments, and of the extra
     arguments of the exception continuation of a call. These may be
     constants or symbols, of which [P] need not hold. *)
Definition step_values_all_statement : Prop :=
  ∀ (P : static_env -> value -> Prop)
    (Q : static_env -> statically_allocated_value -> Prop) (s : state),
    (∀ (statics : static_env) (callee : value) (args : list value)
       (args_arity : arity),
      P statics (Value_partial_application callee args args_arity)
      <-> P statics callee ∧ Forall (P statics) args) ->
    state_values_all P Q s ->
    (∀ (size : nat) (tuple : value) (fields : list value),
      P (state_statics s) tuple ->
      tuple_fields (state_statics s) size tuple = Some fields ->
      Forall (P (state_statics s)) fields) ->
    (∀ (x : variable) (kind : flambda_kind) (defining_expr : named)
       (body : expr) (v : value) (hp' : heap) (rd' : read_record),
      state_expr s = Let x kind defining_expr body ->
      exec_named (state_statics s) (state_heap s) (state_reads s) (state_vars s)
        defining_expr
      = Some (v, hp', rd') ->
      P (state_statics s) v ∧ heap_values_all (P (state_statics s)) hp') ->
    (∀ (bound_vars : list variable)
       (function_decls : list (function_slot * code_id))
       (value_slots : list (value_slot * simple)) (body : expr)
       (vs : list (value_slot * value)),
      state_expr s
      = Let_set_of_closures bound_vars function_decls value_slots body ->
      eval_value_slots (state_vars s) value_slots = Some vs ->
      Forall (P (state_statics s)) (set_closure_values function_decls vs)) ->
    (∀ (bindings : list static_binding) (body : expr)
       (statics' : static_env),
      state_expr s = Let_static bindings body ->
      eval_static_bindings (state_vars s) bindings (state_statics s)
      = Some statics' ->
      (∀ v : value, P (state_statics s) v -> P statics' v)
      ∧ Forall (fun binding => Q statics' (snd binding))
          (static_values statics')) ->
    (∀ (ap : apply_expr) (vs extra : list value),
      state_expr s = Apply ap ->
      eval_simples (state_vars s) (ap_args ap) = Some vs ->
      eval_simples (state_vars s) (exn_extra_simples ap) = Some extra ->
      (∀ callee : value,
        eval_callee (state_vars s) ap = Some callee ->
        P (state_statics s) callee)
      ∧ Forall (P (state_statics s)) vs
      ∧ Forall (P (state_statics s)) extra) ->
    (∀ (ac : apply_cont) (vs : list value),
      state_expr s = Apply_cont ac ->
      eval_simples (state_vars s) (ac_args ac) = Some vs ->
      Forall (P (state_statics s)) vs) ->
    match step s with
    | Step s' => state_values_all P Q s'
    | Exit _ vs _ _ => Forall (P (state_statics s)) vs
    (* CR-someday mshinwell: This arm concludes nothing of a step that is
       undefined. *)
    | Undefined => True
    end.

(* A state has at most one behaviour. *)
Definition behaviour_unique_statement : Prop :=
  ∀ (s : state) (b b' : behaviour), behaves s b -> behaves s b' -> b = b'.

(* A source that does not go wrong is equivalent to a target that refines
   it, divergence included. *)
Definition refines_defined_statement : Prop :=
  ∀ source target : state,
    refines source target ->
    ~ behaves source Goes_wrong ->
    equivalent source target.

(* Two states that refine each other are equivalent. *)
Definition refines_antisymmetric_statement : Prop :=
  ∀ s s' : state, refines s s' -> refines s' s -> equivalent s s'.

(* A step does not change the behaviour. *)
Definition step_equivalent_statement : Prop :=
  ∀ s s' : state, step s = Step s' -> equivalent s s'.
