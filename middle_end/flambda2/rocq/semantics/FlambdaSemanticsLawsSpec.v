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

(* The header above is retained from FlambdaSemanticsSpec.v, from which
   every definition of this file was moved with its comments unchanged:
   it is the header of middle_end/flambda2/simplify/simplify_common.ml.
   The attribution account that FlambdaSemanticsSpec.v keeps counts these
   definitions in "the rest of the file", which is not a transcription;
   the three definitions that it names are in FlambdaCallSpec.v.

   The laws of the machine: statements of [step] and of what it is made
   of (FlambdaSemanticsSpec.v and the files that it exports), with the
   definitions that they are stated with. In this order:
   - closures: what the observations of a closure ([closure_of],
     [closure_in_set]) and the projections of slots see of a closure
     made, by a [Let] or statically;
   - a [Let] and the heap: what [exec_named] and [step] do to the static
     environment and the heap, said without what the primitives of the
     heap do; and, under the premises that
     [exec_named_preserves_statement] names, that a property of values
     holds of the value of a [Let] of a primitive and of the values of
     the heap after;
   - the read record, which does nothing yet: a step ignores it and keeps
     it ([step_ignores_reads_statement], [step_keeps_reads_statement];
     [with_reads], [result_with_reads]); what the memory may become
     ([memory_evolves]); a stable primitive that has run runs again with
     the same value ([stable_prim_again_statement]);
   - where a state holds values ([env_values_all], [cont_values_all],
     [conts_values_all], [state_values_all], [state_values_all_but_cells]),
     and, under the premises that [step_values_all_statement] names,
     that a property of them holds after a step, and of the values of an
     exit;
   - behaviours: a state has one at most ([behaviour_unique_statement]);
     what [refines] comes to; a step does not change the behaviour
     ([step_equivalent_statement]).
   The proofs are in FlambdaSemanticsLawsProofs.v. Read before this file:
   FlambdaSemanticsSpec.v, FlambdaPrimitiveLawsSpec.v and
   FlambdaHeapLawsSpec.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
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
   set that has [move_to]. These are necessary conditions: from a symbol
   the projection also needs the set to name a symbol for [move_to]. *)
Definition project_function_slot_defined_statement : Prop :=
  ∀ (statics : static_env) (move_from move_to : function_slot)
    (v w : value),
    project_function_slot statics move_from move_to v = Some w ->
    ∃ (function_decls : list (function_slot * code_id))
      (value_slots : list (value_slot * value)) (code code' : code_id),
      closure_in_set statics v = Some (move_from, function_decls, value_slots)
      ∧ lookup move_from function_decls = Some code
      ∧ lookup move_to function_decls = Some code'.

(* From a closure made by a [Let] it gives the closure of the same set at
   the other slot. *)
Definition project_function_slot_of_set_statement : Prop :=
  ∀ (statics : static_env) (move_from move_to : function_slot)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * value)) (code code' : code_id),
    lookup move_from function_decls = Some code ->
    lookup move_to function_decls = Some code' ->
    project_function_slot statics move_from move_to
      (Value_closure_of_set move_from function_decls value_slots)
    = Some (Value_closure_of_set move_to function_decls value_slots).

(* What is made at a function slot of a set, by a [Let] or statically, is
   a closure at that slot of that set: a closure at a slot that its set
   has not got is not made. *)
Definition closure_of_set_made_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (slot : function_slot)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (v : value),
    eval_named statics vars (Closure_of_set slot function_decls value_slots)
    = Some v ->
    ∃ slot_values : list (value_slot * value),
      eval_value_slots vars value_slots = Some slot_values
      ∧ closure_in_set statics v = Some (slot, function_decls, slot_values).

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

(* What [exec_named] does, said without saying what the primitives of
   the heap do. A primitive is run by FlambdaHeapSpec.exec_prim, and
   these statements are proved of [exec_named] so defined, from
   statements of FlambdaHeapSpec.v about [exec_prim]:
   [exec_prim_heap_statement], [exec_prim_eval_prim_statement],
   [eval_prim_exec_prim_statement], [exec_prim_no_location_statement],
   [exec_prim_evolves_statement] and [no_coeffects_statement]. They
   are how a proof reasons about the step of a [Let].

   A named expression that is not a primitive does not look at the heap:
   it has the value that [eval_named] gives it, and the heap is as it
   came. *)
Definition exec_named_not_prim_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (d : named),
    (∀ (p : prim) (args : list simple), d <> Prim p args) ->
    exec_named statics hp rd vars d
    = let* v := eval_named statics vars d in
      Some (v, hp, rd).

(* A primitive is run on the values of its arguments: two lists of
   arguments that have the same values, each under its environment, do
   the same. *)
Definition exec_named_args_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars vars' : env)
    (p : prim)
    (args args' : list simple),
    eval_simples vars' args' = eval_simples vars args ->
    exec_named statics hp rd vars' (Prim p args')
    = exec_named statics hp rd vars (Prim p args).

(* And a primitive has no value when one of its arguments has none. *)
Definition exec_named_no_args_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (p : prim)
    (args : list simple),
    eval_simples vars args = None ->
    exec_named statics hp rd vars (Prim p args) = None.

(* A primitive depends on the static environment only through what the
   symbols among the values of its arguments are bound to; and one that
   has a value keeps it, and returns the same heap, when the static
   environment grows: when each of those symbols that is bound stays
   bound to the same thing (FlambdaHeapLawsSpec.exec_prim_static_values_statement
   and exec_prim_statics_extend_statement, which are the two statements
   of FlambdaPrimitiveSpec.v on a heap). *)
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

(* Only a primitive of the heap changes the heap. *)
Definition exec_named_heap_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record) (vars : env)
    (d : named)
    (v : value),
    (∀ (q : heap_primitive) (args : list simple), d <> Prim (Heap q) args) ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    hp' = hp.

(* A primitive that does not read the heap
   (FlambdaHeapLawsSpec.prim_reads_heap) and that has a value has it by
   [eval_named], and leaves the heap and the read record as they came.
   The last is not the record doing nothing: such a primitive reads no
   cell, so there is nothing for it to record. *)
Definition exec_named_eval_named_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record) (vars : env)
    (p : prim)
    (args : list simple) (v : value),
    prim_reads_heap p = false ->
    exec_named statics hp rd vars (Prim p args) = Some (v, hp', rd') ->
    eval_named statics vars (Prim p args) = Some v ∧ hp' = hp ∧ rd' = rd.

(* And it has the value that [eval_named] gives it, when the locations
   among the values of its arguments are bound in the heap. *)
Definition eval_named_exec_named_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (p : prim)
    (args : list simple) (vs : list value) (v : value),
    prim_reads_heap p = false ->
    eval_simples vars args = Some vs ->
    (∀ l : location, Value_location l ∈ vs -> is_bound l hp = true) ->
    eval_named statics vars (Prim p args) = Some v ->
    exec_named statics hp rd vars (Prim p args) = Some (v, hp, rd).

(* A primitive that is not of the heap, applied to arguments none of
   whose values is a location, is as [eval_named] has it: a read of a
   block that is a value or that a symbol is bound to, for one. *)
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

(* The heap after is one that the heap before evolves to
   (FlambdaHeapLawsSpec.heap_evolves): what is bound stays bound, and what
   is not mutable stays as it is. So does the heap of a state at each
   step. *)
Definition exec_named_evolves_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record) (vars : env)
    (d : named)
    (v : value),
    exec_named statics hp rd vars d = Some (v, hp', rd') -> heap_evolves hp hp'.

Definition step_evolves_statement : Prop :=
  ∀ s s' : state,
    step s = Step s' -> heap_evolves (state_heap s) (state_heap s').

(* A step changes the heap only at a [Let]: there the heap after is the
   one that the defining expression leaves, and at every other
   construct it is the heap before. *)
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

(* An exit leaves the heap of the state that exits: the steps that can
   exit are a call and the application of a continuation, and neither
   changes the heap. *)
Definition step_exit_heap_statement : Prop :=
  ∀ (s : state) (k : continuation) (vs : list value) (hp : heap)
    (rd : read_record),
    step s = Exit k vs hp rd -> hp = state_heap s.

(* A named expression that is stable (FlambdaHeapLawsSpec.named_stable: not a
   primitive, or a primitive with no effects and no coeffects) and that
   has a value has the same value, and changes nothing, in every heap
   that the heap evolves to. This is what keeps a fact about the value
   of a variable across the steps that follow, stores among them. *)
Definition exec_named_stable_statement : Prop :=
  ∀ (statics : static_env) (hp hp' later : heap) (rd rd' rd_later : read_record)
    (vars : env) (d : named)
    (v : value),
    named_stable d = true ->
    heap_evolves hp later ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    exec_named statics later rd_later vars d = Some (v, later, rd_later).

(* A primitive makes its value, and what it puts in the heap, out of
   the values of its arguments and of what the heap holds
   (FlambdaHeapLawsSpec.exec_prim_preserves_statement, which is
   FlambdaPrimitiveLawsSpec.eval_prim_preserves_statement on a heap). *)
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

(* The record is carried by the machine and is not yet used: nothing
   looks at it and nothing adds to it. That is said here, once. Decisions
   D49 and D52 change [exec_named], and these statements with it. *)

(* A state with another record, and what a step or a run comes to with
   another record. *)
Definition with_reads (rd : read_record) (s : state) : state :=
  State (state_expr s) (state_vars s) (state_conts s) (state_statics s)
    (state_heap s) rd.

Definition result_with_reads (rd : read_record) (result : step_result)
    : step_result :=
  match result with
  | Step s => Step (with_reads rd s)
  | Exit k vs hp _ => Exit k vs hp rd
  | Undefined => Undefined
  end.

(* Nothing looks at the record: with another record the executor of a
   named expression and a step do what they do with this one, where
   they fail and where a step is undefined as well. *)
Definition exec_named_ignores_reads_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd1 rd2 : read_record) (vars : env)
    (d : named),
    exec_named statics hp rd2 vars d
    = match exec_named statics hp rd1 vars d with
      | Some (v, hp', _) => Some (v, hp', rd2)
      | None => None
      end.

Definition step_ignores_reads_statement : Prop :=
  ∀ (rd : read_record) (s : state),
    step (with_reads rd s) = result_with_reads rd (step s).

(* Nothing adds to the record: the executor gives back the record it was
   given, and a step leaves the record of the state. *)
Definition exec_named_keeps_reads_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (d : named) (v : value),
    exec_named statics hp rd vars d = Some (v, hp', rd') -> rd' = rd.

Definition step_keeps_reads_statement : Prop :=
  ∀ s : state, result_with_reads (state_reads s) (step s) = step s.

(* What the heap and the record of a state may become. While the record
   does nothing: the heap evolves (FlambdaHeapLawsSpec.heap_evolves) and the
   record stays. Decisions D49 and D52 change this definition, not the
   two statements under it. *)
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

(* The executor of a named expression and a step only do that. *)
Definition exec_named_memory_evolves_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (d : named) (v : value),
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    memory_evolves hp rd hp' rd'.

Definition step_memory_evolves_statement : Prop :=
  ∀ s s' : state,
    step s = Step s' ->
    memory_evolves (state_heap s) (state_reads s) (state_heap s')
      (state_reads s').

(* A stable primitive (FlambdaHeapLawsSpec.stable_prim) that has run runs
   again where it left the heap and the record, with the same value, and
   changes neither. *)
Definition stable_prim_again_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (p : prim) (args : list simple) (v : value),
    stable_prim p = true ->
    exec_named statics hp rd vars (Prim p args) = Some (v, hp', rd') ->
    exec_named statics hp' rd' vars (Prim p args) = Some (v, hp', rd').

(* It stays: a stable primitive that runs and changes nothing does the
   same wherever the heap and the record evolve to. *)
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

(* An invariant of a run that is about values (they are well formed, the
   symbols in them are bound) has to hold of every value that a state
   holds. This is where they are, said once: a new place for values, such
   as a heap, is added here.

   [P] is asked of every value that an environment binds, shadowed
   bindings included. *)
Definition env_values_all (P : value -> Prop) (vars : env) : Prop :=
  Forall (fun binding => P (snd binding)) vars.

(* A continuation holds the values of the environment that its closure
   keeps, and those that the continuations it keeps hold. A way out holds
   none. A continuation with extra arguments holds those, and what the
   continuation inside holds. What the return continuation of code
   stands for holds what the continuation that the call returns to
   holds. *)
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

(* A state holds values in its variables, in the environments that its
   continuations keep, in its static environment and in the cells of its
   heap. [P] is asked of the values of the first two and of the values
   of every entry of the heap (FlambdaHeapLawsSpec.heap_values_all), and [Q]
   of what each symbol is bound to; what is to hold of the values inside
   a statically allocated value is for [Q] to say. Both may depend on
   the static environment of the state. The arguments of an exit are
   not in a state: the statement covers them. *)
Definition state_values_all (P : static_env -> value -> Prop)
    (Q : static_env -> statically_allocated_value -> Prop) (s : state)
    : Prop :=
  env_values_all (P (state_statics s)) (state_vars s)
  ∧ conts_values_all (P (state_statics s)) (state_conts s)
  ∧ Forall (fun binding => Q (state_statics s) (snd binding))
      (static_values (state_statics s))
  ∧ heap_values_all (P (state_statics s)) (state_heap s).

(* The same without the cells of the heap: the variables, the
   environments that the continuations keep and the static environment.
   It is what [state_values_all] asked before the cells were a place
   where a state holds values. *)
Definition state_values_all_but_cells (P : static_env -> value -> Prop)
    (Q : static_env -> statically_allocated_value -> Prop) (s : state)
    : Prop :=
  env_values_all (P (state_statics s)) (state_vars s)
  ∧ conts_values_all (P (state_statics s)) (state_conts s)
  ∧ Forall (fun binding => Q (state_statics s) (snd binding))
      (static_values (state_statics s)).

(* Of a state whose heap is empty the two say the same: the empty heap
   holds no value. The state that a unit starts in, run on its own or
   from its imports, is such a state. *)
Definition state_values_all_empty_heap_statement : Prop :=
  ∀ (P : static_env -> value -> Prop)
    (Q : static_env -> statically_allocated_value -> Prop) (s : state),
    state_heap s = empty_heap ->
    (state_values_all P Q s <-> state_values_all_but_cells P Q s).

(* A step keeps it, and the arguments of an exit satisfy [P], given of
   the state at hand:
   - at a [Let], [P] of the value of the defining expression and of the
     values of the heap after ([exec_named_preserves_statement] gives
     both for a primitive);
   - at a [Let_set_of_closures] whose value slots evaluate, [P] of the
     closures that it binds;
   - at a [Let_static] whose bindings evaluate, that [P] is kept by the
     static environment that results, and [Q] of everything bound in it;
   - at an [Apply] and at an [Apply_cont], [P] of the values of the
     simples that the step reads and passes on: the callee, where the
     call names one, the arguments, and the extra arguments of the
     exception continuation of a call, which the continuation given to
     the callee keeps. The value of a variable satisfies [P] already;
     this is for the constants and the symbols among them, of which [P]
     need not hold in general (a symbol that is not bound).
   What a call or the application of a continuation binds are those
   values, so nothing more is asked for them. A call may also make a
   partial application out of its callee and its arguments, or call one
   that an argument or a continuation holds: so [P] of a partial
   application is to be [P] of the value it calls and of its
   arguments. And a call of tupled code binds the fields of the tuple
   that it is given, by an argument or by a continuation: so [P] is to
   hold of the fields of a tuple of which it holds, under the static
   environment of the state. *)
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
    | Undefined => True
    end.

(* A state has at most one behaviour. (That it has one is not provable
   without the excluded middle.) *)
Definition behaviour_unique_statement : Prop :=
  ∀ (s : state) (b b' : behaviour), behaves s b -> behaves s b' -> b = b'.

(* What [refines] comes to: a source that does not go wrong and its target
   are equivalent, divergence included; and two states that refine each
   other are equivalent. *)
Definition refines_defined_statement : Prop :=
  ∀ source target : state,
    refines source target ->
    ~ behaves source Goes_wrong ->
    equivalent source target.

Definition refines_antisymmetric_statement : Prop :=
  ∀ s s' : state, refines s s' -> refines s' s -> equivalent s s'.

(* A step does not change the behaviour. *)
Definition step_equivalent_statement : Prop :=
  ∀ s s' : state, step s = Step s' -> equivalent s s'.
