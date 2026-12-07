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

(* A prototype machine with a heap, and refinement of its runs.

   The machine, [heap_step] on states [heap_state], is the machine of
   FlambdaSemanticsSpec.v without the read record, and with the static
   environment carried in each exit. That machine runs the primitives of
   FlambdaHeapSpec.v too, and the two agree at every step that is not a
   [Let] of a primitive ([heap_step_agrees_statement]). No file outside
   deprecated/ requires this one. The README.md of middle_end/flambda2/rocq/
   explains the terms machine, step and refines.

   [outcome_related] compares the values of two exits up to a
   correspondence between the locations and the values of the two runs,
   through their static environments and heaps. Decision D40 is about
   another relation, the refinement of [step] up to locations
   (FlambdaUpToLocationsSpec.refines_up_to_locations).

   The file defines the machine; the relation on values ([value_related])
   and at an exit, and refinement for it ([heap_refines]); the invariant
   that no location dangles ([state_closed]); the relation on states that
   the machine respects ([states_related]), and the same up to symbols that
   the second state binds and the first does not ([states_related_except]).
   It states refinement for rewrites that Simplify needs: deleting a
   binding, exchanging two, sharing two applications of a primitive,
   lifting a block or a closure to a symbol, and a load from a known block.
   The proofs are in FlambdaHeapMachineProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNormaliseSpec FlambdaUnusedStaticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2 Require Export FlambdaHeapSpec.
From OxCamlFlambda2 Require Export FlambdaHeapExecNamedSpec.
From OxCamlFlambda2 Require FlambdaNameAbstractionSpec.
From OxCamlFlambda2 Require Import FlambdaClosureTermsSpec FlambdaHeapLawsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* [fresh_location], the location that an allocation takes, is
   FlambdaFreshNameSpec.fresh_name of the domain of the heap. That is
   the one function that looks at the number that a name is, for locations
   as for variables. *)
Definition fresh_location_fresh_name_statement : Prop :=
  ∀ h : heap,
    fresh_location h = FlambdaFreshNameSpec.fresh_name (domain h).

(* ======================================================================== *)
(* A machine with a heap                                                    *)
(* ======================================================================== *)

(* A state of FlambdaSemanticsSpec.v without its read record. *)
Record heap_state : Type := Heap_state {
  hs_expr : expr;
  hs_vars : env;
  hs_conts : cont_env;
  hs_statics : static_env;
  hs_heap : heap
}.

(* What a run exits with through a way out: the values, and the static
   environment and heap that they point into. *)
Record outcome : Type := Outcome {
  outcome_values : list value;
  outcome_statics : static_env;
  outcome_heap : heap
}.

Inductive heap_step_result : Type :=
  | Heap_step (s : heap_state)
  | Heap_exit (k : continuation) (o : outcome)
  | Heap_undefined.

(* FlambdaSemanticsCallSpec.call_code, with the heap carried along. *)
Definition heap_call_code (closure : value) (c : code) (vs : list value)
    (args_arity return_arity : arity) (return_to exn_to : cont_value)
    (statics : static_env) (h : heap) : heap_step_result :=
  if binds_statics (code_body c) then Heap_undefined
  else if
    negb
      (kinds_eqb (map kind_of_value vs) (unarize args_arity)
       && kinds_per_parameter_eqb (unarize_per_parameter args_arity)
            (unarize_per_parameter (code_params_arity c))
       && arity_eqb return_arity (code_result_arity c))
  then Heap_undefined
  else if negb (values_of_subkinds statics vs (code_params_subkinds c))
  then Heap_undefined
  else
    match
      bind_params (code_params c) vs
        (my_closure_bound (code_is_my_closure_used c) (code_my_closure c)
           closure)
    with
    | Some callee_vars =>
      Heap_step
        (Heap_state (code_body c) callee_vars
           [(code_return_continuation c,
             Return_at (unarize return_arity) return_to);
            (code_exn_continuation c, exn_to)]
           statics h)
    | None => Heap_undefined
    end.

(* FlambdaSemanticsCallSpec.run_call, with the heap carried along. The shape of
   a
   call ([shape_of_call], [shape_of_no_callee_call]) does not depend on the
   heap: no closure or partial application is a location, and the closure
   of a call with no callee ([no_closure]) is a constant. *)
Definition heap_run_call (return_partial : value -> heap_step_result)
    (shape : option call_shape) (return_arity : arity)
    (return_to exn_to : cont_value) (statics : static_env) (h : heap)
    : heap_step_result :=
  match shape with
  | Some (Full_call closure c vs args_arity) =>
    heap_call_code closure c vs args_arity return_arity return_to exn_to
      statics h
  | Some (Over_call closure c vs remaining args_arity remaining_arity) =>
    heap_call_code closure c vs args_arity (code_result_arity c)
      (Over_application remaining remaining_arity return_arity return_to
         exn_to)
      exn_to statics h
  | Some (Partial_call partial) => return_partial partial
  | None => Heap_undefined
  end.

(* FlambdaSemanticsApplyContSpec.apply_cont_value, with the heap carried along.
   *)
Fixpoint heap_apply_cont_value (c : cont_value) (vs : list value)
    (statics : static_env) (h : heap) {struct c} : heap_step_result :=
  match c with
  | Outer k => Heap_exit k (Outcome vs statics h)
  | Closure (Handler params metadata handler) def_vars def_conts recursive =>
    if kinds_eqb (map kind_of_value vs) (hm_params_kinds metadata)
    then
      if values_of_subkinds statics vs (hm_params_subkinds metadata)
      then
        match bind_params params vs def_vars with
        | Some handler_vars =>
          Heap_step
            (Heap_state handler handler_vars
               (rec_closures recursive def_vars def_conts ++ def_conts)
               statics h)
        | None => Heap_undefined
        end
      else Heap_undefined
    else Heap_undefined
  | Extra_args c extra => heap_apply_cont_value c (vs ++ extra) statics h
  | Over_application remaining remaining_arity return_arity return_to exn_to =>
    match vs with
    | [v] =>
      heap_run_call
        (fun partial => heap_apply_cont_value return_to [partial] statics h)
        (shape_of_call statics v Indirect_unknown_arity remaining
           remaining_arity return_arity)
        return_arity return_to exn_to statics h
    | _ => Heap_undefined
    end
  | Return_at kinds return_to =>
    if kinds_eqb (map kind_of_value vs) kinds
    then heap_apply_cont_value return_to vs statics h
    else Heap_undefined
  end.

(* FlambdaSemanticsApplySpec.call_function, with the heap carried along. *)
Definition heap_call_function (callee : value) (kind : call_kind)
    (vs : list value) (args_arity return_arity : arity)
    (return_to exn_to : cont_value) (statics : static_env) (h : heap)
    : heap_step_result :=
  heap_run_call
    (fun partial => heap_apply_cont_value return_to [partial] statics h)
    (shape_of_call statics callee kind vs args_arity return_arity)
    return_arity return_to exn_to statics h.

(* FlambdaSemanticsStepSpec.step, with the heap carried along. Only the case
   of [Let] may change the heap. *)
Definition heap_step (s : heap_state) : heap_step_result :=
  match s with
  | Heap_state (Let x kind defining_expr body) vars conts statics h =>
    match heap_exec_named statics h vars defining_expr with
    | Some (v, h') =>
      if kind_eqb (kind_of_value v) kind
      then Heap_step (Heap_state body ((x, v) :: vars) conts statics h')
      else Heap_undefined
    | None => Heap_undefined
    end
  | Heap_state (Let_set_of_closures bound_vars function_decls value_slots body)
      vars conts statics h =>
    match function_decls, eval_value_slots vars value_slots with
    | _ :: _, Some vs =>
      match
        bind_params bound_vars (set_closure_values function_decls vs) vars
      with
      | Some vars' => Heap_step (Heap_state body vars' conts statics h)
      | None => Heap_undefined
      end
    | [], _ | _, None => Heap_undefined
    end
  | Heap_state (Let_static bindings body) vars conts statics h =>
    match eval_static_bindings vars bindings statics with
    | Some statics' => Heap_step (Heap_state body vars conts statics' h)
    | None => Heap_undefined
    end
  | Heap_state (Let_cont_non_recursive k handler body) vars conts statics h =>
    Heap_step
      (Heap_state body vars ((k, Closure handler vars conts []) :: conts)
         statics h)
  | Heap_state (Let_cont_recursive handlers body) vars conts statics h =>
    if handlers_bind_statics handlers then Heap_undefined
    else
      Heap_step
        (Heap_state body vars (rec_closures handlers vars conts ++ conts)
           statics h)
  | Heap_state (Apply ap) vars conts statics h =>
    match ap_callee ap with
    | Some callee_simple =>
      match
        eval_simple vars callee_simple, eval_simples vars (ap_args ap),
        eval_simples vars (exn_extra_simples ap)
      with
      | Some callee, Some vs, Some extra =>
        heap_call_function callee (ap_call_kind ap) vs (ap_args_arity ap)
          (ap_return_arity ap) (resolve (ap_continuation ap) conts)
          (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
          statics h
      | _, _, _ => Heap_undefined
      end
    | None =>
      match
        eval_simples vars (ap_args ap),
        eval_simples vars (exn_extra_simples ap)
      with
      | Some vs, Some extra =>
        heap_run_call (fun _ => Heap_undefined)
          (shape_of_no_callee_call statics (ap_call_kind ap) vs
             (ap_args_arity ap))
          (ap_return_arity ap) (resolve (ap_continuation ap) conts)
          (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
          statics h
      | _, _ => Heap_undefined
      end
    end
  | Heap_state (Apply_cont ac) vars conts statics h =>
    match eval_simples vars (ac_args ac) with
    | Some vs =>
      heap_apply_cont_value (resolve (ac_continuation ac) conts) vs statics h
    | None => Heap_undefined
    end
  | Heap_state (Switch scrutinee arms) vars conts statics h =>
    match eval_simple vars scrutinee with
    | Some v =>
      match naked_immediate_of_value v with
      | Some i =>
        match find_arm i arms with
        | Some ac =>
          Heap_step (Heap_state (Apply_cont ac) vars conts statics h)
        | None => Heap_undefined
        end
      | None => Heap_undefined
      end
    | None => Heap_undefined
    end
  | Heap_state Invalid _ _ _ _ => Heap_undefined
  end.

Fixpoint heap_run (fuel : nat) (s : heap_state) : heap_step_result :=
  match fuel with
  | O => Heap_step s
  | S fuel =>
    match heap_step s with
    | Heap_step s' => heap_run fuel s'
    | result => result
    end
  end.

Inductive heap_behaviour : Type :=
  | Heap_exits (k : continuation) (o : outcome)
  | Heap_goes_wrong
  | Heap_diverges.

Definition heap_behaves (s : heap_state) (b : heap_behaviour) : Prop :=
  match b with
  | Heap_exits k o => ∃ fuel : nat, heap_run fuel s = Heap_exit k o
  | Heap_goes_wrong => ∃ fuel : nat, heap_run fuel s = Heap_undefined
  | Heap_diverges =>
    ∀ fuel : nat, ∃ s' : heap_state, heap_run fuel s = Heap_step s'
  end.

(* A step keeps every cell of the heap bound, with its shape and, for an
   immutable block, its fields ([heap_evolves], FlambdaHeapLawsSpec.v). *)
Definition heap_step_evolves_statement : Prop :=
  ∀ s s' : heap_state,
    heap_step s = Heap_step s' -> heap_evolves (hs_heap s) (hs_heap s').

(* The state of FlambdaSemanticsSpec.v with the same fields and the empty
   read record. By [heap_step_agrees_statement], a state whose next step
   is not a [Let] of a primitive steps, exits or is undefined as that state
   does, and its step leaves the heap as it is. *)
Definition forget_heap (s : heap_state) : state :=
  State (hs_expr s) (hs_vars s) (hs_conts s) (hs_statics s) (hs_heap s)
    no_reads.

Definition is_let_prim (e : expr) : bool :=
  match e with
  | Let _ _ (Prim _ _) _ => true
  | _ => false
  end.

Definition heap_step_agrees_statement : Prop :=
  ∀ s : heap_state,
    (* CR-someday mshinwell: The premise on [is_let_prim] leaves out the
       steps of a [Let] of a primitive, which [step] runs too. *)
    is_let_prim (hs_expr s) = false ->
    match heap_step s, step (forget_heap s) with
    | Heap_step s', Step t => forget_heap s' = t ∧ hs_heap s' = hs_heap s
    | Heap_exit k o, Exit k' vs _ _ =>
      k = k' ∧ o = Outcome vs (hs_statics s) (hs_heap s)
    | Heap_undefined, Undefined => True
    | _, _ => False
    end.

(* ======================================================================== *)
(* What is observed at exit, up to a correspondence                         *)
(* ======================================================================== *)

(* A correspondence between the memories of two runs: which locations of
   the first are which of the second, and which values of the first are
   which values of the second. The relation on values lets cyclic static
   data be compared; [correspondence_valid] asks that it is a
   bisimulation. *)
Record correspondence : Type := Correspondence {
  corr_locations : location -> location -> Prop;
  corr_values : value -> value -> Prop
}.

Definition partial_bijection {A B : Type} (R : A -> B -> Prop) : Prop :=
  ∀ (a a' : A) (b b' : B), R a b -> R a' b' -> (a = a' <-> b = b').

(* A value whose set of closures is known in full. A symbol bound to a
   closure of a static set must list its symbols at the same function
   slots, in the same order, as the function declarations, and each of
   those symbols must be bound to the closure of the set at its slot
   (FlambdaClosuresSpec.static_set_bound). Every other value passes.
   Nothing in a static environment asks this of a static set (decision D4,
   and the CR before FlambdaValueSpec.project_function_slot). *)
Definition set_bound (statics : static_env) (v : value) : Prop :=
  match v with
  | Value_symbol s =>
    match lookup s (static_values statics) with
    | Some (Static_closure_of_set _ closure_symbols function_decls slot_values)
      =>
      map fst closure_symbols = map fst function_decls
      ∧ static_set_bound statics closure_symbols function_decls slot_values
    | _ => True
    end
  | _ => True
  end.

Section Related.

Variable poison_refines : bool.
Variable r : correspondence.
Variables statics statics' : static_env.

(* The contents of two related boxed numbers: the same number, or, with
   [poison_refines], a poison in the first and any number of its kind in
   the second. It serves both for a number boxed by a primitive and for one
   that a symbol is bound to. *)
Definition contents_related (c c' : const) : Prop :=
  c = c'
  ∨ (poison_refines = true
     ∧ ∃ kind : flambda_kind, c = Poison kind ∧ kind_of_const c' = kind).

(* One step of the relation on values: what two related values have in
   common at their heads, with [R] on what they hold.
   - A constant is itself, and a location is the location that corresponds
     to it.
   - An immutable block, boxed number, string or immutable array is
     compared by its contents, as the observations of FlambdaValueSpec.v
     give them ([block_of], [array_of] and the others). So a value made by
     a primitive may be related to a symbol bound to static data with
     related contents, either way round. An array of the heap is a
     location.
   - Two closures are at the same function slot of sets with the same
     function declarations ([closure_in_set]), with value slots of the same
     names and related values. And either both sets are known in full
     ([set_bound]), or every slot that can be projected from the first
     ([project_function_slot]) can be projected from the second, to a value
     related by [R], and a slot that cannot be projected from the first
     cannot be projected from the second.
   - A symbol that neither memory allocates ([is_allocated]), such as a
     symbol that is not bound or a symbol of another unit, is itself.
   - With [poison_refines], a poison of the first run is related to any
     value of its kind, and a boxed poison to any boxed number of its kind
     ([contents_related]).
   - Two partial applications have the same arity, related callees and
     related arguments.
   [Step_same_boxed_number] relates a boxed number whose contents have no
   boxed form, and [Step_same_closure_of_set] a closure at a function slot
   that its set does not have, each to itself; no observation reads
   them. *)
Inductive value_step (R : value -> value -> Prop) : value -> value -> Prop :=
  | Step_const (c : const) : value_step R (Value_const c) (Value_const c)
  | Step_location (l l' : location) :
    corr_locations r l l' ->
    value_step R (Value_location l) (Value_location l')
  | Step_block (v v' : value) (tag : Z) (fields fields' : list value) :
    block_of statics v = Some (tag, fields) ->
    block_of statics' v' = Some (tag, fields') ->
    Forall2 R fields fields' ->
    value_step R v v'
  | Step_boxed_number (v v' : value) (c c' : const) :
    boxed_number_of statics v = Some c ->
    boxed_number_of statics' v' = Some c' ->
    contents_related c c' ->
    value_step R v v'
  | Step_same_boxed_number (c : const) :
    value_step R (Value_boxed_number c) (Value_boxed_number c)
  | Step_string (v v' : value) (bytes : list Z) :
    string_of statics v = Some bytes ->
    string_of statics' v' = Some bytes ->
    value_step R v v'
  | Step_closure (v v' : value) (slot : function_slot)
      (function_decls : list (function_slot * code_id))
      (slots slots' : list (value_slot * value)) :
    closure_in_set statics v = Some (slot, function_decls, slots) ->
    closure_in_set statics' v' = Some (slot, function_decls, slots') ->
    map fst slots = map fst slots' ->
    Forall2 R (map snd slots) (map snd slots') ->
    (set_bound statics v ∧ set_bound statics' v')
    ∨ ((∀ (move_to : function_slot) (w : value),
         project_function_slot statics slot move_to v = Some w ->
         ∃ w' : value,
           project_function_slot statics' slot move_to v' = Some w' ∧ R w w')
       ∧ (∀ move_to : function_slot,
           project_function_slot statics slot move_to v = None ->
           project_function_slot statics' slot move_to v' = None))
    ->
    value_step R v v'
  | Step_same_closure_of_set (slot : function_slot)
      (function_decls : list (function_slot * code_id))
      (slots : list (value_slot * value)) :
    lookup slot function_decls = None ->
    value_step R (Value_closure_of_set slot function_decls slots)
      (Value_closure_of_set slot function_decls slots)
  | Step_opaque_symbol (s : symbol) :
    is_allocated statics (Value_symbol s) = false ->
    is_allocated statics' (Value_symbol s) = false ->
    value_step R (Value_symbol s) (Value_symbol s)
  | Step_poison (kind : flambda_kind) (v' : value) :
    poison_refines = true ->
    kind_of_value v' = kind ->
    value_step R (Value_const (Poison kind)) v'
  (* CR-someday mshinwell: [Step_partial_application] relates a partial
     application only to a partial application, not to the closure of a
     wrapper that Simplify makes of a partial application of a known
     function. *)
  | Step_partial_application (callee callee' : value)
      (args args' : list value) (args_arity : arity) :
    R callee callee' ->
    Forall2 R args args' ->
    value_step R (Value_partial_application callee args args_arity)
      (Value_partial_application callee' args' args_arity)
  | Step_array (v v' : value) (elements elements' : list value) :
    array_of statics v = Some elements ->
    array_of statics' v' = Some elements' ->
    Forall2 R elements elements' ->
    value_step R v v'.

(* Two values are related when the correspondence relates them, or when
   [value_step] does, with [value_related] on what they hold. *)
#[local] Set Warnings "-register-all".
Inductive value_related : value -> value -> Prop :=
  | Related_corr (v v' : value) :
    corr_values r v v' -> value_related v v'
  | Related_step (v v' : value) :
    value_step value_related v v' -> value_related v v'.

Definition cell_related (c c' : cell) : Prop :=
  match c, c' with
  | Cell_block mut tag fields, Cell_block mut' tag' fields' =>
    mut = mut' ∧ tag = tag' ∧ Forall2 value_related fields fields'
  | Cell_array kind elements, Cell_array kind' elements' =>
    kind = kind' ∧ Forall2 value_related elements elements'
  | _, _ => False
  end.

(* The correspondence is valid for two memories: on locations it is a
   partial bijection, and locations that correspond are bound to cells with
   related contents; values that correspond are related by [value_step]. *)
Definition correspondence_valid (h h' : heap) : Prop :=
  partial_bijection (corr_locations r)
  ∧ (∀ l l' : location,
      corr_locations r l l' ->
      ∃ c c' : cell,
        lookup l h = Some c ∧ lookup l' h' = Some c' ∧ cell_related c c')
  ∧ (∀ v v' : value,
      corr_values r v v' -> value_step value_related v v').

End Related.

(* Two outcomes are related when some correspondence that is valid for
   their memories relates their values. [outcome_refines] lets a poison be
   refined, and [outcome_equivalent] does not. *)
Definition outcome_related (poison_refines : bool) (o o' : outcome) : Prop :=
  ∃ r : correspondence,
    correspondence_valid poison_refines r (outcome_statics o)
      (outcome_statics o') (outcome_heap o) (outcome_heap o')
    ∧ Forall2
        (value_related poison_refines r (outcome_statics o)
           (outcome_statics o'))
        (outcome_values o) (outcome_values o').

Definition outcome_refines : outcome -> outcome -> Prop :=
  outcome_related true.

Definition outcome_equivalent : outcome -> outcome -> Prop :=
  outcome_related false.

Definition outcome_closed (o : outcome) : Prop :=
  memory_closed (outcome_statics o) (outcome_heap o)
  ∧ (∀ v : value, v ∈ outcome_values o -> value_closed (outcome_heap o) v).

(* A closed outcome is related to itself, whether or not poison may be
   refined. *)
Definition outcome_related_reflexive_statement : Prop :=
  ∀ (poison_refines : bool) (o : outcome),
    outcome_closed o -> outcome_related poison_refines o o.

(* The relation that does not let poison be refined is included in the
   one that does. *)
Definition outcome_equivalent_refines_statement : Prop :=
  ∀ o o' : outcome, outcome_equivalent o o' -> outcome_refines o o'.

(* [outcome_equivalent] is symmetric. *)
Definition outcome_equivalent_symmetric_statement : Prop :=
  ∀ o o' : outcome, outcome_equivalent o o' -> outcome_equivalent o' o.

(* The relation is transitive, so refinements can be chained. *)
Definition outcome_related_transitive_statement : Prop :=
  ∀ (poison_refines : bool) (o1 o2 o3 : outcome),
    outcome_related poison_refines o1 o2 ->
    outcome_related poison_refines o2 o3 ->
    outcome_related poison_refines o1 o3.

(* Where a function slot can be projected from the first of two values
   related under a valid correspondence, it can be projected from the
   second, to a related value. *)
Definition related_projections_statement : Prop :=
  ∀ (poison_refines : bool) (r : correspondence) (statics statics' : static_env)
    (h h' : heap) (v v' w : value) (move_from move_to : function_slot),
    correspondence_valid poison_refines r statics statics' h h' ->
    value_related poison_refines r statics statics' v v' ->
    project_function_slot statics move_from move_to v = Some w ->
    ∃ w' : value,
      project_function_slot statics' move_from move_to v' = Some w'
      ∧ value_related poison_refines r statics statics' w w'.

(* Two distinct locations bound to equal cells are not related to one
   location given twice. *)
Definition aliasing_observed_statement : Prop :=
  ∀ (l1 l2 l : location) (c : cell),
    l1 <> l2 ->
    ~ outcome_related true
        (Outcome [Value_location l1; Value_location l2] empty_static_env
           [(l1, c); (l2, c)])
        (Outcome [Value_location l; Value_location l] empty_static_env
           [(l, c)]).

(* Which location a cell is at is not observed, for a cell that holds just
   the tagged immediate 0. *)
Definition location_names_not_observed_statement : Prop :=
  ∀ (l l' : location) (c : cell),
    values_of_cell c = [Value_const (Tagged_immediate 0)] ->
    outcome_equivalent
      (Outcome [Value_location l] empty_static_env [(l, c)])
      (Outcome [Value_location l'] empty_static_env [(l', c)]).

(* A block made by a primitive, whose one field is a tagged immediate, is
   equivalent at an exit to a symbol bound to a static block with the same
   tag and field (decision D6). *)
Definition block_and_symbol_related_statement : Prop :=
  ∀ (s : symbol) (tag : Z) (i : Z),
    outcome_equivalent
      (Outcome [Value_block tag [Value_const (Tagged_immediate i)]]
         empty_static_env empty_heap)
      (Outcome [Value_symbol s]
         (Static_env []
            [(s, Static_block tag [Value_const (Tagged_immediate i)])])
         empty_heap).

(* A cell that nothing reaches is not observed. *)
Definition garbage_not_observed_statement : Prop :=
  ∀ (l : location) (c : cell) (vs : list value),
    outcome_closed (Outcome vs empty_static_env empty_heap) ->
    outcome_equivalent (Outcome vs empty_static_env [(l, c)])
      (Outcome vs empty_static_env empty_heap).

(* A boxed poison is refined by a boxed number of its kind, whichever of
   the two is a symbol bound to a static boxed number. *)
Definition boxed_poison_refined_statement : Prop :=
  ∀ (s : symbol) (c : const),
    boxable_contents c = Some c ->
    outcome_refines
      (Outcome [Value_boxed_number (Poison (kind_of_const c))]
         empty_static_env empty_heap)
      (Outcome [Value_symbol s]
         (Static_env [] [(s, Static_boxed_number (Value_const c))])
         empty_heap)
    ∧ outcome_refines
        (Outcome [Value_symbol s]
           (Static_env []
              [(s,
                Static_boxed_number (Value_const (Poison (kind_of_const c))))])
           empty_heap)
        (Outcome [Value_boxed_number c] empty_static_env empty_heap).

(* ======================================================================== *)
(* Refinement                                                               *)
(* ======================================================================== *)

Definition heap_behaviour_refines (b b' : heap_behaviour) : Prop :=
  match b, b' with
  | Heap_exits k o, Heap_exits k' o' => k = k' ∧ outcome_refines o o'
  | Heap_goes_wrong, Heap_goes_wrong | Heap_diverges, Heap_diverges => True
  | _, _ => False
  end.

(* FlambdaSemanticsSpec.refines for this machine, with outcomes compared
   by [outcome_refines]. *)
Definition heap_refines (source target : heap_state) : Prop :=
  (∀ (k : continuation) (o : outcome),
    heap_behaves source (Heap_exits k o) ->
    ∃ o' : outcome,
      heap_behaves target (Heap_exits k o') ∧ outcome_refines o o')
  ∧ (∀ b' : heap_behaviour,
      b' <> Heap_diverges ->
      heap_behaves target b' ->
      (∃ b : heap_behaviour,
        heap_behaves source b ∧ heap_behaviour_refines b b')
      ∨ heap_behaves source Heap_goes_wrong).

(* The invariant of a state ([state_closed]): no location dangles in the
   environment, the continuations, the static environment or the heap. In
   a continuation this covers the environments of its closures, its extra
   arguments and the arguments that remain of an over-application. *)
Fixpoint cont_value_closed (h : heap) (c : cont_value) : Prop :=
  match c with
  | Closure _ vars conts _ =>
    (∀ (x : variable) (v : value), (x, v) ∈ vars -> value_closed h v)
    ∧ (fix conts_closed (conts : list (continuation * cont_value)) : Prop :=
         match conts with
         | [] => True
         | (_, c) :: conts => cont_value_closed h c ∧ conts_closed conts
         end)
        conts
  | Outer _ => True
  | Extra_args c extra =>
    (∀ v : value, v ∈ extra -> value_closed h v) ∧ cont_value_closed h c
  | Over_application remaining _ _ return_to exn_to =>
    (∀ v : value, v ∈ remaining -> value_closed h v)
    ∧ cont_value_closed h return_to
    ∧ cont_value_closed h exn_to
  | Return_at _ return_to => cont_value_closed h return_to
  end.

Definition state_closed (s : heap_state) : Prop :=
  memory_closed (hs_statics s) (hs_heap s)
  ∧ (∀ (x : variable) (v : value),
      (x, v) ∈ hs_vars s -> value_closed (hs_heap s) v)
  ∧ (∀ (k : continuation) (c : cont_value),
      (k, c) ∈ hs_conts s -> cont_value_closed (hs_heap s) c).

(* Refinement of expressions, under all environments and memories that
   make the state of the source closed. *)
Definition heap_expr_refines (source target : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (h : heap),
    state_closed (Heap_state source vars conts statics h) ->
    heap_refines (Heap_state source vars conts statics h)
      (Heap_state target vars conts statics h).

(* ======================================================================== *)
(* The machine respects the relation                                        *)
(* ======================================================================== *)

(* The relation on states, and the simulation that gives refinement for
   related states. *)

(* A variable that is needed and bound in the first environment is bound
   in the second, to a related value. Other variables may be bound on one
   side only, so that a binding that is not used can be deleted. *)
Definition env_related (R : value -> value -> Prop)
    (needed : variable -> bool) (vars vars' : env) : Prop :=
  ∀ (x : variable) (v : value),
    needed x = true ->
    lookup x vars = Some v ->
    ∃ v' : value, lookup x vars' = Some v' ∧ R v v'.

(* The variables that a continuation closure may use from the environment
   of its definition: those free in its handler or in the handlers in scope
   in it. *)
Definition needed_by_closure (h : continuation_handler)
    (recursive : list (continuation * continuation_handler)) (x : variable)
    : bool :=
  var_free_in_handler_b x h
  || existsb (fun '(_, h) => var_free_in_handler_b x h) recursive.

(* Two continuation values are related when they are the same way out;
   closures of the same handlers under related environments and
   continuations; related continuations with related extra arguments; what
   is left of two over-applications at the same arities, with related
   remaining arguments and continuations; or [Return_at] at the same kinds,
   with related continuations to return to. *)
#[local] Set Warnings "-register-all".
Inductive cont_related (R : value -> value -> Prop)
    : cont_value -> cont_value -> Prop :=
  | Related_outer (k : continuation) : cont_related R (Outer k) (Outer k)
  | Related_closure (h : continuation_handler) (vars vars' : env)
      (conts conts' : list (continuation * cont_value))
      (recursive : list (continuation * continuation_handler)) :
    env_related R (needed_by_closure h recursive) vars vars' ->
    Forall2
      (fun b b' => fst b = fst b' ∧ cont_related R (snd b) (snd b'))
      conts conts' ->
    cont_related R (Closure h vars conts recursive)
      (Closure h vars' conts' recursive)
  | Related_extra_args (c c' : cont_value) (extra extra' : list value) :
    cont_related R c c' ->
    Forall2 R extra extra' ->
    cont_related R (Extra_args c extra) (Extra_args c' extra')
  | Related_over_application (remaining remaining' : list value)
      (remaining_arity return_arity : arity)
      (return_to return_to' exn_to exn_to' : cont_value) :
    Forall2 R remaining remaining' ->
    cont_related R return_to return_to' ->
    cont_related R exn_to exn_to' ->
    cont_related R
      (Over_application remaining remaining_arity return_arity return_to
         exn_to)
      (Over_application remaining' remaining_arity return_arity return_to'
         exn_to')
  | Related_return_at (kinds : list flambda_kind)
      (return_to return_to' : cont_value) :
    cont_related R return_to return_to' ->
    cont_related R (Return_at kinds return_to) (Return_at kinds return_to').

Definition conts_related (R : value -> value -> Prop)
    (conts conts' : cont_env) : Prop :=
  Forall2
    (fun b b' => fst b = fst b' ∧ cont_related R (snd b) (snd b'))
    conts conts'.

(* Two states are related when they run the same expression, with the same
   code, the same symbols bound and the same symbols imported, each of the
   same class, and some correspondence, valid without poison, takes each
   symbol to itself and relates the values of the free variables of the
   expression and the continuations. *)
Definition states_related (s s' : heap_state) : Prop :=
  hs_expr s = hs_expr s'
  ∧ static_code (hs_statics s) = static_code (hs_statics s')
  ∧ (∀ sym : symbol,
      is_bound sym (static_values (hs_statics s))
      = is_bound sym (static_values (hs_statics s')))
  ∧ (∀ (sym : symbol) (c : import_class),
      lookup sym (static_values (hs_statics s)) = Some (Static_imported c)
      <-> lookup sym (static_values (hs_statics s'))
          = Some (Static_imported c))
  ∧ ∃ r : correspondence,
      correspondence_valid false r (hs_statics s) (hs_statics s')
        (hs_heap s) (hs_heap s')
      ∧ (∀ sym : symbol, corr_values r (Value_symbol sym) (Value_symbol sym))
      ∧ env_related (value_related false r (hs_statics s) (hs_statics s'))
          (fun x => var_free_b x (hs_expr s)) (hs_vars s) (hs_vars s')
      ∧ conts_related (value_related false r (hs_statics s) (hs_statics s'))
          (hs_conts s) (hs_conts s').

(* The simulation: where the first of two related states, run with some
   fuel, steps or exits, the second, run with the same fuel, steps to a
   related state or exits through the same continuation with an equivalent
   outcome. *)
Definition heap_run_related_statement : Prop :=
  ∀ (fuel : nat) (s s' : heap_state),
    states_related s s' ->
    match heap_run fuel s with
    | Heap_step s1 =>
      ∃ s1' : heap_state,
        heap_run fuel s' = Heap_step s1' ∧ states_related s1 s1'
    | Heap_exit k o =>
      ∃ o' : outcome,
        heap_run fuel s' = Heap_exit k o' ∧ outcome_equivalent o o'
    (* CR-someday mshinwell: The arm [Heap_undefined] places no condition on
       the second run where the first is undefined. *)
    | Heap_undefined => True
    end.

(* A state is refined by every state related to it. *)
Definition machine_respects_relation_statement : Prop :=
  ∀ s s' : heap_state, states_related s s' -> heap_refines s s'.

(* A closed state is related to itself, under the correspondence that is
   the identity on the locations it binds. So refinement is reflexive on
   closed states. *)
Definition closed_state_related_statement : Prop :=
  ∀ s : heap_state, state_closed s -> states_related s s.

Definition heap_refines_reflexive_statement : Prop :=
  ∀ s : heap_state, state_closed s -> heap_refines s s.

(* ======================================================================== *)
(* The relation up to symbols that the second state binds                   *)
(* ======================================================================== *)

(* Lifting makes the second state bind a symbol that the first does not,
   which [states_related] does not allow. [states_related_except] leaves
   out of its conditions on symbols those of a [dropped]
   (FlambdaUnusedStaticsSpec.v; only its symbols are used): such a symbol
   is not bound in the first static environment and is allocated in the
   second. The machine respects this relation from a first state that
   passes [state_code_free_of]: its expression, the handlers of its
   continuations and its code neither name nor bind such a symbol. *)

(* The symbols of two memories under a correspondence. A symbol that is
   kept corresponds to itself and is bound in both memories or in neither;
   one that is left out is not bound in the first and is allocated in the
   second. The two memories import the same symbols, each as the same
   class. *)
Definition names_related (D : dropped) (r : correspondence)
    (statics statics' : static_env) : Prop :=
  (∀ s : symbol,
    symbol_kept D s = true ->
    corr_values r (Value_symbol s) (Value_symbol s))
  ∧ (∀ s : symbol,
      symbol_kept D s = true ->
      is_bound s (static_values statics)
      = is_bound s (static_values statics'))
  ∧ (∀ s : symbol,
      symbol_kept D s = false ->
      lookup s (static_values statics) = None
      ∧ is_allocated statics' (Value_symbol s) = true)
  ∧ (∀ (s : symbol) (c : import_class),
      lookup s (static_values statics) = Some (Static_imported c)
      <-> lookup s (static_values statics') = Some (Static_imported c)).

(* Two memories related by a correspondence, valid without poison, up to
   the symbols left out. *)
Definition memories_related (D : dropped) (r : correspondence)
    (statics statics' : static_env) (h h' : heap) : Prop :=
  correspondence_valid false r statics statics' h h'
  ∧ names_related D r statics statics'.

(* Two states related up to symbols left out: [states_related], with the
   conditions of [names_related] on symbols. *)
Definition states_related_except (D : dropped) (s s' : heap_state) : Prop :=
  hs_expr s = hs_expr s'
  ∧ static_code (hs_statics s) = static_code (hs_statics s')
  ∧ ∃ r : correspondence,
      memories_related D r (hs_statics s) (hs_statics s') (hs_heap s)
        (hs_heap s')
      ∧ env_related (value_related false r (hs_statics s) (hs_statics s'))
          (fun x => var_free_b x (hs_expr s)) (hs_vars s) (hs_vars s')
      ∧ conts_related (value_related false r (hs_statics s) (hs_statics s'))
          (hs_conts s) (hs_conts s').

(* With no symbol left out, it is [states_related]. *)
Definition nothing_dropped : dropped := Dropped [] [].

Definition states_related_nothing_statement : Prop :=
  ∀ s s' : heap_state,
    states_related s s' <-> states_related_except nothing_dropped s s'.

(* The handlers that a continuation holds refer to no name left out and
   bind none. It is FlambdaUnusedStaticsSpec.cont_free_of without the
   values. *)
Fixpoint cont_code_free_of (D : dropped) (c : cont_value) : bool :=
  match c with
  | Outer _ => true
  | Closure h _ conts recursive =>
    handler_free_of D h
    && forallb (fun '(_, c) => cont_code_free_of D c) conts
    && forallb (fun '(_, h) => handler_free_of D h) recursive
  | Extra_args c _ => cont_code_free_of D c
  | Over_application _ _ _ return_to exn_to =>
    cont_code_free_of D return_to && cont_code_free_of D exn_to
  | Return_at _ return_to => cont_code_free_of D return_to
  end.

Definition conts_code_free_of (D : dropped) (conts : cont_env) : bool :=
  forallb (fun '(_, c) => cont_code_free_of D c) conts.

(* The invariant of the first of two states related up to symbols left
   out: its expression, the handlers of its continuations and its code
   refer to no name left out and bind none. *)
Definition state_code_free_of (D : dropped) (s : heap_state) : Prop :=
  expr_avoids D (hs_expr s) = true
  ∧ binds_only_kept D (hs_expr s) = true
  ∧ conts_code_free_of D (hs_conts s) = true
  ∧ (∀ (id : code_id) (c : code),
      lookup id (static_code (hs_statics s)) = Some c ->
      code_free_of D c = true).

(* A step keeps [state_code_free_of]. *)
Definition heap_step_code_free_of_statement : Prop :=
  ∀ (D : dropped) (s s1 : heap_state),
    state_code_free_of D s ->
    heap_step s = Heap_step s1 ->
    state_code_free_of D s1.

(* From a state that passes [state_code_free_of], the machine respects the
   relation: the state is refined by every state related to it up to the
   symbols left out. *)
Definition machine_respects_relation_except_statement : Prop :=
  ∀ (D : dropped) (s s' : heap_state),
    state_code_free_of D s ->
    states_related_except D s s' ->
    heap_refines s s'.

(* ======================================================================== *)
(* What Simplify needs                                                      *)
(* ======================================================================== *)

(* A step keeps a state closed. *)
Definition heap_step_closed_statement : Prop :=
  ∀ s s' : heap_state,
    state_closed s -> heap_step s = Heap_step s' -> state_closed s'.

(* A [Let] of a primitive with at most generative effects, whose variable
   the body does not use, may be deleted, as Simplify_let_expr does,
   whatever its coeffects and whether or not the primitive has a value. *)
Definition delete_unused_let_statement : Prop :=
  ∀ (x : variable) (x_kind : flambda_kind) (p : prim) (args : list simple)
    (body : expr),
    at_most_generative_effects p = true ->
    var_free_b x body = false ->
    heap_expr_refines (Let x x_kind (Prim p args) body) body.

(* Deletion is wrong for a primitive with arbitrary effects: a write that
   is deleted is seen. *)
Definition delete_write_wrong_statement : Prop :=
  ∃ (x : variable) (x_kind : flambda_kind) (p : prim) (args : list simple)
    (body : expr),
    var_free_b x body = false
    ∧ ~ heap_expr_refines (Let x x_kind (Prim p args) body) body.

(* Bindings of two distinct variables may be exchanged when neither uses
   the other's variable and the first has neither effects nor
   coeffects. *)
Definition exchange_lets_statement : Prop :=
  ∀ (x y : variable) (x_kind y_kind : flambda_kind) (p q : prim)
    (args_p args_q : list simple) (body : expr),
    effects_of_prim p = No_effects ->
    coeffects_of_prim p = No_coeffects ->
    x <> y ->
    var_in_simples x args_q = false ->
    var_in_simples y args_p = false ->
    heap_expr_refines
      (Let x x_kind (Prim p args_p) (Let y y_kind (Prim q args_q) body))
      (Let y y_kind (Prim q args_q) (Let x x_kind (Prim p args_p) body)).

(* Common subexpression elimination of two adjacent applications of a
   primitive to the same arguments: the second may be replaced by the
   variable of the first, when the primitive has no coeffects and either no
   effects or only the allocation of an immutable value. The two bindings
   are of distinct variables, and the first is not among the arguments. *)
Definition cse_adjacent_statement : Prop :=
  ∀ (x y : variable) (x_kind y_kind : flambda_kind) (p : prim)
    (args : list simple) (body : expr),
    (effects_of_prim p = No_effects
     ∨ effects_of_prim p = Only_generative_effects Immutable) ->
    coeffects_of_prim p = No_coeffects ->
    x <> y ->
    var_in_simples x args = false ->
    heap_expr_refines
      (Let x x_kind (Prim p args) (Let y y_kind (Prim p args) body))
      (Let x x_kind (Prim p args) (Let y y_kind (Simple (Var x)) body)).

(* Lifting: an immutable block made by a primitive may be bound to a new
   symbol, and the variable to that symbol (decision D6). The symbol is
   new: it is not bound, and the body, the environments and the heap
   neither name it nor bind it, by the conditions of
   FlambdaUnusedStaticsSpec.v on a name that is removed. *)
Definition lift_block_statement : Prop :=
  ∀ (x : variable) (x_kind : flambda_kind) (s : symbol) (tag : Z)
    (fields : list simple) (body : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (h : heap),
    lookup s (static_values statics) = None ->
    expr_avoids (Dropped [s] []) body = true ->
    binds_only_kept (Dropped [s] []) body = true ->
    envs_free_of (Dropped [s] []) vars conts statics = true ->
    heap_free_of (Dropped [s] []) h = true ->
    state_closed (Heap_state body vars conts statics h) ->
    heap_refines
      (Heap_state
         (Let x x_kind
            (Prim (Variadic (Make_block (Block_kind_values tag))) fields)
            body)
         vars conts statics h)
      (Heap_state
         (Let_static [Bind_symbol s (Static_const_block tag fields)]
            (Let x x_kind (Simple (Symbol s)) body))
         vars conts statics h).

(* Lifting the closure of one function in the same way. Its value slots
   must not name the new symbol, which would then be bound to a closure
   that holds itself; nothing makes such a closure undefined. *)
Definition lift_closure_statement : Prop :=
  ∀ (x : variable) (x_kind : flambda_kind) (s : symbol) (code : code_id)
    (value_slots : list (value_slot * simple)) (body : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (h : heap),
    lookup s (static_values statics) = None ->
    value_slots_avoid (Dropped [s] []) value_slots = true ->
    expr_avoids (Dropped [s] []) body = true ->
    binds_only_kept (Dropped [s] []) body = true ->
    envs_free_of (Dropped [s] []) vars conts statics = true ->
    heap_free_of (Dropped [s] []) h = true ->
    state_closed (Heap_state body vars conts statics h) ->
    heap_refines
      (Heap_state (Let x x_kind (Set_of_closures code value_slots) body) vars
         conts statics h)
      (Heap_state
         (Let_static
            [Bind_symbol s (Static_const_set_of_closures code value_slots)]
            (Let x x_kind (Simple (Symbol s)) body))
         vars conts statics h).

(* Lifting a closure of a set of several functions. The whole set is
   bound, with a new symbol for each of its functions
   (FlambdaClosureTermsSpec.bind_closures), and the variable is bound to
   the symbol of its function slot. The symbols are new, as above, and
   distinct. *)
Definition lift_closure_of_set_statement : Prop :=
  ∀ (x : variable) (x_kind : flambda_kind) (slot : function_slot)
    (s : symbol) (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (body : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (h : heap),
    let D := Dropped (map snd closure_symbols) [] in
    lookup slot closure_symbols = Some s ->
    map fst closure_symbols = map fst function_decls ->
    distinct (map snd closure_symbols) = true ->
    (∀ t : symbol,
      t ∈ map snd closure_symbols ->
      lookup t (static_values statics) = None) ->
    value_slots_avoid D value_slots = true ->
    expr_avoids D body = true ->
    binds_only_kept D body = true ->
    envs_free_of D vars conts statics = true ->
    heap_free_of D h = true ->
    state_closed (Heap_state body vars conts statics h) ->
    heap_refines
      (Heap_state
         (Let x x_kind (Closure_of_set slot function_decls value_slots) body)
         vars conts statics h)
      (Heap_state
         (Let_static
            (bind_closures closure_symbols function_decls value_slots)
            (Let x x_kind (Simple (Symbol s)) body))
         vars conts statics h).

(* A load from a known block: where a variable holds an immutable block
   whose field is a given value, the load of that field, whatever the
   mutability that the load is given, may be replaced by a [Simple] that
   has that value. The premise is what a [Variant] type that knows the
   field says of the variable; it does not mention the heap, so no write
   can make it false. *)
Definition load_known_field_statement : Prop :=
  ∀ (x b : variable) (x_kind : flambda_kind) (kind : block_access_kind)
    (mut : mutability) (field : Z) (known : simple)
    (body : expr) (vars : env) (conts : cont_env) (statics : static_env)
    (h : heap) (block loaded : value),
    lookup b vars = Some block ->
    eval_block_load statics kind field block = Some loaded ->
    eval_simple vars known = Some loaded ->
    state_closed (Heap_state body vars conts statics h) ->
    heap_refines
      (Heap_state
         (Let x x_kind (Prim (Unary (Block_load kind mut field)) [Var b])
            body)
         vars conts statics h)
      (Heap_state (Let x x_kind (Simple known) body) vars conts statics h).
