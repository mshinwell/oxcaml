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

(* This file states the laws of [exec_prim] on a heap (FlambdaHeapSpec.v).
   A primitive of the heap ([Heap]) allocates a cell or stores into one.
   The proofs are in FlambdaHeapLawsProofs.v; the section
   "FlambdaHeapSpec.v" of the README.md of this folder describes the heap,
   and the README.md of middle_end/flambda2/rocq/ explains the terms
   refines and up to locations.

   The file has, in this order:
   - where [exec_prim] agrees with [eval_prim], and what it asks of the
     arguments and does to the heap;
   - the effects and coeffects of a primitive and of a named expression
     ([effects], [coeffects]: the compiler's [Effects.t] and
     [Coeffects.t]), the tests [named_stable] and [stable_prim], and
     [heap_evolves], what a run may do to a heap;
   - closed memories ([memory_closed]), which a primitive keeps closed on
     closed arguments;
   - the conditions under which a primitive keeps a property of every
     value of a heap ([exec_prim_preserves_statement]);
   - heaps alike up to a relation between values ([heap_alike]): if the
     relation respects the observations and relates each location to
     itself only, then where a primitive has a value on some arguments and
     a heap, it has a related value on related arguments and a heap alike,
     and leaves heaps alike ([exec_prim_related_statement]);
   - the kinds of the arguments and of the value of a primitive;
   - laws that inspect the contents of only the cells named by arguments. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaPrimitive FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require Import FlambdaHeapSpec FlambdaPrimitiveLawsSpec.
Import ListNotations.
Local Open Scope Z_scope.

Definition fresh_location_statement : Prop :=
  ∀ h : heap, lookup (fresh_location h) h = None.

(* [eval_prim_symbols_bound_statement] (FlambdaPrimitiveLawsSpec.v) for
   [exec_prim]: where a primitive has a value, the static environment
   binds every symbol among its arguments. The next statement says the
   same of locations and the heap. *)
Definition exec_prim_symbols_bound_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (p : prim) (vs : list value)
    (v : value) (s : symbol),
    exec_prim statics h p vs = Some (v, h') ->
    Value_symbol s ∈ vs ->
    lookup s (static_values statics) <> None.

Definition exec_prim_locations_bound_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (p : prim) (vs : list value)
    (v : value) (l : location),
    exec_prim statics h p vs = Some (v, h') ->
    Value_location l ∈ vs ->
    lookup l h <> None.

(* ======================================================================== *)
(* The primitives on a heap and [eval_prim]                                 *)
(* ======================================================================== *)

(* The primitives that may have, on a heap, a value that [eval_prim]
   (FlambdaPrimitiveSpec.v) does not give them: those of the heap, the
   unary primitives that read the cell of a location
   ([exec_unary_on_cell]), [Array_load], and [Phys_equal], which compares
   locations. A new primitive that reads a cell belongs here. *)
Definition prim_reads_heap (p : prim) : bool :=
  match p with
  | Heap _ => true
  | Unary
      (Block_load _ _ _ | Get_tag | Is_int _ | Is_null | Opaque_identity _
      | Array_length _) =>
    true
  | Binary (Phys_equal _ | Array_load _ _ _) => true
  | Unary _ | Binary _ | Variadic _ | Region_primitive _ => false
  end.

(* A named expression that may read the heap: a primitive that may. *)
Definition named_reads_heap (d : named) : bool :=
  match d with
  | Prim p _ => prim_reads_heap p
  | Simple _ | Set_of_closures _ _ | Closure_of_set _ _ _
  | Project_value_slot _ _ | Project_value_slot_from _ _ _
  | Project_function_slot _ _ _ =>
    false
  end.

(* A named expression that may change the heap: a primitive of the heap
   ([exec_prim_heap_statement]). Since [refines] compares the heaps of two
   exits, a [Let] of one cannot in general be removed, added or moved
   past another. *)
Definition named_changes_heap (d : named) : bool :=
  match d with
  | Prim (Heap _) _ => true
  | Prim (Unary _ | Binary _ | Variadic _ | Region_primitive _) _ | Simple _
  | Set_of_closures _ _ | Closure_of_set _ _ _ | Project_value_slot _ _
  | Project_value_slot_from _ _ _ | Project_function_slot _ _ _ =>
    false
  end.

(* Only a primitive of the heap changes the heap. *)
Definition exec_prim_heap_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (p : prim) (vs : list value)
    (v : value),
    (∀ q : heap_primitive, p <> Heap q) ->
    exec_prim statics h p vs = Some (v, h') ->
    h' = h.

(* A primitive that does not read the heap and that has a value on a heap
   has that value by [eval_prim]. *)
Definition exec_prim_eval_prim_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (p : prim) (vs : list value)
    (v : value),
    prim_reads_heap p = false ->
    exec_prim statics h p vs = Some (v, h') ->
    eval_prim statics p vs = Some v ∧ h' = h.

(* Conversely, such a primitive has on a heap the value that [eval_prim]
   gives it, when the heap binds every location among its arguments.
   [exec_prim] has no value on an unbound location, whatever the
   primitive. *)
Definition eval_prim_exec_prim_statement : Prop :=
  ∀ (statics : static_env) (h : heap) (p : prim) (vs : list value)
    (v : value),
    prim_reads_heap p = false ->
    (∀ l : location, Value_location l ∈ vs -> is_bound l h = true) ->
    eval_prim statics p vs = Some v ->
    exec_prim statics h p vs = Some (v, h).

(* On arguments none of which is a location, a primitive that is not of
   the heap is [eval_prim] and leaves the heap as it is. This covers the
   loads from a block that is a value or that a symbol is bound to. *)
Definition exec_prim_no_location_statement : Prop :=
  ∀ (statics : static_env) (h : heap) (p : prim) (vs : list value),
    (∀ q : heap_primitive, p <> Heap q) ->
    (∀ l : location, Value_location l ∉ vs) ->
    exec_prim statics h p vs
    = let* v := eval_prim statics p vs in
      Some (v, h).

(* [eval_prim_static_values_statement] (FlambdaPrimitiveLawsSpec.v) for
   [exec_prim]: a primitive depends on the static environment only
   through what the symbols among its arguments are bound to. *)
Definition exec_prim_static_values_statement : Prop :=
  ∀ (statics statics' : static_env) (h : heap) (p : prim) (vs : list value),
    (∀ s : symbol,
      Value_symbol s ∈ vs ->
      lookup s (static_values statics) = lookup s (static_values statics')) ->
    exec_prim statics h p vs = exec_prim statics' h p vs.

(* [eval_prim_statics_extend_statement] (FlambdaPrimitiveLawsSpec.v) for
   [exec_prim]: a primitive that has a value keeps it, and leaves the same
   heap, when the static environment grows. *)
Definition exec_prim_statics_extend_statement : Prop :=
  ∀ (statics statics' : static_env) (h h' : heap) (p : prim)
    (vs : list value) (v : value),
    (∀ (s : symbol) (allocated : statically_allocated_value),
      Value_symbol s ∈ vs ->
      lookup s (static_values statics) = Some allocated ->
      lookup s (static_values statics') = Some allocated) ->
    exec_prim statics h p vs = Some (v, h') ->
    exec_prim statics' h p vs = Some (v, h').

(* ======================================================================== *)
(* Effects and coeffects                                                    *)
(* ======================================================================== *)

(* [Effects.t]. *)
Inductive effects : Type :=
  | No_effects
  | Only_generative_effects (mut : mutability)
  | Arbitrary_effects.

(* [Coeffects.t]. *)
Inductive coeffects : Type :=
  | No_coeffects
  | Has_coeffects.

(* The first component of [Flambda_primitive.effects_and_coeffects].
   [Local_allocation] is not a primitive of the compiler
   (FlambdaPrimitive.region_primitive); it is given the strongest
   effects and, below, a coeffect. *)
Definition effects_of_prim (p : prim) : effects :=
  match p with
  | Unary (Opaque_identity _) => Arbitrary_effects
  | Unary (Box_number _) => Only_generative_effects Immutable
  | Unary _ | Binary _ => No_effects
  | Variadic (Make_block _) | Variadic (Make_immutable_array _) =>
    Only_generative_effects Immutable
  | Heap (Make_block_with_identity Cell_mutable _) =>
    Only_generative_effects Mutable
  | Heap (Make_block_with_identity Cell_immutable_unique _) =>
    Only_generative_effects Immutable_unique
  | Heap (Block_set _ _ _) => Arbitrary_effects
  | Heap (Make_mutable_array _) => Only_generative_effects Mutable
  | Heap (Array_set _ _) => Arbitrary_effects
  | Region_primitive (Begin_region | Begin_try_region) =>
    Only_generative_effects Mutable
  | Region_primitive (End_region | End_try_region | Local_allocation) =>
    Arbitrary_effects
  end.

(* Its second component. *)
Definition coeffects_of_prim (p : prim) : coeffects :=
  match p with
  | Unary (Opaque_identity _) => Has_coeffects
  | Unary (Block_load _ Mutable _) => Has_coeffects
  | Binary (Array_load _ _ Mutable) => Has_coeffects
  | Region_primitive _ => Has_coeffects
  | _ => No_coeffects
  end.

(* [Flambda_primitive.at_most_generative_effects]: what Simplify asks
   before it deletes a [Let] whose variable is not used. *)
Definition at_most_generative_effects (p : prim) : bool :=
  match effects_of_prim p with
  | No_effects | Only_generative_effects _ => true
  | Arbitrary_effects => false
  end.

(* [Named.at_most_generative_effects], as [Simplify_let_expr] asks it:
   everything that is not a primitive passes. It is a premise of
   [unused_let_up_to_locations_statement]. [unused_let_statement]
   (FlambdaUnusedBindingsSpec.v), which compares exact heaps, asks instead that
   [named_changes_heap] is false: an allocation leaves a cell in the heap
   of an exit. *)
Definition named_at_most_generative_effects (d : named) : bool :=
  match d with
  | Prim p _ => at_most_generative_effects p
  | Simple _ | Set_of_closures _ _ | Closure_of_set _ _ _
  | Project_value_slot _ _ | Project_value_slot_from _ _ _
  | Project_function_slot _ _ _ =>
    true
  end.

(* A stricter test, for the statements that compare the heaps of two
   exits exactly: deleting the allocation of a cell can change the heap
   of an exit. It also refuses the allocation of an immutable value,
   which makes no cell. *)
Definition named_has_no_effects (d : named) : bool :=
  match d with
  | Prim p _ =>
    match effects_of_prim p with
    | No_effects => true
    | Only_generative_effects _ | Arbitrary_effects => false
    end
  | Simple _ | Set_of_closures _ _ | Closure_of_set _ _ _
  | Project_value_slot _ _ | Project_value_slot_from _ _ _
  | Project_function_slot _ _ _ =>
    true
  end.

(* A named expression whose value, once it has one, is the same in every
   heap that the heap evolves to ([heap_evolves]): one that is not a
   primitive, or a primitive with no effects and no coeffects. It is
   enough to keep a fact about that value across a store. *)
Definition named_stable (d : named) : bool :=
  match d with
  | Prim p _ =>
    match effects_of_prim p, coeffects_of_prim p with
    | No_effects, No_coeffects => true
    | _, _ => false
    end
  | Simple _ | Set_of_closures _ _ | Closure_of_set _ _ _
  | Project_value_slot _ _ | Project_value_slot_from _ _ _
  | Project_function_slot _ _ _ =>
    true
  end.

(* What a run may do to a heap: a cell that is bound stays bound. A
   block keeps its mutability, its tag and its number of fields, and
   its fields if it is not mutable. An array keeps its kind and its
   number of elements. *)
Definition heap_evolves (h h' : heap) : Prop :=
  (∀ (l : location) (mut : cell_mutability) (tag : Z) (fields : list value),
    lookup l h = Some (Cell_block mut tag fields) ->
    ∃ fields' : list value,
      lookup l h' = Some (Cell_block mut tag fields')
      ∧ length fields' = length fields
      ∧ (mut = Cell_immutable_unique -> fields' = fields))
  ∧ (∀ (l : location) (kind : array_kind) (elements : list value),
      lookup l h = Some (Cell_array kind elements) ->
      ∃ elements' : list value,
        lookup l h' = Some (Cell_array kind elements')
        ∧ length elements' = length elements).

(* Every primitive leaves a heap that the one it was given evolves to. *)
Definition exec_prim_evolves_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (p : prim) (vs : list value)
    (v : value),
    exec_prim statics h p vs = Some (v, h') -> heap_evolves h h'.

(* Every element of each array of the heap passes [array_element_ok] for
   the kind of the array. The type that Simplify gives a mutable array
   says this for as long as the array lives. Every primitive keeps it
   ([exec_prim_arrays_statement]). *)
Definition arrays_hold_their_kinds (h : heap) : Prop :=
  ∀ (l : location) (kind : array_kind) (elements : list value) (v : value),
    lookup l h = Some (Cell_array kind elements) ->
    v ∈ elements ->
    array_element_ok kind v = true.

Definition exec_prim_arrays_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (p : prim) (vs : list value)
    (v : value),
    arrays_hold_their_kinds h ->
    exec_prim statics h p vs = Some (v, h') ->
    arrays_hold_their_kinds h'.

(* The length of a mutable array is the number of arguments that it was
   made of, in every heap that the heap after its allocation evolves to.
   This is what Simplify knows of the array from its [Make_array]
   ([Simplify_variadic_primitive.simplify_make_array],
   [Simplify_unary_primitive.simplify_array_length]). There is no length
   where the number does not fit a tagged immediate ([array_length_of]). *)
Definition array_length_known_statement : Prop :=
  ∀ (statics : static_env) (h h1 h2 : heap) (kind : array_kind)
    (length_kind : array_kind_for_length) (vs : list value) (v : value),
    exec_prim statics h (Heap (Make_mutable_array kind)) vs = Some (v, h1) ->
    heap_evolves h1 h2 ->
    exec_prim statics h2 (Unary (Array_length length_kind)) [v]
    = let* n := array_length_of vs in
      Some (n, h2).

(* The array kind that a length, a load or a store carries does not change
   what it does. [Simplify_common.specialise_array_kind] replaces [Values]
   and [Gc_ignorable_values] by [Immediates] in a load and in a store,
   where the type of the array says that its elements are immediates, and
   keeps the load kind and the set kind. *)
Definition array_kind_of_access_statement : Prop :=
  ∀ (statics : static_env) (h : heap) (vs : list value)
    (kind kind' : array_kind)
    (length_kind length_kind' : array_kind_for_length)
    (load_kind : array_load_kind) (mut : mutability)
    (set_kind : array_set_kind),
    exec_prim statics h (Unary (Array_length length_kind)) vs
    = exec_prim statics h (Unary (Array_length length_kind')) vs
    ∧ exec_prim statics h (Binary (Array_load kind load_kind mut)) vs
      = exec_prim statics h (Binary (Array_load kind' load_kind mut)) vs
    ∧ exec_prim statics h (Heap (Array_set kind set_kind)) vs
      = exec_prim statics h (Heap (Array_set kind' set_kind)) vs.

(* A primitive with no effects leaves the heap as it is. *)
Definition no_effects_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (p : prim) (vs : list value)
    (v : value),
    effects_of_prim p = No_effects ->
    exec_prim statics h p vs = Some (v, h') ->
    h' = h.

(* A primitive with only generative effects leaves the heap as it is, or
   adds one cell at a fresh location, which is its value. One whose result
   is [Immutable] allocates nothing. *)
Definition only_generative_effects_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (p : prim) (vs : list value)
    (v : value) (mut : mutability),
    effects_of_prim p = Only_generative_effects mut ->
    exec_prim statics h p vs = Some (v, h') ->
    (mut = Immutable ∧ h' = h)
    ∨ (mut <> Immutable
       ∧ v = Value_location (fresh_location h)
       ∧ ∃ c : cell, h' = (fresh_location h, c) :: h).

(* A primitive with neither effects nor coeffects has the value it had
   in every heap that the one it was run in evolves to: it may be run
   later, or once in place of twice. *)
Definition no_coeffects_statement : Prop :=
  ∀ (statics : static_env) (h1 h1' h2 : heap) (p : prim) (vs : list value)
    (v : value),
    effects_of_prim p = No_effects ->
    coeffects_of_prim p = No_coeffects ->
    heap_evolves h1 h2 ->
    exec_prim statics h1 p vs = Some (v, h1') ->
    exec_prim statics h2 p vs = Some (v, h2).

(* A primitive with no effects but with a coeffect may lack that
   property: a load marked [Mutable], whose value changes with a write,
   so that it may not be shared with an earlier load. *)
Definition mutable_load_not_stable_statement : Prop :=
  ∃ (statics : static_env) (h1 h2 : heap) (p : prim) (vs : list value)
    (v1 v2 : value),
    effects_of_prim p = No_effects
    ∧ heap_evolves h1 h2
    ∧ exec_prim statics h1 p vs = Some (v1, h1)
    ∧ exec_prim statics h2 p vs = Some (v2, h2)
    ∧ v1 <> v2.

(* A primitive whose value, once it has one, is the same in every heap
   that the heap evolves to, and that leaves the heap as it is: one that
   does not read the heap ([prim_reads_heap]), or that has neither
   effects nor coeffects. [stable_prim_holds_statement] says so. A fact
   about the value of a variable may be about such a primitive. *)
Definition stable_prim (p : prim) : bool :=
  negb (prim_reads_heap p)
  || match effects_of_prim p, coeffects_of_prim p with
     | No_effects, No_coeffects => true
     | _, _ => false
     end.

Definition stable_prim_holds_statement : Prop :=
  ∀ (statics : static_env) (h1 h1' h2 : heap) (p : prim) (vs : list value)
    (v : value),
    stable_prim p = true ->
    heap_evolves h1 h2 ->
    exec_prim statics h1 p vs = Some (v, h1') ->
    h1' = h1 ∧ exec_prim statics h2 p vs = Some (v, h2).

(* ======================================================================== *)
(* Closed memories                                                          *)
(* ======================================================================== *)

(* The locations of a value. *)
Fixpoint locations_of_value (v : value) : list location :=
  match v with
  | Value_const _ | Value_symbol _ | Value_boxed_number _ => []
  | Value_closure _ slots | Value_closure_of_set _ _ slots =>
    flat_map (fun slot => locations_of_value (snd slot)) slots
  | Value_block _ fields | Value_immutable_array fields =>
    flat_map locations_of_value fields
  | Value_location l => [l]
  | Value_partial_application callee args _ =>
    locations_of_value callee ++ flat_map locations_of_value args
  end.

(* No location of the value dangles. *)
Definition value_closed (h : heap) (v : value) : Prop :=
  ∀ l : location, l ∈ locations_of_value v -> is_bound l h = true.

Definition values_of_cell (c : cell) : list value :=
  match c with
  | Cell_block _ _ fields => fields
  | Cell_array _ elements => elements
  end.

Definition values_of_static (a : statically_allocated_value) : list value :=
  match a with
  | Static_closure _ slots | Static_closure_of_set _ _ _ slots =>
    map snd slots
  | Static_block _ fields => fields
  | Static_immutable_array elements => elements
  | Static_boxed_number v => [v]
  | Static_string _ | Static_imported _ => []
  end.

(* No location dangles in the heap or in the static environment, and
   every field of a cell is of kind [Value]. *)
Definition memory_closed (statics : static_env) (h : heap) : Prop :=
  (∀ (l : location) (c : cell) (v : value),
    lookup l h = Some c ->
    v ∈ values_of_cell c ->
    value_closed h v ∧ kind_of_value v = Value)
  ∧ (∀ (s : symbol) (a : statically_allocated_value) (v : value),
      lookup s (static_values statics) = Some a ->
      v ∈ values_of_static a ->
      value_closed h v).

(* A primitive keeps a closed memory closed, and its value is closed,
   when its arguments are. *)
Definition exec_prim_closed_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (p : prim) (vs : list value)
    (v : value),
    memory_closed statics h ->
    (∀ arg : value, arg ∈ vs -> value_closed h arg) ->
    exec_prim statics h p vs = Some (v, h') ->
    memory_closed statics h' ∧ value_closed h' v.

(* ======================================================================== *)
(* The values that a heap holds                                             *)
(* ======================================================================== *)

(* [P] holds of every value that the heap holds, including the values of
   an entry that a later write hides. *)
Definition heap_values_all (P : value -> Prop) (h : heap) : Prop :=
  ∀ (l : location) (c : cell) (v : value),
    (l, c) ∈ h -> v ∈ values_of_cell c -> P v.

(* [eval_prim_preserves_statement] (FlambdaPrimitiveLawsSpec.v) on a heap:
   a primitive makes its value, and the cells that it makes or changes,
   out of its arguments and the cells that it reads. The property is
   asked of every location, since an allocation returns one. *)
Definition exec_prim_preserves_statement : Prop :=
  ∀ (P : value -> Prop) (statics : static_env) (h h' : heap) (p : prim)
    (vs : list value) (v : value),
    holds_of_numbers P ->
    holds_of_blocks P ->
    holds_of_arrays P ->
    holds_in_static_blocks statics P ->
    holds_in_static_arrays statics P ->
    (∀ l : location, P (Value_location l)) ->
    (∀ arg : value, arg ∈ vs -> P arg) ->
    heap_values_all P h ->
    exec_prim statics h p vs = Some (v, h') ->
    P v ∧ heap_values_all P h'.

(* ======================================================================== *)
(* Two heaps alike up to a relation between values                          *)
(* ======================================================================== *)

(* Two cells of the same shape, holding related values: blocks of one
   mutability and tag, or arrays of one kind. *)
Definition cell_alike (R : value -> value -> Prop) (c c' : cell) : Prop :=
  match c, c' with
  | Cell_block mut tag fields, Cell_block mut' tag' fields' =>
    mut = mut' ∧ tag = tag' ∧ Forall2 R fields fields'
  | Cell_array kind elements, Cell_array kind' elements' =>
    kind = kind' ∧ Forall2 R elements elements'
  | _, _ => False
  end.

(* Two heaps alike: the same locations, entry for entry and in the same
   order, bound to cells alike, including the entries that a later write
   hides. At equality it is the equality of heaps
   ([heap_alike_eq_statement]), which [refines] asks of the heaps of two
   exits. It pairs no location with another. *)
Definition heap_alike (R : value -> value -> Prop) (h h' : heap) : Prop :=
  Forall2 (fun b b' => fst b = fst b' ∧ cell_alike R (snd b) (snd b')) h h'.

Definition heap_alike_eq_statement : Prop :=
  ∀ h h' : heap, heap_alike eq h h' <-> h = h'.

(* A location is related to itself, and to nothing else. *)
Definition relates_locations (R : value -> value -> Prop) : Prop :=
  (∀ l : location, R (Value_location l) (Value_location l))
  ∧ (∀ (l : location) (v' : value),
      R (Value_location l) v' -> v' = Value_location l)
  ∧ (∀ (v : value) (l : location),
      R v (Value_location l) -> v = Value_location l).

(* The location that an allocation takes depends on the heap only through
   the list of locations that it binds, so two heaps alike allocate the
   same location. *)
Definition fresh_location_keys_statement : Prop :=
  ∀ h h' : heap,
    map fst h = map fst h' -> fresh_location h = fresh_location h'.

(* [eval_prim_related_statement] (FlambdaPrimitiveLawsSpec.v) on a heap:
   where a primitive has a value on some arguments and a heap, it has a
   related value on related arguments and a heap alike, and the heaps
   after are alike. Beside the premise of that law, the relation must
   relate each location to itself only ([relates_locations]). *)
Definition exec_prim_related_statement : Prop :=
  ∀ (R : value -> value -> Prop) (statics statics' : static_env)
    (h h' h1 : heap) (p : prim) (vs vs' : list value) (v : value),
    respects_observations R statics statics' ->
    relates_locations R ->
    heap_alike R h h' ->
    Forall2 R vs vs' ->
    exec_prim statics h p vs = Some (v, h1) ->
    ∃ (v' : value) (h1' : heap),
      exec_prim statics' h' p vs' = Some (v', h1')
      ∧ R v v'
      ∧ heap_alike R h1 h1'.

(* ======================================================================== *)
(* The kinds of what a primitive run on a heap takes and gives              *)
(* ======================================================================== *)

(* The value of a primitive on a heap has the kind of the result of the
   primitive, for every primitive, including those of the heap. It is the
   second part of [eval_prim_kinds_statement] (FlambdaPrimitiveLawsSpec.v)
   on a heap. *)
Definition exec_prim_result_kind_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (p : prim) (vs : list value)
    (v : value),
    exec_prim statics h p vs = Some (v, h') ->
    kind_of_value v = prim_result_kind p.

(* A primitive that is not of the heap and that has a value has as many
   arguments as it takes, of the kinds that it takes. *)
Definition exec_prim_kinds_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (p : prim) (vs : list value)
    (v : value),
    (* CR-someday mshinwell: This premise leaves out the primitives of the
       heap, whose argument kinds the statement does not give:
       [prim_args_well_kinded] is false of every one of them. *)
    (∀ q : heap_primitive, p <> Heap q) ->
    exec_prim statics h p vs = Some (v, h') ->
    prim_args_well_kinded p (map kind_of_value vs) = true
    ∧ kind_of_value v = prim_result_kind p.

(* ======================================================================== *)
(* What a primitive does, said of the cells that its arguments name         *)
(* ======================================================================== *)

(* Of the cells in a heap, these laws constrain the contents of only
   those named directly by arguments. By contrast,
   [exec_prim_preserves_statement] asks for a property of every value in
   the heap, and [exec_prim_related_statement] compares every entry of
   the two heaps. A primitive reads no other cell and
   changes the heap by one entry at most. A location inside an argument,
   in a field of a block, names no cell here: no primitive reads through
   one. Two heaps must still bind the same locations, entry for entry,
   since an allocation takes its location from all of them
   ([fresh_location]). *)

(* [P] holds of every value of the cell that the heap binds each location
   among the arguments to. *)
Definition heap_values_all_given (P : value -> Prop) (h : heap)
    (vs : list value) : Prop :=
  ∀ (l : location) (c : cell) (v : value),
    Value_location l ∈ vs ->
    lookup l h = Some c ->
    v ∈ values_of_cell c ->
    P v.

(* [exec_prim_preserves_statement] for the value, with the property asked
   of the cells that the arguments name and not of every location. A
   primitive of the heap is left out: its value is a fresh location or
   unit ([exec_prim_adds_statement]). *)
Definition exec_prim_preserves_given_statement : Prop :=
  ∀ (P : value -> Prop) (statics : static_env) (h h' : heap) (p : prim)
    (vs : list value) (v : value),
    holds_of_numbers P ->
    holds_of_blocks P ->
    holds_of_arrays P ->
    holds_in_static_blocks statics P ->
    holds_in_static_arrays statics P ->
    (∀ q : heap_primitive, p <> Heap q) ->
    (∀ arg : value, arg ∈ vs -> P arg) ->
    heap_values_all_given P h vs ->
    exec_prim statics h p vs = Some (v, h') ->
    P v.

(* The two loads: their value is one that a cell holds, when their first
   argument is a location. *)
Definition prim_loads_cell (p : prim) : bool :=
  match p with
  | Unary (Block_load _ _ _) | Binary (Array_load _ _ _) => true
  | _ => false
  end.

(* If a load succeeds with a location as its first argument, its value is
   one of the values of the cell that the heap binds that location to. *)
Definition exec_prim_load_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (p : prim) (l : location)
    (rest : list value) (c : cell) (v : value),
    prim_loads_cell p = true ->
    lookup l h = Some c ->
    exec_prim statics h p (Value_location l :: rest) = Some (v, h') ->
    v ∈ values_of_cell c.

(* The cell with the value at one position replaced: the same
   mutability and tag, or the same kind, and as many values. There is
   none if the cell has no such position. *)
Definition cell_with (i : nat) (w : value) (c : cell) : option cell :=
  match c with
  | Cell_block mut tag fields =>
    let* fields' := replace_nth i w fields in
    Some (Cell_block mut tag fields')
  | Cell_array kind elements =>
    let* elements' := replace_nth i w elements in
    Some (Cell_array kind elements')
  end.

(* Each value of the cell after is the new value or a value of the
   cell before. *)
Definition cell_with_values_statement : Prop :=
  ∀ (i : nat) (w : value) (c c' : cell) (v : value),
    cell_with i w c = Some c' ->
    v ∈ values_of_cell c' ->
    v = w ∨ v ∈ values_of_cell c.

(* A primitive of the heap adds one entry in front of the heap. An
   allocation binds the fresh location to a cell whose values are the
   arguments, in order, and its value is that location. A write binds
   the location that is its first argument to its cell with one value
   replaced by the last argument, and its value is unit. *)
Definition exec_prim_adds_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (q : heap_primitive)
    (vs : list value) (v : value),
    exec_prim statics h (Heap q) vs = Some (v, h') ->
    (∃ c : cell,
      values_of_cell c = vs
      ∧ v = Value_location (fresh_location h)
      ∧ h' = (fresh_location h, c) :: h)
    ∨ (∃ (l : location) (rest : list value) (new : value) (c c' : cell)
         (i : nat),
        vs = Value_location l :: rest ++ [new]
        ∧ lookup l h = Some c
        ∧ cell_with i new c = Some c'
        ∧ v = unit_value
        ∧ h' = (l, c') :: h).

(* The two heaps bind the same locations, entry for entry, and the cells
   that the arguments name are alike: [heap_alike] asked only of the
   entry that [lookup] finds for each location among the arguments. *)
Definition heap_alike_given (R : value -> value -> Prop) (h h' : heap)
    (vs : list value) : Prop :=
  map fst h = map fst h'
  ∧ (∀ (l : location) (c : cell),
      Value_location l ∈ vs ->
      lookup l h = Some c ->
      ∃ c' : cell, lookup l h' = Some c' ∧ cell_alike R c c').

(* What one primitive has done to two heaps: nothing to either, or one
   entry in front of each, at the same location, with cells alike.
   [exec_prim_adds_statement] says which location it is: the fresh one,
   or the one that the first argument names. *)
Definition heap_alike_added (R : value -> value -> Prop) (h h1 h' h1' : heap)
    : Prop :=
  (h1 = h ∧ h1' = h')
  ∨ (∃ (l : location) (c c' : cell),
      h1 = (l, c) :: h ∧ h1' = (l, c') :: h' ∧ cell_alike R c c').

(* [exec_prim_related_statement] with the two heaps alike only where the
   arguments name a cell ([heap_alike_given]), and with the heaps after
   related by [heap_alike_added]. *)
Definition exec_prim_related_given_statement : Prop :=
  ∀ (R : value -> value -> Prop) (statics statics' : static_env)
    (h h' h1 : heap) (p : prim) (vs vs' : list value) (v : value),
    respects_observations R statics statics' ->
    relates_locations R ->
    heap_alike_given R h h' vs ->
    Forall2 R vs vs' ->
    exec_prim statics h p vs = Some (v, h1) ->
    ∃ (v' : value) (h1' : heap),
      exec_prim statics' h' p vs' = Some (v', h1')
      ∧ R v v'
      ∧ heap_alike_added R h h1 h' h1'.
