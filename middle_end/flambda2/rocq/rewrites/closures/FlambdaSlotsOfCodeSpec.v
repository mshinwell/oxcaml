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

(* A closure of code [d] in a value slot of every set with code [c] at [f].
   It is a property that a run keeps, where a test of the unit passes. The
   README.md of middle_end/flambda2/rocq/ explains the terms statement, step
   and run on its own. The proofs are in FlambdaSlotsOfCodeProofs.v, which
   needs no review.

   This file is to be reviewed: [sight_made] and [sets_seen], which
   read the sets of closures that a term makes with what is in sight
   where each is made; [sets_seen_give], the test;
   [state_slots_give], what the test gives of a state; and the
   statements.

   FlambdaSetsOfCodeSpec.v treats a slot given one symbol or constant; here
   the sets may give it different variables, each bound to a closure of [d].

   - In sight where a set is made ([closure_sight]) are the variables that
     a [Let] above binds to a closure that it makes, or to the projection
     of a function slot from a variable in sight ([sight_made]).
   - The test ([sets_seen_give]) asks that each set with [c] at [f] that
     the unit makes ([sets_seen]) gives [slot] a variable in sight that is
     a closure of the code [d].
   - Where the test passes, the state that the unit starts in, run on its
     own, has [state_slots_give] ([state_slots_give_initial_statement]), and
     a step keeps it ([state_slots_give_step_statement]).
     [state_slots_give_from_statement] starts from a static environment and
     continuations that have the property.
   - In such a state, a closure that a variable is bound to, at [f] of a
     set with [c] there, holds in [slot] a closure value of the code [d]
     ([closure_slot_gives_statement]), a closure of [d] under every static
     environment ([closure_value_of_statement]). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSetsOfCodeSpec
  FlambdaContextWhereSpec.
From OxCamlFlambda2 Require Import FlambdaSemanticsLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The closures in sight                                                    *)
(* ======================================================================== *)

(* A closure as it is seen where it is made: the function slot that it
   is at, and the code of the function slots of its set. *)
Definition closure_seen : Type :=
  (function_slot * list (function_slot * code_id))%type.

(* Its code: that of the function slot that it is at. *)
Definition seen_code (seen : closure_seen) : option code_id :=
  lookup (fst seen) (snd seen).

(* The variables in sight that are bound to closures. *)
Definition closure_sight : Type := finite_map closure_seen.

(* The closure, as seen, that a defining expression gives: for a set of one
   function, the closure at [unnamed_function_slot]; for a closure of a set,
   that closure; for the projection of a function slot from a variable in
   sight, the closure of the same set at the slot projected to. *)
Definition sight_made (known : closure_sight) (d : named)
    : option closure_seen :=
  match d with
  | Set_of_closures code _ =>
    Some (unnamed_function_slot, [(unnamed_function_slot, code)])
  | Closure_of_set slot function_decls _ => Some (slot, function_decls)
  | Project_function_slot _ move_to (Var closure) =>
    match lookup closure known with
    | Some (_, function_decls) => Some (move_to, function_decls)
    | None => None
    end
  | Project_function_slot _ _ (Symbol _ | Const _) | Simple _ | Prim _ _
  | Project_value_slot _ _ | Project_value_slot_from _ _ _ =>
    None
  end.

(* What is in sight in the body of a [Let] of [x]: [x], if its defining
   expression gives a closure seen, and what is in sight at the [Let] less
   [x]. *)
Definition sight_under_let (known : closure_sight) (x : variable)
    (d : named) : closure_sight :=
  match sight_made known d with
  | Some seen => (x, seen) :: unbind x known
  | None => unbind x known
  end.

(* [known] less the variables [xs], which are bound again. *)
Fixpoint sight_without (xs : list variable) (known : closure_sight)
    : closure_sight :=
  match xs with
  | [] => known
  | x :: xs => sight_without xs (unbind x known)
  end.

(* The code of the closure in sight that a simple is, if it is a
   variable in sight. *)
Definition simple_seen_code (known : closure_sight) (a : simple)
    : option code_id :=
  match a with
  | Var x =>
    match lookup x known with
    | Some seen => seen_code seen
    | None => None
    end
  (* CR-someday mshinwell: [simple_seen_code] gives [None] for a symbol. A
     set with [c] at [f] therefore fails the test if it gives [slot] a
     symbol, even one bound to a static closure of the code [d]. *)
  | Symbol _ | Const _ => None
  end.

(* ======================================================================== *)
(* The sets of closures that a term makes, as they are seen                 *)
(* ======================================================================== *)

(* A set of closures as a term makes it and as it is seen there: the
   code of its function slots and, for each of its value slots, the
   code of the closure in sight that it gives the slot, if it gives it
   one. *)
Definition set_seen : Type :=
  (list (function_slot * code_id) * list (value_slot * option code_id))%type.

Definition slots_seen (known : closure_sight)
    (value_slots : list (value_slot * simple))
    : list (value_slot * option code_id) :=
  map (fun '(slot, a) => (slot, simple_seen_code known a)) value_slots.

(* The set that a defining expression, or a static constant, makes
   (FlambdaSetsOfCodeSpec.named_sets_made,
   FlambdaSetsOfCodeSpec.static_const_sets_made), seen with what is in
   sight there. *)
Definition named_sets_seen (known : closure_sight) (d : named)
    : list set_seen :=
  match d with
  | Set_of_closures code value_slots =>
    [([(unnamed_function_slot, code)], slots_seen known value_slots)]
  | Closure_of_set _ function_decls value_slots =>
    [(function_decls, slots_seen known value_slots)]
  | Simple _ | Prim _ _ | Project_value_slot _ _
  | Project_value_slot_from _ _ _ | Project_function_slot _ _ _ =>
    []
  end.

Definition static_const_sets_seen (known : closure_sight)
    (const : static_const) : list set_seen :=
  match const with
  | Static_const_set_of_closures code value_slots =>
    [([(unnamed_function_slot, code)], slots_seen known value_slots)]
  | Static_const_closure_of_set _ _ function_decls value_slots =>
    [(function_decls, slots_seen known value_slots)]
  | Static_const_block _ _ | Static_const_boxed_number _
  | Static_const_immutable_string _
  | Static_const_immutable_value_array _ =>
    []
  end.

(* All the sets that an expression makes, in handlers and code too
   (FlambdaSetsOfCodeSpec.sets_made), each with what is in sight where it is
   made. A [Let] updates what is in sight by [sight_under_let]; a
   [Let_set_of_closures] and the parameters of a handler take their
   variables out of sight; nothing is in sight where the body of code
   starts. *)
Fixpoint sets_seen (known : closure_sight) (e : expr) : list set_seen :=
  match e with
  | Let x _ d body =>
    named_sets_seen known d ++ sets_seen (sight_under_let known x d) body
  | Let_set_of_closures bound_vars function_decls value_slots body =>
    (function_decls, slots_seen known value_slots)
    :: sets_seen (sight_without bound_vars known) body
  | Let_static bindings body =>
    flat_map (binding_sets_seen known) bindings ++ sets_seen known body
  | Let_cont_non_recursive _ h body =>
    handler_sets_seen known h ++ sets_seen known body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(_, h) => handler_sets_seen known h) handlers
    ++ sets_seen known body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with handler_sets_seen (known : closure_sight) (h : continuation_handler)
    : list set_seen :=
  match h with
  | Handler params _ handler => sets_seen (sight_without params known) handler
  end
with binding_sets_seen (known : closure_sight) (binding : static_binding)
    : list set_seen :=
  match binding with
  | Bind_code _ c => code_sets_seen c
  | Bind_deleted_code _ => []
  | Bind_symbol _ const => static_const_sets_seen known const
  end
with code_sets_seen (c : code) : list set_seen :=
  match c with
  | Code _ _ _ _ _ body => sets_seen [] body
  end.

(* ======================================================================== *)
(* The test                                                                 *)
(* ======================================================================== *)

(* The set gives [slot] a closure in sight of the code [d]. *)
Definition set_seen_gives (slot : value_slot) (d : code_id) (set : set_seen)
    : bool :=
  match lookup slot (snd set) with
  | Some (Some code) => Pos.eqb code d
  | Some None | None => false
  end.

(* The test: each of the sets with [c] at [f] gives [slot] a closure in
   sight of the code [d]. *)
Definition sets_seen_give (c : code_id) (f : function_slot)
    (slot : value_slot) (d : code_id) (seen : list set_seen) : bool :=
  forallb
    (fun set => negb (has_code_at c f (fst set)) || set_seen_gives slot d set)
    seen.

(* ======================================================================== *)
(* What the test gives of a state                                           *)
(* ======================================================================== *)

(* A closure value as it is seen: the function slot that it is at and
   the code of the function slots of its set, as [closure_in_set] gives
   them. A symbol is not a closure value, whatever it is bound to. *)
Definition closure_value_seen (v : value) : option closure_seen :=
  match v with
  | Value_closure code _ =>
    Some (unnamed_function_slot, [(unnamed_function_slot, code)])
  | Value_closure_of_set slot function_decls _ =>
    let* _ := lookup slot function_decls in
    Some (slot, function_decls)
  | Value_const _ | Value_symbol _ | Value_block _ _
  | Value_immutable_array _ | Value_boxed_number _ | Value_location _
  | Value_partial_application _ _ _ =>
    None
  end.

(* The value is a closure value of the code [d]. *)
Definition value_is_closure_of (d : code_id) (v : value) : bool :=
  match closure_value_seen v with
  | Some seen =>
    match seen_code seen with
    | Some code => Pos.eqb code d
    | None => false
    end
  | None => false
  end.

(* What is in sight holds of [vars]: each variable in sight is bound in
   [vars] to a closure value that is seen as [known] says. *)
Definition sight_holds (known : closure_sight) (vars : env) : Prop :=
  ∀ (x : variable) (seen : closure_seen),
    lookup x known = Some seen ->
    ∃ v : value, lookup x vars = Some v ∧ closure_value_seen v = Some seen.

(* If the set of a closure, with the values [slot_values] of its value
   slots, has [c] at [f], it holds in [slot] a closure value of the code
   [d]. Nothing is asked of another set. *)
Definition set_held_gives (c : code_id) (f : function_slot)
    (slot : value_slot) (d : code_id)
    (function_decls : list (function_slot * code_id))
    (slot_values : list (value_slot * value)) : bool :=
  negb (has_code_at c f function_decls)
  || match lookup slot slot_values with
     | Some v => value_is_closure_of d v
     | None => false
     end.

(* Every closure in the value, including those in value slots, fields of
   blocks and partial applications, passes [set_held_gives] (as in
   [value_sets_have]). A symbol passes whatever it is bound to:
   [allocated_slots_give] asks it of what the symbol is bound to. *)
Fixpoint value_slots_give (c : code_id) (f : function_slot)
    (slot : value_slot) (d : code_id) (v : value) : bool :=
  match v with
  | Value_const _ | Value_symbol _ | Value_boxed_number _ | Value_location _ =>
    true
  | Value_closure code slot_values =>
    set_held_gives c f slot d [(unnamed_function_slot, code)] slot_values
    && forallb (fun '(_, contents) => value_slots_give c f slot d contents)
         slot_values
  | Value_closure_of_set _ function_decls slot_values =>
    set_held_gives c f slot d function_decls slot_values
    && forallb (fun '(_, contents) => value_slots_give c f slot d contents)
         slot_values
  | Value_block _ fields | Value_immutable_array fields =>
    forallb (value_slots_give c f slot d) fields
  | Value_partial_application callee args _ =>
    value_slots_give c f slot d callee
    && forallb (value_slots_give c f slot d) args
  end.

Definition allocated_slots_give (c : code_id) (f : function_slot)
    (slot : value_slot) (d : code_id) (allocated : statically_allocated_value)
    : bool :=
  match allocated with
  | Static_closure code slot_values =>
    set_held_gives c f slot d [(unnamed_function_slot, code)] slot_values
    && forallb (fun '(_, contents) => value_slots_give c f slot d contents)
         slot_values
  | Static_closure_of_set _ _ function_decls slot_values =>
    set_held_gives c f slot d function_decls slot_values
    && forallb (fun '(_, contents) => value_slots_give c f slot d contents)
         slot_values
  | Static_block _ fields => forallb (value_slots_give c f slot d) fields
  | Static_immutable_array elements =>
    forallb (value_slots_give c f slot d) elements
  | Static_boxed_number contents => value_slots_give c f slot d contents
  | Static_string _ | Static_imported _ => true
  end.

(* An expression run under [vars] makes sets that pass the test, seen
   under some sight that holds of [vars]. *)
Definition expr_slots_give (c : code_id) (f : function_slot)
    (slot : value_slot) (d : code_id) (vars : env) (e : expr) : Prop :=
  ∃ known : closure_sight,
    sight_holds known vars
    ∧ sets_seen_give c f slot d (sets_seen known e) = true.

(* The handlers that a continuation keeps make sets that pass the test,
   seen under some sight that holds of the variables that it keeps, and so
   do the continuations that it keeps. What is left of an over-application
   keeps no term: it passes when the two continuations that it keeps do. *)
Fixpoint cont_slots_give (c : code_id) (f : function_slot)
    (slot : value_slot) (d : code_id) (k : cont_value) : Prop :=
  match k with
  | Outer _ => True
  | Closure h vars conts recursive =>
    (∃ known : closure_sight,
       sight_holds known vars
       ∧ sets_seen_give c f slot d (handler_sets_seen known h) = true
       ∧ forallb
           (fun '(_, h) =>
              sets_seen_give c f slot d (handler_sets_seen known h))
           recursive
         = true)
    ∧ fold_right (fun kc acc => cont_slots_give c f slot d (snd kc) ∧ acc)
        True conts
  | Extra_args k' _ => cont_slots_give c f slot d k'
  | Over_application _ _ _ return_to exn_to =>
    cont_slots_give c f slot d return_to ∧ cont_slots_give c f slot d exn_to
  | Return_at _ return_to => cont_slots_give c f slot d return_to
  end.

Definition conts_slots_give (c : code_id) (f : function_slot)
    (slot : value_slot) (d : code_id) (conts : cont_env) : Prop :=
  fold_right (fun kc acc => cont_slots_give c f slot d (snd kc) ∧ acc) True
    conts.

(* The code that is bound makes sets that pass the test, seen with
   nothing in sight where its body starts. *)
Definition code_slots_give (c : code_id) (f : function_slot)
    (slot : value_slot) (d : code_id) (statics : static_env) : Prop :=
  ∀ (id : code_id) (code : code),
    lookup id (static_code statics) = Some code ->
    sets_seen_give c f slot d (code_sets_seen code) = true.

(* Every set with [c] at [f] that the state holds or may come to make
   holds in [slot] a closure value of the code [d]: the sets that its terms
   make (its expression, the handlers that its continuations keep, the code
   that is bound), and those of the closures in its values
   (FlambdaSemanticsLawsSpec.state_values_all). *)
Definition state_slots_give (c : code_id) (f : function_slot)
    (slot : value_slot) (d : code_id) (s : state) : Prop :=
  expr_slots_give c f slot d (state_vars s) (state_expr s)
  ∧ conts_slots_give c f slot d (state_conts s)
  ∧ code_slots_give c f slot d (state_statics s)
  ∧ state_values_all (fun _ v => value_slots_give c f slot d v = true)
      (fun _ allocated => allocated_slots_give c f slot d allocated = true) s.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* The state that a unit starts in, run on its own, has [state_slots_give]
   if the sets that the unit makes, seen with nothing in sight, pass the
   test. *)
Definition state_slots_give_initial_statement : Prop :=
  ∀ (c : code_id) (f : function_slot) (slot : value_slot) (d : code_id)
    (e : expr),
    sets_seen_give c f slot d (sets_seen [] e) = true ->
    state_slots_give c f slot d
      (State e [] [] empty_static_env empty_heap no_reads).

(* The same from a static environment that may bind something already,
   and with continuations. The theorem assumes that the code bound and the
   handlers that the continuations keep make sets that pass the test, and
   that the values they hold have the property. The heap is empty. *)
Definition state_slots_give_from_statement : Prop :=
  ∀ (c : code_id) (f : function_slot) (slot : value_slot) (d : code_id)
    (e : expr) (conts : cont_env) (statics : static_env),
    sets_seen_give c f slot d (sets_seen [] e) = true ->
    conts_slots_give c f slot d conts ->
    conts_values_all (fun v => value_slots_give c f slot d v = true) conts ->
    code_slots_give c f slot d statics ->
    Forall
      (fun binding => allocated_slots_give c f slot d (snd binding) = true)
      (static_values statics) ->
    state_slots_give c f slot d
      (State e [] conts statics empty_heap no_reads).

(* A step keeps [state_slots_give]. *)
Definition state_slots_give_step_statement : Prop :=
  ∀ (c : code_id) (f : function_slot) (slot : value_slot) (d : code_id),
    kept_by_step (state_slots_give c f slot d).

(* In a state that has [state_slots_give], a closure that a variable is
   bound to, at the function slot [f] of a set that has [c] there, holds in
   [slot] a closure value of the code [d]. The closure may be a symbol;
   what it holds in the slot is not. *)
Definition closure_slot_gives_statement : Prop :=
  ∀ (c : code_id) (f : function_slot) (slot : value_slot) (d : code_id)
    (s : state) (x : variable) (v : value)
    (function_decls : list (function_slot * code_id))
    (slot_values : list (value_slot * value)),
    state_slots_give c f slot d s ->
    lookup x (state_vars s) = Some v ->
    closure_in_set (state_statics s) v
    = Some (f, function_decls, slot_values) ->
    lookup f function_decls = Some c ->
    ∃ w : value,
      lookup slot slot_values = Some w ∧ value_is_closure_of d w = true.

(* A closure value of the code [d] is a closure of that code under
   every static environment. *)
Definition closure_value_of_statement : Prop :=
  ∀ (statics : static_env) (d : code_id) (w : value),
    value_is_closure_of d w = true ->
    ∃ slot_values : list (value_slot * value),
      closure_of statics w = Some (d, slot_values).
