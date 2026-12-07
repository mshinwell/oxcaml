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

(* Reading a value slot directly rather than through another closure.

   In the body of code, the projection of a value slot [d] from a closure
   held in the value slot [a] of a closure [x] whose code the body knows
   ([my_closure], or as FlambdaClosureOfCodeSpec.know_own_closures knows
   it) becomes the projection of a value slot [b] of [x], where every set
   with that code at the function slot of the projection of [a] gives [b]
   the simple that the closure in [a] was given for [d]
   ([sets_through_give]). Simplify simplifies the code of a set with the
   types of what the set puts in its value slots ([dacc_inside_function]
   in simplify/simplify_set_of_closures.ml).

   This file is to be reviewed: [made_under_let] and what it is made
   of, which say what is in sight and what is forgotten; [sets_through]
   and [sets_through_give], the test; [state_slots_through], what the
   test gives of a state; [read_through] and [through_under_let], the
   rewrite of one defining expression and what it remembers;
   [read_slots_through]; [know_own_closures_through], which ends the
   Rocq round FlambdaValidateSpec.normalise_lifted_round_own where
   [own] is set; and the statements.

   A variable is in sight where a [Let] above bound it to a closure that it
   made, until it is bound again; a slot of it is known with its simple
   until a variable of that simple is bound again ([made_under_let]). The
   test sees every set of the unit, in handlers and code ([sets_through]).

   In a run of a unit that passes the test, the two value slots hold one
   value ([projection_through_statement]). [read_slots_through] rewrites
   the term before of a unit whose groups bind their static sets whole
   (FlambdaClosureOfCodeSpec.groups_whole); what it gives refines the
   unit run on its own, from its imports and followed by observers; it
   keeps scope and commutes with renaming, as does
   [know_own_closures_through]. The README.md of middle_end/flambda2/rocq/
   explains these terms; the proofs, in FlambdaSlotsThroughProofs.v, need
   no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec FlambdaNominalSpec
  FlambdaNormaliseSpec FlambdaUnusedStaticsSpec FlambdaKnownSlotsSpec
  FlambdaSetsOfCodeSpec FlambdaSlotsOfCodeSpec FlambdaContextWhereSpec
  FlambdaClosureOfCodeSpec.
From OxCamlFlambda2 Require Import FlambdaImportsSpec FlambdaObserversSpec.
From OxCamlFlambda2 Require Import FlambdaSemanticsLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The closures in sight, with what their value slots were given            *)
(* ======================================================================== *)

(* A closure in sight: the value slots of its set as the [Let] listed
   them, each with the simple that the [Let] gave it, or [None] where that
   is forgotten. A forgotten slot keeps its place in the list, since a
   slot is looked up by the first of its name. *)
Definition made_seen : Type := list (value_slot * option simple).

(* The variables in sight, each bound by a [Let] above to a closure that
   the [Let] made. *)
Definition made_sight : Type := finite_map made_seen.

(* What a defining expression gives the value slots of the set that it
   makes, if it makes one. *)
Definition slots_made (d : named) : option made_seen :=
  match d with
  | Set_of_closures _ value_slots | Closure_of_set _ _ value_slots =>
    Some (map_values Some value_slots)
  | Simple _ | Prim _ _ | Project_value_slot _ _
  | Project_value_slot_from _ _ _ | Project_function_slot _ _ _ =>
    None
  end.

(* What is still known of a value slot once [x] is bound again:
   nothing, if it was given [Var x]. *)
Definition forget_simple (x : variable) (given : option simple)
    : option simple :=
  match given with
  | Some s => if var_in_simple x s then None else Some s
  | None => None
  end.

(* What is still known of a closure once [x] is bound again: nothing
   of the value slots that were given [Var x]. *)
Definition forget_in_made (x : variable) (made : made_seen) : made_seen :=
  map_values (forget_simple x) made.

(* What is in sight once [x] is bound again: not [x], and of the other
   variables nothing of the value slots that were given [Var x]. *)
Definition made_without (x : variable) (known : made_sight) : made_sight :=
  map_values (forget_in_made x) (unbind x known).

(* The same of several variables, bound one after the other. *)
Fixpoint made_without_all (xs : list variable) (known : made_sight)
    : made_sight :=
  match xs with
  | [] => known
  | x :: xs => made_without_all xs (made_without x known)
  end.

(* What is in sight in the body of a [Let] of [x] to [d]: what was in
   sight, once [x] is bound again; and [x] itself if [d] makes a set, with
   the slots that [d] gave [Var x] forgotten, as they hold the old [x]. *)
Definition made_under_let (known : made_sight) (x : variable) (d : named)
    : made_sight :=
  match slots_made d with
  | Some made => (x, forget_in_made x made) :: made_without x known
  | None => made_without x known
  end.

(* ======================================================================== *)
(* The sets of closures that a term makes, as they are seen                 *)
(* ======================================================================== *)

(* What a set gives a value slot, seen where the set is made: the simple
   and, if that is a variable in sight, its closure as it is seen. *)
Definition slot_through_seen : Type := (simple * option made_seen)%type.

Definition simple_made_seen (known : made_sight) (s : simple)
    : option made_seen :=
  match s with
  | Var y => lookup y known
  | Symbol _ | Const _ => None
  end.

(* A set of closures as it is seen where it is made: the code at each of
   its function slots and what it gives each of its value slots. *)
Definition set_through : Type :=
  (list (function_slot * code_id)
   * list (value_slot * slot_through_seen))%type.

Definition slots_through (known : made_sight)
    (value_slots : list (value_slot * simple))
    : list (value_slot * slot_through_seen) :=
  map (fun '(slot, s) => (slot, (s, simple_made_seen known s))) value_slots.

(* The set that a defining expression, or a static constant, makes
   (FlambdaSetsOfCodeSpec.named_sets_made,
   FlambdaSetsOfCodeSpec.static_const_sets_made), seen with what is in
   sight there. *)
Definition named_sets_through (known : made_sight) (d : named)
    : list set_through :=
  match d with
  | Set_of_closures code value_slots =>
    [([(unnamed_function_slot, code)], slots_through known value_slots)]
  | Closure_of_set _ function_decls value_slots =>
    [(function_decls, slots_through known value_slots)]
  | Simple _ | Prim _ _ | Project_value_slot _ _
  | Project_value_slot_from _ _ _ | Project_function_slot _ _ _ =>
    []
  end.

Definition static_const_sets_through (known : made_sight)
    (const : static_const) : list set_through :=
  match const with
  | Static_const_set_of_closures code value_slots =>
    [([(unnamed_function_slot, code)], slots_through known value_slots)]
  | Static_const_closure_of_set _ _ function_decls value_slots =>
    [(function_decls, slots_through known value_slots)]
  | Static_const_block _ _ | Static_const_boxed_number _
  | Static_const_immutable_string _
  | Static_const_immutable_value_array _ =>
    []
  end.

(* All the sets that an expression makes, in handlers and in code too
   (FlambdaSetsOfCodeSpec.sets_made), each seen with what is in sight
   where it is made. A handler starts with what is in sight where it is
   defined, once its parameters are bound ([made_without_all]); the body
   of code starts with nothing. *)
Fixpoint sets_through (known : made_sight) (e : expr) : list set_through :=
  match e with
  | Let x _ d body =>
    named_sets_through known d ++ sets_through (made_under_let known x d) body
  | Let_set_of_closures bound_vars function_decls value_slots body =>
    (function_decls, slots_through known value_slots)
    :: sets_through (made_without_all bound_vars known) body
  | Let_static bindings body =>
    flat_map (binding_sets_through known) bindings ++ sets_through known body
  | Let_cont_non_recursive _ h body =>
    handler_sets_through known h ++ sets_through known body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(_, h) => handler_sets_through known h) handlers
    ++ sets_through known body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with handler_sets_through (known : made_sight) (h : continuation_handler)
    : list set_through :=
  match h with
  | Handler params _ handler =>
    sets_through (made_without_all params known) handler
  end
with binding_sets_through (known : made_sight) (binding : static_binding)
    : list set_through :=
  match binding with
  | Bind_code _ c => code_sets_through c
  | Bind_deleted_code _ => []
  | Bind_symbol _ const => static_const_sets_through known const
  end
with code_sets_through (c : code) : list set_through :=
  match c with
  | Code _ _ _ _ _ body => sets_through [] body
  end.

(* ======================================================================== *)
(* The test                                                                 *)
(* ======================================================================== *)

(* The set gives its value slot [a] a variable in sight, and the [Let]
   of that variable gave the slot [d] of its closure, not forgotten since,
   the simple that this set gives [b]. Each slot is the first of its name. *)
Definition set_through_gives (a b d : value_slot) (set : set_through)
    : bool :=
  match lookup a (snd set), lookup b (snd set) with
  | Some (_, Some made), Some (held, _) =>
    match lookup d made with
    | Some (Some inner) => same_simple inner held
    | Some None | None => false
    end
  | _, _ => false
  end.

(* Every set that has [c] at [f] passes [set_through_gives]. *)
Definition sets_through_give (c : code_id) (f : function_slot)
    (a b d : value_slot) (seen : list set_through) : bool :=
  forallb
    (fun set =>
       negb (has_code_at c f (fst set)) || set_through_gives a b d set)
    seen.

(* ======================================================================== *)
(* What the test gives of a state                                           *)
(* ======================================================================== *)

(* The values of the value slots of a closure value. A symbol is not a
   closure value, whatever it is bound to. *)
Definition closure_value_slots (v : value)
    : option (list (value_slot * value)) :=
  match v with
  | Value_closure _ slot_values | Value_closure_of_set _ _ slot_values =>
    Some slot_values
  | Value_const _ | Value_symbol _ | Value_block _ _
  | Value_immutable_array _ | Value_boxed_number _ | Value_location _
  | Value_partial_application _ _ _ =>
    None
  end.

(* A sight holds of the variables when each variable in sight is bound
   to a closure value, and each value slot known of it holds the value
   that its simple has under the variables. *)
Definition made_sight_holds (known : made_sight) (vars : env) : Prop :=
  ∀ (y : variable) (made : made_seen),
    lookup y known = Some made ->
    ∃ (v : value) (slot_values : list (value_slot * value)),
      lookup y vars = Some v
      ∧ closure_value_slots v = Some slot_values
      ∧ ∀ (slot : value_slot) (s : simple),
          lookup slot made = Some (Some s) ->
          ∃ w : value,
            lookup slot slot_values = Some w ∧ eval_simple vars s = Some w.

(* A set with [c] at [f], given the values of its value slots, holds in
   [a] a closure value that holds in [d] the value that the set holds in
   [b]. *)
Definition set_held_through (c : code_id) (f : function_slot)
    (a b d : value_slot) (function_decls : list (function_slot * code_id))
    (slot_values : list (value_slot * value)) : Prop :=
  has_code_at c f function_decls = true ->
  ∃ (inner : value) (inner_slots : list (value_slot * value)) (w : value),
    lookup a slot_values = Some inner
    ∧ closure_value_slots inner = Some inner_slots
    ∧ lookup d inner_slots = Some w
    ∧ lookup b slot_values = Some w.

(* Every closure in the value, through value slots, fields of blocks and
   arrays and partial applications, passes [set_held_through] (as
   FlambdaSlotsOfCodeSpec.value_slots_give). A symbol passes whatever it
   is bound to: that is asked where it is bound
   ([allocated_slots_through]). *)
Fixpoint value_slots_through (c : code_id) (f : function_slot)
    (a b d : value_slot) (v : value) : Prop :=
  match v with
  | Value_const _ | Value_symbol _ | Value_boxed_number _ | Value_location _ =>
    True
  | Value_closure code slot_values =>
    set_held_through c f a b d [(unnamed_function_slot, code)] slot_values
    ∧ fold_right
        (fun contents acc =>
           value_slots_through c f a b d (snd contents) ∧ acc)
        True slot_values
  | Value_closure_of_set _ function_decls slot_values =>
    set_held_through c f a b d function_decls slot_values
    ∧ fold_right
        (fun contents acc =>
           value_slots_through c f a b d (snd contents) ∧ acc)
        True slot_values
  | Value_block _ fields | Value_immutable_array fields =>
    fold_right (fun field acc => value_slots_through c f a b d field ∧ acc)
      True fields
  | Value_partial_application callee args _ =>
    value_slots_through c f a b d callee
    ∧ fold_right (fun arg acc => value_slots_through c f a b d arg ∧ acc)
        True args
  end.

Definition values_slots_through (c : code_id) (f : function_slot)
    (a b d : value_slot) (vs : list value) : Prop :=
  fold_right (fun v acc => value_slots_through c f a b d v ∧ acc) True vs.

Definition allocated_slots_through (c : code_id) (f : function_slot)
    (a b d : value_slot) (allocated : statically_allocated_value) : Prop :=
  match allocated with
  | Static_closure code slot_values =>
    set_held_through c f a b d [(unnamed_function_slot, code)] slot_values
    ∧ values_slots_through c f a b d (map snd slot_values)
  | Static_closure_of_set _ _ function_decls slot_values =>
    set_held_through c f a b d function_decls slot_values
    ∧ values_slots_through c f a b d (map snd slot_values)
  | Static_block _ fields => values_slots_through c f a b d fields
  | Static_immutable_array elements =>
    values_slots_through c f a b d elements
  | Static_boxed_number contents => value_slots_through c f a b d contents
  | Static_string _ | Static_imported _ => True
  end.

(* An expression that runs under the variables [vars] makes sets that
   pass the test, seen under some sight that holds of [vars]. *)
Definition expr_slots_through (c : code_id) (f : function_slot)
    (a b d : value_slot) (vars : env) (e : expr) : Prop :=
  ∃ known : made_sight,
    made_sight_holds known vars
    ∧ sets_through_give c f a b d (sets_through known e) = true.

(* The handlers that a continuation keeps make sets that pass the test,
   under some sight that holds of the variables that it keeps, and so do
   the continuations that it keeps
   (as FlambdaSlotsOfCodeSpec.cont_slots_give). *)
Fixpoint cont_slots_through (c : code_id) (f : function_slot)
    (a b d : value_slot) (k : cont_value) : Prop :=
  match k with
  | Outer _ => True
  | Closure h vars conts recursive =>
    (∃ known : made_sight,
       made_sight_holds known vars
       ∧ sets_through_give c f a b d (handler_sets_through known h) = true
       ∧ forallb
           (fun '(_, h) =>
              sets_through_give c f a b d (handler_sets_through known h))
           recursive
         = true)
    ∧ fold_right
        (fun kc acc => cont_slots_through c f a b d (snd kc) ∧ acc)
        True conts
  | Extra_args k' _ => cont_slots_through c f a b d k'
  | Over_application _ _ _ return_to exn_to =>
    cont_slots_through c f a b d return_to
    ∧ cont_slots_through c f a b d exn_to
  | Return_at _ return_to => cont_slots_through c f a b d return_to
  end.

Definition conts_slots_through (c : code_id) (f : function_slot)
    (a b d : value_slot) (conts : cont_env) : Prop :=
  fold_right (fun kc acc => cont_slots_through c f a b d (snd kc) ∧ acc) True
    conts.

(* The code that is bound makes sets that pass the test, seen with
   nothing in sight where its body starts. *)
Definition code_slots_through (c : code_id) (f : function_slot)
    (a b d : value_slot) (statics : static_env) : Prop :=
  ∀ (id : code_id) (code : code),
    lookup id (static_code statics) = Some code ->
    sets_through_give c f a b d (code_sets_through code) = true.

(* What the test gives of a state: every set with [c] at [f] that the
   state holds or may make holds in [a] a closure value that holds in [d]
   what the set holds in [b]. This covers the sets that its terms make
   and the closures in its values
   (FlambdaSemanticsLawsSpec.state_values_all). *)
Definition state_slots_through (c : code_id) (f : function_slot)
    (a b d : value_slot) (s : state) : Prop :=
  expr_slots_through c f a b d (state_vars s) (state_expr s)
  ∧ conts_slots_through c f a b d (state_conts s)
  ∧ code_slots_through c f a b d (state_statics s)
  ∧ state_values_all (fun _ v => value_slots_through c f a b d v)
      (fun _ allocated => allocated_slots_through c f a b d allocated) s.

(* ======================================================================== *)
(* The rewrite of the body of code                                          *)
(* ======================================================================== *)

(* The value slot [b] for which the sets with [c] at [f] pass the test at
   [a], [b] and [d]: the first value slot of the first such set at which
   every such set passes the test, if there is one. *)
Definition slot_through (seen : list set_through) (c : code_id)
    (f : function_slot) (a d : value_slot) : option value_slot :=
  match find (fun set => has_code_at c f (fst set)) seen with
  | Some set =>
    option_map fst
      (find (fun entry => sets_through_give c f a (fst entry) d seen)
         (snd set))
  | None => None
  end.

(* The variables that a [Let] bound to the projection of a value slot
   from a variable, each with that variable, the function slot that the
   projection names and the value slot. *)
Definition projections : Type :=
  finite_map (variable * function_slot * value_slot).

(* What is remembered once [x] is bound again: nothing of [x], and
   nothing that was projected from the old [x]. *)
Definition through_without (x : variable) (through : projections)
    : projections :=
  filter (fun entry => negb (Pos.eqb x (fst (fst (snd entry)))))
    (unbind x through).

Fixpoint through_without_all (xs : list variable) (through : projections)
    : projections :=
  match xs with
  | [] => through
  | x :: xs => through_without_all xs (through_without x through)
  end.

(* What is remembered in the body of a [Let] of [x] to [d]: what was,
   once [x] is bound again, and [x] if [d] projects a value slot, naming
   a function slot, from another variable. A projection from [x] itself
   is not remembered: the [x] bound is not the [x] read. *)
Definition through_under_let (through : projections) (x : variable)
    (d : named) : projections :=
  match d with
  | Project_value_slot_from f a (Var from) =>
    if Pos.eqb from x then through_without x through
    else (x, (from, f, a)) :: through_without x through
  | Project_value_slot_from _ _ (Symbol _ | Const _) | Simple _ | Prim _ _
  | Set_of_closures _ _ | Closure_of_set _ _ _ | Project_value_slot _ _
  | Project_function_slot _ _ _ =>
    through_without x through
  end.

(* A projection of the value slot [d] from a variable remembered as the
   projection of [a] from a variable [x] known to be a closure of the
   code [c] becomes the projection, from [x] and naming the function slot
   of the first projection, of the slot that [slot_through] finds. *)
Definition read_through (seen : list set_through) (known : closure_codes)
    (through : projections) (d : named) : named :=
  match d with
  | Project_value_slot_from _ slot (Var y) =>
    match lookup y through with
    | Some (x, f, a) =>
      match lookup x known with
      | Some c =>
        match slot_through seen c f a slot with
        | Some b => Project_value_slot_from f b (Var x)
        | None => d
        end
      | None => d
      end
    | None => d
    end
  | Project_value_slot_from _ _ (Symbol _ | Const _) | Simple _ | Prim _ _
  | Set_of_closures _ _ | Closure_of_set _ _ _ | Project_value_slot _ _
  | Project_function_slot _ _ _ =>
    d
  end.

(* The rewrite of the body of code. What is known of the variables is as
   in the second pass of FlambdaClosureOfCodeSpec.know_own_closures
   ([codes_under_read]), computed from the defining expressions before
   the rewrite. *)
(* CR-someday mshinwell: [know_through_in_body] skips at most one intervening
   closure per projection: it does not rewrite the replacement. *)
Fixpoint know_through_in_body (sets : list set_made) (codes : list set_seen)
    (seen : list set_through) (known : closure_codes)
    (through : projections) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind (read_through seen known through d)
      (know_through_in_body sets codes seen
         (codes_under_read sets codes known x d)
         (through_under_let through x d) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (know_through_in_body sets codes seen (forget_code_vars xs known)
         (through_without_all xs through) body)
  | Let_static bindings body =>
    Let_static bindings
      (know_through_in_body sets codes seen known through body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k
      (know_through_in_handler sets codes seen known through h)
      (know_through_in_body sets codes seen known through body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map
         (fun '(k, h) =>
            (k, know_through_in_handler sets codes seen known through h))
         handlers)
      (know_through_in_body sets codes seen known through body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with know_through_in_handler (sets : list set_made) (codes : list set_seen)
    (seen : list set_through) (known : closure_codes)
    (through : projections) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (know_through_in_body sets codes seen (forget_code_vars params known)
         (through_without_all params through) handler)
  end.

(* The code [id], as in FlambdaClosureOfCodeSpec.know_slots_in_code: in
   its body [my_closure] is known to be a closure of [id], unless the code
   is a stub, [my_closure] is one of its parameters, or the code says that
   [my_closure] is not used. Nothing is remembered where the body starts. *)
Definition know_through_in_code (sets : list set_made)
    (codes : list set_seen) (seen : list set_through) (id : code_id)
    (c : code) : code :=
  match c with
  | Code params my_closure ret exn metadata body =>
    if
      cm_is_stub metadata || among my_closure params
      || negb (cm_is_my_closure_used metadata)
    then c
    else
      Code params my_closure ret exn metadata
        (know_through_in_body sets codes seen [(my_closure, id)] [] body)
  end.

Definition know_through_in_binding (sets : list set_made)
    (codes : list set_seen) (seen : list set_through)
    (binding : static_binding) : static_binding :=
  match binding with
  | Bind_code id c => Bind_code id (know_through_in_code sets codes seen id c)
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end.

(* Every piece of code that the expression binds, in handlers too, but
   not the code that a body of code binds. *)
Fixpoint know_code_through (sets : list set_made) (codes : list set_seen)
    (seen : list set_through) (e : expr) {struct e} : expr :=
  match e with
  | Let x kind d body => Let x kind d (know_code_through sets codes seen body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (know_code_through sets codes seen body)
  | Let_static bindings body =>
    Let_static (map (know_through_in_binding sets codes seen) bindings)
      (know_code_through sets codes seen body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (know_code_through_in_handler sets codes seen h)
      (know_code_through sets codes seen body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map
         (fun '(k, h) => (k, know_code_through_in_handler sets codes seen h))
         handlers)
      (know_code_through sets codes seen body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with know_code_through_in_handler (sets : list set_made)
    (codes : list set_seen) (seen : list set_through)
    (h : continuation_handler) {struct h} : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (know_code_through sets codes seen handler)
  end.

(* The rewrite of a unit whose groups bind their static sets whole, from
   the sets that it makes: as made, as FlambdaSlotsOfCodeSpec.sets_seen
   sees them, for what is known of a value slot, and as [sets_through]
   sees them, for the test. Any other unit is left as it is. *)
Definition read_slots_through (e : expr) : expr :=
  if groups_whole e
  then know_code_through (sets_made e) (sets_seen [] e) (sets_through [] e) e
  else e.

(* ======================================================================== *)
(* The statements: the fact                                                 *)
(* ======================================================================== *)

(* The state that a unit starts in, run on its own, has
   [state_slots_through] where the sets that the unit makes pass the
   test. *)
Definition state_slots_through_initial_statement : Prop :=
  ∀ (c : code_id) (f : function_slot) (a b d : value_slot) (e : expr),
    sets_through_give c f a b d (sets_through [] e) = true ->
    state_slots_through c f a b d
      (State e [] [] empty_static_env empty_heap no_reads).

(* The same with an empty heap, from continuations and a static
   environment whose code and handlers make sets that pass the test, and
   whose values pass [value_slots_through] and [allocated_slots_through]. *)
Definition state_slots_through_from_statement : Prop :=
  ∀ (c : code_id) (f : function_slot) (a b d : value_slot) (e : expr)
    (conts : cont_env) (statics : static_env),
    sets_through_give c f a b d (sets_through [] e) = true ->
    conts_slots_through c f a b d conts ->
    conts_values_all (value_slots_through c f a b d) conts ->
    code_slots_through c f a b d statics ->
    Forall
      (fun binding => allocated_slots_through c f a b d (snd binding))
      (static_values statics) ->
    state_slots_through c f a b d
      (State e [] conts statics empty_heap no_reads).

(* A step keeps [state_slots_through]. *)
Definition state_slots_through_step_statement : Prop :=
  ∀ (c : code_id) (f : function_slot) (a b d : value_slot),
    kept_by_step (state_slots_through c f a b d).

(* A [Let] keeps a sight that holds: where the defining expression has a
   value, what [made_under_let] gives holds of the variables with the
   variable of the [Let] bound to that value, whether or not it was bound
   before. *)
Definition made_sight_holds_under_let_statement : Prop :=
  ∀ (statics : static_env) (known : made_sight) (vars : env) (x : variable)
    (d : named) (v : value),
    made_sight_holds known vars ->
    eval_named statics vars d = Some v ->
    made_sight_holds (made_under_let known x d) ((x, v) :: vars).

(* In a state that passes [state_slots_through], a closure that a
   variable is bound to, at [f] of a set with [c] there, holds in [a] a
   closure value that holds in [d] what the closure holds in [b]. The
   closure may be a symbol; what it holds in [a] is not. *)
Definition closure_slot_through_statement : Prop :=
  ∀ (c : code_id) (f : function_slot) (a b d : value_slot) (s : state)
    (x : variable) (v : value)
    (function_decls : list (function_slot * code_id))
    (slot_values : list (value_slot * value)),
    state_slots_through c f a b d s ->
    lookup x (state_vars s) = Some v ->
    closure_in_set (state_statics s) v
    = Some (f, function_decls, slot_values) ->
    lookup f function_decls = Some c ->
    ∃ (inner : value) (inner_slots : list (value_slot * value)) (w : value),
      lookup a slot_values = Some inner
      ∧ closure_value_slots inner = Some inner_slots
      ∧ lookup d inner_slots = Some w
      ∧ lookup b slot_values = Some w.

(* So the two projections give one value: where, in such a state, the
   projection of [a] from that closure gives [inner] and that of [d] from
   [inner], naming any function slot, gives [w], the projection of [b]
   from the closure gives [w]. *)
Definition projection_through_statement : Prop :=
  ∀ (c : code_id) (f g : function_slot) (a b d : value_slot) (s : state)
    (x : variable) (v inner w : value)
    (function_decls : list (function_slot * code_id))
    (slot_values : list (value_slot * value)),
    state_slots_through c f a b d s ->
    lookup x (state_vars s) = Some v ->
    closure_in_set (state_statics s) v
    = Some (f, function_decls, slot_values) ->
    lookup f function_decls = Some c ->
    project_value_slot (state_statics s) f a v = Some inner ->
    project_value_slot (state_statics s) g d inner = Some w ->
    project_value_slot (state_statics s) f b v = Some w.

(* ======================================================================== *)
(* The statements: the rewrite                                              *)
(* ======================================================================== *)

(* Where the groups of a unit bind their static sets whole, the unit
   rewritten by [know_code_through], from sets that include those that it
   makes in the three ways that they are seen, refines the unit run on its
   own. *)
Definition know_code_through_program_refines_statement : Prop :=
  ∀ (sets : list set_made) (codes : list set_seen) (seen : list set_through)
    (e : expr),
    incl (sets_made e) sets ->
    incl (sets_seen [] e) codes ->
    incl (sets_through [] e) seen ->
    groups_whole e = true ->
    program_refines e (know_code_through sets codes seen e).

(* So [read_slots_through] of a unit refines the unit, run on its own.
   Exits compare closures by their contents and not by identity
   (decisions D1 and D2), and do not carry the static environment (D57). *)
(* CR-someday mshinwell: [read_slots_through] is stated on the machine without
   regions. On the machine of regions, the projection that it puts in place may
   read a closure whose region has ended. *)
Definition read_slots_through_program_refines_statement : Prop :=
  ∀ e : expr, program_refines e (read_slots_through e).

(* The same of the two run on their own from the same imports
   (FlambdaImportsSpec.unit_refines). *)
Definition read_slots_through_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (e : expr),
    unit_refines imports e (read_slots_through e).

(* The same of the two run from the static environment of the imports
   and from one environment of the observers of FlambdaObserversSpec.v,
   at the value slots given. *)
Definition read_slots_through_refines_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (slots : list value_slot)
    (conts : cont_env) (e : expr),
    observers slots conts ->
    refines (State e [] conts (imports_statics imports) empty_heap no_reads)
      (State (read_slots_through e) [] conts (imports_statics imports)
         empty_heap no_reads).

(* Where the code of the unit is closed, so is that of the result, and
   the variables and continuations free in the result are free in the
   unit. *)
Definition read_slots_through_names_statement : Prop :=
  ∀ e : expr,
    code_closed e = true ->
    code_closed (read_slots_through e) = true
    ∧ incl (free_variables_of_expr (read_slots_through e))
        (free_variables_of_expr e)
    ∧ incl (free_continuations_of_expr (read_slots_through e))
        (free_continuations_of_expr e).

(* The rewrite commutes with renaming. *)
Definition read_slots_through_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    read_slots_through (rename_expr r e) = rename_expr r (read_slots_through e).

(* ======================================================================== *)
(* With what else is known of the closures of the code of a unit            *)
(* ======================================================================== *)

(* FlambdaClosureOfCodeSpec.know_own_closures, then [read_slots_through]
   of its result. A round of the validation applies this where [own] is
   set (FlambdaValidateSpec.normalise_lifted_round_own). *)
Definition know_own_closures_through (e : expr) : expr :=
  read_slots_through (know_own_closures e).

(* The laws of the two, composed: the result refines the unit run on its
   own, from its imports and followed by observers; it keeps scope; and
   the pass commutes with renaming. *)
Definition know_own_closures_through_program_refines_statement : Prop :=
  ∀ e : expr, program_refines e (know_own_closures_through e).

Definition know_own_closures_through_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (e : expr),
    unit_refines imports e (know_own_closures_through e).

Definition know_own_closures_through_refines_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (slots : list value_slot)
    (conts : cont_env) (e : expr),
    observers slots conts ->
    refines (State e [] conts (imports_statics imports) empty_heap no_reads)
      (State (know_own_closures_through e) [] conts (imports_statics imports)
         empty_heap no_reads).

Definition know_own_closures_through_names_statement : Prop :=
  ∀ e : expr,
    code_closed e = true ->
    code_closed (know_own_closures_through e) = true
    ∧ incl (free_variables_of_expr (know_own_closures_through e))
        (free_variables_of_expr e)
    ∧ incl (free_continuations_of_expr (know_own_closures_through e))
        (free_continuations_of_expr e).

Definition know_own_closures_through_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    know_own_closures_through (rename_expr r e)
    = rename_expr r (know_own_closures_through e).

(* ======================================================================== *)
(* Examples                                                                 *)
(* ======================================================================== *)

(* The rewrite computed on small units. Each binds the code [inner_code]
   of a captured closure and the code [outer_code] of a closure that
   captures it, and makes closures of the two in different ways. In most,
   the body of [outer_code] projects [slot_a] of its closure and then
   [slot_d] of that. The last examples add [holder_code], whose body
   projects through the closure in [slot_a]. *)
Section Examples.

Let u : variable := 1%positive.
Let t : variable := 2%positive.
Let w : variable := 3%positive.
Let p : variable := 4%positive.
Let my_closure : variable := 5%positive.
Let y : variable := 6%positive.
Let z : variable := 7%positive.
Let q : variable := 8%positive.
Let h : variable := 9%positive.
Let ret : continuation := 1%positive.
Let exn : continuation := 2%positive.
Let done : continuation := 3%positive.
Let k : continuation := 4%positive.
Let inner_code : code_id := 1%positive.
Let outer_code : code_id := 2%positive.
Let maker_code : code_id := 3%positive.
Let holder_code : code_id := 4%positive.
Let slot_a : value_slot := 1%positive.
Let slot_b : value_slot := 2%positive.
Let slot_d : value_slot := 3%positive.
Let sym : symbol := 1%positive.
Let other_function_slot : function_slot := 2%positive.

Definition through_example_arity : arity := [Singleton Value].

Definition through_example_metadata : code_metadata :=
  make_code_metadata through_example_arity through_example_arity.

Definition through_example_seven : simple := Const (Tagged_immediate 7).

Definition through_example_eight : simple := Const (Tagged_immediate 8).

(* The code of the closure that is captured: it returns its
   argument. *)
Definition through_example_inner : code :=
  Code [p] my_closure ret exn through_example_metadata
    (Apply_cont (Apply_cont_expr ret [Var p] None)).

(* The projection of [slot_a] from [my_closure]. *)
Definition through_example_first : named :=
  Project_value_slot_from unnamed_function_slot slot_a (Var my_closure).

(* The projection of [slot_d] from the closure that [from] is bound to. *)
Definition through_example_read (from : variable) : named :=
  Project_value_slot_from unnamed_function_slot slot_d (Var from).

(* The projection of [slot_b] from [my_closure] itself. *)
Definition through_example_own : named :=
  Project_value_slot_from unnamed_function_slot slot_b (Var my_closure).

(* The code of the closure that captures: it binds [first] to [slot_a] of
   its closure and returns what [read] gives. *)
Definition through_example_outer (first : variable) (read : named) : code :=
  Code [p] my_closure ret exn through_example_metadata
    (Let first Value through_example_first
       (Let z Value read (Apply_cont (Apply_cont_expr ret [Var z] None)))).

(* A unit that binds the two pieces of code, the second as given, and
   goes on as [body]. *)
Definition through_example_unit (outer : code) (body : expr) : expr :=
  Let_static
    [Bind_code inner_code through_example_inner; Bind_code outer_code outer]
    body.

(* The unit whose second code projects [slot_d] from the closure in
   [slot_a], and the unit that projects [slot_b] of its own closure
   instead. *)
Definition through_example_before (body : expr) : expr :=
  through_example_unit
    (through_example_outer y (through_example_read y)) body.

Definition through_example_after (body : expr) : expr :=
  through_example_unit (through_example_outer y through_example_own) body.

(* A closure of the first code, or of the second, bound to [x] with the
   value slots given. *)
Definition through_example_make_inner (x : variable)
    (value_slots : list (value_slot * simple)) (body : expr) : expr :=
  Let x Value (Set_of_closures inner_code value_slots) body.

Definition through_example_make_outer (x : variable)
    (value_slots : list (value_slot * simple)) (body : expr) : expr :=
  Let x Value (Set_of_closures outer_code value_slots) body.

Definition through_example_done (x : variable) : expr :=
  Apply_cont (Apply_cont_expr done [Var x] None).

(* A closure [t] of the first code with [slot_d] given [in_d], and a
   closure [w] of the second with [slot_a] given [t] and [slot_b]
   given [in_b]. *)
Definition through_example_pair (in_d in_b : simple) (body : expr) : expr :=
  through_example_make_inner t [(slot_d, in_d)]
    (through_example_make_outer w [(slot_a, Var t); (slot_b, in_b)] body).

Definition through_example_let_seven (x : variable) (body : expr) : expr :=
  Let x Value (Simple through_example_seven) body.

(* The reads that are replaced. *)

(* The two value slots are given one variable. *)
Definition read_slots_through_reads_statement : Prop :=
  let body :=
    through_example_let_seven u
      (through_example_pair (Var u) (Var u) (through_example_done w))
  in
  read_slots_through (through_example_before body)
  = through_example_after body.

(* The two value slots are given one constant. *)
Definition read_slots_through_constant_statement : Prop :=
  let body :=
    through_example_pair through_example_seven through_example_seven
      (through_example_done w)
  in
  read_slots_through (through_example_before body)
  = through_example_after body.

(* The two value slots are given one symbol. *)
Definition read_slots_through_symbol_statement : Prop :=
  let body :=
    through_example_pair (Symbol sym) (Symbol sym) (through_example_done w)
  in
  read_slots_through (through_example_before body)
  = through_example_after body.

(* Two places make the closures, with a variable at one and a constant
   at the other: the simple need only be common at each place. *)
Definition read_slots_through_two_places_statement : Prop :=
  let body :=
    through_example_let_seven u
      (through_example_pair (Var u) (Var u)
         (through_example_pair through_example_eight through_example_eight
            (through_example_done w)))
  in
  read_slots_through (through_example_before body)
  = through_example_after body.

(* The second closure is made in a handler that has no parameter, and
   the variable is bound again before the handler is applied: the
   handler runs under the variables of the place where it is defined,
   where the variable is the one that the first closure was given. *)
Definition read_slots_through_handler_statement : Prop :=
  let body :=
    through_example_let_seven u
      (through_example_make_inner t [(slot_d, Var u)]
         (Let_cont_non_recursive k
            (Handler [] (make_handler_metadata [])
               (through_example_make_outer w
                  [(slot_a, Var t); (slot_b, Var u)]
                  (through_example_done w)))
            (Let u Value (Simple through_example_eight)
               (Apply_cont (Apply_cont_expr k [] None)))))
  in
  read_slots_through (through_example_before body)
  = through_example_after body.

(* The two closures are made in a loop from its parameter, which has
   another value each time round. *)
Definition read_slots_through_loop_statement : Prop :=
  let body :=
    Let_cont_recursive
      [(k,
        Handler [u] (make_handler_metadata [Value])
          (through_example_pair (Var u) (Var u)
             (Apply_cont (Apply_cont_expr k [Var w] None))))]
      (Apply_cont (Apply_cont_expr k [through_example_seven] None))
  in
  read_slots_through (through_example_before body)
  = through_example_after body.

(* The two closures are made in the body of code, of its parameter. *)
Definition read_slots_through_in_code_statement : Prop :=
  let unit (outer : code) : expr :=
    Let_static
      [Bind_code inner_code through_example_inner;
       Bind_code outer_code outer;
       Bind_code maker_code
         (Code [p] my_closure ret exn through_example_metadata
            (through_example_pair (Var p) (Var p)
               (Apply_cont (Apply_cont_expr ret [Var w] None))))]
      (Apply_cont (Apply_cont_expr done [] None))
  in
  read_slots_through
    (unit (through_example_outer y (through_example_read y)))
  = unit (through_example_outer y through_example_own).

(* The function slot that the replaced projection names, which the
   closure in [slot_a] is not at, is not looked at. This unit makes no
   call; [read_slots_through_other_function_slot_run_statement] makes one. *)
Definition read_slots_through_other_function_slot_statement : Prop :=
  let body :=
    through_example_let_seven u
      (through_example_pair (Var u) (Var u) (through_example_done w))
  in
  read_slots_through
    (through_example_unit
       (through_example_outer y
          (Project_value_slot_from other_function_slot slot_d (Var y)))
       body)
  = through_example_after body.

(* The reads that are left. In each of these the unit is what
   [read_slots_through] gives of it. *)

Definition through_example_left (body : expr) : Prop :=
  read_slots_through (through_example_before body)
  = through_example_before body.

(* The two value slots are given two simples, which have one value when
   the unit runs: the test compares the simples as they are written. *)
Definition read_slots_through_other_statement : Prop :=
  through_example_left
    (through_example_let_seven u
       (through_example_pair (Var u) through_example_seven
          (through_example_done w))).

(* One is given a variable and the other a variable bound to it. *)
Definition read_slots_through_alias_statement : Prop :=
  through_example_left
    (through_example_let_seven u
       (Let q Value (Simple (Var u))
          (through_example_pair (Var u) (Var q) (through_example_done w)))).

(* Two places make the closures and the second gives two simples: one
   place that fails the test is enough. *)
Definition read_slots_through_one_place_statement : Prop :=
  through_example_left
    (through_example_let_seven u
       (through_example_pair (Var u) (Var u)
          (through_example_pair (Var u) through_example_eight
             (through_example_done w)))).

(* The variable is bound again between the two closures: the first
   holds seven and the second eight. *)
Definition read_slots_through_bound_between_statement : Prop :=
  through_example_left
    (through_example_let_seven u
       (through_example_make_inner t [(slot_d, Var u)]
          (Let u Value (Simple through_example_eight)
             (through_example_make_outer w
                [(slot_a, Var t); (slot_b, Var u)]
                (through_example_done w))))).

(* The [Let] that makes the first closure binds the variable that the
   closure is given: [slot_d] holds the old value of the variable, a
   number, and the second closure is given the new one, the first
   closure, in both its value slots. *)
Definition read_slots_through_own_binder_statement : Prop :=
  through_example_left
    (through_example_let_seven u
       (through_example_make_inner u [(slot_d, Var u)]
          (through_example_make_outer w
             [(slot_a, Var u); (slot_b, Var u)]
             (through_example_done w)))).

(* The second closure is made in a handler one of whose parameters
   has the name of the variable that the first closure was given: the
   first holds seven and the second eight. *)
Definition read_slots_through_parameter_statement : Prop :=
  through_example_left
    (through_example_let_seven u
       (through_example_make_inner t [(slot_d, Var u)]
          (Let_cont_non_recursive k
             (Handler [u] (make_handler_metadata [Value])
                (through_example_make_outer w
                   [(slot_a, Var t); (slot_b, Var u)]
                   (through_example_done w)))
             (Apply_cont (Apply_cont_expr k [through_example_eight] None))))).

(* The first closure comes round a loop as a parameter: it is not in
   sight where the second is made, whatever code it is of. The second
   time round it holds seven and the second closure is given eight. *)
Definition read_slots_through_carried_statement : Prop :=
  through_example_left
    (Let_cont_recursive
       [(k,
         Handler [t; u] (make_handler_metadata [Value; Value])
           (through_example_make_outer w [(slot_a, Var t); (slot_b, Var u)]
              (Apply_cont
                 (Apply_cont_expr k [Var t; through_example_eight] None))))]
       (through_example_let_seven u
          (through_example_make_inner t [(slot_d, Var u)]
             (Apply_cont (Apply_cont_expr k [Var t; Var u] None))))).

(* The first closure is given [slot_d] twice: it holds the first, a
   constant, and the second closure is given what the second [slot_d]
   was given. *)
Definition read_slots_through_twice_statement : Prop :=
  through_example_left
    (through_example_let_seven u
       (through_example_make_inner t
          [(slot_d, through_example_eight); (slot_d, Var u)]
          (through_example_make_outer w [(slot_a, Var t); (slot_b, Var u)]
             (through_example_done w)))).

(* It is given [slot_d] twice and the variable that the first was
   given is bound again: the first is forgotten, and the second is not
   taken for it. The closure holds seven in [slot_d], and the second
   closure is given eight. *)
Definition read_slots_through_twice_forgotten_statement : Prop :=
  through_example_left
    (through_example_let_seven u
       (Let q Value (Simple through_example_eight)
          (through_example_make_inner t [(slot_d, Var u); (slot_d, Var q)]
             (Let u Value (Simple through_example_eight)
                (through_example_make_outer w
                   [(slot_a, Var t); (slot_b, Var q)]
                   (through_example_done w)))))).

(* In one unit the first closure has no [slot_d]; in the other the second
   closure has no [slot_b]. *)
Definition read_slots_through_no_slot_statement : Prop :=
  through_example_left
    (through_example_make_inner t []
       (through_example_make_outer w
          [(slot_a, Var t); (slot_b, through_example_seven)]
          (through_example_done w)))
  ∧ through_example_left
      (through_example_make_inner t [(slot_d, through_example_seven)]
         (through_example_make_outer w [(slot_a, Var t)]
            (through_example_done w))).

(* The second closure is given, in [slot_a], a variable bound to the
   projection of a function slot from the first: that variable is not
   in sight. *)
Definition read_slots_through_projected_statement : Prop :=
  through_example_left
    (through_example_let_seven u
       (through_example_make_inner t [(slot_d, Var u)]
          (Let q Value
             (Project_function_slot unnamed_function_slot
                unnamed_function_slot (Var t))
             (through_example_make_outer w
                [(slot_a, Var q); (slot_b, Var u)]
                (through_example_done w))))).

(* The first closure is static and the second is given its symbol:
   nothing is known of a symbol. The groups of the unit bind their
   static sets whole, so that is not why the read is left. *)
Definition read_slots_through_lifted_statement : Prop :=
  let body :=
    Let_static
      [Bind_symbol sym
         (Static_const_set_of_closures inner_code
            [(slot_d, through_example_seven)])]
      (through_example_make_outer w
         [(slot_a, Symbol sym); (slot_b, through_example_seven)]
         (through_example_done w))
  in
  groups_whole (through_example_before body) = true
  ∧ through_example_left body.

(* In the body of the code, the [Let] of the first projection binds
   the variable that it reads: what it binds is the closure in
   [slot_a], and the closure of the code is no longer in reach. *)
Definition read_slots_through_reads_own_binder_statement : Prop :=
  let unit :=
    through_example_unit
      (through_example_outer my_closure (through_example_read my_closure))
      (through_example_let_seven u
         (through_example_pair (Var u) (Var u) (through_example_done w)))
  in
  read_slots_through unit = unit.

(* In the body of the code, the variable that the first projection
   reads is bound again before the second projection. *)
Definition read_slots_through_base_bound_statement : Prop :=
  let unit :=
    through_example_unit
      (Code [p] my_closure ret exn through_example_metadata
         (Let y Value through_example_first
            (Let my_closure Value (Simple (Var p))
               (Let z Value (through_example_read y)
                  (Apply_cont (Apply_cont_expr ret [Var z] None))))))
      (through_example_let_seven u
         (through_example_pair (Var u) (Var u) (through_example_done w)))
  in
  read_slots_through unit = unit.

(* The closure read from is itself read from a value slot. A third
   code, [holder_code]: its closure holds in [slot_a] a closure of the
   second code. Its body binds [q] to that closure, [y] to the closure
   that [q] holds in [slot_a], and returns what [read] gives. *)
Definition through_example_holder (read : named) : code :=
  Code [p] my_closure ret exn through_example_metadata
    (Let q Value through_example_first
       (Let y Value
          (Project_value_slot_from unnamed_function_slot slot_a (Var q))
          (Let z Value read
             (Apply_cont (Apply_cont_expr ret [Var z] None))))).

(* The read of [slot_b] of the closure that [q] is bound to. *)
Definition through_example_of_held : named :=
  Project_value_slot_from unnamed_function_slot slot_b (Var q).

(* A unit that binds the three pieces of code, the second reading
   [slot_b] of its own closure and the third as given, and goes on as
   [body]. *)
Definition through_example_held_unit (holder : code) (body : expr) : expr :=
  Let_static
    [Bind_code inner_code through_example_inner;
     Bind_code outer_code (through_example_outer y through_example_own);
     Bind_code holder_code holder]
    body.

(* A closure of the third code, bound to [x], with [slot_a] given. *)
Definition through_example_make_holder (x : variable) (in_a : simple)
    (body : expr) : expr :=
  Let x Value (Set_of_closures holder_code [(slot_a, in_a)]) body.

(* The one set with the third code gives its [slot_a] the closure of the
   second code, which is in sight, so [q] is known to be a closure of the
   second code: the last projection becomes that of [slot_b] from [q], not
   from [my_closure], which has no such value slot. *)
Definition read_slots_through_held_statement : Prop :=
  let body :=
    through_example_let_seven u
      (through_example_pair (Var u) (Var u)
         (through_example_make_holder h (Var w) (through_example_done h)))
  in
  read_slots_through
    (through_example_held_unit
       (through_example_holder (through_example_read y)) body)
  = through_example_held_unit
      (through_example_holder through_example_of_held) body.

(* The third closure is given a variable bound to the closure of the
   second code, and not the variable that the [Let] of that closure
   bound: what its [slot_a] holds is not in sight, [q] is not known,
   and the read is left. *)
Definition read_slots_through_held_alias_statement : Prop :=
  let unit :=
    through_example_held_unit
      (through_example_holder (through_example_read y))
      (through_example_let_seven u
         (through_example_pair (Var u) (Var u)
            (Let q Value (Simple (Var w))
               (through_example_make_holder h (Var q)
                  (through_example_done h)))))
  in
  read_slots_through unit = unit.

(* Two places make closures of the third code, and the second gives
   [slot_a] the closure of the first code: what the value slot holds is
   not of one code, [q] is not known, and the read is left. *)
Definition read_slots_through_held_two_codes_statement : Prop :=
  let unit :=
    through_example_held_unit
      (through_example_holder (through_example_read y))
      (through_example_let_seven u
         (through_example_pair (Var u) (Var u)
            (through_example_make_holder h (Var w)
               (through_example_make_holder h (Var t)
                  (through_example_done h)))))
  in
  read_slots_through unit = unit.

(* The closure of the second code is static and the third closure is
   given its symbol, of which nothing is known, so [q] is not known. The
   groups bind their static sets whole and the sets with the second code
   pass the test, so neither is why the read is left. *)
Definition read_slots_through_held_symbol_statement : Prop :=
  let unit :=
    through_example_held_unit
      (through_example_holder (through_example_read y))
      (through_example_make_inner t [(slot_d, through_example_seven)]
         (Let_static
            [Bind_symbol sym
               (Static_const_set_of_closures outer_code
                  [(slot_a, Var t); (slot_b, through_example_seven)])]
            (through_example_make_holder h (Symbol sym)
               (through_example_done h))))
  in
  groups_whole unit = true
  ∧ sets_through_give outer_code unnamed_function_slot slot_a slot_b slot_d
      (sets_through [] unit)
    = true
  ∧ read_slots_through unit = unit.

(* Two runs. The unit makes the two closures as the first example does
   and calls the second with a number; the code of the second returns
   what its read gives. *)
Definition through_example_called (outer : code) : expr :=
  through_example_unit outer
    (through_example_let_seven u
       (through_example_pair (Var u) (Var u)
          (Apply
             (Apply_expr (Some (Var w)) Indirect_unknown_arity
                [through_example_eight] done exn [] through_example_arity
                through_example_arity)))).

(* Where the read names the function slot that the closure in [slot_a]
   is at, the unit and what [read_slots_through] gives of it both end
   with seven. *)
Definition read_slots_through_run_statement : Prop :=
  ∀ e : expr,
    e
    ∈ [through_example_called
         (through_example_outer y (through_example_read y));
       read_slots_through
         (through_example_called
            (through_example_outer y (through_example_read y)))] ->
    behaves (State e [] [] empty_static_env empty_heap no_reads)
      (Exits done [Value_const (Tagged_immediate 7)] empty_heap).

(* Where it names another, the unit goes wrong at that projection, and
   what [read_slots_through] gives of it ends with seven: the rewrite
   refines but is no equivalence. *)
Definition read_slots_through_other_function_slot_run_statement : Prop :=
  let unit :=
    through_example_called
      (through_example_outer y
         (Project_value_slot_from other_function_slot slot_d (Var y)))
  in
  behaves (State unit [] [] empty_static_env empty_heap no_reads) Goes_wrong
  ∧ behaves
      (State (read_slots_through unit) [] [] empty_static_env empty_heap
         no_reads)
      (Exits done [Value_const (Tagged_immediate 7)] empty_heap).

(* A run of the unit whose third code reads through two closures: it
   makes the three closures and calls the third with a number. The
   unit and what [read_slots_through] gives of it both end with
   seven. *)
Definition read_slots_through_held_run_statement : Prop :=
  let unit :=
    through_example_held_unit
      (through_example_holder (through_example_read y))
      (through_example_let_seven u
         (through_example_pair (Var u) (Var u)
            (through_example_make_holder h (Var w)
               (Apply
                  (Apply_expr (Some (Var h)) Indirect_unknown_arity
                     [through_example_eight] done exn [] through_example_arity
                     through_example_arity)))))
  in
  ∀ e : expr,
    e ∈ [unit; read_slots_through unit] ->
    behaves (State e [] [] empty_static_env empty_heap no_reads)
      (Exits done [Value_const (Tagged_immediate 7)] empty_heap).

End Examples.
