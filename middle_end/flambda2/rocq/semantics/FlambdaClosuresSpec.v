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


(* Sets of closures of several functions: first facts.

   This file is to be reviewed: the statements, against the meaning given
   to the closures of a set in FlambdaSemanticsSpec.v ([closure_of],
   [closure_in_set], [project_function_slot]), against the two derived
   forms of FlambdaTermLanguage.v ([let_closures], [bind_closures]) and what
   they
   stand for in the compiler (the [Let] with the bound pattern
   [Bound_pattern.Set_of_closures], and the static binding with the
   pattern [Bound_static.Pattern.Set_of_closures]), and against what
   Simplify knows of a set (simplify/simplify_set_of_closures.ml, where
   each closure gets the type [T.exactly_this_closure], in which the
   closure at every slot of the set is the name bound to it).

   The README.md of middle_end/flambda2/rocq/ explains the terms
   equivalent, run on its own, valid static environment and well-formed
   unit. The sections of the file state:
   - of a set made by a [Let]: how [let_closures] and a
     [Let_set_of_closures] run, that the projection of a function slot
     from a closure of the set is the variable bound at that slot, and that
     an indirect call of unknown arity of the closure projected is
     equivalent to a direct call of its code;
   - of a static set: that [bind_closures] binds each symbol to the closure
     at its slot ([static_set_bound]), and that a projection from one of
     its symbols is the symbol of the slot, or what the set gives the slot;
   - of a well-formed unit: that it never makes a closure at a function
     slot that its set does not have, and that in every state of its run
     the symbols of its static sets are bound ([static_sets_bound]);
   - of valid values ([value_valid], [allocated_valid]): that evaluation
     keeps values valid, and that every state of the run of a well-formed
     unit holds valid values only, so that a closure called is at the slot
     of its code, and that when a full or over-application enters the body
     of a closure whose code uses [my_closure], that variable is bound to
     the closure;
   - of the set that a piece of code belongs to: what holds of a unit that
     passes [sets_are], a test that every set with a given code is one
     given set;
   - an example of two functions of one set that call each other.
   A static closure can name a symbol that is not bound; in the run of a
   well-formed unit every static set is bound.

   The proofs are in FlambdaClosuresProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaBindersSpec FlambdaWellFormedSpec.
From OxCamlFlambda2 Require Import FlambdaClosureTermsSpec
  FlambdaPrimitiveLawsSpec FlambdaSemanticsLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A set of closures made by a [Let]                                        *)
(* ======================================================================== *)

(* What [let_closures] adds to the environment: each variable bound to the
   closure of the set at the slot in its position, the last one first. *)
Definition closures_bound (bound_vars : list variable)
    (function_decls : list (function_slot * code_id))
    (slot_values : list (value_slot * value)) : env :=
  rev
    (map
       (fun '(x, (slot, _)) =>
          (x, Value_closure_of_set slot function_decls slot_values))
       (combine bound_vars function_decls)).

Definition let_closures_runs_statement : Prop :=
  ∀ (bound_vars : list variable)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (body e : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record)
    (slot_values : list (value_slot * value)),
    let_closures bound_vars function_decls value_slots body = Some e ->
    distinct bound_vars = true ->
    eval_value_slots vars value_slots = Some slot_values ->
    run (length bound_vars) (State e vars conts statics hp rd)
    = Step
        (State body
           (closures_bound bound_vars function_decls slot_values ++ vars)
           conts statics hp rd).

Definition let_closures_undefined_statement : Prop :=
  ∀ (bound_vars : list variable)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (body e : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record),
    let_closures bound_vars function_decls value_slots body = Some e ->
    eval_value_slots vars value_slots = None ->
    step (State e vars conts statics hp rd) = Undefined.

(* Where its set has a function, there is one variable per function and
   the value slots have values, a [Let_set_of_closures] comes to its body
   in one step, with the bindings of [closures_bound]. With distinct
   variables, the term of [let_closures] comes to the same state in one
   step per variable ([let_closures_runs_statement]). *)
Definition let_set_of_closures_steps_statement : Prop :=
  ∀ (bound_vars : list variable)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (body : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record)
    (slot_values : list (value_slot * value)),
    function_decls <> [] ->
    length bound_vars = length function_decls ->
    eval_value_slots vars value_slots = Some slot_values ->
    step
      (State (Let_set_of_closures bound_vars function_decls value_slots body)
         vars conts statics hp rd)
    = Step
        (State body
           (closures_bound bound_vars function_decls slot_values ++ vars)
           conts statics hp rd).

(* Where the variables are distinct, the binding is equivalent to the term
   that [let_closures] gives. With a variable given twice it need not be: in
   that term a later projection may read the variable after it has been
   bound again, to another closure of the set. *)
Definition let_set_of_closures_expands_statement : Prop :=
  ∀ (bound_vars : list variable)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (body e : expr),
    let_closures bound_vars function_decls value_slots body = Some e ->
    distinct bound_vars = true ->
    expr_equivalent
      (Let_set_of_closures bound_vars function_decls value_slots body) e.

(* In the scope of the [Let] of a set, the projection of a function slot
   from one of its closures is the variable bound at that slot. *)
Definition project_function_slot_let_closures_statement : Prop :=
  ∀ (bound_vars : list variable)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple))
    (move_from move_to : function_slot) (x_from x_to y : variable)
    (kind : flambda_kind) (code code' : code_id) (i j : nat)
    (body e e' : expr),
    distinct bound_vars = true ->
    nth_error bound_vars i = Some x_from ->
    nth_error function_decls i = Some (move_from, code) ->
    nth_error bound_vars j = Some x_to ->
    nth_error function_decls j = Some (move_to, code') ->
    let_closures bound_vars function_decls value_slots
      (Let y kind (Project_function_slot move_from move_to (Var x_from))
         body)
    = Some e ->
    let_closures bound_vars function_decls value_slots
      (Let y kind (Simple (Var x_to)) body)
    = Some e' ->
    expr_equivalent e e'.

(* An indirect call of unknown arity of the closure projected from a
   closure of a set made by a [Let] is equivalent to a direct call of the
   code of the slot projected. *)
Definition apply_sibling_statement : Prop :=
  ∀ (x : variable) (kind : flambda_kind)
    (move_from move_to : function_slot) (closure : simple)
    (args : list simple) (k exn : continuation)
    (extra : list (simple * flambda_kind))
    (args_arity return_arity : arity)
    (function_decls : list (function_slot * code_id))
    (slot_values : list (value_slot * value)) (code : code_id) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record),
    eval_simple vars closure
    = Some (Value_closure_of_set move_from function_decls slot_values) ->
    lookup move_to function_decls = Some code ->
    equivalent
      (State
         (Let x kind (Project_function_slot move_from move_to closure)
            (Apply
               (Apply_expr (Some (Var x)) Indirect_unknown_arity args k exn
                  extra args_arity return_arity)))
         vars conts statics hp rd)
      (State
         (Let x kind (Project_function_slot move_from move_to closure)
            (Apply
               (Apply_expr (Some (Var x)) (Direct code) args k exn extra
                  args_arity return_arity)))
         vars conts statics hp rd).

(* ======================================================================== *)
(* A static set of closures                                                 *)
(* ======================================================================== *)

(* A static environment binds the symbols of a set to its closures, each
   to the closure at its slot. *)
Definition static_set_bound (statics : static_env)
    (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (slot_values : list (value_slot * value)) : Prop :=
  ∀ (slot : function_slot) (s : symbol),
    (slot, s) ∈ closure_symbols ->
    lookup s (static_values statics)
    = Some
        (Static_closure_of_set slot closure_symbols function_decls
           slot_values).

Definition bind_closures_binds_statement : Prop :=
  ∀ (vars : env) (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple))
    (slot_values : list (value_slot * value)) (statics extended : static_env),
    eval_value_slots vars value_slots = Some slot_values ->
    eval_static_bindings vars
      (bind_closures closure_symbols function_decls value_slots) statics
    = Some extended ->
    static_set_bound extended closure_symbols function_decls slot_values.

Definition static_set_bound_extend_statement : Prop :=
  ∀ (statics statics' : static_env)
    (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (slot_values : list (value_slot * value)),
    static_set_bound statics closure_symbols function_decls slot_values ->
    statics_extend statics statics' ->
    static_set_bound statics' closure_symbols function_decls slot_values.

(* The projection of a function slot from a symbol of a set that is bound
   is the symbol of that slot, which is the closure of the set there. *)
Definition project_static_set_statement : Prop :=
  ∀ (statics : static_env)
    (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (slot_values : list (value_slot * value))
    (move_from move_to : function_slot) (s s' : symbol)
    (code code' : code_id),
    static_set_bound statics closure_symbols function_decls slot_values ->
    (move_from, s) ∈ closure_symbols ->
    lookup move_to closure_symbols = Some s' ->
    lookup move_from function_decls = Some code ->
    lookup move_to function_decls = Some code' ->
    project_function_slot statics move_from move_to (Value_symbol s)
    = Some (Value_symbol s')
    ∧ closure_in_set statics (Value_symbol s')
      = Some (move_to, function_decls, slot_values).

(* The same of terms: after the static binding of the set, the projection
   is equivalent to the symbol of the slot. *)
Definition project_function_slot_static_statement : Prop :=
  ∀ (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple))
    (move_from move_to : function_slot) (s s' : symbol)
    (code code' : code_id) (x : variable) (kind : flambda_kind)
    (body : expr),
    (move_from, s) ∈ closure_symbols ->
    lookup move_to closure_symbols = Some s' ->
    lookup move_from function_decls = Some code ->
    lookup move_to function_decls = Some code' ->
    expr_equivalent
      (Let_static (bind_closures closure_symbols function_decls value_slots)
         (Let x kind (Project_function_slot move_from move_to (Symbol s))
            body))
      (Let_static (bind_closures closure_symbols function_decls value_slots)
         (Let x kind (Simple (Symbol s')) body)).

(* After the static binding of a set, the projection of a value slot from
   one of its symbols is equivalent to what the set gives the slot. *)
Definition project_value_slot_static_statement : Prop :=
  ∀ (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple))
    (project_from : function_slot) (s : symbol) (code : code_id)
    (slot : value_slot) (contents : simple) (x : variable)
    (kind : flambda_kind) (body : expr),
    (project_from, s) ∈ closure_symbols ->
    lookup project_from function_decls = Some code ->
    lookup slot value_slots = Some contents ->
    expr_equivalent
      (Let_static (bind_closures closure_symbols function_decls value_slots)
         (Let x kind (Project_value_slot_from project_from slot (Symbol s))
            body))
      (Let_static (bind_closures closure_symbols function_decls value_slots)
         (Let x kind (Simple contents) body)).

(* In a set whose functions have each their own code, as those of a
   well-formed unit have, the code that a closure runs says which
   function slot the closure is at. *)
Definition closure_code_determines_slot_statement : Prop :=
  ∀ (statics : static_env) (v : value) (slot slot' : function_slot)
    (function_decls : list (function_slot * code_id))
    (value_slots value_slots' : list (value_slot * value)) (code : code_id),
    closure_in_set statics v = Some (slot, function_decls, value_slots) ->
    distinct (map snd function_decls) = true ->
    closure_of statics v = Some (code, value_slots') ->
    lookup slot' function_decls = Some code ->
    slot' = slot.

(* ======================================================================== *)
(* The sets of a well-formed unit                                           *)
(* ======================================================================== *)

(* The state would have to make a closure at a function slot that its set
   does not have, and the machine is undefined there. *)
Definition makes_closure_outside_set (s : state) : bool :=
  match state_expr s with
  | Let _ _ (Closure_of_set slot function_decls _) _ =>
    negb (is_bound slot function_decls)
  | Let_static bindings _ =>
    existsb
      (fun binding =>
         match binding with
         | Bind_symbol _
             (Static_const_closure_of_set slot _ function_decls _) =>
           negb (is_bound slot function_decls)
         | _ => false
         end)
      bindings
  | _ => false
  end.

Definition well_formed_makes_closures_statement : Prop :=
  ∀ (u : unit_interface) (e : expr) (n : nat) (s : state),
    well_formed_unit u e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    makes_closure_outside_set s = false.

(* Every symbol bound to a closure of a static set is the symbol that the
   set has for the slot of that closure, and the symbols of the set are
   bound to its closures. *)
Definition static_sets_bound (statics : static_env) : Prop :=
  ∀ (s : symbol) (slot : function_slot)
    (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (slot_values : list (value_slot * value)),
    lookup s (static_values statics)
    = Some
        (Static_closure_of_set slot closure_symbols function_decls
           slot_values) ->
    lookup slot closure_symbols = Some s
    ∧ static_set_bound statics closure_symbols function_decls slot_values.

Definition well_formed_sets_bound_statement : Prop :=
  ∀ (u : unit_interface) (e : expr) (n : nat) (s : state),
    well_formed_unit u e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    static_sets_bound (state_statics s).

(* Where the static sets are bound, the projection of a function slot is
   a closure of the same set, at the slot asked for. *)
Definition project_function_slot_bound_statement : Prop :=
  ∀ (statics : static_env) (move_from move_to : function_slot)
    (v w : value),
    static_sets_bound statics ->
    project_function_slot statics move_from move_to v = Some w ->
    ∃ (function_decls : list (function_slot * code_id))
      (slot_values : list (value_slot * value)),
      closure_in_set statics v = Some (move_from, function_decls, slot_values)
      ∧ closure_in_set statics w = Some (move_to, function_decls, slot_values).

(* ======================================================================== *)
(* Valid values                                                             *)
(* ======================================================================== *)

(* A value is valid when every closure of a set in it, at any depth, passes
   [set_well_formed]: it is at a function slot of its set, whose function
   slots are distinct and whose functions have each their own code. Every
   symbol is valid: [allocated_valid] is asked of what it is bound to. *)
Fixpoint value_valid (v : value) : bool :=
  match v with
  | Value_const _ | Value_symbol _ | Value_boxed_number _ | Value_location _ =>
    true
  | Value_closure _ value_slots =>
    forallb (fun '(_, contents) => value_valid contents) value_slots
  | Value_closure_of_set slot function_decls value_slots =>
    set_well_formed slot function_decls
    && forallb (fun '(_, contents) => value_valid contents) value_slots
  | Value_block _ fields | Value_immutable_array fields =>
    forallb value_valid fields
  | Value_partial_application callee args _ =>
    value_valid callee && forallb value_valid args
  end.

(* What a symbol is bound to is valid when the values in it are and, for a
   closure of a set, the set passes [set_well_formed] and names a symbol for
   each of its function slots, in their order. *)
Definition allocated_valid (allocated : statically_allocated_value) : bool :=
  match allocated with
  | Static_closure _ value_slots =>
    forallb (fun '(_, contents) => value_valid contents) value_slots
  | Static_closure_of_set slot closure_symbols function_decls value_slots =>
    set_well_formed slot function_decls
    && (if
          list_eq_dec Pos.eq_dec (map fst closure_symbols)
            (map fst function_decls)
        then true
        else false)
    && forallb (fun '(_, contents) => value_valid contents) value_slots
  | Static_block _ fields => forallb value_valid fields
  | Static_immutable_array elements => forallb value_valid elements
  | Static_boxed_number contents => value_valid contents
  | Static_string _ | Static_imported _ => true
  end.

(* Every value of the environment is valid, including those that a later
   binding of the same variable hides. *)
Definition env_valid (vars : env) : Prop :=
  env_values_all (fun v => value_valid v = true) vars.

(* Everything that a symbol is bound to is valid. *)
Definition statics_valid (statics : static_env) : Prop :=
  Forall (fun binding => allocated_valid (snd binding) = true)
    (static_values statics).

(* Every value that the state holds is valid, and so is what each symbol
   is bound to. [state_values_all] (FlambdaSemanticsLawsSpec.v) says where a
   state holds values. *)
Definition state_valid (s : state) : Prop :=
  state_values_all (fun _ v => value_valid v = true)
    (fun _ allocated => allocated_valid allocated = true) s.

(* Under a valid static environment, a valid closure is at a function slot
   of a set that passes [set_well_formed], and the values of its value
   slots are valid. *)
Definition closure_in_set_valid_statement : Prop :=
  ∀ (statics : static_env) (v : value) (slot : function_slot)
    (function_decls : list (function_slot * code_id))
    (slot_values : list (value_slot * value)),
    statics_valid statics ->
    value_valid v = true ->
    closure_in_set statics v = Some (slot, function_decls, slot_values) ->
    set_well_formed slot function_decls = true
    ∧ ∀ (w : value_slot) (contents : value),
        (w, contents) ∈ slot_values -> value_valid contents = true.

(* Under a valid static environment, the projection of a function slot from
   a closure at the slot named has a value whenever the set has the slot
   asked for. Where the static sets are also bound, that value is a closure
   of the same set at that slot ([project_function_slot_bound_statement]). *)
Definition project_function_slot_valid_statement : Prop :=
  ∀ (statics : static_env) (move_from move_to : function_slot) (v : value)
    (function_decls : list (function_slot * code_id))
    (slot_values : list (value_slot * value)),
    statics_valid statics ->
    closure_in_set statics v = Some (move_from, function_decls, slot_values) ->
    is_bound move_to function_decls = true ->
    ∃ w : value, project_function_slot statics move_from move_to v = Some w.

(* The value of a defining expression is valid, where the environment and
   the static environment are valid and the sets that the expression makes
   are well-formed. A primitive makes its value out of its arguments and
   of what it reads from static blocks and arrays
   (FlambdaPrimitiveLawsSpec.eval_prim_preserves_statement). *)
Definition eval_named_valid_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (d : named) (v : value),
    named_sets_well_formed d = true ->
    env_valid vars ->
    statics_valid statics ->
    eval_named statics vars d = Some v ->
    value_valid v = true.

(* What a static constant allocates is valid, where the environment is
   valid and the binding of the constant passes [static_set_whole] in a
   group of bindings. *)
Definition eval_static_const_valid_statement : Prop :=
  ∀ (bindings : list static_binding) (s : symbol) (const : static_const)
    (vars : env) (allocated : statically_allocated_value),
    static_set_whole bindings (Bind_symbol s const) = true ->
    env_valid vars ->
    eval_static_const vars const = Some allocated ->
    allocated_valid allocated = true.

(* ======================================================================== *)
(* The sets of the terms that a state holds                                 *)
(* ======================================================================== *)

(* The handlers that a continuation keeps, and those of the continuations
   that it keeps, have well-formed sets. For an over-application and the
   return continuation of code, which keep no term, this asks it of the
   continuations that they keep. *)
Fixpoint cont_sets_ok (c : cont_value) : Prop :=
  match c with
  | Outer _ => True
  | Extra_args c' _ => cont_sets_ok c'
  | Closure h _ conts recursive =>
    handler_sets_well_formed h = true
    ∧ forallb (fun '(_, h) => handler_sets_well_formed h) recursive = true
    ∧ fold_right (fun kc acc => cont_sets_ok (snd kc) ∧ acc) True conts
  | Over_application _ _ _ return_to exn_to =>
    cont_sets_ok return_to ∧ cont_sets_ok exn_to
  | Return_at _ return_to => cont_sets_ok return_to
  end.

Definition conts_sets_ok (conts : cont_env) : Prop :=
  fold_right (fun kc acc => cont_sets_ok (snd kc) ∧ acc) True conts.

(* The code that is bound has well-formed sets. *)
Definition code_sets_ok (statics : static_env) : Prop :=
  ∀ (id : code_id) (c : code),
    lookup id (static_code statics) = Some c ->
    code_sets_well_formed c = true.

(* The sets of all the terms that the state holds are well-formed: its
   expression, the handlers that its continuations keep and the code that
   is bound; and its static sets are bound. [state_valid] is about its
   values. *)
Definition sets_inv (s : state) : Prop :=
  sets_well_formed (state_expr s) = true
  ∧ conts_sets_ok (state_conts s)
  ∧ code_sets_ok (state_statics s)
  ∧ static_sets_bound (state_statics s).

(* The state that a unit starts in has [sets_inv] where the sets of the
   unit are well-formed. *)
Definition sets_inv_initial_statement : Prop :=
  ∀ e : expr,
    sets_well_formed e = true ->
    sets_inv (State e [] [] empty_static_env empty_heap no_reads).

(* A step keeps [sets_inv]. *)
Definition sets_inv_step_statement : Prop :=
  ∀ s s' : state, sets_inv s -> step s = Step s' -> sets_inv s'.

(* So every state of the run of a well-formed unit has [sets_inv]. *)
Definition well_formed_sets_inv_statement : Prop :=
  ∀ (u : unit_interface) (e : expr) (n : nat) (s : state),
    well_formed_unit u e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    sets_inv s.

(* From a state that has [sets_inv] and holds valid values only, a step
   that comes to a state comes to one that holds valid values only, and a
   step that exits does so with valid values. *)
Definition state_valid_step_statement : Prop :=
  ∀ s : state,
    sets_inv s -> state_valid s ->
    match step s with
    | Step s' => state_valid s'
    | Exit _ vs _ _ => Forall (fun v => value_valid v = true) vs
    (* CR-someday mshinwell: Where the step is undefined, this states
       nothing. *)
    | Undefined => True
    end.

(* ======================================================================== *)
(* The values of a well-formed unit                                         *)
(* ======================================================================== *)

(* Every state of the run of a well-formed unit holds valid values only,
   and a run that exits does so with valid values. *)
Definition well_formed_values_valid_statement : Prop :=
  ∀ (u : unit_interface) (e : expr) (n : nat) (s : state),
    well_formed_unit u e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    state_valid s.

Definition well_formed_exit_valid_statement : Prop :=
  ∀ (u : unit_interface) (e : expr) (n : nat) (k : continuation)
    (vs : list value) (hp : heap) (rd : read_record),
    well_formed_unit u e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Exit k vs hp rd
      ->
    ∀ v : value, v ∈ vs -> value_valid v = true.

(* In the run of a well-formed unit, a closure that a simple stands for is
   at the only function slot of its set that has the code of the closure.
   So a closure called is at the slot of the code called, whichever closure
   of its set it is. The code does not say which set, as two sets may have
   the same code. *)
Definition well_formed_closure_slot_statement : Prop :=
  ∀ (u : unit_interface) (e : expr) (n : nat) (s : state)
    (closure : simple) (v : value) (slot slot' : function_slot)
    (function_decls : list (function_slot * code_id))
    (slot_values slot_values' : list (value_slot * value)) (code : code_id),
    well_formed_unit u e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    eval_simple (state_vars s) closure = Some v ->
    closure_in_set (state_statics s) v
    = Some (slot, function_decls, slot_values) ->
    closure_of (state_statics s) v = Some (code, slot_values') ->
    lookup slot' function_decls = Some code ->
    slot' = slot.

(* A call of a closure that has a step, at an arity of the call no shorter
   than the parameter arity of the code, runs the body of the code with
   [my_closure] bound to the closure called, where the code says that
   [my_closure] is used and is not a parameter. The call binds the
   parameters after [my_closure] (FlambdaSemanticsCallSpec.call_code), so a
   parameter of that name would hide it. *)
Definition call_binds_my_closure_statement : Prop :=
  ∀ (callee : value) (kind : call_kind) (vs : list value)
    (args_arity return_arity : arity) (return_to exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record) (s : state)
      (called : code_id)
    (slot_values : list (value_slot * value)) (c : code),
    call_function callee kind vs args_arity return_arity return_to exn_to
      statics hp rd
    = Step s ->
    (* CR-someday mshinwell: This premise leaves out a callee that is a
       partial application, of which [closure_of] has no value. A call of
       unknown arity can apply its saved closure to the saved and new
       arguments together. *)
    closure_of statics callee = Some (called, slot_values) ->
    lookup called (static_code statics) = Some c ->
    code_is_my_closure_used c = true ->
    among (code_my_closure c) (code_params c) = false ->
    length (code_params_arity c) <= length args_arity ->
    state_expr s = code_body c
    ∧ lookup (code_my_closure c) (state_vars s) = Some callee.

(* The code that the run of a well-formed unit binds has distinct binders
   ([code_binders_distinct], FlambdaBindersSpec.v): [my_closure] and the
   parameters are different names, and so are the return and the exception
   continuations. *)
Definition well_formed_code_binders_statement : Prop :=
  ∀ (u : unit_interface) (e : expr) (n : nat) (s : state) (id : code_id)
    (c : code),
    well_formed_unit u e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    lookup id (static_code (state_statics s)) = Some c ->
    code_binders_distinct c = true.

(* So in the run of a well-formed unit, a call of a closure that has a step
   and is not a partial application runs the body of the code of the
   closure, with [my_closure] bound to the closure called where the code
   says that [my_closure] is used. *)
Definition well_formed_call_binds_my_closure_statement : Prop :=
  ∀ (u : unit_interface) (e : expr) (n : nat) (s s' : state)
    (ap : apply_expr) (callee : value) (called : code_id)
    (slot_values : list (value_slot * value)) (c : code),
    well_formed_unit u e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    state_expr s = Apply ap ->
    eval_callee (state_vars s) ap = Some callee ->
    closure_of (state_statics s) callee = Some (called, slot_values) ->
    lookup called (static_code (state_statics s)) = Some c ->
    code_is_my_closure_used c = true ->
    length (code_params_arity c) <= length (ap_args_arity ap) ->
    step s = Step s' ->
    state_expr s' = code_body c
    ∧ lookup (code_my_closure c) (state_vars s') = Some callee.

(* ======================================================================== *)
(* The set that a piece of code belongs to                                  *)
(* ======================================================================== *)

(* The code of a closure does not say which set the closure belongs to:
   two sets of a unit may have the same code. A rewrite of the body of code
   that uses what is known of the set of [my_closure], such as the code or
   the symbols of its other closures, can rely on a sufficient condition:
   that every set of the unit that has the code is the one that the rewrite
   knows. That is a test on the unit, [sets_are], which a pass that relies
   on it has to make: new code ids do not ensure it. Where Simplify
   simplifies sets of closures it gives their code new code ids, one to
   each old one across the sets that it simplifies together, and none to
   code that it does not simplify
   (simplify/simplify_set_of_closures_context.ml,
   [compute_old_to_new_code_ids_all_sets]); so two of those sets that have
   the same code before have the same code after. *)

Definition function_decls_eq_dec :
  ∀ decls decls' : list (function_slot * code_id),
    {decls = decls'} + {decls <> decls'}.
Proof. apply list_eq_dec. decide equality; apply Pos.eq_dec. Defined.

Definition closure_symbols_eq_dec :
  ∀ symbols symbols' : list (function_slot * symbol),
    {symbols = symbols'} + {symbols <> symbols'}.
Proof. apply list_eq_dec. decide equality; apply Pos.eq_dec. Defined.

(* A set, with the function declarations [decls] and, if it is static, the
   symbols [symbols] of its closures, is as asked if it does not have the
   code [c], or if its declarations are [function_decls] and, where
   [closure_symbols] is given, it is static and has those symbols. *)
Definition set_is (c : code_id)
    (function_decls : list (function_slot * code_id))
    (closure_symbols : option (list (function_slot * symbol)))
    (decls : list (function_slot * code_id))
    (symbols : option (list (function_slot * symbol))) : bool :=
  negb (among c (map snd decls))
  || ((if function_decls_eq_dec decls function_decls then true else false)
      && match closure_symbols, symbols with
         | None, _ => true
         | Some expected, Some given =>
           if closure_symbols_eq_dec given expected then true else false
         | Some _, None => false
         end).

(* The same of the set that a defining expression or a static constant
   makes. A set of one function with no function slot named is the set of
   that function at [unnamed_function_slot], with no symbols given. *)
Definition named_set_is (c : code_id)
    (function_decls : list (function_slot * code_id))
    (closure_symbols : option (list (function_slot * symbol))) (d : named)
    : bool :=
  match d with
  | Set_of_closures code _ =>
    set_is c function_decls closure_symbols [(unnamed_function_slot, code)]
      None
  | Closure_of_set _ decls _ =>
    set_is c function_decls closure_symbols decls None
  | Simple _ | Prim _ _ | Project_value_slot _ _
  | Project_value_slot_from _ _ _ | Project_function_slot _ _ _ =>
    true
  end.

Definition static_const_set_is (c : code_id)
    (function_decls : list (function_slot * code_id))
    (closure_symbols : option (list (function_slot * symbol)))
    (const : static_const) : bool :=
  match const with
  | Static_const_set_of_closures code _ =>
    set_is c function_decls closure_symbols [(unnamed_function_slot, code)]
      None
  | Static_const_closure_of_set _ symbols decls _ =>
    set_is c function_decls closure_symbols decls (Some symbols)
  | Static_const_block _ _ | Static_const_boxed_number _
  | Static_const_immutable_string _
  | Static_const_immutable_value_array _ =>
    true
  end.

(* Every set of closures that the expression makes, including those in its
   handlers and code, is as [set_is] asks. *)
Fixpoint sets_are (c : code_id)
    (function_decls : list (function_slot * code_id))
    (closure_symbols : option (list (function_slot * symbol))) (e : expr)
    : bool :=
  match e with
  | Let _ _ d body =>
    named_set_is c function_decls closure_symbols d
    && sets_are c function_decls closure_symbols body
  | Let_set_of_closures _ decls _ body =>
    set_is c function_decls closure_symbols decls None
    && sets_are c function_decls closure_symbols body
  | Let_static bindings body =>
    forallb (binding_sets_are c function_decls closure_symbols) bindings
    && sets_are c function_decls closure_symbols body
  | Let_cont_non_recursive _ h body =>
    handler_sets_are c function_decls closure_symbols h
    && sets_are c function_decls closure_symbols body
  | Let_cont_recursive handlers body =>
    forallb
      (fun '(_, h) => handler_sets_are c function_decls closure_symbols h)
      handlers
    && sets_are c function_decls closure_symbols body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => true
  end
with handler_sets_are (c : code_id)
    (function_decls : list (function_slot * code_id))
    (closure_symbols : option (list (function_slot * symbol)))
    (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler =>
    sets_are c function_decls closure_symbols handler
  end
with binding_sets_are (c : code_id)
    (function_decls : list (function_slot * code_id))
    (closure_symbols : option (list (function_slot * symbol)))
    (binding : static_binding) : bool :=
  match binding with
  | Bind_code _ code => code_sets_are c function_decls closure_symbols code
  | Bind_deleted_code _ => true
  | Bind_symbol _ const =>
    static_const_set_is c function_decls closure_symbols const
  end
with code_sets_are (c : code_id)
    (function_decls : list (function_slot * code_id))
    (closure_symbols : option (list (function_slot * symbol)))
    (code : code) : bool :=
  match code with
  | Code _ _ _ _ _ body =>
    sets_are c function_decls closure_symbols body
  end.

(* The same of the closures in a value, and in what a symbol is bound
   to. *)
Fixpoint value_sets_are (c : code_id)
    (function_decls : list (function_slot * code_id))
    (closure_symbols : option (list (function_slot * symbol))) (v : value)
    : bool :=
  match v with
  | Value_const _ | Value_symbol _ | Value_boxed_number _
  | Value_location _ =>
    true
  | Value_closure code value_slots =>
    set_is c function_decls closure_symbols [(unnamed_function_slot, code)]
      None
    && forallb
         (fun '(_, contents) =>
            value_sets_are c function_decls closure_symbols contents)
         value_slots
  | Value_closure_of_set _ decls value_slots =>
    set_is c function_decls closure_symbols decls None
    && forallb
         (fun '(_, contents) =>
            value_sets_are c function_decls closure_symbols contents)
         value_slots
  | Value_block _ fields | Value_immutable_array fields =>
    forallb (value_sets_are c function_decls closure_symbols) fields
  | Value_partial_application callee args _ =>
    value_sets_are c function_decls closure_symbols callee
    && forallb (value_sets_are c function_decls closure_symbols) args
  end.

Definition allocated_sets_are (c : code_id)
    (function_decls : list (function_slot * code_id))
    (closure_symbols : option (list (function_slot * symbol)))
    (allocated : statically_allocated_value) : bool :=
  match allocated with
  | Static_closure code value_slots =>
    set_is c function_decls closure_symbols [(unnamed_function_slot, code)]
      None
    && forallb
         (fun '(_, contents) =>
            value_sets_are c function_decls closure_symbols contents)
         value_slots
  | Static_closure_of_set _ symbols decls value_slots =>
    set_is c function_decls closure_symbols decls (Some symbols)
    && forallb
         (fun '(_, contents) =>
            value_sets_are c function_decls closure_symbols contents)
         value_slots
  | Static_block _ fields =>
    forallb (value_sets_are c function_decls closure_symbols) fields
  | Static_immutable_array elements =>
    forallb (value_sets_are c function_decls closure_symbols) elements
  | Static_boxed_number contents =>
    value_sets_are c function_decls closure_symbols contents
  | Static_string _ | Static_imported _ => true
  end.

Definition state_sets_are (c : code_id)
    (function_decls : list (function_slot * code_id))
    (closure_symbols : option (list (function_slot * symbol))) (s : state)
    : Prop :=
  state_values_all
    (fun _ v => value_sets_are c function_decls closure_symbols v = true)
    (fun _ allocated =>
       allocated_sets_are c function_decls closure_symbols allocated = true)
    s.

(* Where every set that a unit makes with the code [c] is the one set
   given, every state of its run holds closures of [c] of that set only.
   The unit need not be well-formed. *)
Definition sets_are_kept_statement : Prop :=
  ∀ (c : code_id) (function_decls : list (function_slot * code_id))
    (closure_symbols : option (list (function_slot * symbol))) (e : expr)
    (n : nat) (s : state),
    sets_are c function_decls closure_symbols e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    state_sets_are c function_decls closure_symbols s.

(* A closure of the code [c], in such a state, is a closure of the set:
   its function declarations are [function_decls], and it is at a slot
   of them that has [c]. *)
Definition closure_of_code_statement : Prop :=
  ∀ (c : code_id) (function_decls : list (function_slot * code_id))
    (closure_symbols : option (list (function_slot * symbol))) (s : state)
    (closure : simple) (v : value)
    (slot_values : list (value_slot * value)),
    state_sets_are c function_decls closure_symbols s ->
    eval_simple (state_vars s) closure = Some v ->
    closure_of (state_statics s) v = Some (c, slot_values) ->
    ∃ slot : function_slot,
      closure_in_set (state_statics s) v
      = Some (slot, function_decls, slot_values)
      ∧ lookup slot function_decls = Some c.

(* In the run of a well-formed unit that passes [sets_are] for the code [c]
   of a slot, the projection of each function slot of the set from a
   closure of [c] is a closure of the code of that slot, with the same
   value slots. So the projection has the code that a direct call of it
   would name. *)
Definition sibling_of_code_statement : Prop :=
  ∀ (u : unit_interface) (c : code_id)
    (function_decls : list (function_slot * code_id))
    (closure_symbols : option (list (function_slot * symbol))) (e : expr)
    (n : nat) (s : state) (closure : simple) (v : value)
    (slot_values : list (value_slot * value)) (slot sibling : function_slot)
    (sibling_code : code_id),
    well_formed_unit u e = true ->
    sets_are c function_decls closure_symbols e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    eval_simple (state_vars s) closure = Some v ->
    closure_of (state_statics s) v = Some (c, slot_values) ->
    lookup slot function_decls = Some c ->
    lookup sibling function_decls = Some sibling_code ->
    ∃ w : value,
      project_function_slot (state_statics s) slot sibling v = Some w
      ∧ closure_of (state_statics s) w = Some (sibling_code, slot_values).

(* The same where the one set is static, with the symbols
   [closure_symbols]: a closure of [c] is the symbol of its slot, and the
   projection of another function slot from it is the symbol of that slot.
   So Simplify may replace, in the code of a function of a static set, the
   projection of a sibling from [my_closure] by the sibling's symbol. *)
Definition sibling_symbol_of_code_statement : Prop :=
  ∀ (u : unit_interface) (c : code_id)
    (function_decls : list (function_slot * code_id))
    (closure_symbols : list (function_slot * symbol)) (e : expr) (n : nat)
    (s : state) (closure : simple) (v : value)
    (slot_values : list (value_slot * value)) (slot sibling : function_slot)
    (sibling_code : code_id),
    well_formed_unit u e = true ->
    sets_are c function_decls (Some closure_symbols) e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    eval_simple (state_vars s) closure = Some v ->
    closure_of (state_statics s) v = Some (c, slot_values) ->
    lookup slot function_decls = Some c ->
    lookup sibling function_decls = Some sibling_code ->
    ∃ slot_symbol sibling_symbol : symbol,
      lookup slot closure_symbols = Some slot_symbol
      ∧ lookup sibling closure_symbols = Some sibling_symbol
      ∧ v = Value_symbol slot_symbol
      ∧ project_function_slot (state_statics s) slot sibling v
        = Some (Value_symbol sibling_symbol).

(* And the static set is bound: wherever a closure of [c] is in sight,
   every symbol of [closure_symbols] is bound to the closure of the set at
   its slot, with the value slots of that closure. This is the premise
   [static_set_bound] of [project_static_set_statement]. *)
Definition set_of_code_bound_statement : Prop :=
  ∀ (u : unit_interface) (c : code_id)
    (function_decls : list (function_slot * code_id))
    (closure_symbols : list (function_slot * symbol)) (e : expr) (n : nat)
    (s : state) (closure : simple) (v : value)
    (slot_values : list (value_slot * value)),
    well_formed_unit u e = true ->
    sets_are c function_decls (Some closure_symbols) e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    eval_simple (state_vars s) closure = Some v ->
    closure_of (state_statics s) v = Some (c, slot_values) ->
    static_set_bound (state_statics s) closure_symbols function_decls
      slot_values.

(* ======================================================================== *)
(* An example: two functions that call each other                           *)
(* ======================================================================== *)

(* The parity of a number from 0 to 3, by two functions of one set that
   call each other: [even n] is 1 at 0 and [odd (n - 1)] otherwise, and
   [odd n] is 0 at 0 and [even (n - 1)] otherwise. A [Switch] gives the
   predecessor. A function reaches the other by projecting its function
   slot from [my_closure], and reads its answer at 0 from a value slot of
   the set. Numbers and answers are naked immediates. *)
Section Parity.

Let n : variable := 1%positive.
Let my_closure : variable := 2%positive.
Let predecessor : variable := 3%positive.
Let other_closure : variable := 4%positive.
Let answer_at_zero : variable := 5%positive.
Let ret : continuation := 1%positive.
Let exn : continuation := 2%positive.
Let call_other : continuation := 3%positive.
Let at_zero : continuation := 4%positive.

Definition parity_kind : flambda_kind := Naked_number Kind_naked_immediate.

Definition parity_arity : arity := [Singleton parity_kind].

Definition parity_code (this other : function_slot)
    (answer_slot : value_slot) : code :=
  Code [n] my_closure ret exn (make_code_metadata parity_arity parity_arity)
    (Let_cont_non_recursive call_other
       (Handler [predecessor] (make_handler_metadata [parity_kind])
          (Let other_closure Value
             (Project_function_slot this other (Var my_closure))
             (Apply
                (Apply_expr (Some (Var other_closure)) Indirect_unknown_arity
                   [Var predecessor] ret exn [] parity_arity parity_arity))))
       (Let_cont_non_recursive at_zero
          (Handler [] (make_handler_metadata [])
             (Let answer_at_zero parity_kind
                (Project_value_slot_from this answer_slot (Var my_closure))
                (Apply_cont (Apply_cont_expr ret [Var answer_at_zero] None))))
          (Switch (Var n)
             [(0%Z, Apply_cont_expr at_zero [] None);
              (1%Z,
               Apply_cont_expr call_other [Const (Naked_immediate 0)] None);
              (2%Z,
               Apply_cont_expr call_other [Const (Naked_immediate 1)] None);
              (3%Z,
               Apply_cont_expr call_other [Const (Naked_immediate 2)]
                 None)]))).

Definition even_slot : function_slot := 1%positive.
Definition odd_slot : function_slot := 2%positive.
Definition even_code : code_id := 1%positive.
Definition odd_code : code_id := 2%positive.
Definition even_at_zero : value_slot := 1%positive.
Definition odd_at_zero : value_slot := 2%positive.

Definition parity_decls : list (function_slot * code_id) :=
  [(even_slot, even_code); (odd_slot, odd_code)].

Definition parity_value_slots : list (value_slot * simple) :=
  [(even_at_zero, Const (Naked_immediate 1));
   (odd_at_zero, Const (Naked_immediate 0))].

Definition parity_code_bindings : list static_binding :=
  [Bind_code even_code (parity_code even_slot odd_slot even_at_zero);
   Bind_code odd_code (parity_code odd_slot even_slot odd_at_zero)].

Let even : variable := 1%positive.
Let odd : variable := 2%positive.
Let done : continuation := 1%positive.
Let error : continuation := 2%positive.

(* The set made by a [Let], and [odd] called on [i]. *)
Definition parity_let (i : Z) : option expr :=
  option_map (Let_static parity_code_bindings)
    (let_closures [even; odd] parity_decls parity_value_slots
       (Apply
          (Apply_expr (Some (Var odd)) Indirect_unknown_arity
             [Const (Naked_immediate i)] done error [] parity_arity
             parity_arity))).

Definition even_symbol : symbol := 1%positive.
Definition odd_symbol : symbol := 2%positive.

(* The set bound statically, and [odd] called on [i]. *)
Definition parity_static (i : Z) : expr :=
  Let_static
    (parity_code_bindings
     ++ bind_closures [(even_slot, even_symbol); (odd_slot, odd_symbol)]
          parity_decls parity_value_slots)
    (Apply
       (Apply_expr (Some (Symbol odd_symbol)) (Direct odd_code)
          [Const (Naked_immediate i)] done error [] parity_arity
          parity_arity)).

(* Run on their own, both say that 3 is odd and that 2 is not. *)
Definition parity_let_statement : Prop :=
  ∀ (i answer : Z),
    (i, answer) ∈ [(3%Z, 1%Z); (2%Z, 0%Z)] ->
    ∃ e : expr,
      parity_let i = Some e
      ∧ behaves (State e [] [] empty_static_env empty_heap no_reads)
          (Exits done [Value_const (Naked_immediate answer)] empty_heap).

Definition parity_static_statement : Prop :=
  ∀ (i answer : Z),
    (i, answer) ∈ [(3%Z, 1%Z); (2%Z, 0%Z)] ->
    behaves (State (parity_static i) [] [] empty_static_env empty_heap no_reads)
      (Exits done [Value_const (Naked_immediate answer)] empty_heap).

(* Both are well-formed units, for every argument [i] in range: [i] is a
   naked immediate of the unit, and a well-formed unit has its numbers in
   range. *)
Definition parity_well_formed_statement : Prop :=
  ∀ i : Z,
    ocaml_int_in_range i = true ->
    well_formed_unit (Unit_interface done error) (parity_static i) = true
    ∧ ∃ e : expr,
        parity_let i = Some e
        ∧ well_formed_unit (Unit_interface done error) e = true.

(* In both, every set that has the code of one of the two functions is the
   one set of the unit, which in the static unit is static, with its two
   symbols. *)
Definition parity_sets_are_statement : Prop :=
  ∀ (i : Z) (c : code_id),
    c ∈ [even_code; odd_code] ->
    sets_are c parity_decls
      (Some [(even_slot, even_symbol); (odd_slot, odd_symbol)])
      (parity_static i)
    = true
    ∧ ∃ e : expr,
        parity_let i = Some e ∧ sets_are c parity_decls None e = true.

(* The static set with one of its two symbols bound, and the other
   projected from it. *)
Definition parity_partial : expr :=
  Let_static
    (parity_code_bindings
     ++ [Bind_symbol even_symbol
           (Static_const_closure_of_set even_slot
              [(even_slot, even_symbol); (odd_slot, odd_symbol)] parity_decls
              parity_value_slots)])
    (Let odd Value
       (Project_function_slot even_slot odd_slot (Symbol even_symbol))
       (Apply_cont (Apply_cont_expr done [Var odd] None))).

(* The machine gives the symbol that the set names for the other slot,
   which is bound to nothing. The unit is not well-formed. *)
Definition partial_static_set_statement : Prop :=
  behaves (State parity_partial [] [] empty_static_env empty_heap no_reads)
    (Exits done [Value_symbol odd_symbol] empty_heap)
  ∧ well_formed_unit (Unit_interface done error) parity_partial = false.

End Parity.
