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

(* A condition of scope on states, which every step of a run keeps.

   This file is to be reviewed: [cont_in_scope] and [state_in_scope]
   against [step] (FlambdaSemanticsStepSpec.v), [variables_read] against the
   evaluations that [step] makes, and the statements.

   A unit that passes [names_in_scope] and [code_closed]
   (FlambdaBindersSpec.v) uses no variable and no continuation that is not
   bound around the use. The machine, though, runs a state, in which part of
   the unit is the expression, part is in the handlers that the
   continuations keep, and part is the code of the static environment.
   [state_in_scope] asks, with [outer] the continuations by which the run
   may leave, that:
   - the free variables of the expression have values, its free
     continuations are bound or among [outer], and its code is closed;
   - each handler that a continuation keeps, and each handler of its
     recursive group, is scoped in the same way by the environments kept,
     and so on through the continuations kept;
   - each way out [Outer k] in a continuation environment has [k] in [outer];
   - the code that the static environment binds is closed.

   The first state of such a unit is in scope ([unit_in_scope_statement]).
   A step keeps a state in scope and exits only by one of [outer]
   ([step_in_scope_statement]), and the step of a state in scope reads no
   variable that has no value ([in_scope_reads_bound_statement]).
   [unit_run_statement] says the same of reads and exits for a unit's run.

   The README.md of middle_end/flambda2/rocq/ explains the terms way out and
   closed code. The proofs are in FlambdaScopeProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaBindersSpec FlambdaSemanticsSpec.
Import ListNotations.

(* ======================================================================== *)
(* States in scope                                                          *)
(* ======================================================================== *)

(* The free variables of the expression are among [vs], its free
   continuations among [ks], and the code bound in it is closed. *)
Definition expr_scoped (vs : list variable) (ks : list continuation)
    (e : expr) : Prop :=
  names_among vs ks e = true ∧ code_closed e = true.

Definition handler_scoped (vs : list variable) (ks : list continuation)
    (h : continuation_handler) : Prop :=
  handler_names_among vs ks h = true ∧ handler_code_closed h = true.

(* A way out is in scope when it is one of [outer]. A closure is in scope
   when its handler and the handlers of its recursive group are scoped by
   the variables it keeps and by the continuations of the group, those it
   keeps and [outer], and when the continuations it keeps are in scope.
   The other values are in scope when the continuations they hold are. *)
Fixpoint cont_in_scope (outer : list continuation) (c : cont_value) : Prop :=
  match c with
  | Outer k => among k outer = true
  | Extra_args c _ => cont_in_scope outer c
  | Closure h vars conts recursive =>
    let vs := map fst vars in
    let ks := map fst recursive ++ map fst conts ++ outer in
    handler_scoped vs ks h
    ∧ Forall (fun binding => handler_scoped vs ks (snd binding)) recursive
    ∧ fold_right
        (fun binding rest => cont_in_scope outer (snd binding) ∧ rest) True
        conts
  | Over_application _ _ _ return_to exn_to =>
    cont_in_scope outer return_to ∧ cont_in_scope outer exn_to
  | Return_at _ return_to => cont_in_scope outer return_to
  end.

Definition conts_in_scope (outer : list continuation) (conts : cont_env)
    : Prop :=
  fold_right (fun binding rest => cont_in_scope outer (snd binding) ∧ rest)
    True conts.

(* A continuation free in the expression that the continuation environment
   does not bind is a way out ([resolve]), so it must be among [outer]. *)
Definition state_in_scope (outer : list continuation) (s : state) : Prop :=
  expr_scoped (map fst (state_vars s)) (map fst (state_conts s) ++ outer)
    (state_expr s)
  ∧ conts_in_scope outer (state_conts s)
  ∧ Forall (fun binding => code_is_closed (snd binding) = true)
      (static_code (state_statics s)).

(* ======================================================================== *)
(* A run stays in scope                                                     *)
(* ======================================================================== *)

(* A unit whose names are in scope and whose code is closed starts in
   scope, with its return and exception continuations as the ways out. *)
Definition unit_in_scope_statement : Prop :=
  ∀ (unit_return unit_exn : continuation) (e : expr),
    names_in_scope unit_return unit_exn e = true ->
    code_closed e = true ->
    state_in_scope [unit_return; unit_exn]
      (State e [] [] empty_static_env empty_heap no_reads).

(* If the step of a state in scope is defined, it reaches another state in
   scope or exits through one of [outer]. *)
Definition step_in_scope_statement : Prop :=
  ∀ (outer : list continuation) (s : state),
    state_in_scope outer s ->
    match step s with
    | Step s' => state_in_scope outer s'
    | Exit k _ _ _ => among k outer = true
    | Undefined => True
    end.

(* ======================================================================== *)
(* A state in scope reads no variable that has no value                     *)
(* ======================================================================== *)

(* The variables whose values the step of an expression may ask for: the
   free variables of the simples that it evaluates. A [Let_static]
   evaluates its static constants and not its code; a [Let_cont] reads
   none. *)
Definition variables_read (e : expr) : list variable :=
  match e with
  | Let _ _ defining_expr _ => free_variables_of_named defining_expr
  | Let_set_of_closures _ _ value_slots _ =>
    free_variables_of_value_slots value_slots
  | Let_static bindings _ =>
    flat_map
      (fun binding =>
         match binding with
         | Bind_symbol _ const => free_variables_of_static_const const
         | Bind_code _ _ | Bind_deleted_code _ => []
         end)
      bindings
  | Apply ap => free_variables_of_apply ap
  | Apply_cont ac => free_variables_of_apply_cont ac
  | Switch scrutinee _ => free_variables_of_simple scrutinee
  | Let_cont_non_recursive _ _ _ | Let_cont_recursive _ _ | Invalid => []
  end.

(* True when the step of the state may ask for the value of a variable that
   has none. [eval_simple] has no value for such a variable, and only for
   such a variable. *)
Definition reads_unbound_variable (s : state) : bool :=
  existsb (fun x => negb (is_bound x (state_vars s)))
    (variables_read (state_expr s)).

Definition in_scope_reads_bound_statement : Prop :=
  ∀ (outer : list continuation) (s : state),
    state_in_scope outer s -> reads_unbound_variable s = false.

(* ======================================================================== *)
(* The run of a unit                                                        *)
(* ======================================================================== *)

(* The unit has its names in scope and its code closed, and is run on its
   own. If the run is defined, it reaches a state that reads no variable that
   has no value, or it exits by the unit's return or exception continuation. *)
Definition unit_run_statement : Prop :=
  ∀ (unit_return unit_exn : continuation) (e : expr) (n : nat),
    names_in_scope unit_return unit_exn e = true ->
    code_closed e = true ->
    match run n (State e [] [] empty_static_env empty_heap no_reads) with
    | Step s => reads_unbound_variable s = false
    | Exit k _ _ _ => k = unit_return ∨ k = unit_exn
    | Undefined => True
    end.
