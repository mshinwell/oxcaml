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

(* A normalisation that binds all the code of a unit at its head.

   This file is to be reviewed: [code_bindings], [without_code],
   [closures_in_scope] and [hoist_code], which are extracted and run by
   the validation of middle_end/flambda2/tests/semantics/, and the
   statements. The proofs are in FlambdaHoistCodeProofs.v, which needs no
   review. The README.md of middle_end/flambda2/rocq/ explains the terms
   run on its own and equivalent.

   The conversion from Lambda binds the code of a unit at its head, and
   Simplify may bind new code in a handler (FlambdaFloatCodeSpec.v says
   where each does). [hoist_code] moves the bindings of code of the
   toplevel of a unit, in handlers too ([code_bindings]), into one group
   around the rest of the unit ([without_code]). Bindings of deleted code
   stay for FlambdaNormaliseSpec.drop_deleted_code to remove. The bodies
   of code and the handlers of recursive continuations are not searched:
   the machine has no step for a call of code whose body binds something
   static, or for a recursive [Let_cont] whose handlers do.

   Binding code first could make a unit defined where it is undefined,
   when a closure is called before its code is bound, and could bind a
   code id twice, when a handler that is never entered binds it again.
   So [hoist_code] answers [None] unless the static bindings are outside
   loops and code and bind each code id once, as [well_formed_unit]
   asks, the code taken out has distinct code ids, and every closure and
   every direct call with no callee is of code bound by then
   ([closures_in_scope]). A unit that passes is equivalent, run on its
   own, to the unit with its code first
   ([hoist_code_program_equivalent_statement]). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaWellFormedSpec FlambdaImportsSpec FlambdaObserversSpec.
From OxCamlFlambda2 Require Import FlambdaSemanticsLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The code of the toplevel                                                 *)
(* ======================================================================== *)

Definition is_code (binding : static_binding) : bool :=
  match binding with
  | Bind_code _ _ => true
  | Bind_deleted_code _ | Bind_symbol _ _ => false
  end.

(* The bindings of code in the [Let_static]s of an expression, those of
   the body of a [Let_cont] before those of its handler. *)
Fixpoint code_bindings (e : expr) : list static_binding :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => code_bindings body
  | Let_static bindings body => filter is_code bindings ++ code_bindings body
  | Let_cont_non_recursive _ h body =>
    code_bindings body ++ handler_code_bindings h
  | Let_cont_recursive _ body => code_bindings body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with handler_code_bindings (h : continuation_handler)
    : list static_binding :=
  match h with
  | Handler _ _ handler => code_bindings handler
  end.

(* The expression without those bindings. A [Let_static] left with no
   binding stays. *)
Fixpoint without_code (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (without_code body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (without_code body)
  | Let_static bindings body =>
    Let_static (filter (fun binding => negb (is_code binding)) bindings)
      (without_code body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (handler_without_code h) (without_code body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (without_code body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with handler_without_code (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (without_code handler)
  end.

(* ======================================================================== *)
(* Closures are made of code that is bound                                  *)
(* ======================================================================== *)

(* CR mshinwell: this check is here, and not a premise taken from
   well-formedness, because FlambdaWellFormedSpec.well_formed_unit does
   not yet ask that the symbols and the code ids a term mentions are
   bound where they are mentioned (row 4 of the table of
   requests/C0-well-formed.md). When it does, this check and
   [closures_in_scope_run_statement] may give way to that condition and
   its invariant of states, but only if those give what is used here:
   that the code of every closure of a state is bound, so that a call
   finds the same code in both runs. The invariant as it is planned
   (every code id that a closure of a state holds is bound, or was
   declared deleted) is not enough by itself: if a code id that is
   declared deleted could be bound later, then with that code bound
   first a call of a closure made in between, which was undefined,
   would run. So the replacement needs that condition together with
   the one planned beside it, that the static names of a unit are
   distinct with the declarations of deleted code counted (a code id
   declared deleted is then not bound by the unit); this check stays
   until both are there. The check is not
   that condition for code ids. It asks less: of the closures that are
   made and of the direct calls with no callee, and not of a direct
   call that has a callee, which names a code id too (the machine has
   no step for such a call unless its callee is a closure of the code
   named, so closures are enough for it). And it asks more in
   two places: a handler is given only the code that is bound where its
   [Let_cont] is, where that condition also gives a handler the code
   that the body of its [Let_cont] binds on every way to it; and the
   code of a closure is to be bound, where that condition accepts code
   that is declared deleted. For a unit that fails the check in either
   place no code is moved; if it needed that to be validated, it stays
   not validated. *)

Definition decls_bound (bound : code_id -> bool)
    (decls : list (function_slot * code_id)) : bool :=
  forallb (fun decl => bound (snd decl)) decls.

Definition named_closures_bound (bound : code_id -> bool) (d : named)
    : bool :=
  match d with
  | Set_of_closures code _ => bound code
  | Closure_of_set _ decls _ => decls_bound bound decls
  | Simple _ | Prim _ _ | Project_value_slot _ _
  | Project_value_slot_from _ _ _ | Project_function_slot _ _ _ =>
    true
  end.

Definition const_closures_bound (bound : code_id -> bool)
    (const : static_const) : bool :=
  match const with
  | Static_const_set_of_closures code _ => bound code
  | Static_const_closure_of_set _ _ decls _ => decls_bound bound decls
  | Static_const_block _ _ | Static_const_boxed_number _
  | Static_const_immutable_string _
  | Static_const_immutable_value_array _ =>
    true
  end.

(* A direct call with no callee names code that [bound] accepts. Every
   other call passes; one with no callee that is not direct is undefined
   (FlambdaSemanticsCallSpec.shape_of_no_callee_call). *)
Definition call_code_bound (bound : code_id -> bool) (ap : apply_expr)
    : bool :=
  match ap_callee ap, ap_call_kind ap with
  | None, Direct code => bound code
  | None, (Indirect_unknown_arity | Indirect_known_arity _) | Some _, _ =>
    true
  end.

(* [bound] with the code ids [ids] added. *)
Definition bound_with (ids : list code_id) (bound : code_id -> bool)
    : code_id -> bool :=
  fun id => among id ids || bound id.

(* Every closure made in the expression, in handlers and code too, and the
   code of every direct call with no callee, is of code that [bound]
   accepts or that a [Let_static] around it binds, its own included. A
   handler gets only the code that is bound where its [Let_cont] is. *)
Fixpoint closures_in_scope (bound : code_id -> bool) (e : expr) : bool :=
  match e with
  | Let _ _ d body =>
    named_closures_bound bound d && closures_in_scope bound body
  | Let_set_of_closures _ decls _ body =>
    decls_bound bound decls && closures_in_scope bound body
  | Let_static bindings body =>
    let bound := bound_with (flat_map code_ids_of_binding bindings) bound in
    forallb (binding_closures_in_scope bound) bindings
    && closures_in_scope bound body
  | Let_cont_non_recursive _ h body =>
    handler_closures_in_scope bound h && closures_in_scope bound body
  | Let_cont_recursive handlers body =>
    forallb (fun '(_, h) => handler_closures_in_scope bound h) handlers
    && closures_in_scope bound body
  | Apply ap => call_code_bound bound ap
  | Apply_cont _ | Switch _ _ | Invalid => true
  end
with handler_closures_in_scope (bound : code_id -> bool)
    (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => closures_in_scope bound handler
  end
with binding_closures_in_scope (bound : code_id -> bool)
    (binding : static_binding) : bool :=
  match binding with
  | Bind_code _ c => code_closures_in_scope bound c
  | Bind_deleted_code _ => true
  | Bind_symbol _ const => const_closures_bound bound const
  end
with code_closures_in_scope (bound : code_id -> bool) (c : code) : bool :=
  match c with
  | Code _ _ _ _ _ body => closures_in_scope bound body
  end.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* The unit with its code bound first, if it passes the checks. *)
Definition hoist_code (e : expr) : option expr :=
  let codes := code_bindings e in
  if
    statics_outside_loops_and_code true e
    && distinct (static_names code_ids_of_binding e)
    && distinct (flat_map code_ids_of_binding codes)
    && closures_in_scope (fun _ => false) e
  then Some (Let_static codes (without_code e))
  else None.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* A unit that passes and the unit with its code first are equivalent,
   both run on their own. *)
Definition hoist_code_program_equivalent_statement : Prop :=
  ∀ e e' : expr,
    hoist_code e = Some e' ->
    equivalent (State e [] [] empty_static_env empty_heap no_reads)
      (State e' [] [] empty_static_env empty_heap no_reads).

(* The same, both run from their imports. No premise is added: the
   static environment of the imports binds no code. *)
Definition hoist_code_equivalent_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (e e' : expr),
    hoist_code e = Some e' ->
    equivalent (State e [] [] (imports_statics imports) empty_heap no_reads)
      (State e' [] [] (imports_statics imports) empty_heap no_reads).

(* The two units are equivalent when run from their imports with the same
   continuation environment of observers (FlambdaObserversSpec.observers). *)
Definition hoist_code_equivalent_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (conts : cont_env)
    (e e' : expr),
    hoist_code e = Some e' ->
    observers [] conts ->
    equivalent (State e [] conts (imports_statics imports) empty_heap no_reads)
      (State e' [] conts (imports_statics imports) empty_heap no_reads).

(* The invariant that [closures_in_scope] is for. Every closure in a
   value, or in what a symbol is bound to ([allocated_closures_bound]),
   is of code that [bound] accepts, for each function of its set. *)
Fixpoint value_closures_bound (bound : code_id -> bool) (v : value) : bool :=
  match v with
  | Value_const _ | Value_symbol _ | Value_boxed_number _
  | Value_location _ =>
    true
  | Value_closure code slots =>
    bound code
    && forallb (fun slot => value_closures_bound bound (snd slot)) slots
  | Value_closure_of_set _ decls slots =>
    decls_bound bound decls
    && forallb (fun slot => value_closures_bound bound (snd slot)) slots
  | Value_block _ fields | Value_immutable_array fields =>
    forallb (value_closures_bound bound) fields
  | Value_partial_application callee args _ =>
    value_closures_bound bound callee
    && forallb (value_closures_bound bound) args
  end.

Definition allocated_closures_bound (bound : code_id -> bool)
    (allocated : statically_allocated_value) : bool :=
  match allocated with
  | Static_closure code slots =>
    bound code
    && forallb (fun slot => value_closures_bound bound (snd slot)) slots
  | Static_closure_of_set _ _ decls slots =>
    decls_bound bound decls
    && forallb (fun slot => value_closures_bound bound (snd slot)) slots
  | Static_block _ fields => forallb (value_closures_bound bound) fields
  | Static_immutable_array elements =>
    forallb (value_closures_bound bound) elements
  | Static_boxed_number contents => value_closures_bound bound contents
  | Static_string _ | Static_imported _ => true
  end.

(* Every closure that the state holds, in a variable, in what a
   continuation keeps, in a cell of the heap or in what a symbol is bound
   to, is of code that the static environment of the state binds. *)
Definition closures_bound (s : state) : Prop :=
  state_values_all
    (fun statics v => value_closures_bound (code_id_bound statics) v = true)
    (fun statics allocated =>
       allocated_closures_bound (code_id_bound statics) allocated = true)
    s.

(* No state of a run of a unit that passes [closures_in_scope], run on
   its own, holds a closure of code that is not bound, so no such closure
   is called. *)
Definition closures_in_scope_run_statement : Prop :=
  ∀ (e : expr) (n : nat) (s : state),
    closures_in_scope (fun _ => false) e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    closures_bound s.

(* [code_bindings] and [without_code] commute with renaming, and renaming
   does not change the answer of [closures_in_scope]. A renaming renames
   no code id. *)
Definition code_bindings_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    code_bindings (rename_expr r e)
    = map (rename_static_binding r) (code_bindings e).

Definition without_code_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    rename_expr r (without_code e) = without_code (rename_expr r e).

Definition closures_in_scope_equivariant_statement : Prop :=
  ∀ (r : renaming) (bound : code_id -> bool) (e : expr),
    closures_in_scope bound (rename_expr r e) = closures_in_scope bound e.
