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

(* A normalisation that uses the closures that [Let_static]s bind.
   It replaces the projection of a value slot from such a closure by what
   the slot holds, where the closure has the slot and, if the projection
   names a function slot, is at it. It makes an indirect call of unknown
   arity direct when it finds the callee's code id.

   This file is to be reviewed: [use_known_closures] and what it is made
   of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statements.

   Simplify does both from the type of a closure that it knows
   (simplify/simplify_unary_primitive.ml, [simplify_project_value_slot];
   simplify/simplify_apply_expr.ml, [simplify_function_call]), and a
   symbol has the type of the closure that it is bound to.
   FlambdaAliasesSpec.follow_aliases does the same for a variable that a
   [Let] binds to a closure; [use_known_closures] does it for a symbol
   that a [Let_static] binds to one.

   The pass records the closures of the [Let_static]s that it passes
   ([known_closures]). Under a binder of a variable it forgets those that
   hold the variable in a value slot ([forget_slot_var]), so it asks
   nothing of the names of the term. It goes into the handlers of
   non-recursive continuations, but not into those of recursive ones nor
   into code. Inlining the direct calls is the work of another pass,
   FlambdaNormaliseSpec.inline_calls.

   The result refines the term under all environments. The pass commutes
   with renaming; for [use_closures_knowing], what is known is renamed by
   [rename_known_closures], which is also to be reviewed. The README.md of
   middle_end/flambda2/rocq/ explains the terms normalisation, refinement
   and commutes with renaming. The proofs are in
   FlambdaKnownClosuresProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaNormaliseSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is known                                                            *)
(* ======================================================================== *)

(* The symbols known to be closures, each with the constant that it is
   bound to. A symbol may be listed more than once; the first entry is
   the one used. *)
Definition known_closures : Type := list (symbol * static_const).

(* The symbol and the closure, if the binding binds a symbol to a
   closure. *)
Definition static_closure_made (binding : static_binding)
    : list (symbol * static_const) :=
  match binding with
  | Bind_symbol s
      ((Static_const_set_of_closures _ _
       | Static_const_closure_of_set _ _ _ _) as const) =>
    [(s, const)]
  | Bind_symbol _
      (Static_const_block _ _ | Static_const_boxed_number _
      | Static_const_immutable_string _
      | Static_const_immutable_value_array _)
  | Bind_code _ _ | Bind_deleted_code _ =>
    []
  end.

(* What is known in the body of a [Let_static]: its closures, followed by
   what is known outside it. *)
Definition closures_under_statics (known : known_closures)
    (bindings : list static_binding) : known_closures :=
  flat_map static_closure_made bindings ++ known.

(* What is known under a new binder of [x]: the closures that hold [x] in
   a value slot are dropped, since [x] names something else there. *)
Definition forget_slot_var (x : variable) (known : known_closures)
    : known_closures :=
  filter
    (fun entry =>
       negb (var_in_static_binding x (Bind_symbol (fst entry) (snd entry))))
    known.

(* [forget_slot_var] of each variable of [xs], in order. *)
Fixpoint forget_slot_vars (xs : list variable) (known : known_closures)
    : known_closures :=
  match xs with
  | [] => known
  | x :: xs => forget_slot_vars xs (forget_slot_var x known)
  end.

(* ======================================================================== *)
(* Reading a slot                                                           *)
(* ======================================================================== *)

(* The function slot that a static closure is at, and its value slots.
   A closure of a set of one function, with no function slot named, is at
   [unnamed_function_slot], as in [closure_in_set] (FlambdaValueSpec.v). *)
Definition static_closure_slots (const : static_const)
    : option (function_slot * list (value_slot * simple)) :=
  match const with
  | Static_const_set_of_closures _ slots =>
    Some (unnamed_function_slot, slots)
  | Static_const_closure_of_set slot _ _ slots => Some (slot, slots)
  | Static_const_block _ _ | Static_const_boxed_number _
  | Static_const_immutable_string _
  | Static_const_immutable_value_array _ =>
    None
  end.

(* What the value slot [slot] holds in the closure that [closure] is
   known to be. If [project_from] is given, the closure must be at that
   function slot. *)
Definition slot_read (known : known_closures)
    (project_from : option function_slot) (slot : value_slot)
    (closure : simple) : option simple :=
  match closure with
  | Symbol s =>
    match lookup s known with
    | Some const =>
      match static_closure_slots const with
      | Some (at_slot, slots) =>
        match project_from with
        | Some from => if Pos.eqb at_slot from then lookup slot slots else None
        | None => lookup slot slots
        end
      | None => None
      end
    | None => None
    end
  | Var _ | Const _ => None
  end.

(* Where [slot_read] finds what the slot holds, that replaces the
   projection. The [Let] stays, and its variable is then an alias, which
   [follow_aliases] follows. *)
Definition read_slot_named (known : known_closures) (d : named) : named :=
  match d with
  | Project_value_slot slot closure =>
    match slot_read known None slot closure with
    | Some contents => Simple contents
    | None => d
    end
  | Project_value_slot_from project_from slot closure =>
    match slot_read known (Some project_from) slot closure with
    | Some contents => Simple contents
    | None => d
    end
  | Simple _ | Prim _ _ | Set_of_closures _ _ | Closure_of_set _ _ _
  | Project_function_slot _ _ _ =>
    d
  end.

(* The code of a static closure: for a closure of a set, that of the
   function slot it is at. *)
Definition static_closure_code (const : static_const) : option code_id :=
  match const with
  | Static_const_set_of_closures code _ => Some code
  | Static_const_closure_of_set slot _ function_decls _ =>
    lookup slot function_decls
  | Static_const_block _ _ | Static_const_boxed_number _
  | Static_const_immutable_string _
  | Static_const_immutable_value_array _ =>
    None
  end.

(* The code of the closure that the callee is known to be. *)
Definition callee_code (known : known_closures) (callee : simple)
    : option code_id :=
  match callee with
  | Symbol s =>
    match lookup s known with
    | Some const => static_closure_code const
    | None => None
    end
  | Var _ | Const _ => None
  end.

(* Only an indirect call of unknown arity whose callee has known code
   becomes direct. A known-arity call is undefined if the argument and
   parameter arities differ in length
   (FlambdaKnownAritySpec.known_arity_other_arity_statement). *)
Definition call_known_closure (known : known_closures) (ap : apply_expr)
    : apply_expr :=
  match
    ap_call_kind ap,
    match ap_callee ap with
    | Some callee => callee_code known callee
    | None => None
    end
  with
  | Indirect_unknown_arity, Some code =>
    Apply_expr (ap_callee ap) (Direct code) (ap_args ap) (ap_continuation ap)
      (ap_exn_continuation ap) (ap_exn_extra_args ap) (ap_args_arity ap)
      (ap_return_arity ap)
  | Indirect_unknown_arity, None | Direct _, _ | Indirect_known_arity _, _ =>
    ap
  end.

Fixpoint use_closures_knowing (known : known_closures) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind (read_slot_named known d)
      (use_closures_knowing (forget_slot_var x known) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (use_closures_knowing (forget_slot_vars xs known) body)
  | Let_static bindings body =>
    Let_static bindings
      (use_closures_knowing (closures_under_statics known bindings) body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (use_closures_in_handler known h)
      (use_closures_knowing known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (use_closures_knowing known body)
  | Apply ap => Apply (call_known_closure known ap)
  | Apply_cont _ | Switch _ _ | Invalid => e
  end
with use_closures_in_handler (known : known_closures)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (use_closures_knowing (forget_slot_vars params known) handler)
  end.

Definition use_known_closures (e : expr) : expr := use_closures_knowing [] e.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Definition use_known_closures_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (use_known_closures e).

(* The theorem assumes that, for every entry of [known], its symbol is
   bound in [statics] to what its constant evaluates to under [vars]. Then
   wherever [d] evaluates to [v], so does [read_slot_named known d]. *)
Definition read_slot_named_sound_statement : Prop :=
  ∀ (known : known_closures) (statics : static_env) (vars : env)
    (d : named) (v : value),
    (∀ (s : symbol) (const : static_const),
      (s, const) ∈ known ->
      ∃ allocated : statically_allocated_value,
        eval_static_const vars const = Some allocated
        ∧ lookup s (static_values statics) = Some allocated) ->
    eval_named statics vars d = Some v ->
    eval_named statics vars (read_slot_named known d) = Some v.

(* Under the same assumption, the call made direct takes the same step as
   the call. *)
Definition call_known_closure_sound_statement : Prop :=
  ∀ (known : known_closures) (statics : static_env) (hp : heap)
    (rd : read_record) (vars : env)
    (conts : cont_env) (ap : apply_expr),
    (∀ (s : symbol) (const : static_const),
      (s, const) ∈ known ->
      ∃ allocated : statically_allocated_value,
        eval_static_const vars const = Some allocated
        ∧ lookup s (static_values statics) = Some allocated) ->
    step (State (Apply (call_known_closure known ap)) vars conts statics hp rd)
    = step (State (Apply ap) vars conts statics hp rd).

(* The action of a renaming on what is known: the constants are renamed,
   the symbols are not. *)
Definition rename_known_closures (r : renaming) (known : known_closures)
    : known_closures :=
  map_values (rename_static_const r) known.

(* The pass commutes with renaming, what is known being renamed with the
   term. *)
Definition use_closures_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : known_closures) (e : expr),
    rename_expr r (use_closures_knowing known e)
    = use_closures_knowing (rename_known_closures r known) (rename_expr r e).

Definition use_known_closures_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    rename_expr r (use_known_closures e) = use_known_closures (rename_expr r e).
