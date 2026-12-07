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

(* Removing unprojected value slots from static sets of closures.

   This file is to be reviewed: [drop_slots], against what Simplify does
   (below); [slots_unused], the check; [drop_unused_slots], which is
   extracted and run by the validation of
   middle_end/flambda2/tests/semantics/; and the statements.

   What Simplify does: for static and newly lifted sets of closures
   (FlambdaLiftSpec.v), [remove_unused_value_slots]
   (simplify/expr_builder.ml) keeps only the slots that are imported or in
   [UA.used_value_slots] ([Name_occurrences.value_slot_is_used_or_imported]).
   On the way down, [simplify_project_value_slot] records a use with
   [DA.add_use_of_value_slot] when it needs a meet
   (simplify/simplify_unary_primitive.ml), so the rebuilt term need not
   project every slot that is kept.

   [drop_slots dropped e] removes the value slots [dropped] from every
   static set of closures that [e] binds, and [slots_unused dropped e]
   checks that [e], code and handlers included, projects none of them.
   That is enough for a unit run on its own, not under all environments,
   where the term may be given a closure whose code projects a dropped
   slot. A value that refers to a symbol does not contain its binding, so
   no premise limits the values that the unit exits with. The model has no
   imported value slots, so [dropped] may be any list; it is not trusted.

   The rewrite refines and is not an equivalence: a dropped slot holding a
   variable with no value can make the binding undefined before and not
   after. README.md of middle_end/flambda2/rocq/ explains the terms used
   here. The proofs, in FlambdaUnusedSlotsProofs.v, need no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaUnusedStaticsSpec
  FlambdaImportsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* The value slots that are not among [dropped], in their order. *)
Definition keep_slots {A : Type} (dropped : list value_slot)
    (slots : list (value_slot * A)) : list (value_slot * A) :=
  filter (fun slot => negb (among (fst slot) dropped)) slots.

(* A static set of closures without the value slots [dropped]. *)
Definition drop_slots_static_const (dropped : list value_slot)
    (const : static_const) : static_const :=
  match const with
  | Static_const_set_of_closures code value_slots =>
    Static_const_set_of_closures code (keep_slots dropped value_slots)
  | Static_const_closure_of_set slot closure_symbols function_decls
      value_slots =>
    Static_const_closure_of_set slot closure_symbols function_decls
      (keep_slots dropped value_slots)
  | Static_const_block _ _ | Static_const_boxed_number _
  | Static_const_immutable_string _
  | Static_const_immutable_value_array _ =>
    const
  end.

(* The expression with the value slots [dropped] removed from every static
   set of closures that it binds, including those in handlers and code. *)
Fixpoint drop_slots (dropped : list value_slot) (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (drop_slots dropped body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (drop_slots dropped body)
  | Let_static bindings body =>
    Let_static (map (drop_slots_binding dropped) bindings)
      (drop_slots dropped body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (drop_slots_handler dropped h)
      (drop_slots dropped body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, drop_slots_handler dropped h)) handlers)
      (drop_slots dropped body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with drop_slots_handler (dropped : list value_slot)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (drop_slots dropped handler)
  end
with drop_slots_binding (dropped : list value_slot)
    (binding : static_binding) : static_binding :=
  match binding with
  | Bind_code id c => Bind_code id (drop_slots_code dropped c)
  | Bind_deleted_code _ => binding
  | Bind_symbol s const =>
    Bind_symbol s (drop_slots_static_const dropped const)
  end
with drop_slots_code (dropped : list value_slot) (c : code) : code :=
  match c with
  | Code params my_closure ret exn metadata body =>
    Code params my_closure ret exn metadata (drop_slots dropped body)
  end.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* The defining expression projects no value slot of [dropped]. *)
Definition named_projects_none (dropped : list value_slot) (d : named)
    : bool :=
  match d with
  | Project_value_slot slot _ | Project_value_slot_from _ slot _ =>
    negb (among slot dropped)
  | Simple _ | Prim _ _ | Set_of_closures _ _ | Closure_of_set _ _ _
  | Project_function_slot _ _ _ =>
    true
  end.

(* The expression, including its handlers and code, projects no value slot
   of [dropped]. *)
Fixpoint slots_unused (dropped : list value_slot) (e : expr) : bool :=
  match e with
  | Let _ _ d body =>
    named_projects_none dropped d && slots_unused dropped body
  | Let_set_of_closures _ _ _ body => slots_unused dropped body
  | Let_static bindings body =>
    forallb (binding_slots_unused dropped) bindings
    && slots_unused dropped body
  | Let_cont_non_recursive _ h body =>
    handler_slots_unused dropped h && slots_unused dropped body
  | Let_cont_recursive handlers body =>
    forallb (fun '(_, h) => handler_slots_unused dropped h) handlers
    && slots_unused dropped body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => true
  end
with handler_slots_unused (dropped : list value_slot)
    (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => slots_unused dropped handler
  end
with binding_slots_unused (dropped : list value_slot)
    (binding : static_binding) : bool :=
  match binding with
  | Bind_code _ c => code_slots_unused dropped c
  | Bind_deleted_code _ | Bind_symbol _ _ => true
  end
with code_slots_unused (dropped : list value_slot) (c : code) : bool :=
  match c with
  | Code _ _ _ _ _ body => slots_unused dropped body
  end.

(* The unit without the value slots [dropped] in its static sets of
   closures, if it projects none of them. *)
Definition drop_unused_slots (dropped : list value_slot) (e : expr)
    : option expr :=
  if slots_unused dropped e then Some (drop_slots dropped e) else None.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* What [drop_unused_slots] gives refines the unit, run on its own. *)
Definition drop_unused_slots_program_refines_statement : Prop :=
  ∀ (dropped : list value_slot) (e e' : expr),
    drop_unused_slots dropped e = Some e' -> program_refines e e'.

(* The same for a unit run from its imports, with no further premise: an
   import is not a closure, so it has no slot to remove, and the rewrite
   moves no binding. *)
Definition drop_unused_slots_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (dropped : list value_slot)
    (e e' : expr),
    drop_unused_slots dropped e = Some e' -> unit_refines imports e e'.

(* The rewrite adds no projection and removes none: the check, for any list
   of slots, gives the same answer after it as before. *)
Definition drop_slots_slots_unused_statement : Prop :=
  ∀ (dropped dropped' : list value_slot) (e : expr),
    slots_unused dropped' (drop_slots dropped e) = slots_unused dropped' e.

(* The rewrite and the check commute with renaming, which renames no
   value slot. *)
Definition drop_slots_equivariant_statement : Prop :=
  ∀ (r : renaming) (dropped : list value_slot) (e : expr),
    rename_expr r (drop_slots dropped e) = drop_slots dropped (rename_expr r e).

Definition slots_unused_equivariant_statement : Prop :=
  ∀ (r : renaming) (dropped : list value_slot) (e : expr),
    slots_unused dropped (rename_expr r e) = slots_unused dropped e.
