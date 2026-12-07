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

(* The action of a renaming on terms, its laws, and what it does to
   the free names of a term.

   This file is to be reviewed, against the functions [apply_renaming]
   and [free_names] of middle_end/flambda2/terms/. In this order:
   - [rename_simple] to [rename_handlers]: the compiler's
     [apply_renaming] on each sort of term. It renames bound and free
     occurrences alike, so it never captures. It goes into code: the
     parameters of code, [my_closure], its two continuations and its
     body are renamed;
   - the laws of a group: identity, composition, inverse;
   - the free variables and the free continuations of a renamed term
     (the functions of FlambdaBindersSpec.v) are those of the term,
     renamed, in the same order; a renaming keeps [code_closed],
     [binders_distinct] and [names_in_scope];
   - simples, named expressions and static constants as types whose
     values contain names (FlambdaNameAbstractionSpec.v), each with the
     statement that the laws of that interface hold;
   - [closed_expr], an expression whose code is closed, and the action
     on it;
   - [expr_finitely_supported_statement]: some variables and some
     continuations are such that a renaming which moves none of them
     leaves the expression as it is. With equality these are the names
     that occur, the bound ones among them, and not the free names.
   The proofs are in FlambdaFiniteSupportExprProofs.v. The README.md of
   middle_end/flambda2/rocq/ explains the terms closed code and renaming. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaBindersSpec FlambdaPermutationSpec FlambdaRenamingSpec
  FlambdaNameAbstractionSpec.
Import ListNotations.
Import Nominal.

(* [apply_renaming], on each sort of term. *)
Definition rename_simple (r : renaming) (s : simple) : simple :=
  match s with
  | Var x => Var (rename_variable r x)
  | Symbol sym => Symbol sym
  | Const c => Const c
  end.

Definition rename_named (r : renaming) (defining_expr : named) : named :=
  match defining_expr with
  | Simple s => Simple (rename_simple r s)
  | Prim p args => Prim p (map (rename_simple r) args)
  | Set_of_closures code value_slots =>
    Set_of_closures code
      (map (fun slot => (fst slot, rename_simple r (snd slot))) value_slots)
  | Closure_of_set slot function_decls value_slots =>
    Closure_of_set slot function_decls
      (map (fun slot => (fst slot, rename_simple r (snd slot))) value_slots)
  | Project_value_slot slot closure =>
    Project_value_slot slot (rename_simple r closure)
  | Project_value_slot_from project_from slot closure =>
    Project_value_slot_from project_from slot (rename_simple r closure)
  | Project_function_slot move_from move_to closure =>
    Project_function_slot move_from move_to (rename_simple r closure)
  end.

Definition rename_trap_action (r : renaming) (action : trap_action)
    : trap_action :=
  match action with
  | Push exn_handler => Push (rename_continuation r exn_handler)
  | Pop exn_handler kind => Pop (rename_continuation r exn_handler) kind
  end.

Definition rename_apply_cont (r : renaming) (ac : apply_cont) : apply_cont :=
  Apply_cont_expr (rename_continuation r (ac_continuation ac))
    (map (rename_simple r) (ac_args ac))
    (option_map (rename_trap_action r) (ac_trap_action ac)).

(* A renaming acts on the variables and the continuations of a term.
   Symbols, code ids, value slots and function slots are not renamed.
   Kinds, arities and metadata have no names in them and are left as
   they are. *)
Definition rename_static_const (r : renaming) (const : static_const)
    : static_const :=
  match const with
  | Static_const_set_of_closures code value_slots =>
    Static_const_set_of_closures code
      (map (fun slot => (fst slot, rename_simple r (snd slot))) value_slots)
  | Static_const_closure_of_set slot closure_symbols function_decls
      value_slots =>
    Static_const_closure_of_set slot closure_symbols function_decls
      (map (fun slot => (fst slot, rename_simple r (snd slot))) value_slots)
  | Static_const_block tag fields =>
    Static_const_block tag (map (rename_simple r) fields)
  | Static_const_boxed_number contents =>
    Static_const_boxed_number (rename_simple r contents)
  | Static_const_immutable_string bytes => Static_const_immutable_string bytes
  | Static_const_immutable_value_array elements =>
    Static_const_immutable_value_array (map (rename_simple r) elements)
  end.

Definition rename_apply (r : renaming) (ap : apply_expr) : apply_expr :=
  Apply_expr (option_map (rename_simple r) (ap_callee ap)) (ap_call_kind ap)
    (map (rename_simple r) (ap_args ap))
    (rename_continuation r (ap_continuation ap))
    (rename_continuation r (ap_exn_continuation ap))
    (map (fun arg => (rename_simple r (fst arg), snd arg))
       (ap_exn_extra_args ap))
    (ap_args_arity ap) (ap_return_arity ap).

(* [apply_renaming], [apply_renaming_continuation_handler],
   [apply_renaming_static_const_or_code] and
   [apply_renaming_function_params_and_body] of terms/flambda.ml. Code is
   renamed as everything else is: its parameters, [my_closure], its two
   continuations and its body, as the compiler renames it
   ([Code0.apply_renaming]). *)
Fixpoint rename_expr (r : renaming) (e : expr) : expr :=
  match e with
  | Let x kind defining_expr body =>
    Let (rename_variable r x) kind (rename_named r defining_expr)
      (rename_expr r body)
  | Let_set_of_closures bound_vars function_decls value_slots body =>
    Let_set_of_closures (map (rename_variable r) bound_vars) function_decls
      (map (fun slot => (fst slot, rename_simple r (snd slot))) value_slots)
      (rename_expr r body)
  | Let_static bindings body =>
    Let_static (map (rename_static_binding r) bindings) (rename_expr r body)
  | Let_cont_non_recursive k handler body =>
    Let_cont_non_recursive (rename_continuation r k)
      (rename_handler r handler) (rename_expr r body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (rename_continuation r k, rename_handler r h))
         handlers)
      (rename_expr r body)
  | Apply ap => Apply (rename_apply r ap)
  | Apply_cont ac => Apply_cont (rename_apply_cont r ac)
  | Switch scrutinee arms =>
    Switch (rename_simple r scrutinee)
      (map (fun arm => (fst arm, rename_apply_cont r (snd arm))) arms)
  | Invalid => Invalid
  end
with rename_handler (r : renaming) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler (map (rename_variable r) params) metadata (rename_expr r handler)
  end
with rename_static_binding (r : renaming) (binding : static_binding)
    : static_binding :=
  match binding with
  | Bind_code id c => Bind_code id (rename_code r c)
  | Bind_deleted_code id => Bind_deleted_code id
  | Bind_symbol s const => Bind_symbol s (rename_static_const r const)
  end
with rename_code (r : renaming) (c : code) : code :=
  match c with
  | Code params my_closure return_continuation exn_continuation metadata
      body =>
    Code (map (rename_variable r) params) (rename_variable r my_closure)
      (rename_continuation r return_continuation)
      (rename_continuation r exn_continuation) metadata (rename_expr r body)
  end.

Definition rename_handlers (r : renaming)
    (handlers : list (continuation * continuation_handler))
    : list (continuation * continuation_handler) :=
  map (fun '(k, h) => (rename_continuation r k, rename_handler r h)) handlers.

Definition rename_expr_identity_statement : Prop :=
  ∀ e : expr, rename_expr identity_renaming e = e.

Definition rename_expr_compose_statement : Prop :=
  ∀ (second first : renaming) (e : expr),
    rename_expr (compose_renaming second first) e
    = rename_expr second (rename_expr first e).

Definition rename_expr_inverse_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    rename_expr (inverse_renaming r) (rename_expr r e) = e.

(* The free names are the functions of FlambdaBindersSpec.v, which look
   into code: the free names of a renamed term are the images of the
   free names of the term, in the same order. *)
Definition free_variables_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    free_variables_of_expr (rename_expr r e)
    = map (rename_variable r) (free_variables_of_expr e).

Definition free_continuations_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    free_continuations_of_expr (rename_expr r e)
    = map (rename_continuation r) (free_continuations_of_expr e).

(* So a renaming keeps each of the three conditions on binders: code that
   is closed stays closed, binders that are distinct stay distinct, and a
   unit whose names are in scope stays so with its two continuations
   renamed. *)
Definition code_closed_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    code_closed (rename_expr r e) = code_closed e.

Definition binders_distinct_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    binders_distinct (rename_expr r e) = binders_distinct e.

Definition names_in_scope_equivariant_statement : Prop :=
  ∀ (r : renaming) (unit_return unit_exn : continuation) (e : expr),
    names_in_scope (rename_continuation r unit_return)
      (rename_continuation r unit_exn) (rename_expr r e)
    = names_in_scope unit_return unit_exn e.

Definition simple_names : contains_names simple :=
  Contains_names (fun p s => rename_simple (variables_renaming p) s)
    free_variables_of_simple eq.

Definition named_names : contains_names named :=
  Contains_names (fun p d => rename_named (variables_renaming p) d)
    free_variables_of_named eq.

Definition static_const_names : contains_names static_const :=
  Contains_names
    (fun p const => rename_static_const (variables_renaming p) const)
    free_variables_of_static_const eq.

Definition simple_nominal_statement : Prop := nominal simple_names.

Definition named_nominal_statement : Prop := nominal named_names.

Definition static_const_nominal_statement : Prop :=
  nominal static_const_names.

Definition closed_expr : Type := { e : expr | code_closed e = true }.

(* The action is [rename_expr]. The test is of what a renaming always
   keeps ([rename_closed_expr_term_statement]). *)
Definition rename_closed_expr (r : renaming) (e : closed_expr)
    : closed_expr :=
  match bool_dec (code_closed (rename_expr r (proj1_sig e))) true with
  | left closed => exist _ (rename_expr r (proj1_sig e)) closed
  | right _ => e
  end.

Definition rename_closed_expr_term_statement : Prop :=
  ∀ (r : renaming) (e : closed_expr),
    proj1_sig (rename_closed_expr r e) = rename_expr r (proj1_sig e).

(* Two closed expressions that are the same expression are equal. *)
Definition closed_expr_equal_statement : Prop :=
  ∀ e e' : closed_expr, proj1_sig e = proj1_sig e' -> e = e'.

Definition expr_finitely_supported_statement : Prop :=
  ∀ e : expr,
    ∃ (vs : list variable) (ks : list continuation),
      ∀ r : renaming,
        fixes (variable_permutation r) vs ->
        fixes (continuation_permutation r) ks ->
        rename_expr r e = e.
