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

(* A normalisation that makes direct the calls of closures that a [Let] makes.

   This file is to be reviewed: [call_made_closures] and what it is made
   of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statements.

   Simplify makes an indirect call direct where the type of the callee
   gives its code (simplify/simplify_apply_expr.ml,
   [simplify_function_call]); a variable that a [Let] binds to a closure of
   a set, or to a function slot projected from one, has such a type. Such a
   callee appears where a function that applies its argument is inlined at
   a call that gives it such a closure.

   [call_made_closures] records, for a variable that a [Let] in scope binds
   to a [Closure_of_set], its slot and the code ids of its set; and for one
   bound to a [Project_function_slot] from a recorded variable whose slot
   is [move_from], the same with the slot [move_to]. It makes direct an
   indirect call of unknown arity whose callee is a recorded variable whose
   slot has a code id. It goes into the handlers of continuations, not into
   code (FlambdaNormaliseSpec.rewrite_code takes it there, with nothing
   known).

   The statements say that the result refines the term under all
   environments; that where the variables are bound to the closures
   recorded, a rewritten call takes the same step as the original; that the
   result has the free variables and free continuations of the term, and
   closed code exactly when the term does; and that the pass commutes with
   renaming ([rename_made_closures] is to be reviewed too). The README.md of
   middle_end/flambda2/rocq/ explains the terms normalisation and
   refinement. The proofs are in FlambdaClosureCallsProofs.v, which needs
   no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaBindersSpec FlambdaNominalSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is known                                                            *)
(* ======================================================================== *)

(* What is known of a closure that a [Let] made: the function slot that
   it is at, and the code of each function slot of its set. *)
Definition made_closure : Type :=
  (function_slot * list (function_slot * code_id))%type.

(* The variables known to be closures that a [Let] made. Where a variable
   is listed more than once, its first entry is used. *)
Definition made_closures : Type := finite_map made_closure.

(* The closure that [d] makes, if the term shows it: a [Closure_of_set], or
   a projection from a variable known to be the closure at [move_from]. *)
Definition closure_made (known : made_closures) (d : named)
    : option made_closure :=
  match d with
  | Closure_of_set slot function_decls _ => Some (slot, function_decls)
  | Project_function_slot move_from move_to (Var closure) =>
    match lookup closure known with
    | Some (slot, function_decls) =>
      if Pos.eqb slot move_from then Some (move_to, function_decls)
      else None
    | None => None
    end
  | Project_function_slot _ _ (Symbol _ | Const _) | Simple _ | Prim _ _
  | Set_of_closures _ _ | Project_value_slot _ _
  | Project_value_slot_from _ _ _ =>
    None
  end.

(* What is known in the body of a [Let] that binds [x] to [d]: what was
   known of [x] is forgotten, and [x] is known to be the closure that [d]
   makes, if [closure_made] gives one. *)
Definition made_under_let (known : made_closures) (x : variable) (d : named)
    : made_closures :=
  match closure_made known d with
  | Some closure => (x, closure) :: unbind x known
  | None => unbind x known
  end.

(* What is known under a binder of [params]: what was known of them is
   forgotten. *)
Fixpoint unbind_params (params : list variable) (known : made_closures)
    : made_closures :=
  match params with
  | [] => known
  | param :: params => unbind_params params (unbind param known)
  end.

(* ======================================================================== *)
(* Calling a closure that a [Let] made                                      *)
(* ======================================================================== *)

(* The code of the closure that the callee is known to be: that of the
   function slot it is at. *)
Definition made_callee_code (known : made_closures) (callee : simple)
    : option code_id :=
  match callee with
  | Var x =>
    match lookup x known with
    | Some (slot, function_decls) => lookup slot function_decls
    | None => None
    end
  | Symbol _ | Const _ => None
  end.

(* An indirect call of unknown arity becomes direct if its callee is a
   variable known to be a closure whose slot has a code id. Every other call
   is left, including a call of known arity: it is undefined where it has
   another number of groups of arguments than the code has parameters
   (FlambdaKnownAritySpec.known_arity_other_arity_statement). *)
Definition call_made_closure (known : made_closures) (ap : apply_expr)
    : apply_expr :=
  match
    ap_call_kind ap,
    match ap_callee ap with
    | Some callee => made_callee_code known callee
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

Fixpoint call_closures_knowing (known : made_closures) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d (call_closures_knowing (made_under_let known x d) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (call_closures_knowing (unbind_params xs known) body)
  | Let_static bindings body =>
    Let_static bindings (call_closures_knowing known body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (call_closures_in_handler known h)
      (call_closures_knowing known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, call_closures_in_handler known h)) handlers)
      (call_closures_knowing known body)
  | Apply ap => Apply (call_made_closure known ap)
  | Apply_cont _ | Switch _ _ | Invalid => e
  end
with call_closures_in_handler (known : made_closures)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (call_closures_knowing (unbind_params params known) handler)
  end.

Definition call_made_closures (e : expr) : expr := call_closures_knowing [] e.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Definition call_made_closures_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (call_made_closures e).

(* The theorem assumes that [vars] binds each variable of [known] to a
   closure at the function slot that [known] gives, of a set with the code
   that it gives. Then the rewritten call steps as the original does. *)
Definition call_made_closure_sound_statement : Prop :=
  ∀ (known : made_closures) (statics : static_env) (hp : heap)
    (rd : read_record) (vars : env)
    (conts : cont_env) (ap : apply_expr),
    (∀ (x : variable) (slot : function_slot)
       (function_decls : list (function_slot * code_id)),
      lookup x known = Some (slot, function_decls) ->
      ∃ value_slots : list (value_slot * value),
        lookup x vars
        = Some (Value_closure_of_set slot function_decls value_slots)) ->
    step (State (Apply (call_made_closure known ap)) vars conts statics hp rd)
    = step (State (Apply ap) vars conts statics hp rd).

(* The pass changes only the kinds of calls: the result has the free
   variables and the free continuations of the term, and its code is
   closed exactly when that of the term is. *)
Definition call_closures_knowing_names_statement : Prop :=
  ∀ (known : made_closures) (e : expr),
    free_variables_of_expr (call_closures_knowing known e)
    = free_variables_of_expr e
    ∧ free_continuations_of_expr (call_closures_knowing known e)
      = free_continuations_of_expr e
    ∧ code_closed (call_closures_knowing known e) = code_closed e.

(* The action of a renaming on what is known: the variables are renamed;
   function slots and code ids are not. *)
Definition rename_made_closures (r : renaming) (known : made_closures)
    : made_closures :=
  map (fun entry => (rename_variable r (fst entry), snd entry)) known.

(* The pass commutes with renaming, with [known] renamed by
   [rename_made_closures]. *)
Definition call_closures_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : made_closures) (e : expr),
    rename_expr r (call_closures_knowing known e)
    = call_closures_knowing (rename_made_closures r known) (rename_expr r e).

Definition call_made_closures_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    rename_expr r (call_made_closures e) = call_made_closures (rename_expr r e).
