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

(* Function calls: what is known of a call, and inlining.

   This file is to be reviewed: [let_params] and [inlined_body], against
   what the simplifier builds when it inlines a call
   (simplify/inlining/inlining_transforms.ml), and the statements.

   - [apply_indirect_known_statement]: a call of unknown arity whose callee
     is a closure of known code is equivalent to the direct call of that
     code, whatever the number of its arguments.
   - [inline_statement]: a direct call refines the body of its code, with
     the arguments bound to the parameters, the callee, where there is one,
     bound to [my_closure], and the code's return and exception
     continuations renamed to those of the call. It is not an equivalence:
     the call is undefined when a supplied callee is not a closure of the
     code named, or when the call's return arity differs from the code's
     result arity (FlambdaSemanticsApplySpec.call_function), and the inlined
     body tests neither. The statement assumes that the static environment
     binds the code id of the call to the code.
   - [inline_let_code_statement]: the same, as a rewrite of terms, where a
     [Let_static] around the call binds the code.
   - [inline_renaming_exists_statement]: the renaming exists when the
     code's two continuations are distinct and so are the call's.
   The two inlining statements assume [inlinable]: the code is closed, the
   bindings do not capture, the call is a full call, the body binds nothing
   static and the code is not tupled.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   refinement, equivalent and closed code. The proofs are in
   FlambdaInlineProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec.
Import ListNotations.

(* ======================================================================== *)
(* Calls of known code                                                      *)
(* ======================================================================== *)

Definition apply_indirect_known_statement : Prop :=
  ∀ (callee : simple) (args : list simple)
    (extra : list (simple * flambda_kind)) (k exn : continuation)
    (args_arity return_arity : arity) (v : value) (called : code_id)
    (slots : list (value_slot * value)) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    eval_simple vars callee = Some v ->
    closure_of statics v = Some (called, slots) ->
    equivalent
      (State
         (Apply
            (Apply_expr (Some callee) Indirect_unknown_arity args k exn
               extra args_arity return_arity))
         vars conts statics hp rd)
      (State
         (Apply
            (Apply_expr (Some callee) (Direct called) args k exn extra
               args_arity return_arity))
         vars conts statics hp rd).

(* ======================================================================== *)
(* Inlining                                                                 *)
(* ======================================================================== *)

(* Binds each parameter to the argument at the same place with a [Let], at
   the kind at that place in the list of kinds, or [Value] where that list
   runs out. It stops at the end of the parameters or of the arguments. *)
Fixpoint let_params (params : list variable) (kinds : list flambda_kind)
    (args : list simple) (body : expr) : expr :=
  match params, args with
  | param :: params, arg :: args =>
    Let param (hd Value kinds) (Simple arg)
      (let_params params (tl kinds) args body)
  | _, _ => body
  end.

(* The body of code [c] inlined at a call [ap]; [r] renames the code's
   continuations to those of the call, and a [Let] binds [my_closure] to the
   callee where there is one, as [Inlining_helpers.make_inlined_body] does. *)
Definition inlined_body (c : code) (r : renaming) (ap : apply_expr) : expr :=
  let body :=
    let_params (code_params c) (code_params_kinds c) (ap_args ap)
      (rename_expr r (code_body c))
  in
  match ap_callee ap with
  | Some callee => Let (code_my_closure c) Value (Simple callee) body
  | None => body
  end.

(* The variables that the inlining tests of FlambdaNormaliseSpec.v allow
   free in the body of code [c] at a call [ap]: [code_bound_variables c]
   where the call has a callee, and only the parameters where it has none. *)
Definition inlinable_variables (c : code) (ap : apply_expr)
    : list variable :=
  match ap_callee ap with
  | Some _ => code_bound_variables c
  | None => code_params c
  end.

(* What makes inlining a call [ap] of code [c] sound, where [r] renames
   the continuations of the code. *)
Definition inlinable (ap : apply_expr) (c : code) (r : renaming) : Prop :=
  (* CR-someday mshinwell: These two conjuncts leave out code that is not
     closed: a body with a free variable that a call of the code does not
     bind, or a free continuation other than the code's two. *)
  (∀ x : variable,
    var_free_in_expr x (code_body c) -> x ∈ code_bound_variables c)
  ∧ (∀ k : continuation,
      cont_free_in_expr k (code_body c) ->
      k = code_return_continuation c ∨ k = code_exn_continuation c)
  (* the renaming *)
  ∧ (∀ x : variable, rename_variable r x = x)
  (* CR-someday mshinwell: A renaming is a permutation, so these two
     conjuncts leave out a call that has one continuation as both its
     return and its exception continuation, of code whose two
     continuations are distinct. *)
  ∧ rename_continuation r (code_return_continuation c) = ap_continuation ap
  ∧ rename_continuation r (code_exn_continuation c) = ap_exn_continuation ap
  (* CR-someday mshinwell: This conjunct leaves out a call whose exception
     continuation is given extra arguments: that of the code takes the
     exception alone. *)
  ∧ ap_exn_extra_args ap = []
  (* CR-someday mshinwell: These two conjuncts leave out a call whose
     arguments have [my_closure] or a parameter of the code free, which the
     bindings of the inlined body could capture. *)
  ∧ ~ var_free_in_simples (code_my_closure c) (ap_args ap)
  ∧ (∀ param : variable,
      param ∈ code_params c -> ~ var_free_in_simples param (ap_args ap))
  (* CR-someday mshinwell: This conjunct and the next leave out a call
     whose numbers of arguments, or of entries of its arity, differ from
     the code's numbers of parameters and of entries of its arity. *)
  ∧ length (code_params c) = length (ap_args ap)
  (* the arities are compared by entries, not by values: an unboxed product
     of nothing is an entry with no value
     (FlambdaSemanticsCallSpec.shape_of_closure_call) *)
  ∧ length (ap_args_arity ap) = length (code_params_arity c)
  (* CR-someday mshinwell: This conjunct leaves out code whose body binds
     something static. A call of such code is undefined, while the body
     inlined at toplevel could have a meaning. *)
  ∧ binds_statics (code_body c) = false
  (* CR-someday mshinwell: This conjunct leaves out tupled code: a call
     gives tupled code a tuple, whereas the inlined body binds the
     parameters to the arguments as they are. *)
  ∧ code_is_tupled c = false.

(* Where the code id of a direct call is bound to code [c], the call
   refines [c] inlined. *)
Definition inline_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (c : code) (r : renaming)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
      (rd : read_record),
    ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    inlinable ap c r ->
    refines (State (Apply ap) vars conts statics hp rd)
      (State (inlined_body c r ap) vars conts statics hp rd).

(* The same as a rewrite of terms, where a [Let_static] around the call
   binds the code. *)
Definition inline_let_code_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (c : code) (r : renaming),
    ap_call_kind ap = Direct called ->
    inlinable ap c r ->
    expr_refines (Let_static [Bind_code called c] (Apply ap))
      (Let_static [Bind_code called c] (inlined_body c r ap)).

Definition inline_renaming_exists_statement : Prop :=
  ∀ ret exn k k_exn : continuation,
    ret <> exn ->
    k <> k_exn ->
    ∃ r : renaming,
      (∀ x : variable, rename_variable r x = x)
      ∧ rename_continuation r ret = k
      ∧ rename_continuation r exn = k_exn.
