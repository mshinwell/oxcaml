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

(* Inlining a direct call with fresh variables for the closure and parameters.

   This file is to be reviewed: [code_variables], [open_code],
   [inlined_at], [inlined_fresh] and the statements; and against the
   simplifier's [Inlining_transforms.inline]
   (simplify/inlining/inlining_transforms.ml), which opens the code by
   [Function_params_and_body.pattern_match], and so at fresh names,
   before it binds the closure and the arguments.

   [inline_let_code_statement] (FlambdaInlineSpec.v) assumes, in
   [inlinable], that binding [my_closure] and the parameters captures
   nothing in the arguments. The simplifier takes fresh names instead,
   and so do the statements here; they assume that the code is closed
   and that [my_closure] and its parameters are distinct.

   - [inline_at_statement], [inline_fresh_statement]: a direct call
     refines its code inlined at any fresh variables ([inlined_at]), and
     at those that [inlined_fresh] makes.
   - [inline_at_state_statement], [inline_fresh_state_statement]: the
     same for a state whose static environment binds the code, as in
     [inline_statement].
   - [inline_at_fresh_statement]: the same at every list of distinct
     variables of the right length outside some finite list of names.
   - [inline_at_choice_statement], [inline_fresh_choice_statement]:
     where the call has a callee, two choices of the fresh variables
     give alpha-equivalent terms.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   refinement and alpha-equivalent. Nothing is trusted here. The proofs
   are in FlambdaInlineFreshProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaBindersSpec FlambdaNominalSpec
  FlambdaAlphaSpec FlambdaInlineSpec FlambdaFreshQuantifierSpec
  FlambdaFreshBindersSpec.
Import ListNotations.

(* ======================================================================== *)
(* Code opened at fresh variables                                           *)
(* ======================================================================== *)

(* The variables that code binds: [my_closure], then the parameters. *)
Definition code_variables (c : code) : list variable :=
  code_my_closure c :: code_params c.

(* [Function_params_and_body.pattern_match], for the variables: [c] with
   [my_closure] and then its parameters exchanged for the variables of
   [fresh] in order, in its body too. *)
Definition open_code (fresh : list variable) (c : code) : code :=
  rename_code (swap_variables (code_variables c) fresh) c.

(* The call [ap] of [c] inlined, with the code opened at [fresh]. *)
Definition inlined_at (fresh : list variable) (c : code) (r : renaming)
    (ap : apply_expr) : expr :=
  inlined_body (open_code fresh c) r ap.

(* The same at the variables that [fresh_names] makes: as many as the
   code binds, outside the names to avoid and the variables of the code. *)
Definition inlined_fresh (avoid : list variable) (c : code) (r : renaming)
    (ap : apply_expr) : expr :=
  inlined_at
    (fresh_names (length (code_variables c)) (avoid ++ code_variables c)) c r
    ap.

(* ======================================================================== *)
(* A call refines its code inlined at fresh variables                       *)
(* ======================================================================== *)

(* What the statements assume of a call [ap] of code [c], [r] renaming
   the continuations of the code: [FlambdaInlineSpec.inlinable] without its
   two conjuncts about capture, with [code_is_closed] for closed code, and
   with [my_closure] and the parameters distinct. *)
Definition inlinable_at_fresh (ap : apply_expr) (c : code) (r : renaming)
    : Prop :=
  code_is_closed c = true
  ∧ distinct (code_variables c) = true
  ∧ (∀ x : variable, rename_variable r x = x)
  ∧ rename_continuation r (code_return_continuation c) = ap_continuation ap
  ∧ rename_continuation r (code_exn_continuation c) = ap_exn_continuation ap
  (* CR-someday mshinwell: [ap_exn_extra_args ap = []] leaves out calls
     whose exception continuation takes extra arguments. *)
  ∧ ap_exn_extra_args ap = []
  (* CR-someday mshinwell: Partial applications and over-applications are
     left out by the two conjuncts on lengths. *)
  ∧ length (code_params c) = length (ap_args ap)
  ∧ length (ap_args_arity ap) = length (code_params_arity c)
  (* CR-someday mshinwell: [binds_statics (code_body c) = false] leaves out
     code whose body binds statics. *)
  ∧ binds_statics (code_body c) = false
  (* CR-someday mshinwell: [code_is_tupled c = false] leaves out calls of
     tupled code. *)
  ∧ code_is_tupled c = false.

(* The explicit form: any variables, as many as the code binds, that are
   distinct, are not variables of the code and are not free in the
   arguments. *)
Definition inline_at_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (c : code) (r : renaming)
    (fresh : list variable),
    ap_call_kind ap = Direct called ->
    inlinable_at_fresh ap c r ->
    length fresh = length (code_variables c) ->
    distinct_outside
      (code_variables c ++ free_variables_of_simples (ap_args ap)) fresh ->
    expr_refines (Let_static [Bind_code called c] (Apply ap))
      (Let_static [Bind_code called c] (inlined_at fresh c r ap)).

(* The same at the variables that [inlined_fresh] makes, where the names
   to avoid include the free variables of the arguments. *)
Definition inline_fresh_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (c : code) (r : renaming)
    (avoid : list variable),
    ap_call_kind ap = Direct called ->
    inlinable_at_fresh ap c r ->
    all_among (free_variables_of_simples (ap_args ap)) avoid = true ->
    expr_refines (Let_static [Bind_code called c] (Apply ap))
      (Let_static [Bind_code called c] (inlined_fresh avoid c r ap)).

(* The same of a state whose static environment binds the code id of the
   call to the code: [inline_statement] with the code opened at fresh
   variables. *)
Definition inline_at_state_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (c : code) (r : renaming)
    (fresh : list variable) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    inlinable_at_fresh ap c r ->
    length fresh = length (code_variables c) ->
    distinct_outside
      (code_variables c ++ free_variables_of_simples (ap_args ap)) fresh ->
    refines (State (Apply ap) vars conts statics hp rd)
      (State (inlined_at fresh c r ap) vars conts statics hp rd).

(* The same at the variables that [inlined_fresh] makes. *)
Definition inline_fresh_state_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (c : code) (r : renaming)
    (avoid : list variable) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    inlinable_at_fresh ap c r ->
    all_among (free_variables_of_simples (ap_args ap)) avoid = true ->
    refines (State (Apply ap) vars conts statics hp rd)
      (State (inlined_fresh avoid c r ap) vars conts statics hp rd).

(* With the quantifier of FlambdaFreshQuantifierSpec.v: there is a finite
   list of names such that every list of distinct variables outside it,
   as many as the code binds, will do. *)
Definition inline_at_fresh_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (c : code) (r : renaming),
    ap_call_kind ap = Direct called ->
    inlinable_at_fresh ap c r ->
    И[length (code_variables c)] fresh,
      expr_refines (Let_static [Bind_code called c] (Apply ap))
        (Let_static [Bind_code called c] (inlined_at fresh c r ap)).

(* ======================================================================== *)
(* The choice of the fresh variables does not matter                        *)
(* ======================================================================== *)

(* Two lists of fresh variables, each outside the variables of the code
   and the free variables of the call, the callee included, give
   alpha-equivalent terms. *)
Definition inline_at_choice_statement : Prop :=
  ∀ (ap : apply_expr) (c : code) (r : renaming)
    (fresh fresh' : list variable),
    (* CR-someday mshinwell: The premise [ap_callee ap <> None], here and in
       [inline_fresh_choice_statement], leaves out calls with no callee. No
       [Let] then binds the variable made for [my_closure], which can be
       free in the result if [my_closure] is free in the body of the code,
       so two choices can give terms that are not alpha-equivalent. *)
    ap_callee ap <> None ->
    code_is_closed c = true ->
    distinct (code_variables c) = true ->
    (∀ x : variable, rename_variable r x = x) ->
    length (code_params c) = length (ap_args ap) ->
    length fresh = length (code_variables c) ->
    length fresh' = length (code_variables c) ->
    distinct_outside (code_variables c ++ free_variables_of_apply ap) fresh ->
    distinct_outside (code_variables c ++ free_variables_of_apply ap) fresh'
    ->
    alpha_equivalent (inlined_at fresh c r ap) (inlined_at fresh' c r ap).

(* Two lists of names to avoid, each including the free variables of the
   call, give alpha-equivalent terms, where the call has a callee. *)
Definition inline_fresh_choice_statement : Prop :=
  ∀ (ap : apply_expr) (c : code) (r : renaming) (avoid avoid' : list variable),
    ap_callee ap <> None ->
    code_is_closed c = true ->
    distinct (code_variables c) = true ->
    (∀ x : variable, rename_variable r x = x) ->
    length (code_params c) = length (ap_args ap) ->
    all_among (free_variables_of_apply ap) avoid = true ->
    all_among (free_variables_of_apply ap) avoid' = true ->
    alpha_equivalent (inlined_fresh avoid c r ap)
      (inlined_fresh avoid' c r ap).
