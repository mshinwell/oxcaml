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


(* This file states when inlining other code refines a direct call. The
   code inlined is either code that [alpha_code] relates to the code called
   once older versions are forgotten, or code whose body refines the body of
   the code called. Two statements rename the code before inlining it, and
   three are about [alpha_code].

   [inlined_at fresh c r ap] (FlambdaInlineFreshSpec.v) is the body of the
   code [c] inlined at the call [ap], opened at the variables [fresh], and
   [inlinable_at_fresh ap c r] states the premises of that inlining that are
   not about [fresh]. [inline_at_state_statement] there inlines the code
   that the static environment binds at the code id of the call. In the
   statements that inline, the source is the call and the target the code
   inlined. [alpha_code] (FlambdaAlphaFreshSpec.v) asks of two pieces of
   code the same number of parameters, equal metadata, and bodies that are
   alpha-equivalent once opened at the same fresh binders. The older version
   of code is the code id that its metadata names as the code of which it
   is a newer version; [forget_versions_code] (FlambdaForgetVersionsSpec.v)
   takes it out of code and of all code inside.

   The README.md of middle_end/flambda2/rocq/ explains the terms refinement,
   under all environments, alpha-equivalent and closed code. The proofs are
   in FlambdaInlineOtherCodeProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec FlambdaBindersSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaInlineSpec
  FlambdaFreshQuantifierSpec FlambdaFreshBindersSpec FlambdaAlphaFreshSpec
  FlambdaCompareSpec FlambdaLocationsMachineSpec FlambdaRefinesModuloSpec
  FlambdaForgetVersionsSpec FlambdaInlineFreshSpec.
Import ListNotations.

(* ======================================================================== *)
(* The code renamed first                                                   *)
(* ======================================================================== *)

(* Where [rho] moves no variable, inlining the code renamed by [rho], with
   [r], gives the same term as inlining the code with [r] after [rho]. *)
Definition inlined_at_renamed_code_statement : Prop :=
  ∀ (fresh : list variable) (c : code) (r rho : renaming) (ap : apply_expr),
    (∀ x : variable, rename_variable rho x = x) ->
    inlined_at fresh (rename_code rho c) r ap
    = inlined_at fresh c (compose_renaming r rho) ap.

(* Where [rho] moves no variable, [inlinable_at_fresh] holds of the
   code renamed by [rho] and [r] exactly when it holds of the code and
   [r] after [rho]. *)
Definition inlinable_at_fresh_renamed_code_statement : Prop :=
  ∀ (ap : apply_expr) (c : code) (r rho : renaming),
    (∀ x : variable, rename_variable rho x = x) ->
    (inlinable_at_fresh ap (rename_code rho c) r
     <-> inlinable_at_fresh ap c (compose_renaming r rho)).

(* ======================================================================== *)
(* Code that is the same up to bound names                                  *)
(* ======================================================================== *)

(* Where [c] is closed, [alpha_code] relates [c] to [c] renamed. *)
Definition alpha_code_renamed_statement : Prop :=
  ∀ (r : renaming) (c : code),
    code_is_closed c = true -> alpha_code c (rename_code r c).

(* Where two pieces of code are closed and [code_binders_distinct] holds of
   each, [code_eqb] answers [true] of them exactly when [alpha_code] relates
   them. Without these conditions [alpha_code] can relate code whose return
   and exception continuations are two names to code in which they are one. *)
Definition code_eqb_iff_alpha_code_statement : Prop :=
  ∀ c c' : code,
    code_is_closed c = true ->
    code_is_closed c' = true ->
    code_binders_distinct c = true ->
    code_binders_distinct c' = true ->
    (code_eqb c c' = true <-> alpha_code c c').

(* Where [alpha_code] relates two pieces of code, it relates them with the
   older versions forgotten in each and in all code inside each. *)
Definition alpha_code_forget_versions_statement : Prop :=
  ∀ c c' : code,
    alpha_code c c' ->
    alpha_code (forget_versions_code c) (forget_versions_code c').

(* Under the premises of [inline_at_state_statement] on [c'], [r] and
   [fresh]: where the static environment binds the code id of the direct
   call [ap] to the closed code [c], [code_binders_distinct] holds of [c] and
   [c'], and [alpha_code] relates them once their older versions are
   forgotten, [c'] inlined at [fresh] refines the call, from its state. *)
Definition inline_at_alpha_code_state_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (c c' : code) (r : renaming)
    (fresh : list variable) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    code_is_closed c = true ->
    code_binders_distinct c = true ->
    code_binders_distinct c' = true ->
    alpha_code (forget_versions_code c) (forget_versions_code c') ->
    inlinable_at_fresh ap c' r ->
    length fresh = length (code_variables c') ->
    distinct_outside
      (code_variables c' ++ free_variables_of_simples (ap_args ap)) fresh ->
    refines (State (Apply ap) vars conts statics hp rd)
      (State (inlined_at fresh c' r ap) vars conts statics hp rd).

(* [inline_at_alpha_code_state_statement] under all environments: the call
   and [c'] inlined are each put inside a [Let_static] that binds [called]
   to [c]. *)
Definition inline_at_alpha_code_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (c c' : code) (r : renaming)
    (fresh : list variable),
    ap_call_kind ap = Direct called ->
    code_is_closed c = true ->
    code_binders_distinct c = true ->
    code_binders_distinct c' = true ->
    alpha_code (forget_versions_code c) (forget_versions_code c') ->
    inlinable_at_fresh ap c' r ->
    length fresh = length (code_variables c') ->
    distinct_outside
      (code_variables c' ++ free_variables_of_simples (ap_args ap)) fresh ->
    expr_refines (Let_static [Bind_code called c] (Apply ap))
      (Let_static [Bind_code called c] (inlined_at fresh c' r ap)).

(* ======================================================================== *)
(* Code whose body refines the body of the code called                      *)
(* ======================================================================== *)

(* Under the premises of [inline_at_state_statement] on [c], [r] and
   [fresh]: where the static environment binds the code id of the direct
   call [ap] to [c], and [c'] is [c] with a body [body'] that refines [body]
   under all environments and metadata that gives the parameters the same
   kinds, [c'] inlined at [fresh] refines the call, from its state. *)
Definition inline_at_refined_body_state_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata metadata' : code_metadata) (body body' : expr) (r : renaming)
    (fresh : list variable) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    let c := Code params my_closure ret exn metadata body in
    let c' := Code params my_closure ret exn metadata' body' in
    ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    code_params_kinds c' = code_params_kinds c ->
    expr_refines body body' ->
    inlinable_at_fresh ap c r ->
    length fresh = length (code_variables c) ->
    distinct_outside
      (code_variables c ++ free_variables_of_simples (ap_args ap)) fresh ->
    refines (State (Apply ap) vars conts statics hp rd)
      (State (inlined_at fresh c' r ap) vars conts statics hp rd).

(* [inline_at_refined_body_state_statement] holds modulo a comparison [E]
   of exits, where [body'] refines [body] modulo [E] and the heap of the
   state of the call binds every location that the state holds.
   [expr_refines_modulo] asks of the bodies only states whose heap binds
   every location that the state holds. *)
Definition inline_at_refined_body_modulo_state_statement : Prop :=
  ∀ (E : exit_comparison) (ap : apply_expr) (called : code_id)
    (params : list variable) (my_closure : variable) (ret exn : continuation)
    (metadata metadata' : code_metadata) (body body' : expr) (r : renaming)
    (fresh : list variable) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    let c := Code params my_closure ret exn metadata body in
    let c' := Code params my_closure ret exn metadata' body' in
    ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    code_params_kinds c' = code_params_kinds c ->
    expr_refines_modulo E body body' ->
    inlinable_at_fresh ap c r ->
    length fresh = length (code_variables c) ->
    distinct_outside
      (code_variables c ++ free_variables_of_simples (ap_args ap)) fresh ->
    state_locations_bound (State (Apply ap) vars conts statics hp rd) ->
    refines_modulo E (State (Apply ap) vars conts statics hp rd)
      (State (inlined_at fresh c' r ap) vars conts statics hp rd).
