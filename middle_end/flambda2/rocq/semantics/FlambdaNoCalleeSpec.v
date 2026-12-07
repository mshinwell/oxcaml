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

(* A call with no callee.

   This file is to be reviewed: [erase_callee] and the statements. The
   arm of the machine is FlambdaSemanticsApplySpec.call_no_callee and is
   reviewed there; that a call with no callee is direct is a condition
   of a well-formed unit (FlambdaWellFormedSpec.no_callee_calls_direct).

   The compiler's call may have no callee ([Apply_expr.callee] is a
   [Simple.t option]). Closure conversion in classic mode makes a direct call
   with no callee where the code called does not use its closure
   (from_lambda/closure_conversion.ml, [can_erase_callee]). The reaper drops
   the callee where its analysis finds the name of the callee unused, and
   where it unboxes the closure of the code called, passing the fields in
   front of the arguments (reaper/rebuild.ml, [rewrite_simple_opt],
   [Unbox_my_closure]). Simplify makes none: its one use of
   [Apply_expr.erase_callee] is switched off
   (simplify/simplify_apply_expr.ml, rebuild_apply). The backend passes the
   callee only where [Code_metadata.is_my_closure_used] of the code named is
   true, and stops where it is true and the call has no callee
   (to_cmm/to_cmm_expr.ml, "Need callee to compile call").

   In the machine ([call_no_callee]), a call with no callee whose arguments
   and extra arguments of its exception continuation have values is the full
   call, with no closure, of the code that it names, where that code is
   bound, is not tupled and says that [my_closure] is not used; otherwise it
   is undefined. The README.md of middle_end/flambda2/rocq/ explains the
   terms step, undefined and refinement.

   The proofs are in FlambdaNoCalleeProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec.
Import ListNotations.

(* The call with its callee taken away ([Apply_expr.erase_callee]). *)
Definition erase_callee (ap : apply_expr) : apply_expr :=
  Apply_expr None (ap_call_kind ap) (ap_args ap) (ap_continuation ap)
    (ap_exn_continuation ap) (ap_exn_extra_args ap) (ap_args_arity ap)
    (ap_return_arity ap).

(* Suppose a direct call with no callee names bound, non-tupled code marked
   as not using its closure. If its arguments and extra exception arguments
   have values, its step is [call_code] with [no_closure]. *)
Definition no_callee_call_step_statement : Prop :=
  ∀ (ap : apply_expr) (named : code_id) (c : code) (vs extra : list value)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    ap_callee ap = None ->
    ap_call_kind ap = Direct named ->
    lookup named (static_code statics) = Some c ->
    code_is_tupled c = false ->
    code_is_my_closure_used c = false ->
    eval_simples vars (ap_args ap) = Some vs ->
    eval_simples vars (exn_extra_simples ap) = Some extra ->
    step (State (Apply ap) vars conts statics hp rd)
    = call_code no_closure c vs (ap_args_arity ap) (ap_return_arity ap)
        (resolve (ap_continuation ap) conts)
        (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
        statics hp rd.

(* A call with no callee never ends the run in its own step. If it has a
   step, it is direct and names code that is bound, is not tupled and says
   that [my_closure] is not used, and the step enters the body of the code
   with only its parameters bound and its continuations standing for the
   call's. *)
Definition no_callee_call_defined_statement : Prop :=
  ∀ (ap : apply_expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record),
    ap_callee ap = None ->
    match step (State (Apply ap) vars conts statics hp rd) with
    | Step s' =>
      ∃ (named : code_id) (c : code) (vs extra : list value)
        (callee_vars : env),
        ap_call_kind ap = Direct named
        ∧ lookup named (static_code statics) = Some c
        ∧ code_is_tupled c = false
        ∧ code_is_my_closure_used c = false
        ∧ eval_simples vars (ap_args ap) = Some vs
        ∧ eval_simples vars (exn_extra_simples ap) = Some extra
        ∧ bind_params (code_params c) vs [] = Some callee_vars
        ∧ s'
          = State (code_body c) callee_vars
              [(code_return_continuation c,
                Return_at (unarize (ap_return_arity ap))
                  (resolve (ap_continuation ap) conts));
               (code_exn_continuation c,
                with_extra_args (resolve (ap_exn_continuation ap) conts)
                  extra)]
              statics hp rd
    | Exit _ _ _ _ => False
    (* CR-someday mshinwell: This arm leaves out the calls with no callee
       whose step is undefined. *)
    | Undefined => True
    end.

(* A direct call to bound, non-tupled code marked as not using its closure
   is refined by the same call with no callee if the argument and parameter
   arities have the same number of components. *)
(* CR-someday mshinwell: The reaper's unboxing of the closure of the code
   called ([Unbox_my_closure]) is not covered: it changes the parameters of
   the code as well as the call. *)
Definition erase_callee_refines_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (c : code) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record),
    ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    code_is_tupled c = false ->
    code_is_my_closure_used c = false ->
    (* CR-someday mshinwell: This premise leaves out calls whose arity of
       arguments does not have as many components as that of the parameters, an
       unboxed product counting as one ([shape_of_code_call]). With its
       callee such a call may be a partial application or an
       over-application; with no callee it is undefined. *)
    length (ap_args_arity ap) = length (code_params_arity c) ->
    refines (State (Apply ap) vars conts statics hp rd)
      (State (Apply (erase_callee ap)) vars conts statics hp rd).
