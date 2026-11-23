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
   arm of the machine is FlambdaSemanticsSpec.call_no_callee and is
   reviewed there; that a call with no callee is direct is a condition
   of a well-formed unit (FlambdaWellFormedSpec.no_callee_calls_direct).

   The compiler's call has a callee or none ([Apply_expr.callee] is a
   [Simple.t option]). It makes a direct call with no callee in three
   places:
   - closure conversion in classic mode, where the metadata of the
     code called says that the code does not use its closure
     (from_lambda/closure_conversion.ml, [can_erase_callee]);
   - the reaper, where the name of the callee is not used after it
     (reaper/rebuild.ml, [rewrite_simple_opt]);
   - the reaper, where it unboxes the closure of the code called: the
     fields go in front of the arguments and the callee goes
     ([Unbox_my_closure], in the same file).
   Simplify makes none: its one use of [Apply_expr.erase_callee] is
   switched off (simplify/simplify_apply_expr.ml, rebuild_apply). The
   backend goes by [Code_metadata.is_my_closure_used] of the code
   named: where it is false the callee is not passed, and where it is
   true and the call has no callee the compiler stops
   (to_cmm/to_cmm_expr.ml, "Need callee to compile call").

   The machine gives such a call this meaning
   (FlambdaSemanticsSpec.step, at a call whose [ap_callee] is [None]):
   the arguments are evaluated, and the call is the full call of the
   code that it names, with no closure, where that code is bound, is
   not tupled and says that [my_closure] is not used
   ([cm_is_my_closure_used]); it is undefined otherwise. A full call
   has the tests of FlambdaSemanticsSpec.call_code: with no closure
   there is no partial application, and an over-application is given
   no meaning. The statements here say this of a step, and give the
   rewrite that closure conversion does:
   - [no_callee_call_step_statement]: where the call names such code
     and its arguments have values, its step is the full call of that
     code;
   - [no_callee_call_defined_statement]: a call with no callee has a
     step only so, to the body of the code under its parameters and no
     other variable; and it never ends the run in its own step;
   - [erase_callee_refines_statement]: a direct call of code that is
     bound, is not tupled and says that [my_closure] is not used, made
     at as many arguments as the code has parameters, counted by
     parameter and not unarized (the two arities have as many
     components), is refined by the same call with no callee
     ([erase_callee]). The call that has its callee is undefined
     unless the callee is a closure of the code named, so the converse
     does not hold: the call with no callee runs whatever the callee
     was.

   The reaper's third case changes the parameters of the code as well
   as the call, and is not stated here.

   The proofs are in FlambdaNoCalleeProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec.
Import ListNotations.

(* The call with its callee taken away ([Apply_expr.erase_callee]). *)
Definition erase_callee (ap : apply_expr) : apply_expr :=
  Apply_expr None (ap_call_kind ap) (ap_args ap) (ap_continuation ap)
    (ap_exn_continuation ap) (ap_exn_extra_args ap) (ap_args_arity ap)
    (ap_return_arity ap).

(* Where a call with no callee names code that is bound, is not tupled
   and says that [my_closure] is not used, and its arguments and the
   extra arguments of its exception continuation have values, its step
   is the full call of that code with those values. The value written
   for the closure, FlambdaSemanticsSpec.no_closure, is bound to
   nothing. *)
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

(* A call with no callee has a step only where it is direct and names
   such code, and the step is to the body of the code under its
   parameters, bound to the values of the arguments, and under no other
   variable. The return continuation of the code stands for that of
   the call, to be given values of the kinds of the return arity of
   the call and no others (FlambdaSemanticsSpec.Return_at), and its
   exception continuation for that of the call. The call does not end
   the run in its own step. *)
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
    | Undefined => True
    end.

(* A direct call of code that is bound, is not tupled and says that
   [my_closure] is not used is refined by the call with its callee
   taken away, where the call has as many arguments as the code has
   parameters, counted by parameter and not unarized: the arity of
   the arguments has as many components as that of the parameters.
   That is the count by which a call that has its callee is a full
   call (FlambdaSemanticsSpec.shape_of_code_call). It does not count
   the arguments themselves, or the variables of the code: a
   parameter that is an unboxed product is one component, and takes
   as many arguments as it has kinds, unarized, which may be none.
   Without the premise the call that has its callee could be a
   partial application or an over-application, which the call with no
   callee is not. *)
Definition erase_callee_refines_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (c : code) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record),
    ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    code_is_tupled c = false ->
    code_is_my_closure_used c = false ->
    length (ap_args_arity ap) = length (code_params_arity c) ->
    refines (State (Apply ap) vars conts statics hp rd)
      (State (Apply (erase_callee ap)) vars conts statics hp rd).
