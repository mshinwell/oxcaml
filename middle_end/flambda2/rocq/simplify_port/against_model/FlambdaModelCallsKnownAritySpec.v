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

(* A DIRECT CALL MADE A CALL OF KNOWN ARITY WITH NO LIST OF CODE IDS.
   A lemma of the model, beside FlambdaModelCallsSpec.v, which this
   file requires; nothing of that file changes. This file names the
   model only. It is to be reviewed: the statement. The proof is in
   FlambdaModelCallsKnownArityProofs.v.

   WHAT OF SIMPLIFY IT IS FOR: on the path where the type of the callee
   is not available
   ([simplify_function_call_where_callee's_type_unavailable] of
   simplify/simplify_apply_expr.ml, at the case [Direct code_id]), a
   direct call whose code id Simplify has not simplified
   ([DA.code_ids_never_simplified]) is made a call of known arity whose
   code ids are unknown, which the model writes
   [Indirect_known_arity None]. That a use of Simplify reads as this
   statement is not proved here.

   WITH NO PREMISE IT IS FALSE: this is decision D58 of
   rocq/DECISIONS.md, said as a theorem with its premise.
   In the model a direct call is the generic
   application (FlambdaSemanticsSpec.shape_of_closure_call, discrepancy
   C3-9): given fewer groups of arguments than its code has
   parameters it can step, to a partial application ([Partial_call]),
   when the remaining checks pass, and given more, to an
   over-application; it gives tupled code one
   argument, the tuple. A call of known arity has a step only where it
   is a full call of code that is not tupled ([known_arity_full]). So
   the premise asks, at each start, of the code bound at [c]: that it
   is not tupled, and that the call has one group of arguments at
   least and as many groups as the code has parameters. A call with no
   callee is ruled out as well: a direct one is the full call of its
   code (FlambdaSemanticsSpec.shape_of_no_callee_call), and one of
   known arity has no step. For Simplify what is missing is an
   invariant of the compiler, or a bridge to it, that the calls it
   makes so are full calls of code that is not tupled. Whether every
   relevant Simplify call satisfies these premises is not proved here;
   observations of runs do not by themselves establish that
   invariant.

   WHY IT HOLDS WITH THE PREMISE: for a direct call and a call of known
   arity, [shape_of_call] is [shape_of_closure_call]. Where the direct
   call has a shape, its callee is a closure of [c] and [c] is bound;
   then the list allows [c] ([code_ids_allow None] is [true]), the
   premise makes [known_arity_full] true, and the two calls have the
   one shape.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaSimplifyApplySpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelCallsSpec.
Import ListNotations.

Definition direct_as_known_arity_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (ap : apply_expr) (callee : simple)
    (c : code_id),
    ap_callee ap = Some callee ->
    ap_call_kind ap = Direct c ->
    (forall (statics : static_env) (vars valuation : env) (cd : code),
       starts good tenv statics vars valuation ->
       lookup c (static_code statics) = Some cd ->
       code_is_tupled cd = false
       /\ ap_args_arity ap <> []
       /\ length (ap_args_arity ap) = length (code_params_arity cd)) ->
    call_as good tenv ap (with_call_kind ap (Indirect_known_arity None)).
