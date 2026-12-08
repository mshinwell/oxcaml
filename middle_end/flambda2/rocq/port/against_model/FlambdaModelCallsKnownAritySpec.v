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

(* The lemma here, [direct_as_known_arity_statement], is about the model
   only; its proof is in FlambdaModelCallsKnownArityProofs.v. README.md
   explains the terms model and starts.

   In [simplify_function_call_where_callee's_type_unavailable]
   (simplify/simplify_apply_expr.ml), at the case [Direct code_id], Simplify
   turns a direct call into a call of known arity with no list of code ids,
   which the model writes [Indirect_known_arity None], when it has not
   simplified the call's code id ([DA.code_ids_never_simplified]). The lemma
   concludes [call_as] (FlambdaModelCallsSpec.v): wherever the direct call
   has a step from a start under [tenv], the call of known arity has the
   same step.

   It assumes that the direct call has a callee, and that at each start
   where [c] is bound, its code is not tupled and the call has at least one
   group of arguments and as many groups as the code has parameters. This is
   decision D58 of rocq/DECISIONS.md: a call of known arity has a step only
   where it is a full call of code that is not tupled ([known_arity_full]),
   while a direct call is the generic application (C3-9), which may step to
   a partial application or an over-application. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaSimplifyApplySpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelCallsSpec.
Import ListNotations.

Definition direct_as_known_arity_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (ap : apply_expr) (callee : simple)
    (c : code_id),
    (* CR-someday mshinwell: Show that the direct calls that Simplify turns
       into calls of known arity satisfy the premises below. Where a direct
       call has a step, the call of known arity has none if the call has no
       callee, or if the code is tupled or its number of groups of arguments
       is zero or differs from the number of parameters of the code (D58). *)
    ap_callee ap = Some callee ->
    ap_call_kind ap = Direct c ->
    (forall (statics : static_env) (vars valuation : env) (cd : code),
       starts good tenv statics vars valuation ->
       lookup c (static_code statics) = Some cd ->
       code_is_tupled cd = false
       /\ ap_args_arity ap <> []
       /\ length (ap_args_arity ap) = length (code_params_arity cd)) ->
    call_as good tenv ap (with_call_kind ap (Indirect_known_arity None)).
