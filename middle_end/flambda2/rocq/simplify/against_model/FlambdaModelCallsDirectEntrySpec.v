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

(* These lemmas of the model are for a call that Simplify makes direct when
   [Provers.meet_single_closures_entry] returns [Meet_shortcut.Known_result]
   for the type of its callee; the direct call names the code of the function
   type returned for the slot. The main statement,
   [call_as_direct_of_entry_statement], says that the call does as that
   direct call. Both statements about the meet assume [well_formed_input]:
   the types of [tenv] and the callee's type are well formed. The first
   lemma also assumes that the valuation strictly satisfies [tenv], which
   holds at a start. The proofs are in FlambdaModelCallsDirectEntryProofs.v.
   README.md explains the terms model and starts.

   [call_as] (FlambdaModelCallsSpec.v) states that one call does as another:
   from a start under [tenv] where the first call has a step, the second has
   the same step. A direct call of a partial application has no step, but a
   value of the callee's type is [Null] or a closure of the code returned. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaProvers FlambdaProversSpec FlambdaSimplifyApplySpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelCallsSpec.
Import ListNotations.

(* A value of a type for which the meet returns [Known_result] is [Null]
   or a closure of the code of the returned function type [fdt]. *)
Definition meet_single_closures_entry_values_statement : Prop :=
  forall (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (ty : flambda_type) (slot : function_slot) (mode : Alloc_mode.t)
    (entry : closures_entry) (fdt : function_type) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    well_formed_input tenv ty ->
    type_satisfied statics valuation v ty ->
    Provers.meet_single_closures_entry tenv ty
    = Some (Meet_shortcut.Known_result (slot, mode, entry, fdt)) ->
    v = Value_const Null
    \/ exists slots : list (value_slot * value),
         closure_of statics v = Some (function_type_code_id fdt, slots).

(* A call whose callee is, at each start, [Null] or a closure of the
   code [c] does as the direct call of [c]; a call of [Null] has no step. *)
Definition call_as_direct_or_null_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (ap : apply_expr) (callee : simple) (c : code_id),
    ap_callee ap = Some callee ->
    (forall (statics : static_env) (vars valuation : env) (v : value),
       starts good tenv statics vars valuation ->
       eval_simple vars callee = Some v ->
       v = Value_const Null
       \/ exists slots : list (value_slot * value),
            closure_of statics v = Some (c, slots)) ->
    call_as good tenv ap (with_call_kind ap (Direct c)).

(* The main statement: if at each start the callee's value has the type
   [ty], and the meet returns [Known_result] for [ty], the call does as the
   direct call of the code of the returned function type. *)
Definition call_as_direct_of_entry_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (ap : apply_expr) (callee : simple)
    (ty : flambda_type) (slot : function_slot) (mode : Alloc_mode.t)
    (entry : closures_entry) (fdt : function_type),
    ap_callee ap = Some callee ->
    (forall (statics : static_env) (vars valuation : env) (v : value),
       starts good tenv statics vars valuation ->
       eval_simple vars callee = Some v ->
       type_satisfied statics valuation v ty) ->
    well_formed_input tenv ty ->
    Provers.meet_single_closures_entry tenv ty
    = Some (Meet_shortcut.Known_result (slot, mode, entry, fdt)) ->
    call_as good tenv ap
      (with_call_kind ap (Direct (function_type_code_id fdt))).
