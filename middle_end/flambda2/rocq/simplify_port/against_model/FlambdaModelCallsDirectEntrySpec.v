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

(* AN INDIRECT CALL WHOSE CALLEE'S TYPE HAS ONE CLOSURES ENTRY DOES AS
   THE DIRECT CALL OF ITS CODE. Lemmas of the model, beside
   FlambdaModelCallsSpec.v, which this file requires; nothing of that
   file changes. This file names the model only. It is to be
   reviewed: the three statements. The proofs are in
   FlambdaModelCallsDirectEntryProofs.v.

   WHAT OF SIMPLIFY IT IS FOR: a call made direct where the meet of the
   type of its callee with a type of closures answers one entry
   (Provers.meet_single_closures_entry, [Meet_shortcut.Known_result]),
   at the code id of the function type of that entry. That a use of
   Simplify reads as this statement is not proved here.

   WHAT THE MACHINE DOES (FlambdaSemanticsSpec.shape_of_call): at a
   call of unknown arity, a closure runs its code; a partial
   application ([Value_partial_application]) is the call of its
   closure with all the arguments, which can have a step when the
   argument and code checks pass (a nonempty new argument arity, and
   the checks of kinds); any other value has no shape, and the call
   no step. A direct call of a partial
   application has no step. So a call made direct from a callee that
   may be a partial application need not do as the call.

   WHY THE STATEMENT HOLDS: the meet answers [Known_result] only on a
   type whose head is a head of closures, which only a closure
   satisfies, or on a type that may also be [Null]
   ([meet_single_closures_entry_values_statement]). No partial
   application satisfies such a type. [Null] has no shape: the call of
   it has no step, and [call_as] asks nothing of a call with no step
   ([call_as_direct_or_null_statement], the premise of
   FlambdaModelCallsSpec.call_as_direct_statement taken at each start
   and with [Null] admitted).

   WHAT IS ASSUMED: no additional axioms are assumed; the hypotheses
   are stated below. The code id is the very code of the closure
   (the CR at FlambdaProversSpec.single_closures_entry_holds: the
   meaning of a type has no code age), so this says nothing of a
   closure made with a newer version of the code than its type names.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaProvers FlambdaProversSpec FlambdaSimplifyApplySpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelCallsSpec.
Import ListNotations.

(* A value of a type of which the meet answers one closures entry is
   [Null] or a closure of the code of the function type answered. *)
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
   code [c] does as the direct call of [c] does. *)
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

(* THE STATEMENT: a call whose callee's values have, at each start, a
   type of which the meet answers one closures entry does as the
   direct call of the code of the function type answered. *)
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
