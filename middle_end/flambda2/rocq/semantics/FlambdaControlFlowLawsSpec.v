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

(* Laws of control flow: rewrites of continuations and switches.

   The statements are first checks of the semantics of
   FlambdaSemanticsSpec.v; none is tied to the code of the simplifier.
   Under the premises that it names, each of the five below says that a
   rewrite gives an equivalent state or term, or one that may only remove
   undefined behaviour:
   - [let_cont_apply_cont_statement]: applying a continuation just bound
     runs its handler; [let_cont_apply_cont_one_param_statement] binds
     the parameter with a [Let] around the handler body;
   - [let_cont_recursive_apply_cont_statement]: the handler runs with
     the recursive group in scope;
   - [switch_const_statement], [switch_same_arms_statement]: a [Switch]
     on a naked immediate takes its first matching arm; one whose arms
     are all the same may become that arm.
   [loop_forever_diverges_statement] says that a loop with no way out
   diverges. FlambdaContextSpec.v lets a rewrite of terms be applied inside
   a larger term. The README.md of middle_end/flambda2/rocq/ explains the
   terms behaviour, equivalent and refines.

   The proofs are in FlambdaControlFlowLawsProofs.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
Import ListNotations.

(* ======================================================================== *)
(* Continuations                                                            *)
(* ======================================================================== *)

(* Binding a non-recursive [k] and applying it at once is running its
   handler, with the parameters bound to the arguments, under the
   continuations outside the [Let_cont]. The theorem assumes that the
   application has a step: the arguments have values, one for each
   parameter, of the kind that the handler gives it and of what it states
   of it beyond its kind. *)
Definition let_cont_apply_cont_statement : Prop :=
  ∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler : expr) (args : list simple) (vars handler_vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record)
      (vs : list value),
    eval_simples vars args = Some vs ->
    map kind_of_value vs = hm_params_kinds metadata ->
    values_of_subkinds statics vs (hm_params_subkinds metadata) = true ->
    bind_params params vs vars = Some handler_vars ->
    equivalent
      (State
         (Let_cont_non_recursive k (Handler params metadata handler)
            (Apply_cont (Apply_cont_expr k args None)))
         vars conts statics hp rd)
      (State handler handler_vars conts statics hp rd).

(* The same with one parameter, as a rewrite of terms: a [Let] at the kind
   that the handler gives the parameter binds it around the handler body. *)
Definition let_cont_apply_cont_one_param_statement : Prop :=
  ∀ (k : continuation) (x : variable) (metadata : handler_metadata)
    (kind : flambda_kind) (handler : expr) (arg : simple),
    hm_params_kinds metadata = [kind] ->
    (* CR-someday mshinwell: This premise leaves out handlers that state more
       of their parameter than its kind: the application tests that of the
       value, and a [Let] tests only the kind. *)
    subkinds_say_nothing (hm_params_subkinds metadata) = true ->
    expr_equivalent
      (Let_cont_non_recursive k (Handler [x] metadata handler)
         (Apply_cont (Apply_cont_expr k [arg] None)))
      (Let x kind (Simple arg) handler).

(* Applying a recursive continuation just bound runs its handler with all
   the handlers of the [Let_cont] in scope. The theorem assumes that the
   handlers bind nothing static and that the application has a step. *)
Definition let_cont_recursive_apply_cont_statement : Prop :=
  ∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler : expr) (handlers : list (continuation * continuation_handler))
    (args : list simple) (vars handler_vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) (vs : list value),
    handlers_bind_statics handlers = false ->
    lookup k handlers = Some (Handler params metadata handler) ->
    eval_simples vars args = Some vs ->
    map kind_of_value vs = hm_params_kinds metadata ->
    values_of_subkinds statics vs (hm_params_subkinds metadata) = true ->
    bind_params params vs vars = Some handler_vars ->
    equivalent
      (State
         (Let_cont_recursive handlers
            (Apply_cont (Apply_cont_expr k args None)))
         vars conts statics hp rd)
      (State handler handler_vars
         (rec_closures handlers vars conts ++ conts) statics hp rd).

(* [loop_forever k] binds [k] to a handler that only applies [k], then
   applies [k]. *)
Definition loop_forever (k : continuation) : expr :=
  Let_cont_recursive
    [(k,
      Handler [] (make_handler_metadata [])
        (Apply_cont (Apply_cont_expr k [] None)))]
    (Apply_cont (Apply_cont_expr k [] None)).

Definition loop_forever_diverges_statement : Prop :=
  ∀ (k : continuation) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record),
    behaves (State (loop_forever k) vars conts statics hp rd) Diverges.

(* ======================================================================== *)
(* Switches                                                                 *)
(* ======================================================================== *)

(* A [Switch] on a naked immediate [i] is the first of its arms for [i]. *)
Definition switch_const_statement : Prop :=
  ∀ (i : Z) (arms : list (Z * apply_cont)) (ac : apply_cont),
    find_arm i arms = Some ac ->
    expr_equivalent (Switch (Const (Naked_immediate i)) arms) (Apply_cont ac).

(* A [Switch] whose arms are all the same [Apply_cont] may become it. This
   is a refinement and not an equivalence: the [Switch] is undefined when
   its scrutinee has no arm, where the [Apply_cont] may have a step. *)
Definition switch_same_arms_statement : Prop :=
  ∀ (scrutinee : simple) (arms : list (Z * apply_cont)) (ac : apply_cont),
    (∀ (i : Z) (arm : apply_cont), (i, arm) ∈ arms -> arm = ac) ->
    expr_refines (Switch scrutinee arms) (Apply_cont ac).
