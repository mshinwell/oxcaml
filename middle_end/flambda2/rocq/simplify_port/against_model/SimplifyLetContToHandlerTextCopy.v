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

(* CR mshinwell: the four definitions of this file are lines of
   Simplify_let_cont_expr.v of the Rocq text (2328 to 2336, 350 to 363,
   2353 to 2398 and 2073 to 2085),
   copied by a generator with the comments that those lines have; so
   are its imports (lines 27 to 47). That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* LINES OF THE ROCQ TEXT OF SIMPLIFY, WRITTEN OUT BY A GENERATOR (not
   typed): the imports of Simplify_let_cont_expr.v (its lines 27 to
   47) and four sub-expressions of it that have no name in the text.
   Each becomes a definition whose head binds the names that the
   sub-expression has free in the text; the generator changes nothing
   else in a line but an opening and a closing parenthesis dropped, a
   full stop added and columns of indentation removed. THE GENERATOR
   COPIES BYTES. THAT EACH DEFINITION IS THE SUB-EXPRESSION OF THE
   TEXT IS NOT SHOWN BY THE GENERATOR: Rocq compares them, by
   conversion, where the proofs use the definition. *)

From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Import Simplify_import.
From SimplifyPort.decl Require Import Simplify_let_cont_expr__local.
From SimplifyPort.decl Require Apply_cont_rewrite Apply_cont_rewrite_id
  Are_lifting_conts Array Bound_parameter Bound_parameters Bound_pattern
  Bound_var Continuation Continuation_use_kind Continuation_uses
  Continuation_uses_env Cost_metrics Debuginfo Flambda Flambda_debug_uid
  Flambda_kind Flambda_primitive Flow Flow_types Int Join_points
  Lifted_cont_params List ListLabels Misc Name Name_mode Name_occurrences
  Non_recursive_handler Num_occurrences One_continuation_use
  One_recursive_handler Option Or_invalid Or_null Or_unknown
  Original_handlers Replay_history Simple Simplified_named Simplify_common
  Specialization_cost Unbox_continuation_params Variable_.
(* CONSTRUCTORS-WITHOUT-MODULE: Are_lifting_conts.reason Are_lifting_conts.t
   Continuation.Sort.t Continuation_use_kind.t Flambda.let_cont_expr
   Flambda_primitive.nullary_primitive Num_occurrences.t Or_null.t
   Or_unknown.t Original_handlers.t Replay_history.replay_result
   Unbox_continuation_params.continuation_arg_types *)
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.
From SimplifyPort Require Import Simplify_let_cont_expr.

(* The test of the toplevel, in [simplify_handlers]: lines 2328 to
   2336. *)
Definition at_unit_toplevel_text (denv : DE.t) (is_exn_handler : bool)
    (cont : Continuation.t) (body_continuation_uses_env : CUE.t)
    : M bool :=
  let! tmp1 := DE.at_unit_toplevel denv in
  and_then tmp1
    (and_then (negb is_exn_handler)
       (let! tmp2 := DE.unit_toplevel_exn_continuation denv in
        let! tmp3 := Continuation.Set_.of_list [cont; tmp2] in
        let! tmp4 :=
          CUE.all_continuations_used body_continuation_uses_env
        in
        Continuation.Set_.subset tmp4 tmp3)).

(* The function that [extra_params_and_args_for_lifting] gives the
   fold over the uses: lines 350 to 363. *)
Definition lifting_step_text (callee_lifted_params : Lifted_cont_params.t)
    : EPA.t -> One_continuation_use.t -> M EPA.t :=
  fun epa one_use =>
    let* id := One_continuation_use.id one_use in
    let* env_at_use := One_continuation_use.env_at_use one_use in
    let* caller_stack_lifted_params :=
      DE.defined_variables_by_scope env_at_use
    in
    let* args :=
      Lifted_cont_params.args callee_lifted_params
        caller_stack_lifted_params
    in
    let* extra_args :=
      List.map (fun arg => ret (EPA.Extra_arg.Already_in_scope arg)) args
    in
    EPA.add_args_for_all_params epa id extra_args.

(* THE CLOSURE THAT [simplify_handlers] GIVES [simplify_handler]:
   lines 2353 to 2398. *)
Definition handler_k_text (fuel : fuel)
    (simplify_expr : Simplify_common.expr_simplifier Expr.t)
    (down_to_up : Simplify_common.down_to_up SE.t) (denv_for_join : DE.t)
    (data : after_downwards_traversal_of_body_data) (simplified_body : SE.t)
    (dacc_after_body : DA.t) (consts_lifted_during_body : LCS.t)
    (body_continuation_uses_env : CUE.t)
    (previous_are_lifting_conts : Are_lifting_conts.t)
    (original : Non_recursive_handler.t) (cont : Continuation.t)
    (params : Bound_parameters.t) (lifted_params : Lifted_cont_params.t)
    (at_unit_toplevel is_cold : bool)
    (unbox_decisions : Unbox_continuation_params.Decisions.t)
    (is_exn_handler : bool) (extra_params_and_args : EPA.t)
    : DA.t -> SE.t -> CUE.t -> M (SE.t * DA.t) :=
  fun dacc simplified_handler cont_uses_env_in_handler =>
    let* '(dacc, consts_lifted_in_handler) :=
      DA.get_and_clear_lifted_constants dacc
    in
    let* consts_lifted_after_fork :=
      LCS.union consts_lifted_during_body consts_lifted_in_handler
    in
    let* cont_uses_env_so_far :=
      CUE.union body_continuation_uses_env cont_uses_env_in_handler
    in
    let& continuations_used := Continuation.Set_.empty in
    let& rebuild :=
      ({| original := Non_rec original;
          params := params;
          simplified_handler := simplified_handler;
          is_exn_handler := is_exn_handler;
          is_cold := is_cold;
          continuations_used := continuations_used;
          unbox_decisions := unbox_decisions;
          extra_params_and_args := extra_params_and_args |}
        : handler_after_downwards_traversal)
    in
    let* dacc :=
      DA.with_are_lifting_conts dacc previous_are_lifting_conts
    in
    (* 1694-1708: the fields in the order of the type; one field has
       a call. *)
    let* data :=
      let! tmp1 := Continuation.Map.singleton cont rebuild in
      ret
        ({| after_downwards_traversal_of_body_ := data;
            cont_uses_env_after_body := body_continuation_uses_env;
            dacc_after_body := dacc_after_body;
            simplified_body := simplified_body;
            cont_uses_env := cont_uses_env_so_far;
            at_unit_toplevel := at_unit_toplevel;
            consts_lifted_during_body := consts_lifted_during_body;
            consts_lifted_after_fork := consts_lifted_after_fork;
            lifted_params := lifted_params;
            invariant_params := Bound_parameters.empty;
            invariant_extra_params_and_args := EPA.empty;
            handlers := tmp1 |}
          : after_downwards_traversal_of_body_and_handlers_data)
    in
    after_downwards_traversal_of_body_and_handlers fuel simplify_expr
      denv_for_join data down_to_up dacc.

(* THE CLOSURE THAT [simplify_handler] GIVES THE SIMPLIFIER, the
   callback of the call on the handler: lines 2073 to 2085. *)
Definition handler_cb_text (cont : Continuation.t) (is_recursive : bool)
    (k : DA.t -> SE.t -> CUE.t -> M (SE.t * DA.t))
    : Simplify_common.down_to_up SE.t :=
  fun dacc simplified_handler =>
    let* dacc :=
      (* 1455 *)
      let! tmp1 := papp1 Flow.Acc.exit_continuation cont in
      DA.map_flow_acc dacc tmp1
    in
    let* cont_uses_env_in_handler := DA.continuation_uses_env dacc in
    let* cont_uses_env_in_handler :=
      if is_recursive
      then CUE.mark_non_inlinable cont_uses_env_in_handler
      else ret cont_uses_env_in_handler
    in
    k dacc simplified_handler cont_uses_env_in_handler.
