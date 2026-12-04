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

(* CR mshinwell: the definition of this file is lines of
   Simplify_let_cont_expr.v of the Rocq text (1840 to 1918),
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
   47) and one sub-expression of it that has no name in the text. It
   becomes a definition whose head binds the name that the
   sub-expression has free in the text; the generator changes nothing
   else in a line but an opening and a closing parenthesis dropped, a
   full stop added and columns of indentation removed. THE GENERATOR
   COPIES BYTES. THAT THE DEFINITION IS THE SUB-EXPRESSION OF THE
   TEXT IS NOT SHOWN BY THE GENERATOR: Rocq compares them, by
   conversion, where the proof uses the definition. *)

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

(* THE CLOSURE THAT [after_downwards_traversal_of_body_and_handlers]
   GIVES [specialize_continuation_if_needed]: lines 1840 to 1918. Its
   last line is the call of the [down_to_up]. *)
Definition end_k_text (down_to_up : Simplify_common.down_to_up SE.t)
    : DA.t -> after_downwards_traversal_of_body_and_handlers_data ->
      M (SE.t * DA.t) :=
  fun dacc (data : after_downwards_traversal_of_body_and_handlers_data) =>
    (* Here, we want to actually rebuild the let-cont, so we need to call the
       global [down_to_up] function. First however, we have to take care of
       several things:

       - We need to compute the extra params and args related to unboxed
       parameters. This could not be done earlier, as we might not have seen
       every use of the continuations (particularly in the recursive case)
       (done in the [create_handler_to_rebuild] function).

       - Now that we were able to compute the extra params and args, we add
       this information to the flow analysis, so that it can correctly compute
       all the information we need when going up.

       - We perform a strongly-connected components analysis of the
       continuations to be able to turn mutually-recursive continuations into
       several independant blocks of recursive or non-recursive continuations.
       In case one of those is non-recursive, we can check whether the
       continuation is inlinable if it is used a single time. *)
    (* We need to restore the lifted constant state so that the lifted
       constants can be placed as needed when rebuilding. *)
    let* dacc :=
      DA.add_to_lifted_constant_accumulator None dacc
        data.(consts_lifted_after_fork)
    in
    let* dacc :=
      DA.add_to_lifted_constant_accumulator None dacc
        data.(after_downwards_traversal_of_body_).(prior_lifted_constants)
    in
    (* We need to reset the [dacc.cont_uses_env] for the rest of the
       traversal. Here, [data.cont_uses_env] contains the total CUE for the
       body + handler, so we only need to remove the continuations that we
       bind from it to reset the [cont_uses_env] correctly. *)
    let* cont_uses_env :=
      Continuation.Map.fold
        (fun cont _ cont_uses_env => CUE.remove cont_uses_env cont)
        data.(handlers) data.(cont_uses_env)
    in
    let* dacc := DA.with_continuation_uses_env dacc cont_uses_env in
    (* 1313-1315: a function of this file, given its first argument. *)
    let* handlers :=
      Continuation.Map.mapi (create_handler_to_rebuild data) data.(handlers)
    in
    let* dacc :=
      DA.map_flow_acc dacc
        (fun flow_acc =>
          Continuation.Map.fold
            (fun cont (handler : Simplified_expr.simplified_handler_)
                 flow_acc =>
              (* PORT-GAP(type): 1322-1323, the eliminator of
                 [Simplified_expr.simplified_handler] stands for the two
                 places where the compiler reads a field of [handler]. *)
              Simplified_expr.match_simplified_handler_ handler
                (fun _ _ _ _ extra_params_and_args
                     invariant_extra_params_and_args _ =>
                  let! tmp1 :=
                    EPA.concat extra_params_and_args
                      invariant_extra_params_and_args
                  in
                  Flow.Acc.add_extra_params_and_args cont tmp1 flow_acc))
            handlers flow_acc)
    in
    let* handlers_from_the_outside_to_the_inside :=
      sort_handlers data handlers
    in
    let& simplified_body := data.(simplified_body) in
    (* 1331-1338: the record of
       [Simplified_expr.simplified_let_cont_handlers], which is abstract
       in decl/, is made by its maker (the fields by place, in the order
       of the type); one field has a call. *)
    let* data :=
      let! tmp1 := EPA.extra_params data.(invariant_extra_params_and_args) in
      ret
        (Simplified_expr.mk_simplified_let_cont_handlers
           data.(at_unit_toplevel) handlers_from_the_outside_to_the_inside
           data.(invariant_params) tmp1)
    in
    let! tmp1 := SE.simplified_let_cont data simplified_body in
    down_to_up dacc tmp1.
