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


(* THE CHECK OF THE ENTRIES OF SimplifyTextValuesSpec.v (made with it by
   codes_list.py): "Check" of each entry kept in the list, "Fail Check"
   of each entry left out, whose input or answer has no code.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyDeclCallsSpec.
Require SimplifyPort.Apply_cont_rewrite.
Require SimplifyPort.Are_lifting_conts.
Require SimplifyPort.Common_subexpression_elimination.
Require SimplifyPort.Comparison_result.
Require SimplifyPort.Continuation_extra_params_and_args.
Require SimplifyPort.Continuation_in_env.
Require SimplifyPort.Continuation_shortcut.
Require SimplifyPort.Expr_builder.
Require SimplifyPort.Join_points.
Require SimplifyPort.Lifted_cont_params.
Require SimplifyPort.Loopify_state.
Require SimplifyPort.Named_rewrite.
Require SimplifyPort.Non_recursive_handler.
Require SimplifyPort.One_recursive_handler.
Require SimplifyPort.Original_handlers.
Require SimplifyPort.Rebuilt_expr.
Require SimplifyPort.Rebuilt_static_const.
Require SimplifyPort.Simplified_expr.
Require SimplifyPort.Simplified_named.
Require SimplifyPort.Simplify_apply_expr.
Require SimplifyPort.Simplify_binary_primitive.
Require SimplifyPort.Simplify_common.
Require SimplifyPort.Simplify_extcall.
Require SimplifyPort.Simplify_let_cont_expr.
Require SimplifyPort.Simplify_named_result.
Require SimplifyPort.Simplify_primitive.
Require SimplifyPort.Simplify_primitive_result.
Require SimplifyPort.Simplify_rec_info_expr.
Require SimplifyPort.Simplify_set_of_closures.
Require SimplifyPort.Simplify_set_of_closures_context.
Require SimplifyPort.Simplify_simple.
Require SimplifyPort.Simplify_switch_expr.
Require SimplifyPort.Specialization_cost.
Require SimplifyPort.env.Closure_info.
Require SimplifyPort.env.Continuation_uses.
Require SimplifyPort.env.Continuation_uses_env.
Require SimplifyPort.env.Downwards_acc.
Require SimplifyPort.env.Downwards_env.
Require SimplifyPort.env.One_continuation_use.
Require SimplifyPort.env.Replay_history.
Require SimplifyPort.env.Upwards_acc.
Require SimplifyPort.env.Upwards_env.
Require SimplifyPort.flow.Control_flow_graph.
Require SimplifyPort.flow.Data_flow_graph.
Require SimplifyPort.flow.Dominator_graph.
Require SimplifyPort.flow.Flow_types.
Require SimplifyPort.flow.Mutable_unboxing.
Require SimplifyPort.inlining.Call_site_inlining_decision.
Require SimplifyPort.lifting.Lifted_constant.
Require SimplifyPort.lifting.Lifted_constant_state.
Require SimplifyPort.unboxing.Unbox_continuation_params.
Require SimplifyPort.unboxing.Unboxers.
Require SimplifyPort.unboxing.Unboxing_epa.
Require SimplifyPort.unboxing.Unboxing_types.

(* Short names of the modules of the text. *)
Module P0 := SimplifyPort.Apply_cont_rewrite.
Module P1 := SimplifyPort.Are_lifting_conts.
Module P2 := SimplifyPort.Common_subexpression_elimination.
Module P3 := SimplifyPort.Comparison_result.
Module P4 := SimplifyPort.Continuation_extra_params_and_args.
Module P5 := SimplifyPort.Continuation_in_env.
Module P6 := SimplifyPort.Continuation_shortcut.
Module P7 := SimplifyPort.Expr_builder.
Module P8 := SimplifyPort.Join_points.
Module P9 := SimplifyPort.Lifted_cont_params.
Module P10 := SimplifyPort.Loopify_state.
Module P11 := SimplifyPort.Named_rewrite.
Module P13 := SimplifyPort.Non_recursive_handler.
Module P15 := SimplifyPort.One_recursive_handler.
Module P16 := SimplifyPort.Original_handlers.
Module P17 := SimplifyPort.Rebuilt_expr.
Module P18 := SimplifyPort.Rebuilt_static_const.
Module P19 := SimplifyPort.Simplified_expr.
Module P20 := SimplifyPort.Simplified_named.
Module P23 := SimplifyPort.Simplify_apply_expr.
Module P24 := SimplifyPort.Simplify_binary_primitive.
Module P26 := SimplifyPort.Simplify_common.
Module P28 := SimplifyPort.Simplify_extcall.
Module P30 := SimplifyPort.Simplify_let_cont_expr.
Module P33 := SimplifyPort.Simplify_named_result.
Module P35 := SimplifyPort.Simplify_primitive.
Module P36 := SimplifyPort.Simplify_primitive_result.
Module P38 := SimplifyPort.Simplify_rec_info_expr.
Module P39 := SimplifyPort.Simplify_set_of_closures.
Module P40 := SimplifyPort.Simplify_set_of_closures_context.
Module P41 := SimplifyPort.Simplify_simple.
Module P43 := SimplifyPort.Simplify_switch_expr.
Module P47 := SimplifyPort.Specialization_cost.
Module P48 := SimplifyPort.env.Closure_info.
Module P49 := SimplifyPort.env.Continuation_uses.
Module P50 := SimplifyPort.env.Continuation_uses_env.
Module P52 := SimplifyPort.env.Downwards_acc.
Module P53 := SimplifyPort.env.Downwards_env.
Module P54 := SimplifyPort.env.One_continuation_use.
Module P55 := SimplifyPort.env.Replay_history.
Module P56 := SimplifyPort.env.Upwards_acc.
Module P57 := SimplifyPort.env.Upwards_env.
Module P58 := SimplifyPort.flow.Control_flow_graph.
Module P59 := SimplifyPort.flow.Data_flow_graph.
Module P60 := SimplifyPort.flow.Dominator_graph.
Module P64 := SimplifyPort.flow.Flow_types.
Module P65 := SimplifyPort.flow.Mutable_unboxing.
Module P66 := SimplifyPort.inlining.Call_site_inlining_decision.
Module P68 := SimplifyPort.lifting.Lifted_constant.
Module P69 := SimplifyPort.lifting.Lifted_constant_state.
Module P74 := SimplifyPort.unboxing.Unbox_continuation_params.
Module P75 := SimplifyPort.unboxing.Unboxers.
Module P76 := SimplifyPort.unboxing.Unboxing_epa.
Module P77 := SimplifyPort.unboxing.Unboxing_types.
Module T0 := P0.
Module T1 := P1.
Module T2 := P2.T0.
Module T3 := P2.
Module T4 := P2.Join_result.
Module T5 := P3.
Module T6 := P4.
Module T7 := P5.
Module T8 := P6.
Module T9 := P7.
Module T10 := P8.
Module T11 := P9.
Module T12 := P10.
Module T13 := P11.Prim_rewrite.
Module T14 := P11.
Module T15 := P13.
Module T16 := P15.
Module T17 := P16.
Module T18 := P17.
Module T19 := P17.Continuation_handler.
Module T20 := P17.Matching_for_unique_handler.Match_permutable_parameters.
Module T21 := P17.Matching_for_unique_handler.
Module T22 := P17.Unique_continuation_handlers.
Module T23 := P18.
Module T24 := P19.
Module T25 := P20.
Module T26 := P23.
Module T27 := P24.
Module T28 := P24.Int_ops_for_binary_arith_tagged_immediate.
Module T29 := P24.Int_ops_for_binary_arith_naked_immediate.
Module T30 := P24.Int_ops_for_binary_arith_int8.
Module T31 := P24.Int_ops_for_binary_arith_int16.
Module T32 := P24.Int_ops_for_binary_arith_int32.
Module T33 := P24.Int_ops_for_binary_arith_int64.
Module T34 := P24.Int_ops_for_binary_arith_nativeint.
Module T35 := P24.Binary_int_arith_tagged_immediate.Possible_result.
Module T36 := P24.Binary_int_arith_naked_immediate.Possible_result.
Module T37 := P24.Binary_int_arith_int8.Possible_result.
Module T38 := P24.Binary_int_arith_int16.Possible_result.
Module T39 := P24.Binary_int_arith_int32.Possible_result.
Module T40 := P24.Binary_int_arith_int64.Possible_result.
Module T41 := P24.Binary_int_arith_nativeint.Possible_result.
Module T42 := P24.Binary_int_shift_tagged_immediate.Possible_result.
Module T43 := P24.Binary_int_shift_naked_immediate.Possible_result.
Module T44 := P24.Binary_int_shift_int8.Possible_result.
Module T45 := P24.Binary_int_shift_int16.Possible_result.
Module T46 := P24.Binary_int_shift_int32.Possible_result.
Module T47 := P24.Binary_int_shift_int64.Possible_result.
Module T48 := P24.Binary_int_shift_nativeint.Possible_result.
Module T49 := P24.Binary_int_comp_tagged_immediate.Possible_result.
Module T50 := P24.Binary_int_comp_naked_immediate.Possible_result.
Module T51 := P24.Binary_int_comp_int8.Possible_result.
Module T52 := P24.Binary_int_comp_int16.Possible_result.
Module T53 := P24.Binary_int_comp_int32.Possible_result.
Module T54 := P24.Binary_int_comp_int64.Possible_result.
Module T55 := P24.Binary_int_comp_nativeint.Possible_result.
Module T56 := P24.Float_ops_for_binary_arith.
Module T57 := P24.Float32_ops_for_binary_arith.
Module T58 := P24.Binary_float_arith.Possible_result.
Module T59 := P24.Binary_float32_arith.Possible_result.
Module T60 := P24.Binary_float_comp.Possible_result.
Module T61 := P24.Binary_float32_comp.Possible_result.
Module T62 := P26.
Module T63 := P28.
Module T64 := P30.
Module T65 := P33.
Module T66 := P35.
Module T67 := P36.
Module T68 := P38.
Module T69 := P38.Evaluated_rec_info_expr.
Module T70 := P39.
Module T71 := P40.
Module T72 := P41.
Module T73 := P43.
Module T74 := P47.
Module T75 := P48.
Module T76 := P49.
Module T77 := P50.
Module T78 := P52.
Module T79 := P53.Disable_inlining_reason.
Module T80 := P53.Disable_inlining.
Module T81 := P53.
Module T82 := P54.
Module T83 := P55.Action.
Module T84 := P55.
Module T85 := P56.
Module T86 := P57.
Module T87 := P58.
Module T88 := P59.
Module T89 := P60.
Module T90 := P64.Cont_arg.
Module T91 := P64.Mutable_prim.
Module T92 := P64.Mutable_let_prim.
Module T93 := P64.Continuation_info.
Module T94 := P64.Acc.
Module T95 := P64.Reachable_code_ids.
Module T96 := P64.Data_flow_result.
Module T97 := P64.Continuation_param_aliases.
Module T98 := P64.Alias_result.
Module T99 := P64.Mutable_unboxing_result.
Module T100 := P64.Flow_result.
Module T101 := P65.
Module T102 := P65.Fold_prims.
Module T103 := P66.
Module T104 := P68.Definition_.
Module T105 := P68.
Module T106 := P69.
Module T107 := P74.
Module T108 := P75.
Module T109 := P76.
Module T110 := P77.
Module T111 := P77.Extra_param_and_args.

(* The values of the types of
   SimplifyPort.Apply_cont_rewrite. *)
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T0.Unused))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T0.Used))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T0.Used_as_invariant))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T0.Build_t
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T0.t => ret (T0.original_params_usage r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T0.t => ret (T0.extra_params_usage r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T0.t => ret (T0.extra_args r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T0.t => ret (T0.original_params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T0.t => ret (T0.extra_params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T0.Apply_cont))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T0.Apply_expr
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T0.rewrite_apply_cont_ctx =>
         ret (match r with
              | T0.Apply_expr x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T1.At_toplevel))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T1.In_speculative_inlining))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@T1.In_continuation_specialization))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T1.In_recursive_continuation))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T1.In_inlinable_continuation))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T1.Not_lifting
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T1.t =>
         ret (match r with
              | T1.Not_lifting x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T1.Analyzing
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T1.t =>
         ret (match r with
              | T1.Analyzing x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T1.Lifting_out_of
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T1.t =>
         ret (match r with
              | T1.Lifting_out_of x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T2.Build_t
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T2.t => ret (T2.by_scope r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T2.t => ret (T2.combined r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T3.Build_extra_binding
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T3.extra_binding => ret (T3.extra_param r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T3.extra_binding => ret (T3.extra_args r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T4.Build_t
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T4.t => ret (T4.cse_at_join_point r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T4.t => ret (T4.extra_params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T4.t => ret (T4.env_extension r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T4.t => ret (T4.extra_allowed_names r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T5.Tagged))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T5.Untagged))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T5.Build_t
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T5.t => ret (T5.lhs r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T5.t => ret (T5.rhs r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T5.t => ret (T5.kind r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T5.t => ret (T5.signed r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T5.t => ret (T5.tagged_or_untagged r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T6.Already_in_scope
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T6.Extra_arg_t =>
         ret (match r with
              | T6.Already_in_scope x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T6.New_let_binding
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T6.Extra_arg_t =>
         ret (match r with
              | T6.New_let_binding x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T6.Empty))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T6.Non_empty
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T6.t =>
         ret (match r with
              | T6.Non_empty x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T7.Linearly_used_and_inlinable
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T7.t =>
         ret (match r with
              | T7.Linearly_used_and_inlinable x1 x2 x3 x4 => Some (x1, x2,
                  x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T7.Non_inlinable_zero_arity
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T7.t =>
         ret (match r with
              | T7.Non_inlinable_zero_arity x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T7.Non_inlinable_non_zero_arity
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T7.t =>
         ret (match r with
              | T7.Non_inlinable_non_zero_arity x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T7.Toplevel_or_function_return_or_exn_continuation
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T7.t =>
         ret (match r with
              | T7.Toplevel_or_function_return_or_exn_continuation x1 => Some
                  x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T7.Invalid
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T7.t =>
         ret (match r with
              | T7.Invalid x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T8.Build_t
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T8.t => ret (T8.params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T8.t => ret (T8.continuation r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T8.t => ret (T8.args r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T9.Build_new_let_cont
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T9.new_let_cont => ret (T9.cont r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T9.new_let_cont => ret (T9.handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T9.new_let_cont => ret
      (T9.free_names_of_handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T9.new_let_cont => ret
      (T9.cost_metrics_of_handler r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T9.Invalid
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T9.rewrite_apply_cont_result_ =>
         ret (match r with
              | T9.Invalid x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T9.Apply_cont
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T9.rewrite_apply_cont_result_ =>
         ret (match r with
              | T9.Apply_cont x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T9.Invalid_
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T9.rewrite_fixed_arity_continuation0_result_ =>
         ret (match r with
              | T9.Invalid_ x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T9.This_continuation
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T9.rewrite_fixed_arity_continuation0_result_ =>
         ret (match r with
              | T9.This_continuation x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T9.Apply_cont_
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T9.rewrite_fixed_arity_continuation0_result_ =>
         ret (match r with
              | T9.Apply_cont_ x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T9.New_wrapper
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T9.rewrite_fixed_arity_continuation0_result_ =>
         ret (match r with
              | T9.New_wrapper x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T9.Continuation
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T9.cont_or_apply_cont_ =>
         ret (match r with
              | T9.Continuation x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T9.Apply_cont__
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T9.cont_or_apply_cont_ =>
         ret (match r with
              | T9.Apply_cont__ x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T9.Invalid__
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T9.rewrite_switch_arm_result_ =>
         ret (match r with
              | T9.Invalid__ x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T9.Apply_cont___
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T9.rewrite_switch_arm_result_ =>
         ret (match r with
              | T9.Apply_cont___ x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T9.New_wrapper_
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T9.rewrite_switch_arm_result_ =>
         ret (match r with
              | T9.New_wrapper_ x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T10.Build_result
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T10.result => ret (T10.handler_env r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T10.result => ret (T10.extra_params_and_args r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T10.result => ret (T10.is_single_inlinable_use
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T10.result => ret (T10.escapes r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T11.Build_t
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T11.t => ret (T11.len r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T11.t => ret (T11.new_params_indexed r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T12.Do_not_loopify))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T12.Loopify
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T12.t =>
         ret (match r with
              | T12.Loopify x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T13.Remove_prim))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T13.Invalid
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T13.t_ =>
         ret (match r with
              | T13.Invalid x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T13.Replace_by_binding
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T13.t_ =>
         ret (match r with
              | T13.Replace_by_binding x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T14.Prim_rewrite
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T14.t =>
         ret (match r with
              | T14.Prim_rewrite x1 => Some x1
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T15.Build_t
           (F (F (F (F (F (F p))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T15.t => ret (T15.cont r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T15.t => ret (T15.params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T15.t => ret (T15.lifted_params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T15.t => ret (T15.handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T15.t => ret (T15.is_exn_handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T15.t => ret (T15.can_be_lifted r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T15.t => ret (T15.is_cold r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T16.Build_t
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T16.t => ret (T16.params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T16.t => ret (T16.handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T16.t => ret (T16.is_cold r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T17.Recursive
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T17.t =>
         ret (match r with
              | T17.Recursive x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T17.Non_recursive
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T17.t =>
         ret (match r with
              | T17.Non_recursive x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T18.Build_contents_hash_
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T18.contents_hash_ => ret (T18.depth r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T18.contents_hash_ => ret (T18.structural_hash
      r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T18.Build_t
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T18.t => ret (T18.expr r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T18.t => ret (T18.is_cold r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T18.t => ret (T18.contents_hash r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T19.Continuation_handler
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T19.t_ =>
         ret (match r with
              | T19.Continuation_handler x1 x2 x3 x4 x5 => Some (x1, x2, x3,
                  x4, x5)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@T19.Continuation_handler_not_rebuilt))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T20.Build_t
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T20.t => ret (T20.params1 r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T20.t => ret (T20.params2 r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T21.Build_matching_env
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T21.matching_env => ret (T21.permutable_params1
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T21.matching_env => ret (T21.permutable_params2
      r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T23.Normal
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T23.t_ =>
         ret (match r with
              | T23.Normal x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T23.Block_not_rebuilt
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T23.t_ =>
         ret (match r with
              | T23.Block_not_rebuilt x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T23.Set_of_closures_not_rebuilt
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T23.t_ =>
         ret (match r with
              | T23.Set_of_closures_not_rebuilt x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T23.Code_not_rebuilt
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T23.t_ =>
         ret (match r with
              | T23.Code_not_rebuilt x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T24.mk_simplified_defining_expr
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T24.simplified_defining_expr =>
         ret (match r with
              | T24.mk_simplified_defining_expr x1 x2 x3 x4 x5 x6 => Some
                  (x1, x2, x3, x4, x5, x6)
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T24.Recursive
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T24.simplified_handlers_group =>
         ret (match r with
              | T24.Recursive x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T24.Non_recursive
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T24.simplified_handlers_group =>
         ret (match r with
              | T24.Non_recursive x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T24.mk_simplified_let_cont_handlers
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T24.simplified_let_cont_handlers =>
         ret (match r with
              | T24.mk_simplified_let_cont_handlers x1 x2 x3 x4 => Some (x1,
                  x2, x3, x4)
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T24.Simplified_terminator))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T24.Simplified_let
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T24.simplified_lets_and_let_conts_ =>
         ret (match r with
              | T24.Simplified_let x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T24.Simplified_let_cont
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T24.simplified_lets_and_let_conts_ =>
         ret (match r with
              | T24.Simplified_let_cont x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T24.mk_simplified_apply_
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T24.simplified_apply_ =>
         ret (match r with
              | T24.mk_simplified_apply_ x1 x2 x3 x4 x5 => Some (x1, x2, x3,
                  x4, x5)
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T24.mk_simplified_apply_cont_
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T24.simplified_apply_cont_ =>
         ret (match r with
              | T24.mk_simplified_apply_cont_ x1 x2 x3 => Some (x1, x2, x3)
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T24.mk_simplified_switch_
           (F (F (F (F (F (F p))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T24.simplified_switch_ =>
         ret (match r with
              | T24.mk_simplified_switch_ x1 x2 x3 x4 x5 x6 x7 => Some (x1,
                  x2, x3, x4, x5, x6, x7)
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T24.Simplified_apply
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T24.simplified_terminator_ =>
         ret (match r with
              | T24.Simplified_apply x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T24.Simplified_apply_cont
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T24.simplified_terminator_ =>
         ret (match r with
              | T24.Simplified_apply_cont x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T24.Simplified_switch
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T24.simplified_terminator_ =>
         ret (match r with
              | T24.Simplified_switch x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T24.Simplified_invalid
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T24.simplified_terminator_ =>
         ret (match r with
              | T24.Simplified_invalid x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T24.mk_t
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T24.t_ =>
         ret (match r with
              | T24.mk_t x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T25.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T25.simplified_named =>
         ret (match r with
              | T25.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T25.Prim
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T25.simplified_named =>
         ret (match r with
              | T25.Prim x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T25.Set_of_closures
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T25.simplified_named =>
         ret (match r with
              | T25.Set_of_closures x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T25.Rec_info
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T25.simplified_named =>
         ret (match r with
              | T25.Rec_info x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T25.Build_t
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T25.t => ret (T25.named r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T25.t => ret (T25.cost_metrics r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T25.t => ret (T25.free_names r))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@T25.Simplified (dEl A)
            p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : T25.or_rewritten (dEl A) =>
          ret (match r with
               | T25.Simplified x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T25.Keep_binding
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T25.binding_to_place =>
         ret (match r with
              | T25.Keep_binding x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T25.Delete_binding
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T25.binding_to_place =>
         ret (match r with
              | T25.Delete_binding x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T26.Do_not_inline
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T26.inlining_decision_ =>
         ret (match r with
              | T26.Do_not_inline x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T26.Inline
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T26.inlining_decision_ =>
         ret (match r with
              | T26.Inline x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T26.Const
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T26.applied_value_ =>
         ret (match r with
              | T26.Const x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T26.Symbol
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T26.applied_value_ =>
         ret (match r with
              | T26.Symbol x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T26.In_closure
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T26.applied_value_ =>
         ret (match r with
              | T26.In_closure x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Fail Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@T26.Ok (dEl A) (dEl B)
            p)))
  ).
Fail Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun r : T26.simplify_apply_shared_result (dEl A) (dEl B) =>
          ret (match r with
               | T26.Ok x1 => Some x1
               | _ => None
               end)))
  ).
Fail Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@T26.Invalid (dEl A) (dEl B)
            p)))
  ).
Fail Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun r : T26.simplify_apply_shared_result (dEl A) (dEl B) =>
          ret (match r with
               | T26.Invalid x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (a : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@T27.Exactly (dEl a)
            p)))
  ).
Check (fun c : call =>
(exists (a : dcode),
     c = mk_call _ _
       (fun r : T27.binary_arith_outcome_for_one_side_only (dEl a) =>
          ret (match r with
               | T27.Exactly x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (a : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@T27.The_other_side (dEl a))))
  ).
Check (fun c : call =>
(exists (a : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@T27.Negation_of_the_other_side
         (dEl a))))
  ).
Check (fun c : call =>
(exists (a : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@T27.Bitwise_not_of_the_other_side (dEl a)
            p)))
  ).
Check (fun c : call =>
(exists (a : dcode),
     c = mk_call _ _
       (fun r : T27.binary_arith_outcome_for_one_side_only (dEl a) =>
          ret (match r with
               | T27.Bitwise_not_of_the_other_side x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (a : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@T27.Float_negation_of_the_other_side (dEl a)
            p)))
  ).
Check (fun c : call =>
(exists (a : dcode),
     c = mk_call _ _
       (fun r : T27.binary_arith_outcome_for_one_side_only (dEl a) =>
          ret (match r with
               | T27.Float_negation_of_the_other_side x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (a : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@T27.Cannot_simplify (dEl a))))
  ).
Check (fun c : call =>
(exists (a : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@T27.Invalid (dEl a))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T28.Add))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T28.Mul))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T28.And))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T28.Or))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T28.Xor))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T29.Add))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T29.Mul))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T29.And))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T29.Or))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T29.Xor))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T30.Add))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T30.Mul))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T30.And))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T30.Or))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T30.Xor))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T31.Add))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T31.Mul))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T31.And))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T31.Or))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T31.Xor))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T32.Add))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T32.Mul))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T32.And))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T32.Or))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T32.Xor))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T33.Add))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T33.Mul))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T33.And))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T33.Or))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T33.Xor))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T34.Add))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T34.Mul))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T34.And))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T34.Or))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T34.Xor))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T35.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T35.t =>
         ret (match r with
              | T35.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T35.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T35.t =>
         ret (match r with
              | T35.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T35.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T35.t =>
         ret (match r with
              | T35.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T36.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T36.t =>
         ret (match r with
              | T36.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T36.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T36.t =>
         ret (match r with
              | T36.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T36.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T36.t =>
         ret (match r with
              | T36.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T37.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T37.t =>
         ret (match r with
              | T37.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T37.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T37.t =>
         ret (match r with
              | T37.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T37.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T37.t =>
         ret (match r with
              | T37.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T38.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T38.t =>
         ret (match r with
              | T38.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T38.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T38.t =>
         ret (match r with
              | T38.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T38.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T38.t =>
         ret (match r with
              | T38.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T39.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T39.t =>
         ret (match r with
              | T39.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T39.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T39.t =>
         ret (match r with
              | T39.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T39.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T39.t =>
         ret (match r with
              | T39.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T40.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T40.t =>
         ret (match r with
              | T40.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T40.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T40.t =>
         ret (match r with
              | T40.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T40.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T40.t =>
         ret (match r with
              | T40.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T41.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T41.t =>
         ret (match r with
              | T41.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T41.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T41.t =>
         ret (match r with
              | T41.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T41.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T41.t =>
         ret (match r with
              | T41.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T42.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T42.t =>
         ret (match r with
              | T42.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T42.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T42.t =>
         ret (match r with
              | T42.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T42.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T42.t =>
         ret (match r with
              | T42.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T43.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T43.t =>
         ret (match r with
              | T43.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T43.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T43.t =>
         ret (match r with
              | T43.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T43.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T43.t =>
         ret (match r with
              | T43.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T44.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T44.t =>
         ret (match r with
              | T44.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T44.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T44.t =>
         ret (match r with
              | T44.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T44.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T44.t =>
         ret (match r with
              | T44.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T45.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T45.t =>
         ret (match r with
              | T45.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T45.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T45.t =>
         ret (match r with
              | T45.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T45.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T45.t =>
         ret (match r with
              | T45.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T46.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T46.t =>
         ret (match r with
              | T46.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T46.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T46.t =>
         ret (match r with
              | T46.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T46.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T46.t =>
         ret (match r with
              | T46.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T47.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T47.t =>
         ret (match r with
              | T47.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T47.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T47.t =>
         ret (match r with
              | T47.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T47.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T47.t =>
         ret (match r with
              | T47.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T48.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T48.t =>
         ret (match r with
              | T48.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T48.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T48.t =>
         ret (match r with
              | T48.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T48.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T48.t =>
         ret (match r with
              | T48.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T49.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T49.t =>
         ret (match r with
              | T49.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T49.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T49.t =>
         ret (match r with
              | T49.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T49.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T49.t =>
         ret (match r with
              | T49.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T50.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T50.t =>
         ret (match r with
              | T50.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T50.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T50.t =>
         ret (match r with
              | T50.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T50.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T50.t =>
         ret (match r with
              | T50.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T51.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T51.t =>
         ret (match r with
              | T51.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T51.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T51.t =>
         ret (match r with
              | T51.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T51.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T51.t =>
         ret (match r with
              | T51.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T52.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T52.t =>
         ret (match r with
              | T52.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T52.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T52.t =>
         ret (match r with
              | T52.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T52.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T52.t =>
         ret (match r with
              | T52.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T53.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T53.t =>
         ret (match r with
              | T53.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T53.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T53.t =>
         ret (match r with
              | T53.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T53.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T53.t =>
         ret (match r with
              | T53.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T54.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T54.t =>
         ret (match r with
              | T54.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T54.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T54.t =>
         ret (match r with
              | T54.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T54.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T54.t =>
         ret (match r with
              | T54.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T55.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T55.t =>
         ret (match r with
              | T55.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T55.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T55.t =>
         ret (match r with
              | T55.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T55.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T55.t =>
         ret (match r with
              | T55.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T56.Add))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T56.Mul))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T57.Add))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T57.Mul))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T58.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T58.t =>
         ret (match r with
              | T58.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T58.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T58.t =>
         ret (match r with
              | T58.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T58.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T58.t =>
         ret (match r with
              | T58.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T59.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T59.t =>
         ret (match r with
              | T59.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T59.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T59.t =>
         ret (match r with
              | T59.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T59.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T59.t =>
         ret (match r with
              | T59.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T60.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T60.t =>
         ret (match r with
              | T60.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T60.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T60.t =>
         ret (match r with
              | T60.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T60.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T60.t =>
         ret (match r with
              | T60.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T61.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T61.t =>
         ret (match r with
              | T61.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T61.Prim
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T61.t =>
         ret (match r with
              | T61.Prim x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T61.Exactly
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T61.t =>
         ret (match r with
              | T61.Exactly x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T62.Apply_cont_expr))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T62.Switch_branch))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T63.Unchanged
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T63.t_ =>
         ret (match r with
              | T63.Unchanged x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T63.Specialised
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T63.t_ =>
         ret (match r with
              | T63.Specialised x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T63.Invalid))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T64.Rec
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T64.one_original_handler =>
         ret (match r with
              | T64.Rec x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T64.Non_rec
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T64.one_original_handler =>
         ret (match r with
              | T64.Non_rec x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T64.Build_simplify_let_cont_data_
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.simplify_let_cont_data_ => ret (T64.body r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.simplify_let_cont_data_ => ret
      (T64.handlers_ r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T64.Build_after_downwards_traversal_of_body_data_
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.after_downwards_traversal_of_body_data_ =>
      ret (T64.denv_for_join r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.after_downwards_traversal_of_body_data_ =>
      ret (T64.prior_lifted_constants r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.after_downwards_traversal_of_body_data_ =>
      ret (T64.handlers__ r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T64.Build_handler_after_downwards_traversal
           (F (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.handler_after_downwards_traversal => ret
      (T64.original r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.handler_after_downwards_traversal => ret
      (T64.params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.handler_after_downwards_traversal => ret
      (T64.simplified_handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.handler_after_downwards_traversal => ret
      (T64.is_exn_handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.handler_after_downwards_traversal => ret
      (T64.is_cold r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.handler_after_downwards_traversal => ret
      (T64.continuations_used r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.handler_after_downwards_traversal => ret
      (T64.unbox_decisions r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.handler_after_downwards_traversal => ret
      (T64.extra_params_and_args r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T64.Build_after_downwards_traversal_of_body_and_handlers_data_
           (F (F (F (F (F (F (F (F (F (F (F p)))))))))))
           (S (F (F (F (F (F (F (F (F (F (F p)))))))))))
           (S (F (F (F (F (F (F (F (F (F p))))))))))
           (S (F (F (F (F (F (F (F (F p)))))))))
           (S (F (F (F (F (F (F (F p))))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r :
      T64.after_downwards_traversal_of_body_and_handlers_data_ => ret
      (T64.after_downwards_traversal_of_body_ r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r :
      T64.after_downwards_traversal_of_body_and_handlers_data_ => ret
      (T64.cont_uses_env_after_body r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r :
      T64.after_downwards_traversal_of_body_and_handlers_data_ => ret
      (T64.dacc_after_body r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r :
      T64.after_downwards_traversal_of_body_and_handlers_data_ => ret
      (T64.simplified_body r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r :
      T64.after_downwards_traversal_of_body_and_handlers_data_ => ret
      (T64.cont_uses_env r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r :
      T64.after_downwards_traversal_of_body_and_handlers_data_ => ret
      (T64.at_unit_toplevel r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r :
      T64.after_downwards_traversal_of_body_and_handlers_data_ => ret
      (T64.consts_lifted_during_body r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r :
      T64.after_downwards_traversal_of_body_and_handlers_data_ => ret
      (T64.consts_lifted_after_fork r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r :
      T64.after_downwards_traversal_of_body_and_handlers_data_ => ret
      (T64.lifted_params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r :
      T64.after_downwards_traversal_of_body_and_handlers_data_ => ret
      (T64.invariant_params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r :
      T64.after_downwards_traversal_of_body_and_handlers_data_ => ret
      (T64.invariant_extra_params_and_args r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r :
      T64.after_downwards_traversal_of_body_and_handlers_data_ => ret
      (T64.handlers r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T64.Build_rebuilt_handler
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.rebuilt_handler => ret (T64.handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.rebuilt_handler => ret (T64.handler_expr r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.rebuilt_handler => ret
      (T64.name_occurrences_of_handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.rebuilt_handler => ret
      (T64.cost_metrics_of_handler r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T64.Recursive
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T64.rebuilt_handlers_group_ =>
         ret (match r with
              | T64.Recursive x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T64.Non_recursive
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T64.rebuilt_handlers_group_ =>
         ret (match r with
              | T64.Non_recursive x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T64.Build_rebuild_let_cont_data_
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.rebuild_let_cont_data_ => ret
      (T64.handlers_from_the_inside_to_the_outside_ r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.rebuild_let_cont_data_ => ret
      (T64.name_occurrences_of_subsequent_exprs_ r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.rebuild_let_cont_data_ => ret
      (T64.cost_metrics_of_subsequent_exprs_ r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T64.rebuild_let_cont_data_ => ret
      (T64.uenv_of_subsequent_exprs_ r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T64.Invalid))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T64.Shortcut_to
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T64.behaviour =>
         ret (match r with
              | T64.Shortcut_to x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T64.Unknown))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T65.Build_t
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T65.t => ret (T65.dacc r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T65.t => ret (T65.bindings_to_place r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T65.t => ret (T65.was_lifted_set_of_closures
      r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T66.Applied
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T66.cse_result =>
         ret (match r with
              | T66.Applied x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T66.Not_applied
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T66.cse_result =>
         ret (match r with
              | T66.Not_applied x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T67.Build_t_simplified
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T67.t_simplified => ret (T67.simplified_named
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T67.t_simplified => ret (T67.try_reify r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T67.t_simplified => ret (T67.dacc r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T68.Leave_unevaluated))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T68.Assume_value
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T68.on_unknown =>
         ret (match r with
              | T68.Assume_value x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T69.Build_t
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T69.t => ret (T69.depth r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T69.t => ret (T69.unrolling r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T70.Build_simplify_function_body_result
           (F (F (F (F (F (F (F (F (F p)))))))))
           (S (F (F (F (F (F (F (F (F p)))))))))
           (S (F (F (F (F (F (F (F p))))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_function_body_result => ret
      (T70.params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_function_body_result => ret
      (T70.params_and_body r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_function_body_result => ret
      (T70.body_is_cold r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_function_body_result => ret
      (T70.dacc_at_function_entry r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_function_body_result => ret
      (T70.dacc_after_body r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_function_body_result => ret
      (T70.free_names_of_code r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_function_body_result => ret
      (T70.return_cont_uses r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_function_body_result => ret
      (T70.is_my_closure_used r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_function_body_result => ret
      (T70.recursive r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_function_body_result => ret
      (T70.uacc_after_upwards_traversal r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T70.Rebuilding
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T70.rebuilt_code =>
         ret (match r with
              | T70.Rebuilding x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T70.Not_rebuilding))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T70.Build_simplify_function_result
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_function_result => ret
      (T70.code_id r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_function_result => ret (T70.code
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_function_result => ret
      (T70.outer_dacc r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_function_result => ret
      (T70.should_resimplify r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T70.Build_simplify_set_of_closures0_result
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_set_of_closures0_result => ret
      (T70.set_of_closures r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.simplify_set_of_closures0_result => ret
      (T70.dacc r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T70.Build_lifting_decision_result
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.lifting_decision_result => ret
      (T70.can_lift r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.lifting_decision_result => ret
      (T70.value_slots r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.lifting_decision_result => ret
      (T70.value_slot_types r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T70.lifting_decision_result => ret
      (T70.symbol_projections r))
  ).
Fail Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T71.Build_t
           (F (F (F (F (F (F p))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T71.t => ret (T71.dacc_prior_to_sets r))
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun r : T71.t => ret (T71.simplify_function_body r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T71.t => ret (T71.dacc_inside_functions r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T71.t => ret
      (T71.closure_bound_names_inside_functions_all_sets r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T71.t => ret (T71.old_to_new_code_ids_all_sets
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T71.t => ret
      (T71.previously_free_depth_variables r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T71.t => ret (T71.single_set_of_size_one r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T72.Build_simplify_simples_result
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T72.simplify_simples_result => ret (T72.simples
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T72.simplify_simples_result => ret
      (T72.simple_tys r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T73.Aliases
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T73.alias_set =>
         ret (match r with
              | T73.Aliases x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T73.Poison
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T73.alias_set =>
         ret (match r with
              | T73.Poison x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.No_arms))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T73.Mergeable
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T73.mergeable_arms_ =>
         ret (match r with
              | T73.Mergeable x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Not_mergeable))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T73.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T73.named_ =>
         ret (match r with
              | T73.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T73.Prim
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T73.named_ =>
         ret (match r with
              | T73.Prim x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T73.Lookup_table
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T73.named_ =>
         ret (match r with
              | T73.Lookup_table x1 x2 x3 x4 x5 => Some (x1, x2, x3, x4, x5)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Tagged))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Naked))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Not_affine))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Maybe_affine))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T73.Constant
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T73.affine_argument_of_mergeable_arm =>
         ret (match r with
              | T73.Constant x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T73.Affine
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T73.affine_argument_of_mergeable_arm =>
         ret (match r with
              | T73.Affine x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T73.Invariant_argument
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T73.mergeable_argument_ =>
         ret (match r with
              | T73.Invariant_argument x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Tagged_scrutinee))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Not_scrutinee))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T73.Affine_argument
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T73.mergeable_argument_ =>
         ret (match r with
              | T73.Affine_argument x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T73.Lookup_table_argument
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T73.mergeable_argument_ =>
         ret (match r with
              | T73.Lookup_table_argument x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T73.Const
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T73.const_or_symbol =>
         ret (match r with
              | T73.Const x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Symbol))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Not_enough_join_info_))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.No_reason_to_spec_))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T73.Spec
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T73.join_analysis_result =>
         ret (match r with
              | T73.Spec x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.All_unknown_))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Too_many_unknown_uses_))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Disabled))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Single_use))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Exn_handler))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Toplevel))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.All_unknown))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.No_reason_to_spec))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Not_lifting))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Cannot_specialize))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Insufficient_lifting_budget))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Not_enough_join_info))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Too_many_unknown_uses))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T73.Too_costly))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T73.Specialized
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T73.continuation_specialization =>
         ret (match r with
              | T73.Specialized x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T74.Specialization_disabled))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T74.At_toplevel))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T74.Contains_static_consts))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T74.Contains_set_of_closures))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T74.Build_cost
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T74.cost => ret (T74.primitives r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T74.cost => ret (T74.non_lifted_continuations
      r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T74.Can_specialize
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T74.t_ =>
         ret (match r with
              | T74.Can_specialize x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T74.Cannot_specialize
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T74.t_ =>
         ret (match r with
              | T74.Cannot_specialize x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T75.Not_in_a_closure))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@T75.In_a_set_of_closures_but_not_yet_in_a_specific_closure))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T75.Closure
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T75.t =>
         ret (match r with
              | T75.Closure x1 x2 x3 x4 x5 => Some (x1, x2, x3, x4, x5)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T75.In_a_closure))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T75.Not_in_a_closure_))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T76.Build_t
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T76.t => ret (T76.continuation r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T76.t => ret (T76.arity r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T76.t => ret (T76.uses r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T76.Build_arg_at_use
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T76.arg_at_use => ret (T76.arg_type r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T76.arg_at_use => ret (T76.typing_env r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T77.Build_t
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T77.t => ret (T77.continuation_uses r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T77.t => ret (T77.continuation_arities r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T78.Build_t
           (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F p))))))))))))))))
           (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F p))))))))))))))))
           (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))))
           (S (F (F (F (F (F (F (F (F (F (F (F (F (F p))))))))))))))
           (S (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))
           (S (F (F (F (F (F (F (F (F (F (F (F p))))))))))))
           (S (F (F (F (F (F (F (F (F (F (F p)))))))))))
           (S (F (F (F (F (F (F (F (F (F p))))))))))
           (S (F (F (F (F (F (F (F (F p)))))))))
           (S (F (F (F (F (F (F (F p))))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.denv r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.continuation_uses_env r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.shareable_constants r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.used_value_slots r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.lifted_constants r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.flow_acc r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.demoted_exn_handlers r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.code_ids_to_remember r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.code_ids_to_never_delete r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.code_ids_never_simplified r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.slot_offsets r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.debuginfo_rewrites r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.are_lifting_conts r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.lifted_continuations r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.continuation_lifting_budget
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.continuations_to_specialize
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T78.t => ret (T78.specialization_map r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T79.Stub))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T79.Speculative_inlining))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T80.Disable_inlining
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T80.t =>
         ret (match r with
              | T80.Disable_inlining x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T80.Do_not_disable_inlining))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T81.Attribute_to_forward
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T81.attribute_to_forward =>
         ret (match r with
              | T81.Attribute_to_forward x1 x2 => Some (x1, x2)
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.round r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.machine_width r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.typing_env r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.inlined_debuginfo r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.disable_inlining r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret
      (T81.disable_partial_application_stub_generation r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.inlined_attribute_to_forward
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.inlining_state r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.propagating_float_consts r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.at_unit_toplevel r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret
      (T81.unit_toplevel_return_continuation r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret
      (T81.unit_toplevel_exn_continuation r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.unit_toplevel_alloc_region r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.variables_defined_at_toplevel
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.cse r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.comparison_results r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.are_rebuilding_terms r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.closure_info r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.all_code r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.inlining_history_tracker r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.loopify_state r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.replay_history r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.specialization_cost r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.join_analysis r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.defined_variables_by_scope r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.lifted r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret
      (T81.cost_of_lifting_continuations_out_of_current_one r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret
      (T81.has_seen_a_non_liftable_continuation r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T81.t => ret (T81.is_cold r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T82.Build_t
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T82.t => ret (T82.id r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T82.t => ret (T82.kind r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T82.t => ret (T82.arg_types r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T82.t => ret (T82.env r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T83.Bound_variable
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T83.t =>
         ret (match r with
              | T83.Bound_variable x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T83.Bound_continuations
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T83.t =>
         ret (match r with
              | T83.Bound_continuations x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T83.Inlining_decision
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T83.t =>
         ret (match r with
              | T83.Inlining_decision x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T84.First_pass
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T84.t_ =>
         ret (match r with
              | T84.First_pass x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T84.Replaying
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T84.t_ =>
         ret (match r with
              | T84.Replaying x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@T84.Still_recording (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@T84.Replayed (dEl A)
            p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : T84.replay_result (dEl A) =>
          ret (match r with
               | T84.Replayed x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T85.Build_t
           (F (F (F (F (F (F (F (F p))))))))
           (S (F (F (F (F (F (F (F p))))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T85.t => ret (T85.uenv r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T85.t => ret (T85.creation_dacc r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T85.t => ret (T85.lifted_constants r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T85.t => ret (T85.all_code r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T85.t => ret (T85.name_occurrences r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T85.t => ret (T85.cost_metrics r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T85.t => ret (T85.slot_offsets r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T85.t => ret (T85.flow_result r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T85.t => ret (T85.resimplify r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T86.Build_t
           (F (F (F (F (F (F p))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T86.t => ret (T86.continuations r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T86.t => ret (T86.cold_continuations r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T86.t => ret (T86.continuation_shortcuts r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T86.t => ret (T86.unique_handlers_map r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T86.t => ret (T86.apply_cont_rewrites r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T86.t => ret (T86.are_rebuilding_terms r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T86.t => ret (T86.machine_width r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T86.Handler_with_labels
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T86.handler_with_labels =>
         ret (match r with
              | T86.Handler_with_labels x1 x2 x3 => Some (x1, x2, x3)
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T87.Build_t
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T87.t => ret (T87.dummy_toplevel_cont r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T87.t => ret (T87.callers r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T87.t => ret (T87.parents r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T87.t => ret (T87.children r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T87.Not_aliased))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T87.Aliased_to_poison))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T87.Aliased_to_a_symbol))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T87.Aliased
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T87.exn_param_alias_ =>
         ret (match r with
              | T87.Aliased x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T88.Build_t
           (F (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T88.t => ret (T88.code_age_relation r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T88.t => ret (T88.name_to_name r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T88.t => ret (T88.name_to_code_id r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T88.t => ret (T88.code_id_to_name r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T88.t => ret (T88.code_id_to_code_id r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T88.t => ret (T88.unconditionally_used r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T88.t => ret (T88.code_id_unconditionally_used
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T88.t => ret (T88.is_toplevel r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T89.Build_t
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T89.t => ret (T89.required_names r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T89.t => ret (T89.params_kind r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T89.t => ret (T89.graph r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T89.t => ret (T89.dominator_roots r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T90.Function_result))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T90.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T90.t =>
         ret (match r with
              | T90.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T90.New_let_binding
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T90.t =>
         ret (match r with
              | T90.New_let_binding x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T91.Is_int
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T91.t_ =>
         ret (match r with
              | T91.Is_int x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T91.Get_tag
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T91.t_ =>
         ret (match r with
              | T91.Get_tag x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T91.Block_load
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T91.t_ =>
         ret (match r with
              | T91.Block_load x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T91.Block_set
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T91.t_ =>
         ret (match r with
              | T91.Block_set x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T91.Make_block
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T91.t_ =>
         ret (match r with
              | T91.Make_block x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T92.Build_t
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T92.t => ret (T92.bound_var r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T92.t => ret (T92.prim r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T92.t => ret (T92.original_prim r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T92.t => ret (T92.named_rewrite_id r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T93.Build_t
           (F (F (F (F (F (F (F (F (F (F (F (F p))))))))))))
           (S (F (F (F (F (F (F (F (F (F (F (F p))))))))))))
           (S (F (F (F (F (F (F (F (F (F (F p)))))))))))
           (S (F (F (F (F (F (F (F (F (F p))))))))))
           (S (F (F (F (F (F (F (F (F p)))))))))
           (S (F (F (F (F (F (F (F p))))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T93.t => ret (T93.continuation r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T93.t => ret (T93.recursive r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T93.t => ret (T93.is_exn_handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T93.t => ret (T93.params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T93.t => ret (T93.parent_continuation r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T93.t => ret (T93.used_in_handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T93.t => ret (T93.bindings r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T93.t => ret (T93.direct_aliases r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T93.t => ret (T93.mutable_let_prims_rev r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T93.t => ret (T93.defined r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T93.t => ret (T93.code_ids r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T93.t => ret (T93.value_slots r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T93.t => ret (T93.apply_cont_args r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T94.Build_t
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T94.t => ret (T94.stack r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T94.t => ret (T94.map r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T94.t => ret (T94.extra r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T94.t => ret (T94.lifted_constants r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T94.t => ret (T94.dummy_toplevel_cont r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T95.Build_t
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T95.t => ret (T95.live_code_ids r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T95.t => ret (T95.ancestors_of_live_code_ids r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T96.Build_t
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T96.t => ret (T96.required_names r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T96.t => ret (T96.reachable_code_ids r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T97.No_wrapper))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T97.Wrapper_needed))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T97.Build_t
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T97.t_ =>
         ret (match r with
              | T97.Build_t x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T98.Build_t
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T98.t => ret (T98.aliases_kind r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T98.t => ret (T98.continuation_parameters r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T99.Build_t
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T99.t => ret (T99.did_unbox_a_mutable_block r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T99.t => ret (T99.additional_epa r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T99.t => ret (T99.let_rewrites r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T100.Build_t
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T100.t => ret (T100.data_flow_result r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T100.t => ret (T100.aliases_result r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T100.t => ret (T100.mutable_unboxing_result r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T101.Build_block_to_unbox
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T101.block_to_unbox => ret (T101.tag r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T101.block_to_unbox => ret (T101.mut r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T101.block_to_unbox => ret (T101.fields_kinds
      r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T101.Build_t
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T101.t => ret (T101.blocks_to_unbox_ r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T101.t => ret
      (T101.continuations_with_live_block_ r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T101.t => ret (T101.extra_params_and_args r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T101.t => ret (T101.rewrites r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T102.Build_env
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T102.env => ret (T102.bindings r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T102.env => ret (T102.rewrites r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T103.Coarse))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T103.Fine))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T103.Heuristic))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T103.Unroll
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T103.policy_ =>
         ret (match r with
              | T103.Unroll x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T103.Always))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T104.Code
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T104.descr_ =>
         ret (match r with
              | T104.Code x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T104.Set_of_closures
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T104.descr_ =>
         ret (match r with
              | T104.Set_of_closures x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T104.Block_like
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T104.descr_ =>
         ret (match r with
              | T104.Block_like x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T104.Build_t
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T104.t => ret (T104.descr r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T104.t => ret (T104.defining_expr r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T105.Build_t
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T105.t => ret (T105.definitions r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T105.t => ret (T105.bound_static_ r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T105.t => ret (T105.defining_exprs_ r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T105.t => ret (T105.symbol_projections r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T105.t => ret (T105.is_fully_static r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T106.Empty))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T106.Leaf
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T106.t_ =>
         ret (match r with
              | T106.Leaf x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T106.Leaf_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T106.t_ =>
         ret (match r with
              | T106.Leaf_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T106.Union
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T106.t_ =>
         ret (match r with
              | T106.Union x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T106.Build_sort_result
           p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T106.sort_result => ret (T106.innermost_first
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T107.Recursive))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T107.Non_recursive
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T107.continuation_arg_types =>
         ret (match r with
              | T107.Non_recursive x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T108.number_decider => ret (T108.param_name r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T108.number_decider => ret (T108.kind r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T108.unboxer => ret (T108.var_name r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T108.unboxer => ret (T108.var_kind r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T108.unboxer => ret (T108.poison_const r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T109.Poison))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T109.Available
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T109.unboxed_arg_ =>
         ret (match r with
              | T109.Available x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T109.Generated
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T109.unboxed_arg_ =>
         ret (match r with
              | T109.Generated x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T109.Added_by_wrapper_at_rewrite_use
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T109.unboxed_arg_ =>
         ret (match r with
              | T109.Added_by_wrapper_at_rewrite_use x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T109.Not_a_constant_constructor))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@T109.Maybe_constant_constructor
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : T109.variant_argument_ =>
         ret (match r with
              | T109.Maybe_constant_constructor x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T110.Not_beneficial))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T110.Max_depth_exceeded))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T110.Incomplete_parameter_type))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@T110.Not_enough_information_at_use))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T110.Not_of_kind_value))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T110.Unboxing_not_requested))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T110.All_fields_invalid))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T111.Build_t
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T111.t => ret (T111.param r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T111.t => ret (T111.param_debug_uid r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T111.t => ret (T111.args r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (T110.Build_decisions_
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T110.decisions_ => ret (T110.decisions r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T110.decisions_ => ret (T110.rewrite_ids_seen
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : T110.decisions_ => ret
      (T110.rewrites_ids_known_as_invalid r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T110.Filter))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@T110.Compute_all_extra_args))
  ).
