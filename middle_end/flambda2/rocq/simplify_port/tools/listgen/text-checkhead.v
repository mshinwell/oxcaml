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
