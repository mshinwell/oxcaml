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


(* THE CHECK OF THE ENTRIES OF SimplifyDeclCallsSpec.v (made with it by
   codes_list.py): "Check" of each entry kept in the list, "Fail Check"
   of each entry left out, whose input or answer has no code.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyReachedSpec.

Require SimplifyPort.decl.Alloc_mode.
Require SimplifyPort.decl.Apply_cont_expr.
Require SimplifyPort.decl.Apply_cont_rewrite.
Require SimplifyPort.decl.Apply_cont_rewrite_id.
Require SimplifyPort.decl.Apply_expr.
Require SimplifyPort.decl.Are_lifting_conts.
Require SimplifyPort.decl.Are_rebuilding_terms.
Require SimplifyPort.decl.Array.
Require SimplifyPort.decl.ArrayLabels.
Require SimplifyPort.decl.Asttypes.
Require SimplifyPort.decl.Bool.
Require SimplifyPort.decl.Bound_name.
Require SimplifyPort.decl.Bound_parameter.
Require SimplifyPort.decl.Bound_parameters.
Require SimplifyPort.decl.Bound_pattern.
Require SimplifyPort.decl.Bound_static.
Require SimplifyPort.decl.Bound_var.
Require SimplifyPort.decl.Branch_annotations.
Require SimplifyPort.decl.Build_unboxing_denv.
Require SimplifyPort.decl.Call_kind.
Require SimplifyPort.decl.Call_site_inlining_decision.
Require SimplifyPort.decl.Call_site_inlining_decision_type.
Require SimplifyPort.decl.Clflags.
Require SimplifyPort.decl.Closure_info.
Require SimplifyPort.decl.Code.
Require SimplifyPort.decl.Code0.
Require SimplifyPort.decl.Code_id.
Require SimplifyPort.decl.Code_id_or_symbol.
Require SimplifyPort.decl.Code_metadata.
Require SimplifyPort.decl.Code_or_metadata.
Require SimplifyPort.decl.Code_size.
Require SimplifyPort.decl.Coeffects.
Require SimplifyPort.decl.Coercion.
Require SimplifyPort.decl.Common_subexpression_elimination.
Require SimplifyPort.decl.Common_subexpression_elimination__local.
Require SimplifyPort.decl.Comparison_result.
Require SimplifyPort.decl.Compilation_unit.
Require SimplifyPort.decl.Container_types.
Require SimplifyPort.decl.Continuation.
Require SimplifyPort.decl.Continuation_callsite_map.
Require SimplifyPort.decl.Continuation_extra_params_and_args.
Require SimplifyPort.decl.Continuation_in_env.
Require SimplifyPort.decl.Continuation_shortcut.
Require SimplifyPort.decl.Continuation_use_kind.
Require SimplifyPort.decl.Continuation_uses.
Require SimplifyPort.decl.Continuation_uses_env.
Require SimplifyPort.decl.Continuation_uses_env_intf.
Require SimplifyPort.decl.Control_flow_graph.
Require SimplifyPort.decl.Control_flow_graph__local.
Require SimplifyPort.decl.Cost_metrics.
Require SimplifyPort.decl.Current_unit.
Require SimplifyPort.decl.Data_flow_graph.
Require SimplifyPort.decl.Debuginfo.
Require SimplifyPort.decl.Dominator_graph.
Require SimplifyPort.decl.Dominator_graph__local.
Require SimplifyPort.decl.Downwards_acc.
Require SimplifyPort.decl.Downwards_env.
Require SimplifyPort.decl.Dwarf_flags.
Require SimplifyPort.decl.Effects.
Require SimplifyPort.decl.Empty_array_kind.
Require SimplifyPort.decl.Exn_continuation.
Require SimplifyPort.decl.Exported_code.
Require SimplifyPort.decl.Expr_builder.
Require SimplifyPort.decl.First_complex_local_param.
Require SimplifyPort.decl.Flambda.
Require SimplifyPort.decl.Flambda2_types.
Require SimplifyPort.decl.Flambda_arity.
Require SimplifyPort.decl.Flambda_cmx.
Require SimplifyPort.decl.Flambda_colours.
Require SimplifyPort.decl.Flambda_debug_uid.
Require SimplifyPort.decl.Flambda_features.
Require SimplifyPort.decl.Flambda_kind.
Require SimplifyPort.decl.Flambda_primitive.
Require SimplifyPort.decl.Flambda_unit.
Require SimplifyPort.decl.Float.
Require SimplifyPort.decl.Flow.
Require SimplifyPort.decl.Flow_acc.
Require SimplifyPort.decl.Flow_analysis.
Require SimplifyPort.decl.Flow_types.
Require SimplifyPort.decl.Format.
Require SimplifyPort.decl.Format_doc.
Require SimplifyPort.decl.Function_decl_inlining_decision.
Require SimplifyPort.decl.Function_decl_inlining_decision_type.
Require SimplifyPort.decl.Function_declarations.
Require SimplifyPort.decl.Function_slot.
Require SimplifyPort.decl.Hashtbl.
Require SimplifyPort.decl.Inline_attribute.
Require SimplifyPort.decl.Inlined_attribute.
Require SimplifyPort.decl.Inlined_debuginfo.
Require SimplifyPort.decl.Inlining_arguments.
Require SimplifyPort.decl.Inlining_helpers.
Require SimplifyPort.decl.Inlining_history.
Require SimplifyPort.decl.Inlining_report.
Require SimplifyPort.decl.Inlining_state.
Require SimplifyPort.decl.Inlining_transforms.
Require SimplifyPort.decl.Int.
Require SimplifyPort.decl.Int32.
Require SimplifyPort.decl.Int64.
Require SimplifyPort.decl.Int_ids.
Require SimplifyPort.decl.Is_unboxing_beneficial.
Require SimplifyPort.decl.Join_points.
Require SimplifyPort.decl.Lambda.
Require SimplifyPort.decl.Lazy.
Require SimplifyPort.decl.Lifted_constant.
Require SimplifyPort.decl.Lifted_constant_state.
Require SimplifyPort.decl.Lifted_constant_state__local.
Require SimplifyPort.decl.Lifted_cont_params.
Require SimplifyPort.decl.Likelihood.
Require SimplifyPort.decl.Linkage_name.
Require SimplifyPort.decl.List.
Require SimplifyPort.decl.ListLabels.
Require SimplifyPort.decl.Location.
Require SimplifyPort.decl.Loopify_attribute.
Require SimplifyPort.decl.Loopify_state.
Require SimplifyPort.decl.Misc.
Require SimplifyPort.decl.Mutability.
Require SimplifyPort.decl.Mutable_unboxing.
Require SimplifyPort.decl.Name.
Require SimplifyPort.decl.Name_mode.
Require SimplifyPort.decl.Name_occurrences.
Require SimplifyPort.decl.Named_rewrite.
Require SimplifyPort.decl.Named_rewrite_id.
Require SimplifyPort.decl.Non_constructed_code.
Require SimplifyPort.decl.Non_recursive_handler.
Require SimplifyPort.decl.Num_occurrences.
Require SimplifyPort.decl.Number_adjuncts.
Require SimplifyPort.decl.Number_adjuncts__local.
Require SimplifyPort.decl.Numeric_types.
Require SimplifyPort.decl.One_continuation_use.
Require SimplifyPort.decl.One_recursive_handler.
Require SimplifyPort.decl.Optimistic_unboxing_decision.
Require SimplifyPort.decl.Option.
Require SimplifyPort.decl.Or_bottom.
Require SimplifyPort.decl.Or_infinity.
Require SimplifyPort.decl.Or_invalid.
Require SimplifyPort.decl.Or_null.
Require SimplifyPort.decl.Or_unknown.
Require SimplifyPort.decl.Or_unknown_or_bottom.
Require SimplifyPort.decl.Or_variable.
Require SimplifyPort.decl.Original_handlers.
Require SimplifyPort.decl.Oxcaml_args.
Require SimplifyPort.decl.Oxcaml_flags.
Require SimplifyPort.decl.Poll_attribute.
Require SimplifyPort.decl.Printexc.
Require SimplifyPort.decl.Printf.
Require SimplifyPort.decl.Probe.
Require SimplifyPort.decl.Profile.
Require SimplifyPort.decl.Queue.
Require SimplifyPort.decl.Rebuilt_expr.
Require SimplifyPort.decl.Rebuilt_expr__local.
Require SimplifyPort.decl.Rebuilt_static_const.
Require SimplifyPort.decl.Rec_info_expr.
Require SimplifyPort.decl.Recursive.
Require SimplifyPort.decl.Reg_width_const.
Require SimplifyPort.decl.Regalloc_attribute.
Require SimplifyPort.decl.Regalloc_param_attribute.
Require SimplifyPort.decl.Reification.
Require SimplifyPort.decl.Removed_operations.
Require SimplifyPort.decl.Renaming.
Require SimplifyPort.decl.Replay_history.
Require SimplifyPort.decl.Result_types.
Require SimplifyPort.decl.Scalar.
Require SimplifyPort.decl.Scope.
Require SimplifyPort.decl.Seq.
Require SimplifyPort.decl.Set_of_closures.
Require SimplifyPort.decl.Simple.
Require SimplifyPort.decl.Simplified_expr.
Require SimplifyPort.decl.Simplified_named.
Require SimplifyPort.decl.Simplify.
Require SimplifyPort.decl.Simplify_apply_cont_expr.
Require SimplifyPort.decl.Simplify_apply_expr.
Require SimplifyPort.decl.Simplify_binary_primitive.
Require SimplifyPort.decl.Simplify_coercion.
Require SimplifyPort.decl.Simplify_common.
Require SimplifyPort.decl.Simplify_expr.
Require SimplifyPort.decl.Simplify_extcall.
Require SimplifyPort.decl.Simplify_import.
Require SimplifyPort.decl.Simplify_let_cont_expr.
Require SimplifyPort.decl.Simplify_let_cont_expr__local.
Require SimplifyPort.decl.Simplify_let_expr.
Require SimplifyPort.decl.Simplify_named.
Require SimplifyPort.decl.Simplify_named_result.
Require SimplifyPort.decl.Simplify_nullary_primitive.
Require SimplifyPort.decl.Simplify_primitive.
Require SimplifyPort.decl.Simplify_primitive_result.
Require SimplifyPort.decl.Simplify_quaternary_primitive.
Require SimplifyPort.decl.Simplify_rec_info_expr.
Require SimplifyPort.decl.Simplify_set_of_closures.
Require SimplifyPort.decl.Simplify_set_of_closures_context.
Require SimplifyPort.decl.Simplify_simple.
Require SimplifyPort.decl.Simplify_static_const.
Require SimplifyPort.decl.Simplify_switch_expr.
Require SimplifyPort.decl.Simplify_ternary_primitive.
Require SimplifyPort.decl.Simplify_unary_primitive.
Require SimplifyPort.decl.Simplify_variadic_primitive.
Require SimplifyPort.decl.Slot_offsets.
Require SimplifyPort.decl.Specialization_cost.
Require SimplifyPort.decl.Static_const.
Require SimplifyPort.decl.Stdlib_.
Require SimplifyPort.decl.String.
Require SimplifyPort.decl.String_info.
Require SimplifyPort.decl.Switch_arm.
Require SimplifyPort.decl.Switch_expr.
Require SimplifyPort.decl.Symbol.
Require SimplifyPort.decl.Symbol_projection.
Require SimplifyPort.decl.Tag.
Require SimplifyPort.decl.Target_ocaml_int.
Require SimplifyPort.decl.Target_system.
Require SimplifyPort.decl.Targetint_32_64.
Require SimplifyPort.decl.Trap_action.
Require SimplifyPort.decl.Unbox_continuation_params.
Require SimplifyPort.decl.Unboxers.
Require SimplifyPort.decl.Unboxing_epa.
Require SimplifyPort.decl.Unboxing_types.
Require SimplifyPort.decl.Unit.
Require SimplifyPort.decl.Upwards_acc.
Require SimplifyPort.decl.Upwards_env.
Require SimplifyPort.decl.Value_slot.
Require SimplifyPort.decl.Variable_.
Require SimplifyPort.decl.Vector_types.
Require SimplifyPort.decl.Warnings.
Require SimplifyPort.decl.Zero_alloc_attribute.
Require SimplifyPort.Port_monad.

(* The parts of a tuple, short. *)
Definition F {A B : Type} (p : A * B) : A := fst p.
Definition S {A B : Type} (p : A * B) : B := snd p.

(* Short names of the declared modules. *)
Module D0 := SimplifyPort.decl.Alloc_mode.
Module D1 := SimplifyPort.decl.Apply_cont_expr.
Module D2 := SimplifyPort.decl.Apply_cont_rewrite.
Module D3 := SimplifyPort.decl.Apply_cont_rewrite_id.
Module D4 := SimplifyPort.decl.Apply_expr.
Module D5 := SimplifyPort.decl.Are_lifting_conts.
Module D6 := SimplifyPort.decl.Are_rebuilding_terms.
Module D7 := SimplifyPort.decl.Array.
Module D8 := SimplifyPort.decl.ArrayLabels.
Module D9 := SimplifyPort.decl.Asttypes.
Module D10 := SimplifyPort.decl.Bool.
Module D11 := SimplifyPort.decl.Bound_name.
Module D12 := SimplifyPort.decl.Bound_parameter.
Module D13 := SimplifyPort.decl.Bound_parameters.
Module D14 := SimplifyPort.decl.Bound_pattern.
Module D15 := SimplifyPort.decl.Bound_static.
Module D16 := SimplifyPort.decl.Bound_var.
Module D17 := SimplifyPort.decl.Branch_annotations.
Module D18 := SimplifyPort.decl.Build_unboxing_denv.
Module D19 := SimplifyPort.decl.Call_kind.
Module D20 := SimplifyPort.decl.Call_site_inlining_decision.
Module D21 := SimplifyPort.decl.Call_site_inlining_decision_type.
Module D22 := SimplifyPort.decl.Clflags.
Module D23 := SimplifyPort.decl.Closure_info.
Module D24 := SimplifyPort.decl.Code.
Module D25 := SimplifyPort.decl.Code0.
Module D26 := SimplifyPort.decl.Code_id.
Module D27 := SimplifyPort.decl.Code_id_or_symbol.
Module D28 := SimplifyPort.decl.Code_metadata.
Module D29 := SimplifyPort.decl.Code_or_metadata.
Module D30 := SimplifyPort.decl.Code_size.
Module D31 := SimplifyPort.decl.Coeffects.
Module D32 := SimplifyPort.decl.Coercion.
Module D33 := SimplifyPort.decl.Common_subexpression_elimination.
Module D34 := SimplifyPort.decl.Common_subexpression_elimination__local.
Module D35 := SimplifyPort.decl.Comparison_result.
Module D36 := SimplifyPort.decl.Compilation_unit.
Module D37 := SimplifyPort.decl.Container_types.
Module D38 := SimplifyPort.decl.Continuation.
Module D39 := SimplifyPort.decl.Continuation_callsite_map.
Module D40 := SimplifyPort.decl.Continuation_extra_params_and_args.
Module D41 := SimplifyPort.decl.Continuation_in_env.
Module D42 := SimplifyPort.decl.Continuation_shortcut.
Module D43 := SimplifyPort.decl.Continuation_use_kind.
Module D44 := SimplifyPort.decl.Continuation_uses.
Module D45 := SimplifyPort.decl.Continuation_uses_env.
Module D46 := SimplifyPort.decl.Continuation_uses_env_intf.
Module D47 := SimplifyPort.decl.Control_flow_graph.
Module D48 := SimplifyPort.decl.Control_flow_graph__local.
Module D49 := SimplifyPort.decl.Cost_metrics.
Module D50 := SimplifyPort.decl.Current_unit.
Module D51 := SimplifyPort.decl.Data_flow_graph.
Module D52 := SimplifyPort.decl.Debuginfo.
Module D53 := SimplifyPort.decl.Dominator_graph.
Module D54 := SimplifyPort.decl.Dominator_graph__local.
Module D55 := SimplifyPort.decl.Downwards_acc.
Module D56 := SimplifyPort.decl.Downwards_env.
Module D57 := SimplifyPort.decl.Dwarf_flags.
Module D58 := SimplifyPort.decl.Effects.
Module D59 := SimplifyPort.decl.Empty_array_kind.
Module D60 := SimplifyPort.decl.Exn_continuation.
Module D61 := SimplifyPort.decl.Exported_code.
Module D62 := SimplifyPort.decl.Expr_builder.
Module D63 := SimplifyPort.decl.First_complex_local_param.
Module D64 := SimplifyPort.decl.Flambda.
Module D65 := SimplifyPort.decl.Flambda2_types.
Module D66 := SimplifyPort.decl.Flambda_arity.
Module D67 := SimplifyPort.decl.Flambda_cmx.
Module D68 := SimplifyPort.decl.Flambda_colours.
Module D69 := SimplifyPort.decl.Flambda_debug_uid.
Module D70 := SimplifyPort.decl.Flambda_features.
Module D71 := SimplifyPort.decl.Flambda_kind.
Module D72 := SimplifyPort.decl.Flambda_primitive.
Module D73 := SimplifyPort.decl.Flambda_unit.
Module D74 := SimplifyPort.decl.Float.
Module D75 := SimplifyPort.decl.Flow.
Module D76 := SimplifyPort.decl.Flow_acc.
Module D77 := SimplifyPort.decl.Flow_analysis.
Module D78 := SimplifyPort.decl.Flow_types.
Module D79 := SimplifyPort.decl.Format.
Module D80 := SimplifyPort.decl.Format_doc.
Module D81 := SimplifyPort.decl.Function_decl_inlining_decision.
Module D82 := SimplifyPort.decl.Function_decl_inlining_decision_type.
Module D83 := SimplifyPort.decl.Function_declarations.
Module D84 := SimplifyPort.decl.Function_slot.
Module D85 := SimplifyPort.decl.Hashtbl.
Module D86 := SimplifyPort.decl.Inline_attribute.
Module D87 := SimplifyPort.decl.Inlined_attribute.
Module D88 := SimplifyPort.decl.Inlined_debuginfo.
Module D89 := SimplifyPort.decl.Inlining_arguments.
Module D90 := SimplifyPort.decl.Inlining_helpers.
Module D91 := SimplifyPort.decl.Inlining_history.
Module D92 := SimplifyPort.decl.Inlining_report.
Module D93 := SimplifyPort.decl.Inlining_state.
Module D94 := SimplifyPort.decl.Inlining_transforms.
Module D95 := SimplifyPort.decl.Int.
Module D96 := SimplifyPort.decl.Int32.
Module D97 := SimplifyPort.decl.Int64.
Module D98 := SimplifyPort.decl.Int_ids.
Module D99 := SimplifyPort.decl.Is_unboxing_beneficial.
Module D100 := SimplifyPort.decl.Join_points.
Module D101 := SimplifyPort.decl.Lambda.
Module D102 := SimplifyPort.decl.Lazy.
Module D103 := SimplifyPort.decl.Lifted_constant.
Module D104 := SimplifyPort.decl.Lifted_constant_state.
Module D105 := SimplifyPort.decl.Lifted_constant_state__local.
Module D106 := SimplifyPort.decl.Lifted_cont_params.
Module D107 := SimplifyPort.decl.Likelihood.
Module D108 := SimplifyPort.decl.Linkage_name.
Module D109 := SimplifyPort.decl.List.
Module D110 := SimplifyPort.decl.ListLabels.
Module D111 := SimplifyPort.decl.Location.
Module D112 := SimplifyPort.decl.Loopify_attribute.
Module D113 := SimplifyPort.decl.Loopify_state.
Module D114 := SimplifyPort.decl.Misc.
Module D115 := SimplifyPort.decl.Mutability.
Module D116 := SimplifyPort.decl.Mutable_unboxing.
Module D117 := SimplifyPort.decl.Name.
Module D118 := SimplifyPort.decl.Name_mode.
Module D119 := SimplifyPort.decl.Name_occurrences.
Module D120 := SimplifyPort.decl.Named_rewrite.
Module D121 := SimplifyPort.decl.Named_rewrite_id.
Module D122 := SimplifyPort.decl.Non_constructed_code.
Module D123 := SimplifyPort.decl.Non_recursive_handler.
Module D124 := SimplifyPort.decl.Num_occurrences.
Module D125 := SimplifyPort.decl.Number_adjuncts.
Module D126 := SimplifyPort.decl.Number_adjuncts__local.
Module D127 := SimplifyPort.decl.Numeric_types.
Module D128 := SimplifyPort.decl.One_continuation_use.
Module D129 := SimplifyPort.decl.One_recursive_handler.
Module D130 := SimplifyPort.decl.Optimistic_unboxing_decision.
Module D131 := SimplifyPort.decl.Option.
Module D132 := SimplifyPort.decl.Or_bottom.
Module D133 := SimplifyPort.decl.Or_infinity.
Module D134 := SimplifyPort.decl.Or_invalid.
Module D135 := SimplifyPort.decl.Or_null.
Module D136 := SimplifyPort.decl.Or_unknown.
Module D137 := SimplifyPort.decl.Or_unknown_or_bottom.
Module D138 := SimplifyPort.decl.Or_variable.
Module D139 := SimplifyPort.decl.Original_handlers.
Module D140 := SimplifyPort.decl.Oxcaml_args.
Module D141 := SimplifyPort.decl.Oxcaml_flags.
Module D142 := SimplifyPort.decl.Poll_attribute.
Module D143 := SimplifyPort.decl.Printexc.
Module D144 := SimplifyPort.decl.Printf.
Module D145 := SimplifyPort.decl.Probe.
Module D146 := SimplifyPort.decl.Profile.
Module D147 := SimplifyPort.decl.Queue.
Module D148 := SimplifyPort.decl.Rebuilt_expr.
Module D149 := SimplifyPort.decl.Rebuilt_expr__local.
Module D150 := SimplifyPort.decl.Rebuilt_static_const.
Module D151 := SimplifyPort.decl.Rec_info_expr.
Module D152 := SimplifyPort.decl.Recursive.
Module D153 := SimplifyPort.decl.Reg_width_const.
Module D154 := SimplifyPort.decl.Regalloc_attribute.
Module D155 := SimplifyPort.decl.Regalloc_param_attribute.
Module D156 := SimplifyPort.decl.Reification.
Module D157 := SimplifyPort.decl.Removed_operations.
Module D158 := SimplifyPort.decl.Renaming.
Module D159 := SimplifyPort.decl.Replay_history.
Module D160 := SimplifyPort.decl.Result_types.
Module D161 := SimplifyPort.decl.Scalar.
Module D162 := SimplifyPort.decl.Scope.
Module D163 := SimplifyPort.decl.Seq.
Module D164 := SimplifyPort.decl.Set_of_closures.
Module D165 := SimplifyPort.decl.Simple.
Module D166 := SimplifyPort.decl.Simplified_expr.
Module D167 := SimplifyPort.decl.Simplified_named.
Module D168 := SimplifyPort.decl.Simplify.
Module D169 := SimplifyPort.decl.Simplify_apply_cont_expr.
Module D170 := SimplifyPort.decl.Simplify_apply_expr.
Module D171 := SimplifyPort.decl.Simplify_binary_primitive.
Module D172 := SimplifyPort.decl.Simplify_coercion.
Module D173 := SimplifyPort.decl.Simplify_common.
Module D174 := SimplifyPort.decl.Simplify_expr.
Module D175 := SimplifyPort.decl.Simplify_extcall.
Module D176 := SimplifyPort.decl.Simplify_import.
Module D177 := SimplifyPort.decl.Simplify_let_cont_expr.
Module D178 := SimplifyPort.decl.Simplify_let_cont_expr__local.
Module D179 := SimplifyPort.decl.Simplify_let_expr.
Module D180 := SimplifyPort.decl.Simplify_named.
Module D181 := SimplifyPort.decl.Simplify_named_result.
Module D182 := SimplifyPort.decl.Simplify_nullary_primitive.
Module D183 := SimplifyPort.decl.Simplify_primitive.
Module D184 := SimplifyPort.decl.Simplify_primitive_result.
Module D185 := SimplifyPort.decl.Simplify_quaternary_primitive.
Module D186 := SimplifyPort.decl.Simplify_rec_info_expr.
Module D187 := SimplifyPort.decl.Simplify_set_of_closures.
Module D188 := SimplifyPort.decl.Simplify_set_of_closures_context.
Module D189 := SimplifyPort.decl.Simplify_simple.
Module D190 := SimplifyPort.decl.Simplify_static_const.
Module D191 := SimplifyPort.decl.Simplify_switch_expr.
Module D192 := SimplifyPort.decl.Simplify_ternary_primitive.
Module D193 := SimplifyPort.decl.Simplify_unary_primitive.
Module D194 := SimplifyPort.decl.Simplify_variadic_primitive.
Module D195 := SimplifyPort.decl.Slot_offsets.
Module D196 := SimplifyPort.decl.Specialization_cost.
Module D197 := SimplifyPort.decl.Static_const.
Module D198 := SimplifyPort.decl.Stdlib_.
Module D199 := SimplifyPort.decl.String.
Module D200 := SimplifyPort.decl.String_info.
Module D201 := SimplifyPort.decl.Switch_arm.
Module D202 := SimplifyPort.decl.Switch_expr.
Module D203 := SimplifyPort.decl.Symbol.
Module D204 := SimplifyPort.decl.Symbol_projection.
Module D205 := SimplifyPort.decl.Tag.
Module D206 := SimplifyPort.decl.Target_ocaml_int.
Module D207 := SimplifyPort.decl.Target_system.
Module D208 := SimplifyPort.decl.Targetint_32_64.
Module D209 := SimplifyPort.decl.Trap_action.
Module D210 := SimplifyPort.decl.Unbox_continuation_params.
Module D211 := SimplifyPort.decl.Unboxers.
Module D212 := SimplifyPort.decl.Unboxing_epa.
Module D213 := SimplifyPort.decl.Unboxing_types.
Module D214 := SimplifyPort.decl.Unit.
Module D215 := SimplifyPort.decl.Upwards_acc.
Module D216 := SimplifyPort.decl.Upwards_env.
Module D217 := SimplifyPort.decl.Value_slot.
Module D218 := SimplifyPort.decl.Variable_.
Module D219 := SimplifyPort.decl.Vector_types.
Module D220 := SimplifyPort.decl.Warnings.
Module D221 := SimplifyPort.decl.Zero_alloc_attribute.
Module D222 := SimplifyPort.Port_monad.
Module L0 := D105.SCC_lifted_constants.
Module L1 := D149.Matching_for_unique_handler.Match_permutable_parameters.HV.

(* The values of SimplifyPort.decl.Alloc_mode: constants, constructors made
    and taken
   apart, records made and projected. *)

