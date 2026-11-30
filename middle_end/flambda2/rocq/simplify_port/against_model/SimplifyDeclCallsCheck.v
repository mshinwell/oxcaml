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

Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D0.For_types.Heap))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D0.For_types.Local))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D0.For_types.Heap_or_local))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D0.For_types.heap))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D0.For_applications.Not_alloc_stack
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D0.For_applications.t =>
         ret (match r with
              | D0.For_applications.Not_alloc_stack x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D0.For_applications.Maybe_alloc_stack
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D0.For_applications.t =>
         ret (match r with
              | D0.For_applications.Maybe_alloc_stack x1 x2 x3 => Some (x1,
                  x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D0.For_allocations.Heap
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D0.For_allocations.t =>
         ret (match r with
              | D0.For_allocations.Heap x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D0.For_allocations.Local
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D0.For_allocations.t =>
         ret (match r with
              | D0.For_allocations.Local x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D0.For_types.unknown p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D0.For_applications.not_alloc_stack p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D0.For_applications.maybe_alloc_stack
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D0.For_applications.as_type p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D0.For_applications.alloc_region p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D0.For_applications.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D0.For_applications.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D0.For_allocations.heap p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D0.For_allocations.local (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D0.For_allocations.as_type p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D1.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D1.create
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D1.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D1.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D2.Unused))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D2.Used))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D2.Used_as_invariant))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D2.Apply_cont))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D2.Apply_expr
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D2.rewrite_apply_cont_ctx =>
         ret (match r with
              | D2.Apply_expr x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D2.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D2.does_nothing p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D2.get_used_params p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D2.get_unused_params p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D2.original_params_arity p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D2.make_rewrite
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D2.rewrite_exn_continuation
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D3.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D3.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D3.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D3.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D3.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D3.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D3.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D3.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D3.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D3.Map.mem (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D3.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D3.Map.singleton (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D3.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D3.Map.find_or_null (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D3.Map.data (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D3.create p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D4.Result_continuation.Return
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D4.Result_continuation.t =>
         ret (match r with
              | D4.Result_continuation.Return x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D4.Result_continuation.Never_returns))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D4.Position.Normal))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D4.Position.Nontail))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D4.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D4.return_arity p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D4.return_mode p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D4.with_call_kind (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D4.with_inlined_attribute (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D5.At_toplevel))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D5.In_speculative_inlining))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D5.In_continuation_specialization))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D5.In_recursive_continuation))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D5.In_inlinable_continuation))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D5.Not_lifting
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D5.t =>
         ret (match r with
              | D5.Not_lifting x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D5.Analyzing
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D5.t =>
         ret (match r with
              | D5.Analyzing x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D5.Lifting_out_of
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D5.t =>
         ret (match r with
              | D5.Lifting_out_of x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D5.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D5.no_lifting p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D5.think_about_lifting_out_of
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D5.lift_continuations_out_of p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D6.are_rebuilding))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D6.are_not_rebuilding))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D6.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D6.do_rebuild_terms p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D6.do_not_rebuild_terms p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D7.length (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D7.get (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D7.to_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D7.of_list (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D10.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D10.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D11.create (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D11.create_var p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D11.create_symbol p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D11.name p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D11.name_mode p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D11.is_symbol p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D11.print (F p) (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D12.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D12.create (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D12.var p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D12.var_and_uid p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D12.name p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D12.simple p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D12.kind p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D12.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D12.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D12.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D12.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D12.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D12.Map.find_opt (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D12.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D13.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.create p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.cons (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.append (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.to_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.same_number (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.arity p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.check_no_duplicates p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.simples p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.to_set p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.vars p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.var_set p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.rename p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D13.renaming (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D14.Singleton
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D14.t =>
         ret (match r with
              | D14.Singleton x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D14.Set_of_closures
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D14.t =>
         ret (match r with
              | D14.Set_of_closures x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D14.Static
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D14.t =>
         ret (match r with
              | D14.Static x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D14.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D14.set_of_closures p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D14.static p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D14.must_be_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D14.must_be_singleton_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D14.must_be_set_of_closures p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D14.must_be_static p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D14.name_mode p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D14.with_name_mode (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D14.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D15.Pattern.Code
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D15.Pattern.t =>
         ret (match r with
              | D15.Pattern.Code x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D15.Pattern.Set_of_closures
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D15.Pattern.t =>
         ret (match r with
              | D15.Pattern.Set_of_closures x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D15.Pattern.Block_like
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D15.Pattern.t =>
         ret (match r with
              | D15.Pattern.Block_like x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D15.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D15.Pattern.code p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D15.Pattern.set_of_closures p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D15.Pattern.block_like p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D15.create p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D15.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D15.to_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D15.binds_code p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D15.binds_symbols p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D15.symbols_being_defined p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D15.code_being_defined p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D15.everything_being_defined p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D15.everything_being_defined_as_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D15.concat (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D15.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D16.create (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D16.var p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D16.debug_uid p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D16.name_mode p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D16.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D17.with_likelihood (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D18.denv_of_decision (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D19.Function_call.Direct
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D19.Function_call.t =>
         ret (match r with
              | D19.Function_call.Direct x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D19.Function_call.Indirect_unknown_arity))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D19.Function_call.Indirect_known_arity
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D19.Function_call.t =>
         ret (match r with
              | D19.Function_call.Indirect_known_arity x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D19.Effect.Perform
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D19.Effect.t =>
         ret (match r with
              | D19.Effect.Perform x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D19.Effect.Reperform
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D19.Effect.t =>
         ret (match r with
              | D19.Effect.Reperform x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D19.Effect.With_stack
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D19.Effect.t =>
         ret (match r with
              | D19.Effect.With_stack x1 x2 x3 x4 x5 => Some (x1, x2, x3, x4,
                  x5)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D19.Effect.With_stack_preemptible
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D19.Effect.t =>
         ret (match r with
              | D19.Effect.With_stack_preemptible x1 x2 x3 x4 x5 x6 => Some
                  (x1, x2, x3, x4, x5, x6)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D19.Effect.Continue
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D19.Effect.t =>
         ret (match r with
              | D19.Effect.Continue x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D19.Effect.Discontinue
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D19.Effect.t =>
         ret (match r with
              | D19.Effect.Discontinue x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D19.Effect.Discontinue_with_backtrace
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D19.Effect.t =>
         ret (match r with
              | D19.Effect.Discontinue_with_backtrace x1 x2 x3 => Some (x1,
                  x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D19.Function
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D19.t =>
         ret (match r with
              | D19.Function x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D19.Method
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D19.t =>
         ret (match r with
              | D19.Method x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D19.C_call
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D19.t =>
         ret (match r with
              | D19.C_call x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D19.Effect
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D19.t =>
         ret (match r with
              | D19.Effect x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D19.indirect_function_call_unknown_arity))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D19.Function_call.indirect_known_arity p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D19.Effect.perform p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D19.Effect.reperform (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D19.Effect.with_stack
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D19.Effect.with_stack_preemptible
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D19.Effect.continue (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D19.Effect.discontinue (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D19.Effect.discontinue_with_backtrace
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D19.direct_function_call p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D19.indirect_function_call_known_arity p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D19.effect_ p)
  ).
Fail Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D20.make_decision
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D20.get_rec_info (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D21.Missing_code))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D21.Definition_says_not_to_inline))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D21.In_a_stub))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D21.Doing_speculative_inlining))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D21.Argument_types_not_useful))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D21.Unrolling_depth_exceeded))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D21.Max_inlining_depth_exceeded))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D21.Recursion_depth_exceeded))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D21.Never_inlined_attribute))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D21.Forward_inlined_attribute_but_nothing_to_forward))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D21.Speculatively_not_inline
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D21.t =>
         ret (match r with
              | D21.Speculatively_not_inline x1 x2 x3 x4 => Some (x1, x2, x3,
                  x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D21.Attribute_always))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D21.Replay_history_says_must_inline
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D21.t =>
         ret (match r with
              | D21.Replay_history_says_must_inline x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D21.Begin_unrolling
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D21.t =>
         ret (match r with
              | D21.Begin_unrolling x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D21.Continue_unrolling))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D21.Definition_says_inline
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D21.t =>
         ret (match r with
              | D21.Definition_says_inline x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D21.Speculatively_inline
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D21.t =>
         ret (match r with
              | D21.Speculatively_inline x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D21.Jsir_inlining_disabled))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D21.Do_not_inline
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D21.can_inline_ =>
         ret (match r with
              | D21.Do_not_inline x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D21.Inline
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D21.can_inline_ =>
         ret (match r with
              | D21.Inline x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D21.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D21.can_inline p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D22.target_is_jsir p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D23.Not_in_a_closure))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D23.In_a_set_of_closures_but_not_yet_in_a_specific_closure))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D23.Closure
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D23.t =>
         ret (match r with
              | D23.Closure x1 x2 x3 x4 x5 => Some (x1, x2, x3, x4, x5)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D23.not_in_a_closure))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D23.in_a_set_of_closures))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D23.In_a_closure))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D23.Not_in_a_closure_))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D23.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D23.in_a_closure
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D23.in_or_out_of_closure p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.code_metadata p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.params_and_body p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.code_id p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.newer_version_of p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.params_arity p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.param_modes p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.first_complex_local_param p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.result_arity p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.result_mode p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.stub p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.inline p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.zero_alloc_attribute p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.poll_attribute p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.regalloc_attribute p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.regalloc_param_attribute p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.cold p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.is_a_functor p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.is_opaque p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.inlining_arguments p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.dbg p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.is_tupled p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.absolute_history p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.relative_history p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.loopify p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D24.create_with_metadata
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.with_code_id (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.with_newer_version_of (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D24.free_names p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D25.code_metadata (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D25.free_names (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D26.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D26.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D26.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.Map.Set_.get_singleton p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.mem (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.singleton (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.remove (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.union_left_biased (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.union_right_biased (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.min_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.min_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.max_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.max_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.choose_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.split (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.find_opt (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.find_or_null (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D26.Map.subset_domain (dEl A) (dEl B) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D26.Map.diff_domains (dEl A) (dEl B) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D26.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D26.Map.get_singleton (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.create (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.get_compilation_unit p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.in_compilation_unit (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.is_imported p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.name p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D26.rename p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D27.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D27.Map.empty (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D27.Lmap.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D27.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D27.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D27.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D27.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D27.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D27.Lmap.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D27.Lmap.bindings (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D27.set_of_code_id_set p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D27.set_of_symbol_set p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.code_id p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.params_arity p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.param_modes p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.first_complex_local_param p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.result_arity p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.result_types p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.result_mode p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.stub p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.zero_alloc_attribute p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.cold p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.is_a_functor p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.recursive p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.cost_metrics p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.dbg p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.is_tupled p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.inlining_decision p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.absolute_history p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.relative_history p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.function_slot_size p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D28.with_cost_metrics (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D29.View.Code_present
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D29.View.t =>
         ret (match r with
              | D29.View.Code_present x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D29.View.Metadata_only
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D29.View.t =>
         ret (match r with
              | D29.View.Metadata_only x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D29.view p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D29.get_code p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D29.create p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D29.code_metadata p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D29.code_present p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D30.zero))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D30.invalid))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D30.of_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D30.op_plus (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D30.op_minus (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D30.op_lt_eq (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D30.box_number (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D30.block p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D30.array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D30.prim (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D30.simple p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D30.apply p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D30.apply_cont p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D30.switch p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D32.id))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D32.change_depth (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D32.is_id p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D32.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D32.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D32.compose_exn (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D33.empty))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D33.Join_result.Build_t
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D33.Join_result.t => ret
      (D33.Join_result.cse_at_join_point r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D33.Join_result.t => ret
      (D33.Join_result.extra_params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D33.Join_result.t => ret
      (D33.Join_result.env_extension r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D33.Join_result.t => ret
      (D33.Join_result.extra_allowed_names r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D33.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D33.add
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D33.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D34.Rhs_kind.Needs_extra_binding
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D34.Rhs_kind.t =>
         ret (match r with
              | D34.Rhs_kind.Needs_extra_binding x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D34.Rhs_kind.Rhs_in_scope
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D34.Rhs_kind.t =>
         ret (match r with
              | D34.Rhs_kind.Rhs_in_scope x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D34.Rhs_kind.bound_to p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D34.Rhs_kind.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D34.Rhs_kind.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D35.create (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D35.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D35.convert_result_compared_to_tagged_zero
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D38.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D38.Map.empty (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D38.Lmap.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D38.Sort.Normal_or_exn))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D38.Sort.Return))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D38.Sort.Define_root_symbol))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D38.Sort.Toplevel_return))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D38.Map.mem (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D38.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D38.Map.singleton (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D38.Map.remove (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D38.Map.min_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D38.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D38.Map.find_opt (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D38.Map.find_or_null (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D38.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D38.Map.get_singleton (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D38.Lmap.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D38.Lmap.singleton (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D38.Lmap.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D38.Lmap.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.create (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.rename p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.is_renamed_version_of (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.name p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D38.sort p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D39.find (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D39.add (dEl A)
            (F (F (F p)))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D40.Extra_arg.Already_in_scope
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D40.Extra_arg.t =>
         ret (match r with
              | D40.Extra_arg.Already_in_scope x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D40.Extra_arg.New_let_binding
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D40.Extra_arg.t =>
         ret (match r with
              | D40.Extra_arg.New_let_binding x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D40.Empty))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D40.Non_empty
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D40.t =>
         ret (match r with
              | D40.Non_empty x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D40.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D40.Extra_arg.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D40.Extra_arg.List.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D40.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D40.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D40.add
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D40.init_with_params_only p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D40.add_args_for_all_params
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D40.concat (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D40.replace_extra_args (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D40.extra_params p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D40.extra_args p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D41.Linearly_used_and_inlinable
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D41.t =>
         ret (match r with
              | D41.Linearly_used_and_inlinable x1 x2 x3 x4 => Some (x1, x2,
                  x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D41.Non_inlinable_zero_arity
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D41.t =>
         ret (match r with
              | D41.Non_inlinable_zero_arity x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D41.Non_inlinable_non_zero_arity
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D41.t =>
         ret (match r with
              | D41.Non_inlinable_non_zero_arity x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D41.Toplevel_or_function_return_or_exn_continuation
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D41.t =>
         ret (match r with
              | D41.Toplevel_or_function_return_or_exn_continuation x1 =>
                  Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D41.Invalid
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D41.t =>
         ret (match r with
              | D41.Invalid x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D41.print (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D41.arity p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D42.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D42.create (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D42.apply (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D42.continuation p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D42.to_alias p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D43.Inlinable))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D43.Non_inlinable
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D43.t =>
         ret (match r with
              | D43.Non_inlinable x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D44.Build_arg_at_use
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D44.arg_at_use => ret (D44.arg_type r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D44.arg_at_use => ret (D44.typing_env r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D44.create (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D44.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D44.add_use (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D44.get_uses p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D44.print_arg_type_at_use (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D44.get_arg_types_by_use_id p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D44.get_arg_types_by_use_id_for_invariant_params
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D44.get_use_ids p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D44.number_of_uses p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D44.arity p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D44.get_typing_env_no_more_than_one_use p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D44.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D44.mark_non_inlinable p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D44.clear_uses p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D45.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D45.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D45.record_continuation
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D45.record_continuation_use
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D45.delete_continuation_uses (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D45.get_typing_env_no_more_than_one_use
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D45.num_continuation_uses (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D45.all_continuations_used p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D45.record_continuation_arity (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D45.get_continuation_uses (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D45.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D45.reset_uses p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D45.clear_continuation_uses (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D45.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D45.mark_non_inlinable p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D45.add_continuation_use
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D47.create (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D47.compute_continuation_extra_args_for_aliases
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D48.G.Has_loop
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D48.G.component =>
         ret (match r with
              | D48.G.Has_loop x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D48.G.No_loop
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D48.G.component =>
         ret (match r with
              | D48.G.No_loop x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D48.G.connected_components_sorted_from_roots_to_leaf
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D49.zero))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D49.Build_code_characteristics
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D49.code_characteristics => ret
      (D49.cost_metrics r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D49.code_characteristics => ret
      (D49.function_slot_size r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D49.from_size p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D49.size p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D49.removed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D49.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D49.op_plus (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D49.increase_due_to_let_expr (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D49.increase_due_to_let_cont_non_recursive p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D49.increase_due_to_let_cont_recursive p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D49.notify_added (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D49.notify_removed (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D49.evaluate (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D50.get_cu_exn p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D51.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D51.create
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D51.required_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D52.none))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D52.to_location p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D52.print_compact (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D52.merge (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D53.Build_t
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D53.t => ret (D53.required_names r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D53.t => ret (D53.params_kind r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D53.t => ret (D53.graph r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D53.t => ret (D53.dominator_roots r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D53.G.stable_connected_components_sorted_from_roots_to_leaf
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D53.G.connected_components_sorted_from_roots_to_leaf
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D53.G.component_graph p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D53.create
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D53.dominator_analysis p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D53.aliases_kind (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D53.Dot.print
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D54.G.Has_loop
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D54.G.component =>
         ret (match r with
              | D54.G.Has_loop x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D54.G.No_loop
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D54.G.component =>
         ret (match r with
              | D54.G.No_loop x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D54.G.connected_components_sorted_from_roots_to_leaf
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.create (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.denv p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.with_denv (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.flow_acc p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.with_flow_acc (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D55.record_continuation
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D55.record_continuation_use
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.delete_continuation_uses (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D55.get_typing_env_no_more_than_one_use
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.num_continuation_uses (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.all_continuations_used p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.continuation_uses_env p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.with_continuation_uses_env (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.demote_exn_handler (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.demoted_exn_handlers p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.code_age_relation p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.with_code_age_relation (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.typing_env p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.add_variable (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.no_lifted_constants p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D55.add_to_lifted_constant_accumulator
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.get_lifted_constants p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.get_and_clear_lifted_constants p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.clear_lifted_constants p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.set_lifted_constants (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.find_shareable_constant (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D55.consider_constant_for_sharing
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.with_shareable_constants (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.shareable_constants p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.add_use_of_value_slot (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.used_value_slots p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.with_used_value_slots (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.add_code_ids_to_remember (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.code_ids_to_remember p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.with_code_ids_to_remember (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.add_code_ids_to_never_delete (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.code_ids_to_never_delete p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.with_code_ids_to_never_delete (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.add_code_ids_never_simplified (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.code_ids_never_simplified p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.with_code_ids_never_simplified (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.are_rebuilding_terms p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.slot_offsets p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.with_slot_offsets (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D55.merge_debuginfo_rewrite
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.find_debuginfo_rewrite (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.are_lifting_conts p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.with_are_lifting_conts (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.get_and_clear_lifted_continuations p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D55.add_lifted_continuation
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.get_continuation_lifting_budget p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.reset_continuation_lifting_budget p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D55.with_continuation_lifting_budget
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D55.decrease_continuation_lifting_budget
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.prepare_for_speculative_inlining p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.continuations_to_specialize p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.add_continuation_to_specialize (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D55.specialization_map p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D55.add_specialization
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D56.Disable_inlining_reason.Stub))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D56.Disable_inlining_reason.Speculative_inlining))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D56.Disable_inlining.Disable_inlining
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D56.Disable_inlining.t =>
         ret (match r with
              | D56.Disable_inlining.Disable_inlining x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D56.Disable_inlining.Do_not_disable_inlining))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D56.Forwarded_from_tuple
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D56.forwarded_from_tuple =>
         ret (match r with
              | D56.Forwarded_from_tuple x1 x2 => Some (x1, x2)
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.print (F p) (S p))
  ).
Fail Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.create
           (F (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.all_code p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.machine_width p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.resolver (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.propagating_float_consts p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.at_unit_toplevel p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.set_at_unit_toplevel_state (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.is_defined_at_toplevel (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.add_symbol_projection
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.find_symbol_projection (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.unit_toplevel_return_continuation p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.unit_toplevel_exn_continuation p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.unit_toplevel_alloc_region p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.increment_continuation_scope p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.bump_current_level_scope p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.get_continuation_scope p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.typing_env p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.define_continuations
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.define_variable (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.define_extra_variable
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.add_name (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.add_variable (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.add_equation_on_variable
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.mem_variable (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.add_symbol (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.define_symbol (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.mem_symbol (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.find_symbol (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.add_equation_on_symbol
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.define_name (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.define_name_if_undefined
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.add_equation_on_name
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.define_parameters (F (F p)) (S (F p)) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.add_parameters
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.add_parameters_with_unknown_types
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.mark_parameters_as_toplevel (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.extend_typing_environment (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.with_typing_env (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.check_simple_is_bound (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.define_code (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.mem_code (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.find_code_exn (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.find_code_metadata_exn (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.set_inlined_debuginfo (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.merge_inlined_debuginfo_and_forward_inlined_attribute
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.add_inlined_debuginfo (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.round p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.set_inlining_state (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.get_inlining_state p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.add_cse
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.find_cse (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.find_comparison_result (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.cse p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.comparison_results p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.with_cse (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.set_do_not_rebuild_terms_and_disable_inlining
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.set_disable_inlining (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.disable_inlining p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.disable_partial_application_stub_generation
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.inlined_attribute_to_forward p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.enter_set_of_closures p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.enter_stub_function p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.set_rebuild_terms p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.are_rebuilding_terms p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.enter_closure
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.closure_info p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.inlining_arguments p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.set_inlining_arguments (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.enter_inlined_apply
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.generate_phantom_lets p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.inlining_history_tracker p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.set_inlining_history_tracker (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.relative_history p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.loopify_state p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.set_loopify_state (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.with_code_age_relation (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.defined_variables_by_scope p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.enter_continuation_handler (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.add_lifted_constant_state
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.variables_defined_in_current_continuation
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.cost_of_lifting_continuations_out_of_current_one
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.add_lifting_cost (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.must_inline p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.replay_history p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.with_replay_history (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D56.record_inlining_decision
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.with_join_analysis (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.join_analysis p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.specialization_cost p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.denv_for_lifted_continuation (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.has_seen_a_non_liftable_continuation p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.set_has_seen_a_non_liftable_continuation p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.is_cold p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D56.mark_as_cold p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D57.gdwarf_may_alter_codegen))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D60.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D60.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D60.create (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D60.exn_handler p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D60.extra_args p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D60.arity p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D60.with_exn_handler (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D60.without_extra_args p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D61.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D61.mark_as_imported p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D61.merge (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D61.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D61.find_exn (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D62.Build_new_let_cont
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D62.new_let_cont => ret (D62.cont r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D62.new_let_cont => ret (D62.handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D62.new_let_cont => ret
      (D62.free_names_of_handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D62.new_let_cont => ret
      (D62.cost_metrics_of_handler r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D62.Invalid
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D62.rewrite_apply_cont_result =>
         ret (match r with
              | D62.Invalid x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D62.Apply_cont
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D62.rewrite_apply_cont_result =>
         ret (match r with
              | D62.Apply_cont x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D62.Invalid_
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D62.rewrite_switch_arm_result =>
         ret (match r with
              | D62.Invalid_ x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D62.Apply_cont_
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D62.rewrite_switch_arm_result =>
         ret (match r with
              | D62.Apply_cont_ x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D62.New_wrapper
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D62.rewrite_switch_arm_result =>
         ret (match r with
              | D62.New_wrapper x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D62.create_let_binding
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D62.make_new_let_bindings
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D62.create_let_symbols
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D62.create_switch
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D62.bind_let_conts (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D62.no_rewrite_apply_cont (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D62.rewrite_apply_cont
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D62.rewrite_switch_arm
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D62.rewrite_fixed_arity_apply
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D62.rewrite_exn_continuation
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D63.Index
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D63.t =>
         ret (match r with
              | D63.Index x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D63.Never_partially_applied))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Non_recursive
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.let_cont_expr =>
         ret (match r with
              | D64.Non_recursive x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Recursive
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.let_cont_expr =>
         ret (match r with
              | D64.Recursive x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Let
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.expr_descr =>
         ret (match r with
              | D64.Let x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Let_cont
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.expr_descr =>
         ret (match r with
              | D64.Let_cont x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Apply
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.expr_descr =>
         ret (match r with
              | D64.Apply x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Apply_cont
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.expr_descr =>
         ret (match r with
              | D64.Apply_cont x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Switch
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.expr_descr =>
         ret (match r with
              | D64.Switch x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Invalid
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.expr_descr =>
         ret (match r with
              | D64.Invalid x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.named =>
         ret (match r with
              | D64.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Prim
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.named =>
         ret (match r with
              | D64.Prim x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Set_of_closures
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.named =>
         ret (match r with
              | D64.Set_of_closures x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Static_consts
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.named =>
         ret (match r with
              | D64.Static_consts x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Rec_info
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.named =>
         ret (match r with
              | D64.Rec_info x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Code
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.static_const_or_code =>
         ret (match r with
              | D64.Code x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D64.Deleted_code))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Static_const
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.static_const_or_code =>
         ret (match r with
              | D64.Static_const x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Invalid.Body_of_unreachable_continuation
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.Invalid.t =>
         ret (match r with
              | D64.Invalid.Body_of_unreachable_continuation x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Invalid.Apply_cont_of_unreachable_continuation
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.Invalid.t =>
         ret (match r with
              | D64.Invalid.Apply_cont_of_unreachable_continuation x1 => Some
                  x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Invalid.Defining_expr_of_let
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.Invalid.t =>
         ret (match r with
              | D64.Invalid.Defining_expr_of_let x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Invalid.Closure_type_was_invalid
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.Invalid.t =>
         ret (match r with
              | D64.Invalid.Closure_type_was_invalid x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Invalid.Direct_application_parameter_kind_mismatch
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.Invalid.t =>
         ret (match r with
              | D64.Invalid.Direct_application_parameter_kind_mismatch x1 x2
                  x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Invalid.Application_argument_kind_mismatch
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.Invalid.t =>
         ret (match r with
              | D64.Invalid.Application_argument_kind_mismatch x1 x2 => Some
                  (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Invalid.Application_result_kind_mismatch
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.Invalid.t =>
         ret (match r with
              | D64.Invalid.Application_result_kind_mismatch x1 x2 => Some
                  (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Invalid.Application_result_kind_mismatch_in_lambda
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.Invalid.t =>
         ret (match r with
              | D64.Invalid.Application_result_kind_mismatch_in_lambda x1 =>
                  Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Invalid.Partial_application_mode_mismatch
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.Invalid.t =>
         ret (match r with
              | D64.Invalid.Partial_application_mode_mismatch x1 x2 => Some
                  (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Invalid.Partial_application_mode_mismatch_in_lambda
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.Invalid.t =>
         ret (match r with
              | D64.Invalid.Partial_application_mode_mismatch_in_lambda x1 =>
                  Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Invalid.Calling_local_returning_closure_with_normal_apply
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.Invalid.t =>
         ret (match r with
              | D64.Invalid.Calling_local_returning_closure_with_normal_apply
                  x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D64.Invalid.Zero_switch_arms))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D64.Invalid.Code_not_rebuilt))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D64.Invalid.To_cmm_dummy_body))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Invalid.Application_never_returns
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.Invalid.t =>
         ret (match r with
              | D64.Invalid.Application_never_returns x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Invalid.Over_application_never_returns
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.Invalid.t =>
         ret (match r with
              | D64.Invalid.Over_application_never_returns x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D64.Invalid.Message
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D64.Invalid.t =>
         ret (match r with
              | D64.Invalid.Message x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D64.Static_const_or_code.deleted_code))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Expr.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Expr.apply_renaming (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Expr.descr p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Expr.create_let p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Expr.create_apply p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Expr.create_apply_cont p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Expr.create_invalid p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Named.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Named.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Named.create_simple p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Named.create_prim (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Named.create_set_of_closures (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Named.create_static_consts p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Named.create_rec_info p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Named.at_most_generative_effects p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Continuation_handler.create
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Continuation_handler.is_exn_handler p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Continuation_handler.is_cold p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Continuation_handlers.to_map p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Continuation_handlers.contains_exn_handler
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Non_recursive_let_cont_handler.handler p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Function_params_and_body.create
           (F (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Function_params_and_body.is_my_closure_used
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Static_const_or_code.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Static_const_or_code.is_block p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Static_const_or_code.is_set_of_closures p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Static_const_or_code.is_code p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Static_const_or_code.create_code p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Static_const_or_code.create_static_const p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Static_const_or_code.to_code p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Static_const_group.create p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.free_names_without_exn_continuation
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Apply.create
           (F (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))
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
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.callee p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.args p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.args_arity p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.return_arity p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.call_kind p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.return_mode p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.continuation p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.exn_continuation p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.dbg p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.inlined p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.position p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.erase_callee p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.with_continuation (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.with_exn_continuation (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.with_args (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.with_call_kind (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.inlining_state p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.probe p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.relative_history p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply.with_inlined_attribute (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply_cont.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Apply_cont.create
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply_cont.goto p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply_cont.continuation p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply_cont.args p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply_cont.trap_action p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply_cont.debuginfo p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply_cont.with_continuation (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply_cont.update_args (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply_cont.with_debuginfo (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply_cont.is_raise p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply_cont.is_goto p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply_cont.clear_trap_action p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Apply_cont.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Function_declarations.create p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Function_declarations.funs p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Function_declarations.funs_in_order p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Let.create
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Let.defining_expr p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Let_cont.create_non_recursive
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Let_cont.create_non_liftable
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Set_of_closures.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Set_of_closures.create
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Set_of_closures.function_decls p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Set_of_closures.value_slots p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Set_of_closures.debuginfo p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Switch.scrutinee p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Switch.condition_dbg p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Switch.arms p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Apply.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Apply.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Apply.args p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Apply.continuation p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Apply.exn_continuation p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Apply.dbg p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Apply.inlined p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Apply.with_continuations
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Apply.inlining_state p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Apply.inlining_arguments p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Apply.relative_history p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Apply_cont.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Apply_cont.create
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Apply_cont.continuation p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Apply_cont.args p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Apply_cont.trap_action p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Apply_cont.with_continuation
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Apply_cont.with_continuation_and_args
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Apply_cont.update_args (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Continuation_handler.print
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Continuation_handler.create
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Expr.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Expr.apply_renaming (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Expr.descr p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Expr.create_let p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Expr.create_apply p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Expr.create_apply_cont p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Expr.create_switch p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Expr.create_invalid p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Function_params_and_body.create
           (F (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Function_params_and_body.is_my_closure_used
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Let.create
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Let.defining_expr p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Let_cont.create_non_recursive
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Let_cont.create_non_recursive'
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Let_cont.create_recursive
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Named.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Named.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Named.create_simple p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Named.create_prim (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Named.create_set_of_closures
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Named.create_rec_info p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Set_of_closures.create
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Set_of_closures.function_decls p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Set_of_closures.value_slots p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Set_of_closures.debuginfo p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Static_const_group.create p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Static_const_group.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Static_const_group.to_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Static_const_group.pieces_of_code
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Static_const_or_code.create_code p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Static_const_or_code.to_code p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D64.Import_.Switch.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D64.Import_.Switch.create
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D65.Code_age_relation.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D65.Typing_env_extension.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D65.Join_analysis.Not_refined_at_join (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D65.Join_analysis.Invariant_in_all_uses (dEl A)
            p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : D65.Join_analysis.simple_refined_at_join_ (dEl A) =>
          ret (match r with
               | D65.Join_analysis.Invariant_in_all_uses x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D65.Join_analysis.Variable_refined_at_these_uses (dEl A)
            p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : D65.Join_analysis.simple_refined_at_join_ (dEl A) =>
          ret (match r with
               | D65.Join_analysis.Variable_refined_at_these_uses x1 => Some
                   x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Join_analysis.Simples_at_join.At_normal_mode
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.Join_analysis.Simples_at_join.definition_at_use =>
         ret (match r with
              | D65.Join_analysis.Simples_at_join.At_normal_mode x1 => Some x1
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Everything_not_in
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_erase =>
         ret (match r with
              | D65.Everything_not_in x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.All_variables_except
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_erase =>
         ret (match r with
              | D65.All_variables_except x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D65.any_value))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D65.any_tagged_immediate))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D65.any_tagged_immediate_or_null))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_immediate))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_float32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_float))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_int8))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_int16))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_int32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_int64))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_nativeint))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D65.any_region))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D65.Known_result (dEl A)
            p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : D65.meet_shortcut (dEl A) =>
          ret (match r with
               | D65.Known_result x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D65.Need_meet (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D65.Invalid (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D65.Proved (dEl A)
            p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : D65.proof_of_property (dEl A) =>
          ret (match r with
               | D65.Proved x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D65.Unknown (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D65.Build_variant_like_proof
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D65.variant_like_proof => ret (D65.const_ctors
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D65.variant_like_proof => ret
      (D65.non_const_ctors_with_sizes r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.boxed_or_tagged_number =>
         ret (match r with
              | D65.Boxed x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D65.Tagged_immediate))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_block
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_block x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_float32
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_float32 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_float
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_float x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_int32
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_int32 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_int64
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_int64 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_nativeint
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_nativeint x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_vec128
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_vec128 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_vec256
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_vec256 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_vec512
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_vec512 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_mask
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_mask x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_float32_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_float32_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_float_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_float_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_int_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_int_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_int8_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_int8_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_int16_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_int16_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_int32_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_int32_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_int64_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_int64_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_nativeint_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_nativeint_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_vec128_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_vec128_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_vec256_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_vec256_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_vec512_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_vec512_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_mask_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_mask_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_value_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_value_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Empty_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Empty_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Lift
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.reification_result =>
         ret (match r with
              | D65.Lift x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D65.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D65.reification_result =>
         ret (match r with
              | D65.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D65.Cannot_reify))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D65.Invalid_))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.arity_of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Code_age_relation.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Code_age_relation.get_older_version_of
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env_extension.has_equation
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env_extension.add_or_replace_equation
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env_extension.add_is_int_relation
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env_extension.add_get_tag_relation
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env_extension.disjoint_union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.machine_width p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.closure_env p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.resolver (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.code_age_relation_resolver
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.current_scope p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.increment_scope p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_definition
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_definitions_of_params
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_symbol_definition
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_symbol_projection
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.find_symbol_projection
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_equation
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_is_null_relation
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_is_int_relation
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_get_tag_relation
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.mem (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.mem_simple
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.find (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.find_params (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.add_env_extension (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_env_extension_with_extra_variables
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.get_canonical_simple_exn
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.type_simple_in_term_exn
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.get_alias_then_canonical_simple_exn
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.code_age_relation p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.with_code_age_relation
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_to_code_age_relation
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.free_names_transitive
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.bump_current_level_scope p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.stable_compare_simples
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.Alias_set.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.Alias_set.find_best p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.Alias_set.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.Alias_set.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.Typing_env.aliases_of_simple
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Typing_env.notify_test_observer (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_shape (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D65.Join_analysis.print (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D65.Join_analysis.simple_refined_at_join (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.cut_and_n_way_join
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Function_type.create (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Function_type.code_id p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Function_type.rec_info p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.Closures_entry.value_slot_types p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.make_suitable_for_environment
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.type_is_useful (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.bottom p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.unknown p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.unknown_with_subkind
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.any_tagged_bool p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.any_naked_bool p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_tagged_immediate p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_boxed_float32 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_boxed_float (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_boxed_int32 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_boxed_int64 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_boxed_nativeint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_boxed_vec128 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_boxed_vec256 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_boxed_vec512 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_boxed_mask (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.these_tagged_immediates p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.these_boxed_float32s (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.these_boxed_floats (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.these_boxed_int32s (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.these_boxed_int64s (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.these_boxed_nativeints (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_naked_immediate p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_naked_float32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_naked_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_naked_int8 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_naked_int16 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_naked_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_naked_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_naked_nativeint p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_naked_vec128 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_naked_vec256 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_naked_vec512 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_naked_mask p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_rec_info p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.these_naked_immediates p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.these_naked_float32s p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.these_naked_floats p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.these_naked_int8s p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.these_naked_int16s p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.these_naked_int32s p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.these_naked_int64s p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.these_naked_nativeints p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.boxed_float32_alias_to (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.boxed_float_alias_to (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.boxed_int32_alias_to (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.boxed_int64_alias_to (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.boxed_nativeint_alias_to (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.boxed_vec128_alias_to (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.boxed_vec256_alias_to (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.boxed_vec512_alias_to (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.boxed_mask_alias_to (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.box_float32 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.box_float (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.box_int32 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.box_int64 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.box_nativeint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.box_vec128 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.box_vec256 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.box_vec512 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.box_mask (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.tagged_immediate_alias_to p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.tag_immediate p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.immutable_block
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.immutable_block_with_size_at_least
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.mutable_block p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.variant
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.this_immutable_string p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.exactly_this_closure
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.closure_with_at_least_these_function_slots
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.closure_with_at_least_this_value_slot
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.closure_with_at_least_these_value_slots
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.array_of_length (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.mutable_array (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.immutable_array
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.alias_type_of (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.kind p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.unknown_types_from_arity
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.is_unknown (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.is_unknown_maybe_null (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.is_alias_to_a_symbol p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_equals_tagged_immediates (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_equals_tagged_immediates (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_naked_immediates (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_naked_float32s (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_naked_floats (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_naked_int8s (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_naked_int16s (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_naked_int32s (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_naked_int64s (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_naked_nativeints (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_variant_like (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_variant_like (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.prove_is_a_boxed_or_tagged_number
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_is_a_tagged_immediate (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_is_a_boxed_float32 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_is_a_boxed_float (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_is_a_boxed_int32 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_is_a_boxed_int64 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_is_a_boxed_nativeint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_is_a_boxed_vec128 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_is_a_boxed_vec256 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_is_a_boxed_vec512 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_is_a_boxed_mask (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.prove_is_or_is_not_a_boxed_float
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_unique_tag_and_size (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.prove_unique_fully_constructed_immutable_heap_block
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_is_int (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_is_not_a_pointer (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_is_flat_float_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.meet_is_non_empty_naked_number_array
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_is_immediates_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_is_immutable_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_is_immutable_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_single_closures_entry (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_single_closures_entry (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_code_ids (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_strings (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.prove_strings (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.meet_tagging_of_simple
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.meet_boxed_float32_containing_simple
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.meet_boxed_float_containing_simple
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.meet_boxed_int32_containing_simple
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.meet_boxed_int64_containing_simple
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.meet_boxed_nativeint_containing_simple
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.meet_boxed_vec128_containing_simple
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.meet_boxed_vec256_containing_simple
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.meet_boxed_vec512_containing_simple
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.meet_boxed_mask_containing_simple
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.meet_block_field_simple
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.meet_project_value_slot_simple
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.meet_project_function_slot_simple
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.meet_rec_info (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.prove_alloc_mode_of_boxed_number
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.prove_physical_equality
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D65.never_holds_locally_allocated_values
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D65.remove_outermost_alias (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D66.nullary))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D66.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D66.create p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D66.create_singletons p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D66.num_params p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D66.equal_ignoring_subkinds (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D66.is_one_param_of_kind_value p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D66.unarize p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D66.unarized_components p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D66.unarize_per_parameter p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D66.unarize_t p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D66.cardinal_unarized p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D66.partially_apply (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D66.concat (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D67.get_imported_code (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D67.load_cmx_file_contents (F p) (S p))
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D68.pop))
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D68.error))
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D68.each_file))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D69.none))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D70.Inlining.Round
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D70.Inlining.round_or_default =>
         ret (match r with
              | D70.Inlining.Round x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D70.Inlining.Default
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D70.Inlining.round_or_default =>
         ret (match r with
              | D70.Inlining.Default x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D70.Inlining.depth_scaling_factor))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.debug_flambda2 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.join_points p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.cse_depth p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.simplify_stubs p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.kind_checks p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.match_in_match p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.flat_float_array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.function_result_types p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.debug p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.float_const_prop p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.check_invariants p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.check_light_invariants p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.dump_flambda p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.dump_flow p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.erase_in_types_depth_variables p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.Inlining.max_rec_depth p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D70.Inlining.speculative_inlining_only_if_arguments_useful
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D70.Inlining.speculative_inlining_track_lifted_constants
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.Debug.keep_invalid_handlers p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.Expert.phantom_lets p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.Expert.max_unboxing_depth p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.Expert.max_function_simplify_run p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.Expert.cont_lifting_budget p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D70.Expert.cont_spec_threshold p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_immediate))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_float32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_float))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Naked_number_kind.Naked_int8))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_int16))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_int32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_int64))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_nativeint))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_vec128))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_vec256))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_vec512))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Naked_number_kind.Naked_mask))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Value))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D71.Naked_number
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D71.t =>
         ret (match r with
              | D71.Naked_number x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Region))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Rec_info))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.value))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.naked_immediate))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.naked_float32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.naked_float))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.naked_int8))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.naked_int16))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.naked_int32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.naked_int64))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.naked_nativeint))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.naked_vec128))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.naked_vec256))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.naked_vec512))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.naked_mask))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.region))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.rec_info))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Scannable_block_shape.Value_only))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D71.Scannable_block_shape.Mixed_record
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D71.Scannable_block_shape.t =>
         ret (match r with
              | D71.Scannable_block_shape.Mixed_record x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D71.Block_shape.Scannable
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D71.Block_shape.t =>
         ret (match r with
              | D71.Block_shape.Scannable x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Block_shape.Float_record))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int.Tagged_immediate))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Standard_int.Naked_immediate))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Standard_int.Naked_int8))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Standard_int.Naked_int16))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Standard_int.Naked_int32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Standard_int.Naked_int64))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Standard_int.Naked_nativeint))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_float32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_float))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_int32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_int64))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Boxable_number.Naked_nativeint))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_vec128))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_vec256))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_vec512))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_mask))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Nullable.Nullable))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Nullable.Non_nullable))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Anything))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_float32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_float))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_int32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_int64))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_nativeint))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_vec128))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_vec256))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_vec512))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_mask))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Tagged_immediate))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D71.With_subkind.Non_null_value_subkind.Variant
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D71.With_subkind.Non_null_value_subkind.t =>
         ret (match r with
              | D71.With_subkind.Non_null_value_subkind.Variant x1 x2 => Some
                  (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D71.With_subkind.Non_null_value_subkind.Float_block
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D71.With_subkind.Non_null_value_subkind.t =>
         ret (match r with
              | D71.With_subkind.Non_null_value_subkind.Float_block x1 =>
                  Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Float_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Immediate_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Value_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Generic_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_float32_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Untagged_int_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Untagged_int8_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Untagged_int16_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_int32_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_int64_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_nativeint_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_vec128_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_vec256_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_vec512_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_mask_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_product_array))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.any_value))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_immediate))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_float32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_float))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_int8))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_int16))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_int32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_int64))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_nativeint))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_vec128))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_vec256))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_vec512))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_mask))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.region))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.rec_info))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Tagged_immediate))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_immediate))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_float32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_float))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_int8))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_int16))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_int32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_int64))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_nativeint))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.Naked_number_kind.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.naked_number p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.is_value p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.Mixed_block_shape.field_kinds p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.Mixed_block_shape.value_prefix_size p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.Mixed_block_shape.flat_suffix p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.Mixed_block_shape.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.Block_shape.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.Block_shape.element_kind (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.Standard_int.to_kind p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.Standard_int.print_lowercase (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.Boxable_number.unboxed_kind p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D71.With_subkind.create
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.With_subkind.anything p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.With_subkind.kind p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.With_subkind.non_null_value_subkind p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.With_subkind.has_useful_subkind_info p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.With_subkind.of_naked_number_kind p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.With_subkind.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.With_subkind.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.Flat_suffix_element.kind p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.Standard_int_or_float.to_kind p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D71.Standard_int_or_float.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Block_kind.Values
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.Block_kind.t =>
         ret (match r with
              | D72.Block_kind.Values x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Block_kind.Naked_floats))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Block_kind.Mixed
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.Block_kind.t =>
         ret (match r with
              | D72.Block_kind.Mixed x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_kind.Immediates))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Array_kind.Gc_ignorable_values))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_kind.Values))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_kind.Naked_floats))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_kind.Naked_float32s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_kind.Naked_ints))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_kind.Naked_int8s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_kind.Naked_int16s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_kind.Naked_int32s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_kind.Naked_int64s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_kind.Naked_nativeints))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_kind.Naked_vec128s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_kind.Naked_vec256s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_kind.Naked_vec512s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_kind.Naked_masks))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Array_kind.Unboxed_product
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.Array_kind.t =>
         ret (match r with
              | D72.Array_kind.Unboxed_product x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_load_kind.Immediates))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Array_load_kind.Gc_ignorable_values))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_load_kind.Values))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_load_kind.Naked_floats))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Array_load_kind.Naked_float32s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_load_kind.Naked_ints))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_load_kind.Naked_int8s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_load_kind.Naked_int16s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_load_kind.Naked_int32s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_load_kind.Naked_int64s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Array_load_kind.Naked_nativeints))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Array_load_kind.Naked_vec128s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Array_load_kind.Naked_vec256s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Array_load_kind.Naked_vec512s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_load_kind.Naked_masks))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_set_kind.Immediates))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Array_set_kind.Gc_ignorable_values))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Array_set_kind.Values
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.Array_set_kind.t =>
         ret (match r with
              | D72.Array_set_kind.Values x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_set_kind.Naked_floats))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Array_set_kind.Naked_float32s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_set_kind.Naked_ints))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_set_kind.Naked_int8s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_set_kind.Naked_int16s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_set_kind.Naked_int32s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_set_kind.Naked_int64s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Array_set_kind.Naked_nativeints))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_set_kind.Naked_vec128s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_set_kind.Naked_vec256s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_set_kind.Naked_vec512s))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Array_set_kind.Naked_masks))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Block_access_field_kind.Any_value))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Block_access_field_kind.Immediate))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Mixed_block_access_field_kind.Value_prefix
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.Mixed_block_access_field_kind.t =>
         ret (match r with
              | D72.Mixed_block_access_field_kind.Value_prefix x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Mixed_block_access_field_kind.Flat_suffix
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.Mixed_block_access_field_kind.t =>
         ret (match r with
              | D72.Mixed_block_access_field_kind.Flat_suffix x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Block_access_kind.Values
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.Block_access_kind.t =>
         ret (match r with
              | D72.Block_access_kind.Values x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Block_access_kind.Naked_floats
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.Block_access_kind.t =>
         ret (match r with
              | D72.Block_access_kind.Naked_floats x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Block_access_kind.Mixed
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.Block_access_kind.t =>
         ret (match r with
              | D72.Block_access_kind.Mixed x1 x2 x3 x4 => Some (x1, x2, x3,
                  x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
(exists (Signed_or_unsigned : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D72.Eq (dEl Signed_or_unsigned))))
  ).
Check (fun c : call =>
(exists (Signed_or_unsigned : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D72.Neq (dEl Signed_or_unsigned))))
  ).
Check (fun c : call =>
(exists (Signed_or_unsigned : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D72.Lt (dEl Signed_or_unsigned)
            p)))
  ).
Check (fun c : call =>
(exists (Signed_or_unsigned : dcode),
     c = mk_call _ _
       (fun r : D72.comparison (dEl Signed_or_unsigned) =>
          ret (match r with
               | D72.Lt x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (Signed_or_unsigned : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D72.Gt (dEl Signed_or_unsigned)
            p)))
  ).
Check (fun c : call =>
(exists (Signed_or_unsigned : dcode),
     c = mk_call _ _
       (fun r : D72.comparison (dEl Signed_or_unsigned) =>
          ret (match r with
               | D72.Gt x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (Signed_or_unsigned : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D72.Le (dEl Signed_or_unsigned)
            p)))
  ).
Check (fun c : call =>
(exists (Signed_or_unsigned : dcode),
     c = mk_call _ _
       (fun r : D72.comparison (dEl Signed_or_unsigned) =>
          ret (match r with
               | D72.Le x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (Signed_or_unsigned : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D72.Ge (dEl Signed_or_unsigned)
            p)))
  ).
Check (fun c : call =>
(exists (Signed_or_unsigned : dcode),
     c = mk_call _ _
       (fun r : D72.comparison (dEl Signed_or_unsigned) =>
          ret (match r with
               | D72.Ge x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Eq_))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Neq_))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Float32))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Float64))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Signed))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Unsigned))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Invalid
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.nullary_primitive =>
         ret (match r with
              | D72.Invalid x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Optimised_out
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.nullary_primitive =>
         ret (match r with
              | D72.Optimised_out x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Probe_is_enabled
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.nullary_primitive =>
         ret (match r with
              | D72.Probe_is_enabled x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Enter_inlined_apply
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.nullary_primitive =>
         ret (match r with
              | D72.Enter_inlined_apply x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Dls_get))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Tls_get))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Domain_index))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Poll))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Cpu_relax))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Swap_byte_endianness))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Not))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Abs))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Neg))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Reinterpret_64_bit_word.Tagged_int63_as_unboxed_int64))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Reinterpret_64_bit_word.Unboxed_int64_as_tagged_int63))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Reinterpret_64_bit_word.Unboxed_int64_as_unboxed_float64))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D72.Reinterpret_64_bit_word.Unboxed_float64_as_unboxed_int64))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Block_load
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Block_load x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Duplicate_block
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Duplicate_block x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Duplicate_array
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Duplicate_array x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Is_int
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Is_int x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Is_null))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Get_tag))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Array_length
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Array_length x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Bigarray_length
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Bigarray_length x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.String_length
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.String_length x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Int_as_pointer
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Int_as_pointer x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Opaque_identity
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Opaque_identity x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Int_arith
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Int_arith x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Float_arith
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Float_arith x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Num_conv
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Num_conv x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Boolean_not))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Reinterpret_64_bit_word
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Reinterpret_64_bit_word x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Reinterpret_boxed_vector))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Unbox_number
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Unbox_number x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Box_number
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Box_number x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Untag_immediate))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Tag_immediate))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Project_function_slot
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Project_function_slot x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Project_value_slot
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Project_value_slot x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Is_boxed_float))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Is_flat_float_array))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.End_region
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.End_region x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.End_try_region
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.End_try_region x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Obj_dup
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Obj_dup x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Get_header))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Peek
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Peek x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Make_lazy
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.unary_primitive =>
         ret (match r with
              | D72.Make_lazy x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
(exists (Signed_or_unsigned : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D72.Yielding_bool (dEl Signed_or_unsigned)
            p)))
  ).
Check (fun c : call =>
(exists (Signed_or_unsigned : dcode),
     c = mk_call _ _
       (fun r : D72.comparison_behaviour (dEl Signed_or_unsigned) =>
          ret (match r with
               | D72.Yielding_bool x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (Signed_or_unsigned : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D72.Yielding_int_like_compare_functions (dEl Signed_or_unsigned)
            p)))
  ).
Check (fun c : call =>
(exists (Signed_or_unsigned : dcode),
     c = mk_call _ _
       (fun r : D72.comparison_behaviour (dEl Signed_or_unsigned) =>
          ret (match r with
               | D72.Yielding_int_like_compare_functions x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Add))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Sub))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Mul))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Div
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_int_arith_op =>
         ret (match r with
              | D72.Div x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Mod
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_int_arith_op =>
         ret (match r with
              | D72.Mod x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.And))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Or))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Xor))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Lsl))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Lsr))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Asr))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Add_))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Sub_))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Mul_))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D72.Div_))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Block_set
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_primitive =>
         ret (match r with
              | D72.Block_set x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Array_load
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_primitive =>
         ret (match r with
              | D72.Array_load x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.String_or_bigstring_load
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_primitive =>
         ret (match r with
              | D72.String_or_bigstring_load x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Bigarray_load
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_primitive =>
         ret (match r with
              | D72.Bigarray_load x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Phys_equal
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_primitive =>
         ret (match r with
              | D72.Phys_equal x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Int_arith_
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_primitive =>
         ret (match r with
              | D72.Int_arith_ x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Int_shift
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_primitive =>
         ret (match r with
              | D72.Int_shift x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Int_comp
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_primitive =>
         ret (match r with
              | D72.Int_comp x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Float_arith_
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_primitive =>
         ret (match r with
              | D72.Float_arith_ x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Float_comp
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_primitive =>
         ret (match r with
              | D72.Float_comp x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Bigarray_get_alignment
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_primitive =>
         ret (match r with
              | D72.Bigarray_get_alignment x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Atomic_load
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_primitive =>
         ret (match r with
              | D72.Atomic_load x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Poke
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_primitive =>
         ret (match r with
              | D72.Poke x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Read_offset
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.binary_primitive =>
         ret (match r with
              | D72.Read_offset x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Array_set
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.ternary_primitive =>
         ret (match r with
              | D72.Array_set x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Bytes_or_bigstring_set
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.ternary_primitive =>
         ret (match r with
              | D72.Bytes_or_bigstring_set x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Bigarray_set
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.ternary_primitive =>
         ret (match r with
              | D72.Bigarray_set x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Atomic_int_arith
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.ternary_primitive =>
         ret (match r with
              | D72.Atomic_int_arith x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Atomic_set
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.ternary_primitive =>
         ret (match r with
              | D72.Atomic_set x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Atomic_exchange
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.ternary_primitive =>
         ret (match r with
              | D72.Atomic_exchange x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Write_offset
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.ternary_primitive =>
         ret (match r with
              | D72.Write_offset x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Atomic_compare_and_set
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.quaternary_primitive =>
         ret (match r with
              | D72.Atomic_compare_and_set x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Atomic_compare_exchange
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.quaternary_primitive =>
         ret (match r with
              | D72.Atomic_compare_exchange x1 x2 x3 x4 => Some (x1, x2, x3,
                  x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Begin_region
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.variadic_primitive =>
         ret (match r with
              | D72.Begin_region x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Begin_try_region
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.variadic_primitive =>
         ret (match r with
              | D72.Begin_try_region x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Make_block
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.variadic_primitive =>
         ret (match r with
              | D72.Make_block x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Make_array
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.variadic_primitive =>
         ret (match r with
              | D72.Make_array x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Nullary
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.t =>
         ret (match r with
              | D72.Nullary x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Unary
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.t =>
         ret (match r with
              | D72.Unary x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Binary
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.t =>
         ret (match r with
              | D72.Binary x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Ternary
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.t =>
         ret (match r with
              | D72.Ternary x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Quaternary
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.t =>
         ret (match r with
              | D72.Quaternary x1 x2 x3 x4 x5 => Some (x1, x2, x3, x4, x5)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Variadic
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.t =>
         ret (match r with
              | D72.Variadic x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Variadic_mixed
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.arg_kinds =>
         ret (match r with
              | D72.Variadic_mixed x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Variadic_all_of_kind
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.arg_kinds =>
         ret (match r with
              | D72.Variadic_all_of_kind x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Variadic_zero_or_one
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.arg_kinds =>
         ret (match r with
              | D72.Variadic_zero_or_one x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D72.Variadic_unboxed_product
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D72.arg_kinds =>
         ret (match r with
              | D72.Variadic_unboxed_product x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D72.Eligible_for_cse.Map.empty
         (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.Block_kind.to_shape p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.Array_kind.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.Array_kind.element_kinds p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.Array_load_kind.kind_of_loaded_value p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.Array_set_kind.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.Block_access_kind.element_kind_for_load p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D72.Block_access_kind.element_subkind_for_load
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D72.Block_access_kind.from_block_shape
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.args p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.Without_args.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.Without_args.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.without_args p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.arg_kind_of_unary_primitive p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.args_kind_of_binary_primitive p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.args_kind_of_ternary_primitive p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.args_kind_of_quaternary_primitive p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.args_kind_of_variadic_primitive p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.result_kind' p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.at_most_generative_effects p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.only_generative_effects p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.Eligible_for_cse.create p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.Eligible_for_cse.create_exn p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.Eligible_for_cse.create_is_int (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.Eligible_for_cse.create_get_tag p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.Eligible_for_cse.to_primitive p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D72.Eligible_for_cse.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D72.Eligible_for_cse.Map.mem (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D72.Eligible_for_cse.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D72.Eligible_for_cse.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D72.Eligible_for_cse.Map.find (dEl A) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D72.Eligible_for_cse.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D72.is_end_region p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D73.create
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D73.return_continuation p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D73.exn_continuation p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D73.toplevel_my_alloc_region p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D73.module_symbol p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D73.body p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D74.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D75.Acc.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D75.Acc.empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D75.Acc.init_toplevel (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D75.Acc.enter_continuation
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D75.Acc.exit_continuation (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D75.Acc.record_lifted_constants (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D75.Acc.record_defined_var (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D75.Acc.record_var_binding
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D75.Acc.record_let_binding
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D75.Acc.record_symbol_projection
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D75.Acc.record_symbol_binding
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D75.Acc.record_code_id_binding
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D75.Acc.record_value_slot
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D75.Acc.add_used_in_current_handler (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D75.Acc.add_apply_conts
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D75.Acc.add_apply_cont_args
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D75.Acc.add_extra_params_and_args
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D75.Analysis.analyze
           (F (F (F (F (F (F (F (F (F p)))))))))
           (S (F (F (F (F (F (F (F (F p)))))))))
           (S (F (F (F (F (F (F (F p))))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D75.Analysis.did_perform_mutable_unboxing p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D75.Analysis.added_useful_alias_in_loop
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D76.wrong_dummy_toplevel_cont_name))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D76.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D76.normalize_acc (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D76.empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D76.init_toplevel (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D76.enter_continuation
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D76.exit_continuation (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D76.record_lifted_constants (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D76.record_defined_var (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D76.record_var_binding
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D76.record_let_binding
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D76.record_symbol_projection
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D76.record_symbol_binding
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D76.record_code_id_binding
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D76.record_value_slot
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D76.add_used_in_current_handler (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D76.add_apply_conts
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D76.add_apply_cont_args
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D76.add_extra_params_and_args
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D77.analyze
           (F (F (F (F (F (F (F (F (F p)))))))))
           (S (F (F (F (F (F (F (F (F p)))))))))
           (S (F (F (F (F (F (F (F p))))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D77.did_perform_mutable_unboxing p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D77.added_useful_alias_in_loop
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D78.Cont_arg.Function_result))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D78.Cont_arg.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D78.Cont_arg.t =>
         ret (match r with
              | D78.Cont_arg.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D78.Cont_arg.New_let_binding
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D78.Cont_arg.t =>
         ret (match r with
              | D78.Cont_arg.New_let_binding x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D78.Mutable_prim.Is_int
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D78.Mutable_prim.t =>
         ret (match r with
              | D78.Mutable_prim.Is_int x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D78.Mutable_prim.Get_tag
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D78.Mutable_prim.t =>
         ret (match r with
              | D78.Mutable_prim.Get_tag x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D78.Mutable_prim.Block_load
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D78.Mutable_prim.t =>
         ret (match r with
              | D78.Mutable_prim.Block_load x1 x2 x3 x4 => Some (x1, x2, x3,
                  x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D78.Mutable_prim.Block_set
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D78.Mutable_prim.t =>
         ret (match r with
              | D78.Mutable_prim.Block_set x1 x2 x3 x4 => Some (x1, x2, x3,
                  x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D78.Mutable_prim.Make_block
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D78.Mutable_prim.t =>
         ret (match r with
              | D78.Mutable_prim.Make_block x1 x2 x3 x4 => Some (x1, x2, x3,
                  x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D78.Mutable_let_prim.Build_t
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Mutable_let_prim.t => ret
      (D78.Mutable_let_prim.bound_var r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Mutable_let_prim.t => ret
      (D78.Mutable_let_prim.prim r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Mutable_let_prim.t => ret
      (D78.Mutable_let_prim.original_prim r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Mutable_let_prim.t => ret
      (D78.Mutable_let_prim.named_rewrite_id r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D78.Continuation_info.Build_t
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
c = mk_call _ _ (fun r : D78.Continuation_info.t => ret
      (D78.Continuation_info.continuation r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_info.t => ret
      (D78.Continuation_info.recursive r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_info.t => ret
      (D78.Continuation_info.is_exn_handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_info.t => ret
      (D78.Continuation_info.params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_info.t => ret
      (D78.Continuation_info.parent_continuation r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_info.t => ret
      (D78.Continuation_info.used_in_handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_info.t => ret
      (D78.Continuation_info.bindings r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_info.t => ret
      (D78.Continuation_info.direct_aliases r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_info.t => ret
      (D78.Continuation_info.mutable_let_prims_rev r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_info.t => ret
      (D78.Continuation_info.defined r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_info.t => ret
      (D78.Continuation_info.code_ids r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_info.t => ret
      (D78.Continuation_info.value_slots r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_info.t => ret
      (D78.Continuation_info.apply_cont_args r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D78.Acc.Build_t
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Acc.t => ret (D78.Acc.stack r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Acc.t => ret (D78.Acc.map r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Acc.t => ret (D78.Acc.extra r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Acc.t => ret (D78.Acc.lifted_constants r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Acc.t => ret (D78.Acc.dummy_toplevel_cont
      r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D78.Reachable_code_ids.Build_t
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Reachable_code_ids.t => ret
      (D78.Reachable_code_ids.live_code_ids r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Reachable_code_ids.t => ret
      (D78.Reachable_code_ids.ancestors_of_live_code_ids r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D78.Data_flow_result.Build_t
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Data_flow_result.t => ret
      (D78.Data_flow_result.required_names r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Data_flow_result.t => ret
      (D78.Data_flow_result.reachable_code_ids r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D78.Continuation_param_aliases.No_wrapper))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D78.Continuation_param_aliases.Wrapper_needed))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D78.Continuation_param_aliases.Build_t
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_param_aliases.t => ret
      (D78.Continuation_param_aliases.removed_aliased_params_and_extra_params
          r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_param_aliases.t => ret
      (D78.Continuation_param_aliases.lets_to_introduce r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_param_aliases.t => ret
      (D78.Continuation_param_aliases.extra_args_for_aliases r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Continuation_param_aliases.t => ret
      (D78.Continuation_param_aliases.recursive_continuation_wrapper r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D78.Alias_result.Build_t
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Alias_result.t => ret
      (D78.Alias_result.aliases_kind r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Alias_result.t => ret
      (D78.Alias_result.continuation_parameters r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D78.Mutable_unboxing_result.Build_t
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Mutable_unboxing_result.t => ret
      (D78.Mutable_unboxing_result.did_unbox_a_mutable_block r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Mutable_unboxing_result.t => ret
      (D78.Mutable_unboxing_result.additional_epa r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Mutable_unboxing_result.t => ret
      (D78.Mutable_unboxing_result.let_rewrites r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D78.Flow_result.Build_t
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Flow_result.t => ret
      (D78.Flow_result.data_flow_result r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Flow_result.t => ret
      (D78.Flow_result.aliases_result r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D78.Flow_result.t => ret
      (D78.Flow_result.mutable_unboxing_result r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D78.Cont_arg.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D78.Mutable_prim.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D78.Mutable_let_prim.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D78.Mutable_let_prim.List.print_rev (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D78.Continuation_info.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D78.Acc.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D78.Reachable_code_ids.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D78.Data_flow_result.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D78.Continuation_param_aliases.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D78.Alias_result.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D78.Mutable_unboxing_result.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D78.Flow_result.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D79.pp_print_space (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D79.formatter_of_out_channel p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D79.fprintf0 (F p) (S p))
  ).
Check (fun c : call =>
(exists (A1 : dcode),
     c = mk_call _ _ (fun p => @D79.fprintf1 (dEl A1) (F (F p)) (S (F p)) (S
         p)))
  ).
Check (fun c : call =>
(exists (A1 A2 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf2 (dEl A1) (dEl A2)
            (F (F (F p)))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf3 (dEl A1) (dEl A2) (dEl A3)
            (F (F (F (F p))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf4 (dEl A1) (dEl A2) (dEl A3) (dEl A4)
            (F (F (F (F (F p)))))
            (S (F (F (F (F p)))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 A5 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf5 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5)
            (F (F (F (F (F (F p))))))
            (S (F (F (F (F (F p))))))
            (S (F (F (F (F p)))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 A5 A6 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf6 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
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
(exists (A1 A2 A3 A4 A5 A6 A7 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf7 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf8 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7) (dEl A8)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf9 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7) (dEl A8) (dEl A9)
            (F (F (F (F (F (F (F (F (F (F p))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf10 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf11 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf12 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
            (F (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf13 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13)
            (F (F (F (F (F (F (F (F (F (F (F (F (F (F p))))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf14 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13) (dEl A14)
            (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf15 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13) (dEl A14) (dEl A15)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf16 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13) (dEl A14) (dEl A15)
              (dEl A16)
            (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                p)))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                p)))))))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18
      A19 A20 A21 A22 A23 A24 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf24 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13) (dEl A14) (dEl A15)
              (dEl A16) (dEl A17) (dEl A18) (dEl A19) (dEl A20) (dEl A21)
                  (dEl A22) (dEl A23) (dEl A24)
            (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F (F (F p)))))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F (F (F p)))))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F (F p))))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F p)))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                p))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                p)))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                p))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                p)))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                p))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                p)))))))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18
      A19 A20 A21 A22 A23 A24 A25 A26 A27 A28 A29 A30 A31 A32 A33 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.fprintf33 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13) (dEl A14) (dEl A15)
              (dEl A16) (dEl A17) (dEl A18) (dEl A19) (dEl A20) (dEl A21)
                  (dEl A22) (dEl A23) (dEl A24) (dEl A25) (dEl A26) (dEl A27)
                      (dEl A28) (dEl A29) (dEl A30) (dEl A31)
                  (dEl A32) (dEl A33)
            (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F (F (F (F (F (F (F (F (F (F (F (F
                    p))))))))))))))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F (F (F (F (F (F (F (F (F (F (F (F
                    p))))))))))))))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F (F (F (F (F (F (F (F (F (F (F
                    p)))))))))))))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F (F (F (F (F (F (F (F (F (F
                    p))))))))))))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F (F (F (F (F (F (F (F (F p)))))))))))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F (F (F (F (F (F (F (F p))))))))))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F (F (F (F (F (F (F p)))))))))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F (F (F (F (F (F p))))))))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F (F (F (F (F p)))))))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F (F (F (F p))))))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F (F (F p)))))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F (F p))))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                (F p)))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                p))))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                p)))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                p))))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                p)))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                p))))))))))))))))))
            (S (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F
                p)))))))))))))))))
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
c = mk_call _ _ (fun p => D79.printf0 p)
  ).
Check (fun c : call =>
(exists (A1 : dcode),
     c = mk_call _ _ (fun p => @D79.printf1 (dEl A1) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 : dcode),
     c = mk_call _ _ (fun p => @D79.printf2 (dEl A1) (dEl A2) (F (F p)) (S (F
         p)) (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.printf3 (dEl A1) (dEl A2) (dEl A3)
            (F (F (F p)))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.printf4 (dEl A1) (dEl A2) (dEl A3) (dEl A4)
            (F (F (F (F p))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 A5 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.printf5 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5)
            (F (F (F (F (F p)))))
            (S (F (F (F (F p)))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 A5 A6 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.printf6 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
            (F (F (F (F (F (F p))))))
            (S (F (F (F (F (F p))))))
            (S (F (F (F (F p)))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 A5 A6 A7 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.printf7 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.printf8 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7) (dEl A8)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.printf9 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7) (dEl A8) (dEl A9)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.printf10 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7) (dEl A8) (dEl A9) (dEl A10)
            (F (F (F (F (F (F (F (F (F (F p))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.printf11 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.printf12 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.printf13 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12) (dEl A13)
            (F (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.printf14 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12) (dEl
                  A13) (dEl A14)
            (F (F (F (F (F (F (F (F (F (F (F (F (F (F p))))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.printf15 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12) (dEl
                  A13) (dEl A14) (dEl A15)
            (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.printf16 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12) (dEl
                  A13) (dEl A14) (dEl A15) (dEl A16)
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
c = mk_call _ _ (fun p => D79.eprintf0 p)
  ).
Check (fun c : call =>
(exists (A1 : dcode),
     c = mk_call _ _ (fun p => @D79.eprintf1 (dEl A1) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 : dcode),
     c = mk_call _ _ (fun p => @D79.eprintf2 (dEl A1) (dEl A2) (F (F p)) (S
         (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.eprintf3 (dEl A1) (dEl A2) (dEl A3)
            (F (F (F p)))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.eprintf4 (dEl A1) (dEl A2) (dEl A3) (dEl A4)
            (F (F (F (F p))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 A5 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.eprintf5 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5)
            (F (F (F (F (F p)))))
            (S (F (F (F (F p)))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 A5 A6 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.eprintf6 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
            (F (F (F (F (F (F p))))))
            (S (F (F (F (F (F p))))))
            (S (F (F (F (F p)))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 A5 A6 A7 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.eprintf7 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.eprintf8 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7) (dEl A8)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.eprintf9 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
              (dEl A7) (dEl A8) (dEl A9)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.eprintf10 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10)
            (F (F (F (F (F (F (F (F (F (F p))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.eprintf11 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.eprintf12 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.eprintf13 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13)
            (F (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.eprintf14 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13) (dEl A14)
            (F (F (F (F (F (F (F (F (F (F (F (F (F (F p))))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.eprintf15 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13) (dEl A14) (dEl A15)
            (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.eprintf16 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13) (dEl A14) (dEl A15)
              (dEl A16)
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
c = mk_call _ _ (fun p => D79.asprintf0 p)
  ).
Check (fun c : call =>
(exists (A1 : dcode),
     c = mk_call _ _ (fun p => @D79.asprintf1 (dEl A1) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 : dcode),
     c = mk_call _ _ (fun p => @D79.asprintf2 (dEl A1) (dEl A2) (F (F p)) (S
         (F p)) (S
         p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.asprintf3 (dEl A1) (dEl A2) (dEl A3)
            (F (F (F p)))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.asprintf4 (dEl A1) (dEl A2) (dEl A3) (dEl A4)
            (F (F (F (F p))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 A5 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.asprintf5 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5)
            (F (F (F (F (F p)))))
            (S (F (F (F (F p)))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 A5 A6 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.asprintf6 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
            (F (F (F (F (F (F p))))))
            (S (F (F (F (F (F p))))))
            (S (F (F (F (F p)))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 A5 A6 A7 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.asprintf7 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.asprintf8 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.asprintf9 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.asprintf10 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10)
            (F (F (F (F (F (F (F (F (F (F p))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.asprintf11 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.asprintf12 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.asprintf13 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13)
            (F (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.asprintf14 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13) (dEl A14)
            (F (F (F (F (F (F (F (F (F (F (F (F (F (F p))))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.asprintf15 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13) (dEl A14) (dEl A15)
            (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 : dcode),
     c = mk_call _ _
       (fun p =>
          @D79.asprintf16 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13) (dEl A14) (dEl A15)
              (dEl A16)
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
c = mk_call _ _
      (fun p =>
         D81.make_decision
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D82.Not_yet_decided))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D82.Never_inline_attribute))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D82.Function_body_too_large
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D82.t =>
         ret (match r with
              | D82.Function_body_too_large x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D82.Functor_body_too_large
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D82.t =>
         ret (match r with
              | D82.Functor_body_too_large x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D82.Stub))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D82.Attribute_inline))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D82.Small_function
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D82.t =>
         ret (match r with
              | D82.Small_function x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D82.Small_functor
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D82.t =>
         ret (match r with
              | D82.Small_functor x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D82.Speculatively_inlinable
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D82.t =>
         ret (match r with
              | D82.Speculatively_inlinable x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D82.Speculatively_inlinable_functor
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D82.t =>
         ret (match r with
              | D82.Speculatively_inlinable_functor x1 x2 x3 => Some (x1, x2,
                  x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D82.Recursive))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D82.Jsir_inlining_disabled))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D82.must_be_inlined p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D82.has_attribute_inline p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D82.cannot_be_inlined p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D83.Deleted
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D83.code_id_in_function_declaration =>
         ret (match r with
              | D83.Deleted x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D83.Code_id
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D83.code_id_in_function_declaration =>
         ret (match r with
              | D83.Code_id x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D83.free_names p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D84.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D84.print (F p) (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D84.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D84.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D84.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D84.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D84.Lmap.singleton (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D84.Lmap.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D84.Lmap.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D84.Lmap.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D84.Lmap.is_singleton (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D84.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D84.name p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D84.canonical_name p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D84.create (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D84.size_from_arity (F p) (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D85.hash (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D86.Always_inline))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D86.Available_inline))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D86.Never_inline))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D86.Unroll
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D86.t =>
         ret (match r with
              | D86.Unroll x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D86.Default_inline))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D87.Use_info.Expected_to_be_used))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D87.Use_info.Unused_because_of_call_site_decision))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D87.Use_info.Unused_because_function_unknown))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D87.Use_info.Jsir_inlining_disabled))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D87.Always_inlined
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D87.t =>
         ret (match r with
              | D87.Always_inlined x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D87.Hint_inlined))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D87.Forward_inlined))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D87.Never_inlined))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D87.Unroll
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D87.t =>
         ret (match r with
              | D87.Unroll x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D87.Default_inlined))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D87.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D87.with_use_info (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D87.forward_inlined p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D88.none))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D88.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D88.create (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D88.merge (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D88.rewrite (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D89.combine (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D89.threshold p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D90.Inlined))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D90.Unrolled))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D90.inlined_attribute_on_partial_application_msg
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D91.Relative.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D91.Relative.concat (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D91.Tracker.empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D91.Tracker.relative p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D91.Tracker.fundecl
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D91.Tracker.enter_inlined_apply
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D91.Tracker.inside_function p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D92.Pass.After_closure_conversion))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D92.Pass.Before_simplify))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D92.Pass.After_simplify))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D92.record_decision_at_call_site_for_known_function
           (F (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D92.record_decision_at_call_site_for_unknown_function
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D92.record_decision_at_function_definition
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D93.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D93.default p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D93.stub_depth p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D93.increment_depth (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D93.is_depth_exceeded p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D93.combine (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D93.with_arguments (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D93.arguments p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D94.inline
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D95.neg p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D95.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D95.sub (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D95.mul (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D95.div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D95.rem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D95.logand (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D95.logor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D95.logxor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D95.lognot p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D95.shift_left (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D95.shift_right (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D95.shift_right_logical (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D95.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Const.Descr.Naked_immediate
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Const.Descr.t =>
         ret (match r with
              | D98.Const.Descr.Naked_immediate x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Const.Descr.Tagged_immediate
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Const.Descr.t =>
         ret (match r with
              | D98.Const.Descr.Tagged_immediate x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Const.Descr.Naked_float32
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Const.Descr.t =>
         ret (match r with
              | D98.Const.Descr.Naked_float32 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Const.Descr.Naked_float
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Const.Descr.t =>
         ret (match r with
              | D98.Const.Descr.Naked_float x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Const.Descr.Naked_int8
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Const.Descr.t =>
         ret (match r with
              | D98.Const.Descr.Naked_int8 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Const.Descr.Naked_int16
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Const.Descr.t =>
         ret (match r with
              | D98.Const.Descr.Naked_int16 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Const.Descr.Naked_int32
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Const.Descr.t =>
         ret (match r with
              | D98.Const.Descr.Naked_int32 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Const.Descr.Naked_int64
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Const.Descr.t =>
         ret (match r with
              | D98.Const.Descr.Naked_int64 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Const.Descr.Naked_nativeint
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Const.Descr.t =>
         ret (match r with
              | D98.Const.Descr.Naked_nativeint x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Const.Descr.Naked_vec128
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Const.Descr.t =>
         ret (match r with
              | D98.Const.Descr.Naked_vec128 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Const.Descr.Naked_vec256
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Const.Descr.t =>
         ret (match r with
              | D98.Const.Descr.Naked_vec256 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Const.Descr.Naked_vec512
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Const.Descr.t =>
         ret (match r with
              | D98.Const.Descr.Naked_vec512 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Const.Descr.Naked_mask
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Const.Descr.t =>
         ret (match r with
              | D98.Const.Descr.Naked_mask x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D98.Const.Descr.Null))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Const.Descr.Poison
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Const.Descr.t =>
         ret (match r with
              | D98.Const.Descr.Poison x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D98.Rec_info_expr.Unrolling_state.Not_unrolling))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Rec_info_expr.Unrolling_state.Unrolling
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Rec_info_expr.Unrolling_state.t =>
         ret (match r with
              | D98.Rec_info_expr.Unrolling_state.Unrolling x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D98.Rec_info_expr.Unrolling_state.Do_not_unroll))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Rec_info_expr.Const
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Rec_info_expr.t =>
         ret (match r with
              | D98.Rec_info_expr.Const x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Rec_info_expr.Var
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Rec_info_expr.t =>
         ret (match r with
              | D98.Rec_info_expr.Var x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Rec_info_expr.Succ
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Rec_info_expr.t =>
         ret (match r with
              | D98.Rec_info_expr.Succ x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Rec_info_expr.Unroll_to
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Rec_info_expr.t =>
         ret (match r with
              | D98.Rec_info_expr.Unroll_to x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D98.Coercion.Id))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D98.Coercion.Change_depth
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D98.Coercion.t =>
         ret (match r with
              | D98.Coercion.Change_depth x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D99.filter_non_beneficial_decisions p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D100.Build_result
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D100.result => ret (D100.handler_env r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D100.result => ret (D100.extra_params_and_args
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D100.result => ret
      (D100.is_single_inlinable_use r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D100.result => ret (D100.escapes r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D100.compute_handler_env
           (F (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D101.Maybe_alloc_stack))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D101.Not_alloc_stack))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D101.Default_zero_alloc))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D101.Check
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D101.zero_alloc_attribute =>
         ret (match r with
              | D101.Check x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D101.Assume
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D101.zero_alloc_attribute =>
         ret (match r with
              | D101.Assume x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D101.Default_regalloc))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D101.Regalloc
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D101.regalloc_attribute =>
         ret (match r with
              | D101.Regalloc x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D101.Default_regalloc_params))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D101.Regalloc_params
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D101.regalloc_param_attribute =>
         ret (match r with
              | D101.Regalloc_params x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D103.Definition_.Code
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D103.Definition_.descr_ =>
         ret (match r with
              | D103.Definition_.Code x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D103.Definition_.Set_of_closures
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D103.Definition_.descr_ =>
         ret (match r with
              | D103.Definition_.Set_of_closures x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D103.Definition_.Block_like
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D103.Definition_.descr_ =>
         ret (match r with
              | D103.Definition_.Block_like x1 x2 x3 x4 => Some (x1, x2, x3,
                  x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.Definition_.descr p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.Definition_.defining_expr p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.Definition_.typing_env p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.Definition_.code (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D103.Definition_.set_of_closures
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D103.Definition_.block_like
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.Definition_.bound_static p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.Definition_.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.Definition_.symbol_projections p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D103.create_block_like
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D103.create_set_of_closures
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.create_code (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.create_definition p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.definitions p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.bound_static p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.defining_exprs p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.types_of_symbols p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.symbol_projections p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.concat p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.is_fully_static p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.all_defined_symbols p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.free_names_of_defining_exprs p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D103.apply_projection (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D104.empty))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D104.Build_sort_result
           p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D104.sort_result => ret (D104.innermost_first
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D104.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D104.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D104.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D104.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D104.singleton_list_of_constants p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D104.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D104.all_defined_symbols p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D104.sort p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@L0.Has_loop
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : L0.component =>
         ret (match r with
              | L0.Has_loop x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@L0.No_loop
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : L0.component =>
         ret (match r with
              | L0.No_loop x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         L0.stable_connected_components_sorted_from_roots_to_leaf
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D106.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D106.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D106.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D106.length p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D106.new_param (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D106.rename p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D106.args (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D106.bound_parameters p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D107.cold))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D108.to_string p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D109.length (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D109.compare_lengths (dEl A) (dEl B) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D109.compare_length_with (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D109.hd (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D109.tl (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D109.nth (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D109.rev (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D109.rev_append (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D109.concat (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D109.split (dEl A) (dEl B) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D109.combine (dEl A) (dEl B) (F p) (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D111.prerr_warning (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D112.Always_loopify))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D112.Never_loopify))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D112.Already_loopified))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D112.Default_loopify_and_tailrec))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D112.Default_loopify_and_not_tailrec))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D112.should_loopify p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D113.Do_not_loopify))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D113.Loopify
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D113.t =>
         ret (match r with
              | D113.Loopify x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D113.do_not_loopify))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D113.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D113.loopify p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D114.Stdlib.List.split_at (dEl A) (F p) (S p)))
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun p => D114.Sexp.d (F (F p)) (S (F p)) (S p))
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun p => D114.Sexp.b (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D114.Sexp.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D115.Mutable))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D115.Immutable))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D115.Immutable_unique))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D115.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D116.create
           (F (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D116.make_result p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D116.pp_node (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D117.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D117.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D117.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.Map.Set_.get_singleton p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.mem (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.singleton (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.remove (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.union_left_biased (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.union_right_biased (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.min_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.min_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.max_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.max_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.choose_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.split (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.find_opt (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.find_or_null (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D117.Map.subset_domain (dEl A) (dEl B) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D117.Map.diff_domains (dEl A) (dEl B) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D117.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D117.Map.get_singleton (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.var p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.symbol p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.set_of_var_set p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D117.set_of_symbol_set p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D118.Normal))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D118.Phantom))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D118.In_types))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D118.normal))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D118.in_types))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D118.phantom))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D118.Or_absent.Absent))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D118.Or_absent.Present
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D118.Or_absent.t =>
         ret (match r with
              | D118.Or_absent.Present x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D118.Or_absent.absent))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D118.is_normal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D118.is_phantom p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D118.can_be_in_terms p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D118.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D118.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D118.Or_absent.present p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D118.Or_absent.is_present p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D118.Or_absent.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D118.Or_absent.compare_partial_order
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D118.Or_absent.join_in_terms (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D119.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.count_continuation (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D119.continuation_is_applied_with_traps
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.count_variable_normal_mode (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.singleton_variable (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.add_variable (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.add_symbol (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.add_name (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D119.add_value_slot_in_projection
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.create_variables (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.inter_domain_is_non_empty (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.no_variables p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.no_continuations p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.symbols p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.code_ids p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.code_ids_and_newer_version_of_code_ids p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.without_names_or_continuations p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.mem_var (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.mem_name (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.value_slot_is_used_or_imported (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.remove_var (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.remove_code_id_or_symbol (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.remove_continuation (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.greatest_name_mode_var (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D119.downgrade_occurrences_at_strictly_greater_name_mode
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D119.increase_counts p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D120.Prim_rewrite.Remove_prim))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D120.Prim_rewrite.Invalid
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D120.Prim_rewrite.t =>
         ret (match r with
              | D120.Prim_rewrite.Invalid x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D120.Prim_rewrite.Replace_by_binding
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D120.Prim_rewrite.t =>
         ret (match r with
              | D120.Prim_rewrite.Replace_by_binding x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D120.Prim_rewrite.remove_prim))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D120.Prim_rewrite
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D120.t =>
         ret (match r with
              | D120.Prim_rewrite x1 => Some x1
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D120.Prim_rewrite.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D120.Prim_rewrite.invalid p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D120.Prim_rewrite.replace_by_binding
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D120.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D120.prim_rewrite p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D121.Map.empty (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D121.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D121.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D121.create p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.code_metadata p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.code_id p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.newer_version_of p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.params_arity p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.param_modes p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.first_complex_local_param p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.result_arity p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.result_types p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.result_mode p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.stub p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.inline p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.zero_alloc_attribute p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.poll_attribute p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.regalloc_attribute p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.regalloc_param_attribute p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.cold p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.is_a_functor p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.is_opaque p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.recursive p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.cost_metrics p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.inlining_arguments p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.dbg p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.is_tupled p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.is_my_closure_used p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.inlining_decision p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.absolute_history p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.relative_history p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.loopify p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.function_slot_size p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.create_with_metadata (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.apply_renaming (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D122.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D123.Build_t
           (F (F (F (F (F (F p))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D123.t => ret (D123.cont r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D123.t => ret (D123.params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D123.t => ret (D123.lifted_params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D123.t => ret (D123.handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D123.t => ret (D123.is_exn_handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D123.t => ret (D123.can_be_lifted r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D123.t => ret (D123.is_cold r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D123.create
           (F (F (F (F (F (F p))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D123.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D123.with_handler (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D123.rename_params p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D123.with_can_be_lifted (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D124.Zero))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D124.One))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D124.More_than_one))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_tagged_immediates.Num.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_tagged_immediates.Num.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D125.For_tagged_immediates.Num.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_tagged_immediates.Num.Pair.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_tagged_immediates.Num.Pair.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D125.For_tagged_immediates.Num.Pair.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_tagged_immediates.standard_int_or_float_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_tagged_immediates.standard_int_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_naked_immediates.Num.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_naked_immediates.Num.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D125.For_naked_immediates.Num.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_naked_immediates.Num.Pair.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_naked_immediates.Num.Pair.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D125.For_naked_immediates.Num.Pair.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_naked_immediates.standard_int_or_float_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_naked_immediates.standard_int_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D125.For_float32s.Num.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_float32s.Num.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D125.For_float32s.Num.Map.empty
         (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_float32s.Num.Pair.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_float32s.Num.Pair.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D125.For_float32s.Num.Pair.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_float32s.standard_int_or_float_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_float32s.boxable_number_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D125.For_floats.Num.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_floats.Num.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D125.For_floats.Num.Map.empty
         (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_floats.Num.Pair.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_floats.Num.Pair.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D125.For_floats.Num.Pair.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_floats.standard_int_or_float_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_floats.boxable_number_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D125.For_int8s.Num.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D125.For_int8s.Num.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D125.For_int8s.Num.Map.empty (dEl
         A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int8s.Num.Pair.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int8s.Num.Pair.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D125.For_int8s.Num.Pair.Map.empty
         (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int8s.standard_int_or_float_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D125.For_int8s.standard_int_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D125.For_int16s.Num.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int16s.Num.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D125.For_int16s.Num.Map.empty
         (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int16s.Num.Pair.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int16s.Num.Pair.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D125.For_int16s.Num.Pair.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int16s.standard_int_or_float_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D125.For_int16s.standard_int_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D125.For_int32s.Num.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int32s.Num.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D125.For_int32s.Num.Map.empty
         (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int32s.Num.Pair.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int32s.Num.Pair.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D125.For_int32s.Num.Pair.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int32s.standard_int_or_float_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D125.For_int32s.standard_int_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int32s.boxable_number_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D125.For_int64s.Num.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int64s.Num.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D125.For_int64s.Num.Map.empty
         (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int64s.Num.Pair.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int64s.Num.Pair.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D125.For_int64s.Num.Pair.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int64s.standard_int_or_float_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D125.For_int64s.standard_int_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_int64s.boxable_number_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_nativeints.Num.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_nativeints.Num.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D125.For_nativeints.Num.Map.empty
         (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_nativeints.Num.Pair.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_nativeints.Num.Pair.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D125.For_nativeints.Num.Pair.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_nativeints.standard_int_or_float_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_nativeints.standard_int_kind))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D125.For_nativeints.boxable_number_kind))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.T.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.T.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.T.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.singleton
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.choose_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.to_string
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.union_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.is_empty
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.cardinal
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.elements
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.min_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.max_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.choose
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.choose_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.of_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.to_string
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.union_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.is_empty (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.mem (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.cardinal (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.bindings (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.min_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.max_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_tagged_immediates.Num.Map.choose
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.choose_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.find (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_tagged_immediates.Num.Map.of_list
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_tagged_immediates.Num.Map.keys (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_tagged_immediates.Num.Map.data (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.get_singleton (dEl A)
            p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.T.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Pair.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.T.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.T.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Pair.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.is_empty
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.cardinal
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.elements
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.min_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.max_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.choose
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.choose_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.of_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.to_string
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.union_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.is_empty
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.cardinal
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.elements
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.min_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.max_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.choose
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.choose_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.of_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.to_string
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.union_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.is_empty (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.mem (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.cardinal (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.bindings (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.min_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.max_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.choose (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.choose_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.find (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.of_list (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.keys (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.data (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.inter_domain_is_non_empty
              (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.get_singleton (dEl A)
            p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.cross_product
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.zero p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.minus_one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.sub (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.mul (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.mod_ (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.to_const p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.to_immediate
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.to_naked_float32
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.to_naked_float
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.to_naked_int8 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.to_naked_int16
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.to_naked_int32
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.to_naked_int64
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.to_naked_nativeint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.and_ (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.or_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.xor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.not_ p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.unsigned_div
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.unsigned_mod
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.shift_left
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.shift_right
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.shift_right_logical
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.swap_byte_endianness
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.neg p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.compare_unsigned
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.unboxed_prover
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.this_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.these_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_tagged_immediates.term_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.T.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.T.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.T.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.equal (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.print (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.choose_opt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.union_list
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.is_empty
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.cardinal
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.elements
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.min_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.max_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Map.Set_.choose
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.choose_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.of_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.to_string
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.union_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_naked_immediates.Num.Map.is_empty
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.mem (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_naked_immediates.Num.Map.cardinal
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_naked_immediates.Num.Map.bindings
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.min_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.max_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_naked_immediates.Num.Map.choose (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.choose_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.find (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_naked_immediates.Num.Map.of_list
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_naked_immediates.Num.Map.keys (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_naked_immediates.Num.Map.data (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.get_singleton (dEl A)
            p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.T.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Pair.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.T.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.T.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Pair.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.is_empty
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.cardinal
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.elements
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.min_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.max_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.choose
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.choose_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.of_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.to_string
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.union_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.is_empty
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.cardinal
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.elements
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.min_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.max_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.choose
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.choose_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.of_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.to_string
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.union_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.is_empty (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.mem (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.cardinal (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.bindings (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.min_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.max_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.choose (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.choose_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.find (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.of_list (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.keys (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.data (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.inter_domain_is_non_empty
              (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.get_singleton (dEl A)
            p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.cross_product
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.zero p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.minus_one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.sub (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.mul (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.mod_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.to_const p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.to_immediate
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.to_naked_float32
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.to_naked_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.to_naked_int8 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.to_naked_int16 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.to_naked_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.to_naked_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.to_naked_nativeint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.and_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.or_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.xor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.not_ p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.unsigned_div
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.unsigned_mod
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.shift_left
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.shift_right
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.shift_right_logical
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.swap_byte_endianness
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.neg p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.compare_unsigned
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.unboxed_prover
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.this_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.these_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_naked_immediates.term_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.disjoint (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.diff (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.find (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.get_singleton p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.mem (dEl A) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.remove (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.min_binding (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.min_binding_opt
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.max_binding (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.max_binding_opt
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.choose_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.split (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.find (dEl A) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.get_singleton (dEl
         A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.T.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.mem (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.add (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.get_singleton
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.singleton
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.choose_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.to_string
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.union_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.is_empty (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.mem (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.cardinal (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.bindings (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.min_binding
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.max_binding
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.choose (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.choose_opt
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.find (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.of_list (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.get_singleton (dEl A)
            p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.cross_product (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.zero p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.minus_one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.sub (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.mul (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.mod_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.to_const p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.to_immediate (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.to_naked_float32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.to_naked_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.to_naked_int8 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.to_naked_int16 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.to_naked_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.Num.to_naked_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.to_naked_nativeint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.unboxed_prover (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.this_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.these_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.term_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.this_boxed (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.these_boxed (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_float32s.box (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.remove (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.subset (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.get_singleton p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.mem (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.remove (dEl A) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.min_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.min_binding_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.max_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.max_binding_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.choose_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.split (dEl A) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.find (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.find_opt (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.get_singleton (dEl A)
         p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.union (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.inter (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.equal (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.split (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.print (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.min_elt_opt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.max_elt_opt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.is_empty (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.mem (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.cardinal (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.bindings (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.min_binding (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.max_binding (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.choose_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.find (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.get_singleton
         (dEl A)
         p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.cross_product (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.zero p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.minus_one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.sub (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.mul (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.mod_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.to_const p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.to_immediate (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.to_naked_float32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.to_naked_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.to_naked_int8 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.to_naked_int16 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.to_naked_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.Num.to_naked_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.to_naked_nativeint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.unboxed_prover (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.this_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.these_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.term_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.this_boxed (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.these_boxed (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_floats.box (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.diff_shared (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.compare (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.get_singleton p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.mem (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.singleton (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.remove (dEl A) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.min_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.min_binding_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.max_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.max_binding_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.choose_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.split (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.find (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.find_opt (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.get_singleton (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.remove (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.subset (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.mem (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.min_binding (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.max_binding (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.choose_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.find (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.get_singleton
         (dEl A)
         p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.cross_product (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.zero p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.minus_one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.sub (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.mul (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.mod_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.to_const p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.to_immediate (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.to_naked_float32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.to_naked_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.to_naked_int8 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.to_naked_int16 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.to_naked_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.to_naked_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.to_naked_nativeint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.and_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.or_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.xor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.not_ p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.unsigned_div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.unsigned_mod (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.shift_left (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.shift_right (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.shift_right_logical
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.swap_byte_endianness p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.neg p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.Num.compare_unsigned (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.unboxed_prover (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.this_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.these_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int8s.term_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.remove (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.subset (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.get_singleton p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.mem (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.remove (dEl A) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.min_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.min_binding_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.max_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.max_binding_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.choose_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.split (dEl A) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.find (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.find_opt (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.get_singleton (dEl A)
         p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.union (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.inter (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.equal (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.split (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.print (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.min_elt_opt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.max_elt_opt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.is_empty (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.mem (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.cardinal (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.bindings (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.min_binding (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.max_binding (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.choose_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.find (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.get_singleton
         (dEl A)
         p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.cross_product (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.zero p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.minus_one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.sub (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.mul (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.mod_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.to_const p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.to_immediate (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.to_naked_float32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.to_naked_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.to_naked_int8 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.to_naked_int16 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.to_naked_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.to_naked_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.to_naked_nativeint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.and_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.or_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.xor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.not_ p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.unsigned_div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.unsigned_mod (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.shift_left (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.shift_right (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.shift_right_logical
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.swap_byte_endianness p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.Num.neg p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.compare_unsigned
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.unboxed_prover (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.this_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.these_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int16s.term_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.remove (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.subset (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.get_singleton p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.mem (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.remove (dEl A) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.min_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.min_binding_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.max_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.max_binding_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.choose_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.split (dEl A) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.find (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.find_opt (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.get_singleton (dEl A)
         p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.union (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.inter (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.equal (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.split (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.print (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.min_elt_opt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.max_elt_opt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.is_empty (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.mem (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.cardinal (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.bindings (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.min_binding (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.max_binding (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.choose_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.find (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.get_singleton
         (dEl A)
         p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.cross_product (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.zero p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.minus_one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.sub (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.mul (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.mod_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.to_const p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.to_immediate (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.to_naked_float32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.to_naked_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.to_naked_int8 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.to_naked_int16 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.to_naked_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.to_naked_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.to_naked_nativeint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.and_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.or_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.xor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.not_ p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.unsigned_div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.unsigned_mod (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.shift_left (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.shift_right (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.shift_right_logical
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.swap_byte_endianness p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.Num.neg p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.compare_unsigned
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.unboxed_prover (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.this_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.these_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.term_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.this_boxed (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.these_boxed (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int32s.box (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.remove (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.subset (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.get_singleton p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.mem (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.remove (dEl A) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.min_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.min_binding_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.max_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.max_binding_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.choose_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.split (dEl A) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.find (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.find_opt (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.get_singleton (dEl A)
         p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.union (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.inter (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.equal (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.split (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.print (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.min_elt_opt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.max_elt_opt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.is_empty (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.mem (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.cardinal (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.bindings (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.min_binding (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.max_binding (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.choose_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.find (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.get_singleton
         (dEl A)
         p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.cross_product (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.zero p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.minus_one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.sub (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.mul (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.mod_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.to_const p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.to_immediate (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.to_naked_float32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.to_naked_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.to_naked_int8 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.to_naked_int16 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.to_naked_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.to_naked_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.to_naked_nativeint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.and_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.or_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.xor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.not_ p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.unsigned_div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.unsigned_mod (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.shift_left (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.shift_right (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.shift_right_logical
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.swap_byte_endianness p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.Num.neg p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.compare_unsigned
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.unboxed_prover (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.this_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.these_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.term_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.this_boxed (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.these_boxed (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_int64s.box (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.remove (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.subset (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.mem (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.min_binding (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.max_binding (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.choose_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.find (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.get_singleton
         (dEl A)
         p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.T.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.T.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.T.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.min_elt_opt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.max_elt_opt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.is_empty
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.cardinal
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.elements
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Map.Set_.min_elt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Map.Set_.max_elt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.choose_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Map.Set_.of_list
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.to_string
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.union_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Pair.Map.is_empty
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.mem (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Pair.Map.cardinal
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Pair.Map.bindings
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.min_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.max_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Pair.Map.choose (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.choose_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.find (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Pair.Map.of_list (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Pair.Map.keys (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Pair.Map.data (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.get_singleton (dEl A)
            p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.cross_product
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.zero p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.minus_one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.sub (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.mul (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.mod_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.to_const p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.to_immediate
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.to_naked_float32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.to_naked_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.to_naked_int8 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.to_naked_int16 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.to_naked_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.to_naked_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.to_naked_nativeint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.and_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.or_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.xor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.not_ p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.unsigned_div
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.unsigned_mod
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.shift_left (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.shift_right (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.shift_right_logical
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.swap_byte_endianness p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.Num.neg p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.compare_unsigned
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.unboxed_prover (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.this_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.these_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.term_unboxed p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.this_boxed (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.these_boxed (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D125.For_nativeints.box (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D126.For_int8s.Num.Pair.create_from_cross_product
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D126.For_int16s.Num.Pair.create_from_cross_product
           (F p)
           (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D127.Int.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int8.zero))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int8.one))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int8.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int8.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D127.Int8.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int16.zero))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int16.one))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int16.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int16.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D127.Int16.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int32.zero))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int32.one))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int32.minus_one))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int32.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int32.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D127.Int32.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int64.zero))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int64.one))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int64.minus_one))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int64.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Int64.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D127.Int64.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D127.Float_by_bit_pattern.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D127.Float_by_bit_pattern.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D127.Float_by_bit_pattern.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Float_by_bit_pattern.one))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Float_by_bit_pattern.zero))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D127.Float_by_bit_pattern.minus_one))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D127.Float_by_bit_pattern.Pair.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D127.Float_by_bit_pattern.Pair.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D127.Float_by_bit_pattern.Pair.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D127.Float32_by_bit_pattern.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D127.Float32_by_bit_pattern.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D127.Float32_by_bit_pattern.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Float32_by_bit_pattern.one))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D127.Float32_by_bit_pattern.zero))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D127.Float32_by_bit_pattern.minus_one))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D127.Float32_by_bit_pattern.Pair.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (D127.Float32_by_bit_pattern.Pair.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D127.Float32_by_bit_pattern.Pair.Map.empty (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int.Map.find_or_null (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int.Map.add (dEl A) (F (F p)) (S (F p))
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int.Map.max_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int.Map.find_opt (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.of_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.to_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.unsigned_to_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.to_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.of_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int8.Map.Set_.get_singleton p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.mem (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.add (dEl A) (F (F p)) (S (F p)) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.singleton (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.remove (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.union_left_biased (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.union_right_biased (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.min_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.min_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.max_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.max_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.choose_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.split (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.find_opt (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.find_or_null (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.subset_domain (dEl A) (dEl B)
         (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.diff_domains (dEl A) (dEl B) (F
         p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Int8.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int8.Map.get_singleton (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.of_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.to_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.unsigned_to_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.to_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.of_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int16.Map.Set_.get_singleton p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.mem (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.add (dEl A) (F (F p)) (S (F
         p)) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.singleton (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.remove (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.union_left_biased (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Int16.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.min_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.min_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.max_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.max_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.choose_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.split (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.find_opt (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.find_or_null (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.subset_domain (dEl A) (dEl B)
         (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.diff_domains (dEl A) (dEl B)
         (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Int16.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int16.Map.get_singleton (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.unsigned_div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.rem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.unsigned_rem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.logand (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.logor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.logxor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.lognot p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.shift_left (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.shift_right (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.shift_right_logical (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.of_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.to_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.of_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.to_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int32.Map.Set_.get_singleton p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.mem (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.add (dEl A) (F (F p)) (S (F
         p)) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.singleton (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.remove (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.union_left_biased (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Int32.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.min_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.min_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.max_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.max_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.choose_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.split (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.find_opt (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.find_or_null (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.subset_domain (dEl A) (dEl B)
         (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.diff_domains (dEl A) (dEl B)
         (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Int32.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int32.Map.get_singleton (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.mul (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.unsigned_div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.rem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.unsigned_rem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.logand (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.logor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.logxor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.lognot p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.shift_left (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.shift_right (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.shift_right_logical (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.of_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.to_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.of_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.to_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.of_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.to_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Int64.Map.Set_.get_singleton p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.mem (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.add (dEl A) (F (F p)) (S (F
         p)) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.singleton (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.remove (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.union_left_biased (dEl A) (F
         p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Int64.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.min_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.min_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.max_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.max_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.choose_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.split (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.find_opt (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.find_or_null (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.subset_domain (dEl A) (dEl B)
         (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.diff_domains (dEl A) (dEl B)
         (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Int64.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Int64.Map.get_singleton (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.T.compare (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.diff (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.find (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Map.Set_.choose_opt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Map.Set_.union_list
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float_by_bit_pattern.Map.is_empty (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.mem (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float_by_bit_pattern.Map.cardinal (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float_by_bit_pattern.Map.bindings (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float_by_bit_pattern.Map.min_binding
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float_by_bit_pattern.Map.max_binding
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float_by_bit_pattern.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float_by_bit_pattern.Map.choose_opt (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.find (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float_by_bit_pattern.Map.of_list (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float_by_bit_pattern.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float_by_bit_pattern.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Map.get_singleton (dEl A)
            p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.create p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.of_bits p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.to_bits p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.of_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.of_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.to_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.is_either_zero p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.is_any_nan p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.IEEE_semantics.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.IEEE_semantics.sub
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.IEEE_semantics.mul
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.IEEE_semantics.div
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.IEEE_semantics.mod_
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.IEEE_semantics.neg p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.IEEE_semantics.abs p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.IEEE_semantics.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.IEEE_semantics.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.T.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Pair.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.T.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.T.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Pair.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Pair.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Pair.Set_.singleton
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Pair.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Pair.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Pair.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Pair.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Pair.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.choose_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Pair.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float_by_bit_pattern.Pair.Set_.to_string
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.union_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.is_empty
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.cardinal
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.elements
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.min_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.max_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.choose
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.choose_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.of_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.to_string
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.union_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.Pair.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.is_empty (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.mem (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.cardinal (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.bindings (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.min_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.max_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float_by_bit_pattern.Pair.Map.choose
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.choose_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.find (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float_by_bit_pattern.Pair.Map.of_list
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float_by_bit_pattern.Pair.Map.keys (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float_by_bit_pattern.Pair.Map.data (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float_by_bit_pattern.Pair.Map.get_singleton (dEl A)
            p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float_by_bit_pattern.cross_product
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.T.equal (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.T.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.T.print (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.compare (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Map.Set_.is_empty
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Map.Set_.cardinal
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Map.Set_.elements
      p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.choose_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.to_string
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.union_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float32_by_bit_pattern.Map.is_empty (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.mem (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float32_by_bit_pattern.Map.cardinal (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float32_by_bit_pattern.Map.bindings (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.min_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.max_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float32_by_bit_pattern.Map.choose (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float32_by_bit_pattern.Map.choose_opt
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.find (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float32_by_bit_pattern.Map.of_list (dEl
         A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float32_by_bit_pattern.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float32_by_bit_pattern.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Map.get_singleton (dEl A)
            p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.create p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.of_bits p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.to_bits p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.of_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.of_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.to_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.is_either_zero p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.is_any_nan p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.IEEE_semantics.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.IEEE_semantics.sub
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.IEEE_semantics.mul
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.IEEE_semantics.div
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.IEEE_semantics.mod_
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.IEEE_semantics.neg
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.IEEE_semantics.abs
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.IEEE_semantics.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.IEEE_semantics.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.T.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Pair.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.T.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.T.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Pair.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.is_empty
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.cardinal
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.elements
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Pair.Set_.min_elt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Pair.Set_.max_elt
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Pair.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.choose_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D127.Float32_by_bit_pattern.Pair.Set_.of_list
      p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.to_string
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.union_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.is_empty
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.mem
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.add
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.singleton
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.remove
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.union
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.union_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.union_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.inter
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.disjoint
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.diff
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.diff_sharing
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.diff_shared
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.compare
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.equal
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.subset
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.cardinal
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.elements
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.min_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.min_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.max_elt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.max_elt_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.choose
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.choose_opt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.split
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.find
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.of_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.print
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.to_string
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.union_list
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.Pair.Map.Set_.get_singleton
           p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.is_empty (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.mem (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.singleton (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.remove (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.cardinal (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.bindings (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.min_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.min_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.max_binding (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.max_binding_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.choose (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.choose_opt (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.split (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.find (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.find_opt (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.of_list (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float32_by_bit_pattern.Pair.Map.keys
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D127.Float32_by_bit_pattern.Pair.Map.data
         (dEl A)
         p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.inter_domain_is_non_empty
              (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D127.Float32_by_bit_pattern.Pair.Map.get_singleton (dEl A)
            p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D127.Float32_by_bit_pattern.cross_product
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D128.create
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D128.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D128.id p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D128.use_kind p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D128.arg_types p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D128.env_at_use p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D128.mark_non_inlinable p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D129.Build_t
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D129.t => ret (D129.params r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D129.t => ret (D129.handler r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D129.t => ret (D129.is_cold r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D129.create (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D129.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D129.with_handler (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D130.make_optimistic_decision
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D131.value (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D131.get (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D131.is_none (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D131.is_some (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D132.Ok (dEl A)
            p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : D132.t (dEl A) =>
          ret (match r with
               | D132.Ok x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D132.Bottom (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D133.Finite (dEl A)
            p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : D133.t (dEl A) =>
          ret (match r with
               | D133.Finite x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D133.Infinity (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D134.Ok (dEl A)
            p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : D134.t (dEl A) =>
          ret (match r with
               | D134.Ok x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D134.Invalid (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D135.Null (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D135.This (dEl A)
            p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : D135.t (dEl A) =>
          ret (match r with
               | D135.This x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D135.null (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D135.this (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D135.of_option (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D136.Known (dEl A)
            p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : D136.t (dEl A) =>
          ret (match r with
               | D136.Known x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D136.Unknown (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D137.Unknown (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D137.Ok (dEl A)
            p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : D137.t (dEl A) =>
          ret (match r with
               | D137.Ok x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D137.Bottom (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D138.Const (dEl A)
            p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : D138.t (dEl A) =>
          ret (match r with
               | D138.Const x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D138.Var (dEl A)
            (F p)
            (S p))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : D138.t (dEl A) =>
          ret (match r with
               | D138.Var x1 x2 => Some (x1, x2)
               | _ => None
               end)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D138.free_names (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D139.Recursive
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D139.t =>
         ret (match r with
              | D139.Recursive x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D139.Non_recursive
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D139.t =>
         ret (match r with
              | D139.Non_recursive x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D139.create_recursive
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D139.create_non_recursive p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D139.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D139.bound_continuations p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D139.can_be_lifted p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D139.add_params_to_lift (F p) (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D140.Extra_options.symbol (dEl A)
            (F (F (F (F p))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D142.Default))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D142.Error))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D143.get_raw_backtrace p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D143.raise_with_backtrace (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D144.sprintf0 p)
  ).
Check (fun c : call =>
(exists (A1 : dcode),
     c = mk_call _ _ (fun p => @D144.sprintf1 (dEl A1) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 : dcode),
     c = mk_call _ _ (fun p => @D144.sprintf2 (dEl A1) (dEl A2) (F (F p)) (S
         (F p)) (S
         p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 : dcode),
     c = mk_call _ _
       (fun p =>
          @D144.sprintf3 (dEl A1) (dEl A2) (dEl A3)
            (F (F (F p)))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 : dcode),
     c = mk_call _ _
       (fun p =>
          @D144.sprintf4 (dEl A1) (dEl A2) (dEl A3) (dEl A4)
            (F (F (F (F p))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 A5 : dcode),
     c = mk_call _ _
       (fun p =>
          @D144.sprintf5 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5)
            (F (F (F (F (F p)))))
            (S (F (F (F (F p)))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 A5 A6 : dcode),
     c = mk_call _ _
       (fun p =>
          @D144.sprintf6 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl A6)
            (F (F (F (F (F (F p))))))
            (S (F (F (F (F (F p))))))
            (S (F (F (F (F p)))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A1 A2 A3 A4 A5 A6 A7 : dcode),
     c = mk_call _ _
       (fun p =>
          @D144.sprintf7 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 : dcode),
     c = mk_call _ _
       (fun p =>
          @D144.sprintf8 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 : dcode),
     c = mk_call _ _
       (fun p =>
          @D144.sprintf9 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 : dcode),
     c = mk_call _ _
       (fun p =>
          @D144.sprintf10 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10)
            (F (F (F (F (F (F (F (F (F (F p))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 : dcode),
     c = mk_call _ _
       (fun p =>
          @D144.sprintf11 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 : dcode),
     c = mk_call _ _
       (fun p =>
          @D144.sprintf12 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 : dcode),
     c = mk_call _ _
       (fun p =>
          @D144.sprintf13 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13)
            (F (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 : dcode),
     c = mk_call _ _
       (fun p =>
          @D144.sprintf14 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13) (dEl A14)
            (F (F (F (F (F (F (F (F (F (F (F (F (F (F p))))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 : dcode),
     c = mk_call _ _
       (fun p =>
          @D144.sprintf15 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13) (dEl A14) (dEl A15)
            (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))))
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
(exists (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 : dcode),
     c = mk_call _ _
       (fun p =>
          @D144.sprintf16 (dEl A1) (dEl A2) (dEl A3) (dEl A4) (dEl A5) (dEl
              A6) (dEl A7) (dEl A8) (dEl A9) (dEl A10) (dEl A11) (dEl A12)
                  (dEl A13) (dEl A14) (dEl A15)
              (dEl A16)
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
c = mk_call _ _ (fun p => D146.Counters.create p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D146.Counters.incr (F p) (S p))
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D147.Empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D147.create (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D147.add (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D147.push (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D147.take (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D147.pop (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D147.is_empty (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D148.term_not_rebuilt))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D148.Unique_continuation_handlers.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D148.print (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D148.to_expr (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D148.to_apply_cont p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D148.is_cold p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D148.mark_as_cold p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D148.can_be_removed_as_invalid (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D148.create_let
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D148.create_apply (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D148.create_apply_cont (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D148.Function_params_and_body.create
           (F (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D148.Function_params_and_body.to_function_params_and_body
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D148.Function_params_and_body.is_my_closure_used
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D148.Continuation_handler.print
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D148.Continuation_handler.create
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D148.create_non_recursive_let_cont
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D148.create_non_recursive_let_cont'
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D148.create_non_recursive_let_cont_without_free_names
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D148.create_recursive_let_cont
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D148.create_switch (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D148.create_invalid p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D148.bind_no_simplification
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D148.Unique_continuation_handlers.add (dEl A)
            (F (F (F (F (F (F p))))))
            (S (F (F (F (F (F p))))))
            (S (F (F (F (F p)))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D148.Unique_continuation_handlers.find_opt (dEl A)
            (F (F (F (F (F p)))))
            (S (F (F (F (F p)))))
            (S (F (F (F p))))
            (S (F (F p)))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @L1.create (dEl A)
            p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @L1.find (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @L1.replace (dEl A)
            (F (F p))
            (S (F p))
            (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D150.Group.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.cost_metrics p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_code' p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D150.create_block
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D150.create_boxed_float32
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D150.create_boxed_float
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D150.create_boxed_int32
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D150.create_boxed_int64
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D150.create_boxed_nativeint
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D150.create_boxed_vec128
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D150.create_boxed_vec256
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D150.create_boxed_vec512
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D150.create_boxed_mask
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_immutable_float_block (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_immutable_float_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_immutable_float32_array (F p) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_immutable_int_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_immutable_int8_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_immutable_int16_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_immutable_int32_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_immutable_int64_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D150.create_immutable_nativeint_array
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_immutable_vec128_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_immutable_vec256_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_immutable_vec512_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_immutable_mask_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_immutable_value_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_empty_array (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.create_immutable_string (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.is_block p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.is_set_of_closures p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.is_code p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.is_fully_static p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.make_code_deleted (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.to_const p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.Group.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.Group.create p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.Group.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.Group.cost_metrics p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.Group.to_named p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D150.Group.pieces_of_code_including_those_not_rebuilt
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.Group.pieces_of_code_for_cmx p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.Group.to_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.Group.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D150.Group.concat (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D151.initial))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D151.unknown))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D151.do_not_inline))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D151.Unrolling_state.unrolling p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D151.const (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D151.var p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D151.succ p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D151.unroll_to (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D151.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D152.Non_recursive))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D152.Recursive))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.untagged_const_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.const_zero p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.const_poison (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.naked_immediate p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.tagged_immediate p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.naked_float32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.naked_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.naked_int8 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.naked_int16 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.naked_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.naked_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.naked_nativeint p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.descr p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.is_naked_immediate p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.is_tagged_immediate p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.is_naked_float32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.is_naked_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.is_naked_int8 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.is_naked_int16 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.is_naked_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.is_naked_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.is_naked_nativeint p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.is_naked_vec128 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.is_naked_vec256 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.is_naked_vec512 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.is_naked_mask p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.is_poison p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.of_int_of_kind (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D153.kind p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D156.try_to_reify
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D157.zero))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D157.call))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D157.branch))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D157.alloc))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D157.direct_call_of_indirect))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D157.updated_direct_call))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D157.specialized_poly_compare))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D157.prim p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D157.op_plus (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D157.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D158.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D158.compose (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D158.add_variable (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D159.first_pass))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D159.Still_recording (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D159.Replayed (dEl A)
            p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : D159.replay_result (dEl A) =>
          ret (match r with
               | D159.Replayed x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D159.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D159.replay (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D159.define_variable (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D159.define_continuations
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D159.record_inlining_decision
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D159.must_inline p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D159.replay_variable_mapping p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D159.replay_continuation_mapping p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D159.replay_inlining_decision p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D160.create (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D160.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D161.Signedness.Signed))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D161.Signedness.Unsigned))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D162.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D162.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D162.print (F p) (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D162.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D162.Map.split (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D162.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D162.prev p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D162.next p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D164.function_decls p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D164.value_slots p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D165.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D165.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.Set_.get_singleton p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D165.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D165.Map.mem (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D165.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D165.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D165.Map.find_opt (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D165.Map.find_or_null (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D165.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.name p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.var p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.symbol p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.const p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.coercion p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.with_coercion (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.apply_coercion_exn (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.without_coercion p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.must_be_var p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.must_be_const p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.const_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.untagged_const_bool (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.untagged_const_true p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.untagged_const_false p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.const_zero p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.untagged_const_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.const_unit p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D165.const_int_of_kind
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.is_const p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.kind p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.List.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.List.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.With_debuginfo.create (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.With_debuginfo.simple p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.With_debuginfo.dbg p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D165.With_debuginfo.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D166.Arms_tuple
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D166.arms_tuple =>
         ret (match r with
              | D166.Arms_tuple x1 x2 x3 x4 x5 => Some (x1, x2, x3, x4, x5)
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D166.Build_simplified_defining_expr
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_defining_expr => ret
      (D166.bindings_to_place r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_defining_expr => ret
      (D166.removed_operations r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_defining_expr => ret
      (D166.lifted_constants_from_defining_expr r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_defining_expr => ret
      (D166.at_unit_toplevel r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_defining_expr => ret
      (D166.closure_info r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_defining_expr => ret
      (D166.rewrite_id r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D166.Simplified_terminator))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D166.Simplified_let
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D166.simplified_lets_and_let_conts_ =>
         ret (match r with
              | D166.Simplified_let x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D166.Simplified_let_cont
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D166.simplified_lets_and_let_conts_ =>
         ret (match r with
              | D166.Simplified_let_cont x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D166.Recursive
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D166.simplified_handlers_group =>
         ret (match r with
              | D166.Recursive x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D166.Non_recursive
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D166.simplified_handlers_group =>
         ret (match r with
              | D166.Non_recursive x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D166.Build_simplified_apply_
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_apply_ => ret (D166.apply r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_apply_ => ret (D166.use_id r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_apply_ => ret
      (D166.exn_cont_use_id r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_apply_ => ret
      (D166.result_arity r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_apply_ => ret (D166.is_cold r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D166.Build_simplified_switch_
           (F (F (F (F (F (F p))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_switch_ => ret (D166.arms r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_switch_ => ret
      (D166.condition_dbg r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_switch_ => ret (D166.scrutinee
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_switch_ => ret
      (D166.scrutinee_ty r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_switch_ => ret
      (D166.shareable_constants r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_switch_ => ret
      (D166.typing_env_before_switch r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D166.simplified_switch_ => ret
      (D166.cse_before_switch r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D166.Simplified_apply
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D166.simplified_terminator_ =>
         ret (match r with
              | D166.Simplified_apply x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D166.Simplified_apply_cont
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D166.simplified_terminator_ =>
         ret (match r with
              | D166.Simplified_apply_cont x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D166.Simplified_switch
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D166.simplified_terminator_ =>
         ret (match r with
              | D166.Simplified_switch x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D166.Simplified_invalid
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D166.simplified_terminator_ =>
         ret (match r with
              | D166.Simplified_invalid x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D166.notify_removed (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D166.mark_as_cold p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D166.simplified_let
           (F (F (F (F (F (F p))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D166.simplified_let_cont (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D166.simplified_apply
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D166.simplified_apply_cont
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D166.simplified_switch
           (F (F (F (F (F (F p))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D166.simplified_invalid p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D167.Simple
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D167.simplified_named =>
         ret (match r with
              | D167.Simple x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D167.Prim
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D167.simplified_named =>
         ret (match r with
              | D167.Prim x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D167.Set_of_closures
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D167.simplified_named =>
         ret (match r with
              | D167.Set_of_closures x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D167.Rec_info
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D167.simplified_named =>
         ret (match r with
              | D167.Rec_info x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D167.Build_t
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D167.t => ret (D167.named r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D167.t => ret (D167.cost_metrics r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D167.t => ret (D167.free_names r))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D167.Simplified (dEl A)
            p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun r : D167.or_rewritten (dEl A) =>
          ret (match r with
               | D167.Simplified x1 => Some x1
               | _ => None
               end)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D167.Keep_binding
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D167.binding_to_place =>
         ret (match r with
              | D167.Keep_binding x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D167.Delete_binding
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D167.binding_to_place =>
         ret (match r with
              | D167.Delete_binding x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D167.to_named p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D167.create (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D167.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D167.cost_metrics_ p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D167.update_cost_metrics (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D168.run
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D169.simplify_apply_cont))
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D170.rebuild_apply))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D171.simplify_binary_primitive
           (F (F (F (F (F (F (F (F p))))))))
           (S (F (F (F (F (F (F (F p))))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D172.simplify_coercion (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D173.Apply_cont_expr))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D173.Switch_branch))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D173.simplify_projection
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D173.update_exn_continuation_extra_args
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D173.project_tuple
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D173.split_direct_over_application
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D173.apply_cont_use_kind (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D173.clear_demoted_trap_action_and_patch_unused_exn_bucket
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D173.specialise_array_kind
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D173.add_symbol_projection
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D174.simplify_expr))
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D174.simplify_toplevel))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D175.Unchanged
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D175.t =>
         ret (match r with
              | D175.Unchanged x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D175.Specialised
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D175.t =>
         ret (match r with
              | D175.Specialised x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D175.Invalid))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D175.simplify_extcall
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D176.debug p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D178.SCC.Has_loop
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D178.SCC.component =>
         ret (match r with
              | D178.SCC.Has_loop x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D178.SCC.No_loop
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D178.SCC.component =>
         ret (match r with
              | D178.SCC.No_loop x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D178.SCC.connected_components_sorted_from_roots_to_leaf
           p)
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D179.rebuild_let))
  ).
Fail Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D180.simplify_named
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D181.create (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D181.create_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D181.create_have_lifted_set_of_closures
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D181.dacc p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D181.bindings_to_place p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D181.no_bindings p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D181.was_lifted_set_of_closures p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D181.with_dacc (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D182.simplify_nullary_primitive
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D183.simplify_primitive
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D184.Build_t_simplified
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D184.t_simplified => ret (D184.simplified_named
      r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D184.t_simplified => ret (D184.try_reify r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D184.t_simplified => ret (D184.dacc r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D184.create (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D184.create_simplified
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D184.create_invalid p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D184.create_unit (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D184.create_unknown
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D184.is_invalid p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D185.simplify_atomic_compare_and_set_or_exchange_args
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
(exists (A A1 A2 A3 : dcode),
     c = mk_call _ _
       (fun p =>
          @D185.simplify_atomic_compare_and_set (dEl A) (dEl A1) (dEl A2)
              (dEl A3)
            (F (F (F (F (F (F (F (F (F (F (F (F (F (F (F p)))))))))))))))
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
(exists (A A1 A2 A3 : dcode),
     c = mk_call _ _
       (fun p =>
          @D185.simplify_atomic_compare_exchange (dEl A) (dEl A1) (dEl A2)
              (dEl A3)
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
(exists (A A1 : dcode),
     c = mk_call _ _
       (fun p =>
          @D185.simplify_quaternary_primitive (dEl A) (dEl A1)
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
c = mk_call _ _ (fun p => D186.simplify_rec_info_expr (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D186.Evaluated_rec_info_expr.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D186.evaluate_rec_info_expr (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D186.depth_may_exceed (F (F p)) (S (F p)) (S
      p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D186.known_remaining_unrolling_depth
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D186.can_unroll (F p) (S p))
  ).
Fail Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D187.simplify_non_lifted_set_of_closures
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Fail Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D187.simplify_lifted_sets_of_closures
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Fail Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D187.simplify_static_stub_function
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Fail Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D188.create
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Fail Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D188.create_for_static_stub
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D188.dacc_inside_functions p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D188.dacc_prior_to_sets p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D188.old_to_new_code_ids_all_sets p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D188.closure_bound_names_inside_functions_all_sets
           p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D188.closure_bound_names_inside_functions_exactly_one_set
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D188.previously_free_depth_variables p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D188.function_decl_type
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D188.stub_can_be_simplified p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D188.single_set_of_size_one p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D189.Build_simplify_simples_result
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D189.simplify_simples_result => ret
      (D189.simples r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D189.simplify_simples_result => ret
      (D189.simple_tys r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D189.simplify_simple (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D189.simplify_simple_if_in_scope
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D189.simplify_simples (F p) (S p))
  ).
Fail Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D190.simplify_static_consts
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D191.simplify_switch))
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D191.rebuild_switch))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D192.simplify_ternary_primitive
           (F (F (F (F (F (F (F (F (F (F p))))))))))
           (S (F (F (F (F (F (F (F (F (F p))))))))))
           (S (F (F (F (F (F (F (F (F p)))))))))
           (S (F (F (F (F (F (F (F p))))))))
           (S (F (F (F (F (F (F p)))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D193.simplify_unary_primitive
           (F (F (F (F (F (F p))))))
           (S (F (F (F (F (F p))))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D194.simplify_variadic_primitive
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D195.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D195.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D195.add_set_of_closures
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D195.add_offsets_from_function (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D196.Specialization_disabled))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D196.At_toplevel))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D196.Contains_static_consts))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D196.Contains_set_of_closures))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D196.Can_specialize
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D196.t =>
         ret (match r with
              | D196.Can_specialize x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D196.Cannot_specialize
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D196.t =>
         ret (match r with
              | D196.Cannot_specialize x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D196.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D196.can_specialize p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D196.cannot_specialize p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D196.add_prim (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D196.add_continuations
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D196.add_set_of_closures (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D196.add_lifted_set_of_closures (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D196.cost_metrics
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Set_of_closures
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Set_of_closures x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Block
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Block x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Boxed_float32
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Boxed_float32 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Boxed_float
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Boxed_float x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Boxed_int32
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Boxed_int32 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Boxed_int64
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Boxed_int64 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Boxed_nativeint
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Boxed_nativeint x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Boxed_vec128
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Boxed_vec128 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Boxed_vec256
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Boxed_vec256 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Boxed_vec512
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Boxed_vec512 x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Boxed_mask
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Boxed_mask x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Immutable_float_block
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Immutable_float_block x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Immutable_float_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Immutable_float_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Immutable_float32_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Immutable_float32_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Immutable_int_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Immutable_int_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Immutable_int8_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Immutable_int8_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Immutable_int16_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Immutable_int16_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Immutable_int32_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Immutable_int32_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Immutable_int64_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Immutable_int64_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Immutable_nativeint_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Immutable_nativeint_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Immutable_vec128_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Immutable_vec128_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Immutable_vec256_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Immutable_vec256_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Immutable_vec512_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Immutable_vec512_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Immutable_mask_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Immutable_mask_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Immutable_value_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Immutable_value_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Empty_array
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Empty_array x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D197.Immutable_string
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D197.t =>
         ret (match r with
              | D197.Immutable_string x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D197.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.print (F p) (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D197.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D197.Map.find_opt (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.set_of_closures p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D197.block
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.boxed_float32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.boxed_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.boxed_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.boxed_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.boxed_nativeint p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.boxed_vec128 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.boxed_vec256 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.boxed_vec512 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.boxed_mask p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.immutable_float_block p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.immutable_float_array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.immutable_float32_array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.immutable_int_array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.immutable_int8_array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.immutable_int16_array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.immutable_int32_array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.immutable_int64_array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.immutable_nativeint_array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.immutable_vec128_array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.immutable_vec256_array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.immutable_vec512_array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.immutable_mask_array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.immutable_value_array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.empty_array p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.immutable_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.can_share p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D197.must_be_set_of_closures p)
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D198.Invalid_argument))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D198.__LOC__))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D198.max_int))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D198.invalid_arg (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D198.mod_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D198.land (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D198.lor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D198.lsl (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D198.lsr (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D198.string_of_int p)
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D198.fst (dEl A) (dEl B) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D198.snd (dEl A) (dEl B) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D198.open_out p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D198.close_out p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D198.incr p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D199.length p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D199.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D199.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D200.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D201.create (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D201.annotations p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D201.action p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D201.is_cold p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D203.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D203.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D203.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D203.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D203.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D203.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D203.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D203.Set_.of_list p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D203.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D203.Map.singleton (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D203.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D203.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D203.linkage_name p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D203.manufacture (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D204.Projection.Block_load
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D204.Projection.t =>
         ret (match r with
              | D204.Projection.Block_load x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D204.Projection.Project_value_slot
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D204.Projection.t =>
         ret (match r with
              | D204.Projection.Project_value_slot x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D204.Projection.block_load (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D204.Projection.project_value_slot (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D204.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D204.create (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D204.kind p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D204.symbol p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D204.projection p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D204.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D204.free_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D205.double_array_tag))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D205.Scannable.zero))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D205.Scannable.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D205.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D205.to_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D205.to_targetint_31_63 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D205.Scannable.of_tag p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D205.Scannable.to_targetint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D205.Scannable.to_tag p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D205.Scannable.equal (F p) (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D205.Scannable.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D205.Scannable.Map.get_singleton (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D206.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D206.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D206.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.Map.Set_.get_singleton p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.mem (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.singleton (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.remove (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.union_left_biased (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.union_right_biased (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.min_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.min_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.max_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.max_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.choose_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.split (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.find_opt (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.find_or_null (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D206.Map.subset_domain (dEl A) (dEl B) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D206.Map.diff_domains (dEl A) (dEl B) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D206.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D206.Map.get_singleton (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.machine_width p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.minus_one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.zero p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.zero_one_and_minus_one p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.bool_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.bool_true p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.bool_false p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.all_bools p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.op_gt_eq (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.op_lt (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.of_int (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.of_int_option (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.to_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.to_int_option p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.of_int32 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.to_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.of_int64 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.to_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.of_targetint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.to_targetint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.of_float (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.to_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.neg p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D206.get_least_significant_16_bits_then_byte_swap
           p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.sub (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.mul (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.unsigned_div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.mod_ (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.unsigned_mod (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.xor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.shift_left (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.shift_right (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.shift_right_logical (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D206.is_non_negative p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D207.Machine_width.mk_Sixty_four))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D207.is_32_bit p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D207.Machine_width.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D207.Machine_width.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D208.Set_.empty))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D208.Map.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D208.Map.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.zero_like p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.unsigned_div (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.rem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.unsigned_rem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.logand (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.logor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.logxor (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.lognot p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.shift_left (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.shift_right (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.shift_right_logical (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.of_int (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.to_int p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.of_float (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.to_float p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.of_int32 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.to_int32 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.of_int64 (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.to_int64 p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.T.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.T.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.T.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.T.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Set_.get_singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.singleton p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.union_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.union_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.inter (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.disjoint (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.diff_sharing (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.diff_shared (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.compare (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.subset (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.cardinal p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.elements p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.min_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.min_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.max_elt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.max_elt_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.choose p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.choose_opt p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.split (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.find (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.of_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.union_list p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D208.Map.Set_.get_singleton p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.is_empty (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.mem (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.singleton (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.remove (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.union_left_biased (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.union_right_biased (dEl A) (F p) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.cardinal (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.bindings (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.min_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.min_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.max_binding (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.max_binding_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.choose (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.choose_opt (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.split (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.find_opt (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.find_or_null (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.keys (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.data (dEl A) p))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D208.Map.subset_domain (dEl A) (dEl B) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A B : dcode),
     c = mk_call _ _ (fun p => @D208.Map.diff_domains (dEl A) (dEl B) (F p)
         (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D208.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D208.Map.get_singleton (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D209.Raise_kind.Regular))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D209.Raise_kind.Reraise))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D209.Raise_kind.No_trace))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D209.Push
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D209.t =>
         ret (match r with
              | D209.Push x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D209.Pop
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D209.t =>
         ret (match r with
              | D209.Pop x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D210.Recursive))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D210.Non_recursive
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D210.continuation_arg_types =>
         ret (match r with
              | D210.Non_recursive x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D210.Decisions.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D210.make_do_not_unbox_decisions p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D210.make_decisions
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D210.compute_extra_params_and_args
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D211.number_decider => ret (D211.param_name r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D211.number_decider => ret (D211.kind r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D211.unboxer => ret (D211.var_name r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D211.unboxer => ret (D211.var_kind r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D211.unboxer => ret (D211.poison_const r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Immediate.decider))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Immediate.unboxer))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Float32.decider))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Float32.unboxer))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Float.decider))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Float.unboxer))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Int32.decider))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Int32.unboxer))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Int64.decider))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Int64.unboxer))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Nativeint.decider))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Nativeint.unboxer))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Vec128.decider))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Vec128.unboxer))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Vec256.decider))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Vec256.unboxer))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Vec512.decider))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Vec512.unboxer))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Mask.decider))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D211.Mask.unboxer))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D211.Field.unboxing_prim
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D211.Field.unboxer (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D211.Closure_field.unboxing_prim
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D211.Closure_field.unboxer (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D211.Immediate.unboxing_prim p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D211.Float32.unboxing_prim p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D211.Float.unboxing_prim p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D211.Int32.unboxing_prim p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D211.Int64.unboxing_prim p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D211.Nativeint.unboxing_prim p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D211.Vec128.unboxing_prim p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D211.Vec256.unboxing_prim p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D211.Vec512.unboxing_prim p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D211.Mask.unboxing_prim p)
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D212.Invalid_apply_cont))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D212.Poison))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D212.Available
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D212.unboxed_arg =>
         ret (match r with
              | D212.Available x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D212.Generated
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D212.unboxed_arg =>
         ret (match r with
              | D212.Generated x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D212.Added_by_wrapper_at_rewrite_use
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D212.unboxed_arg =>
         ret (match r with
              | D212.Added_by_wrapper_at_rewrite_use x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D212.compute_extra_args_for_one_decision_and_use
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D212.add_extra_params_and_args
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D213.Not_beneficial))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D213.Max_depth_exceeded))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D213.Incomplete_parameter_type))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D213.Not_enough_information_at_use))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D213.Not_of_kind_value))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D213.Unboxing_not_requested))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D213.All_fields_invalid))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D213.Extra_param_and_args.Build_t
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D213.Extra_param_and_args.t => ret
      (D213.Extra_param_and_args.param r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D213.Extra_param_and_args.t => ret
      (D213.Extra_param_and_args.param_debug_uid r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D213.Extra_param_and_args.t => ret
      (D213.Extra_param_and_args.args r))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D213.Unique_tag_and_size
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D213.unboxing_decision =>
         ret (match r with
              | D213.Unique_tag_and_size x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D213.Variant
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D213.unboxing_decision =>
         ret (match r with
              | D213.Variant x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D213.Closure_single_entry
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D213.unboxing_decision =>
         ret (match r with
              | D213.Closure_single_entry x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D213.Number
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D213.unboxing_decision =>
         ret (match r with
              | D213.Number x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (D213.Decisions.Build_t
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D213.Decisions.t => ret
      (D213.Decisions.decisions r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D213.Decisions.t => ret
      (D213.Decisions.rewrite_ids_seen r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun r : D213.Decisions.t => ret
      (D213.Decisions.rewrites_ids_known_as_invalid r))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D213.Filter))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D213.Compute_all_extra_args))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D213.Extra_param_and_args.create
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D213.Extra_param_and_args.update_param_args
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D213.Extra_param_and_args.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D213.print_decision (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D213.Decisions.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D214.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D215.create
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.creation_dacc p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.uenv p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.cost_metrics p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.code_age_relation p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.lifted_constants p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.get_and_clear_lifted_constants p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.with_lifted_constants (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.no_lifted_constants p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.add_lifted_constant (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.with_uenv (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.remember_code_for_cmx (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.all_code p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.shareable_constants p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.name_occurrences p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.with_name_occurrences (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.clear_name_occurrences p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.add_free_names (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.used_value_slots p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D215.remove_all_occurrences_of_free_names
           (F p)
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.clear_cost_metrics p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.with_cost_metrics (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.add_cost_metrics (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D215.add_cost_metrics_and_with_name_occurrences
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.notify_added (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.notify_removed (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.generate_phantom_lets p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.are_rebuilding_terms p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.is_demoted_exn_handler (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.slot_offsets p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.with_slot_offsets (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.required_names p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.reachable_code_ids p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.continuation_param_aliases p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.mutable_unboxing_result p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.set_resimplify p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.resimplify p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D215.specialization_map p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D216.Handler_tuple
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D216.handler_tuple =>
         ret (match r with
              | D216.Handler_tuple x1 x2 x3 => Some (x1, x2, x3)
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D216.create (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D216.machine_width p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D216.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D216.add_non_inlinable_continuation
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D216.add_invalid_continuation
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D216.add_continuation_shortcut
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D216.add_linearly_used_inlinable_continuation
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D216.add_function_return_or_exn_continuation
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D216.find_continuation (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D216.mem_continuation (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D216.is_cold_continuation (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D216.find_continuation_shortcut (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D216.find_unique_continuation_handler
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D216.add_apply_cont_rewrite
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D216.replace_apply_cont_rewrite
           (F (F p))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D216.find_apply_cont_rewrite (F p) (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D217.Map.empty (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D217.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D217.Map.of_list (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D217.Map.data (dEl A) p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D217.to_string p)
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         D217.create
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D217.kind p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (D218.Set_.empty))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D218.Map.empty (dEl A))))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D218.Lmap.empty (dEl A))))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.hash p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.Set_.is_empty p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.Set_.mem (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.Set_.add (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.Set_.remove (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.Set_.union (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.Set_.diff (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.Set_.equal (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.Set_.print (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.Set_.union_list p)
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D218.Map.mem (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D218.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D218.Map.find (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D218.Map.find_opt (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D218.Map.find_or_null (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D218.Lmap.add (dEl A) (F (F p)) (S (F p)) (S
         p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D218.Lmap.singleton (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.create (F (F p)) (S (F p)) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.name_stamp p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.kind p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.user_visible p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.is_renamed_version_of (F p) (S p))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun p => D218.canonical_name p)
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Comment_start))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Comment_not_end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Fragile_match
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Fragile_match x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Ignored_partial_application))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Labels_omitted
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Labels_omitted x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Method_override
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Method_override x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Partial_match
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Partial_match x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Missing_record_field_pattern
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Missing_record_field_pattern x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Non_unit_statement))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Redundant_case))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Redundant_subpat))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Instance_variable_override
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Instance_variable_override x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Illegal_backslash))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Implicit_public_methods
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Implicit_public_methods x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D220.Unerasable_optional_argument))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Undeclared_virtual_method
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Undeclared_virtual_method x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Not_principal
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Not_principal x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Non_principal_labels
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Non_principal_labels x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Ignored_extra_argument))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Nonreturning_statement))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Preprocessor
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Preprocessor x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Useless_record_with
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Useless_record_with x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Bad_module_name
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Bad_module_name x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.All_clauses_guarded))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unused_var
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unused_var x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unused_var_strict
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unused_var_strict x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D220.Wildcard_arg_to_constant_constr))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Eol_in_string))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Duplicate_definitions
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Duplicate_definitions x1 x2 x3 x4 => Some (x1, x2, x3,
                  x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unused_value_declaration
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unused_value_declaration x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unused_open
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unused_open x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unused_type_declaration
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unused_type_declaration x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unused_for_index
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unused_for_index x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unused_ancestor
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unused_ancestor x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unused_constructor
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unused_constructor x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unused_extension
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unused_extension x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Unused_rec_flag))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Name_out_of_scope
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Name_out_of_scope x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Ambiguous_name
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Ambiguous_name x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Disambiguated_name
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Disambiguated_name x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Nonoptional_label
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Nonoptional_label x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Open_shadow_identifier
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Open_shadow_identifier x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Open_shadow_label_constructor
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Open_shadow_label_constructor x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Bad_env_variable
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Bad_env_variable x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Attribute_payload
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Attribute_payload x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Eliminated_optional_arguments
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Eliminated_optional_arguments x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.No_cmi_file
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.No_cmi_file x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unexpected_docstring
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unexpected_docstring x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Wrong_tailcall_expectation
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Wrong_tailcall_expectation x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Fragile_literal_pattern))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Misplaced_attribute
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Misplaced_attribute x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Duplicated_attribute
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Duplicated_attribute x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Inlining_impossible
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Inlining_impossible x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Unreachable_case))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Ambiguous_var_in_pattern_guard
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Ambiguous_var_in_pattern_guard x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.No_cmx_file
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.No_cmx_file x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D220.Flambda_assignment_to_non_mutable_value))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unused_module
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unused_module x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unboxable_type_in_prim_decl
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unboxable_type_in_prim_decl x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Constraint_on_gadt))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Erroneous_printed_signature
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Erroneous_printed_signature x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D220.Unsafe_array_syntax_without_parsing))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Redefining_unit
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Redefining_unit x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unused_open_bang
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unused_open_bang x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unused_functor_parameter
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unused_functor_parameter x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D220.Match_on_mutable_state_prevent_uncurry))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unused_field
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unused_field x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Missing_mli))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Unused_tmc_attribute))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Tmc_breaks_tailcall))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D220.Generative_application_expects_unit))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Degraded_to_partial_match))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D220.Unnecessarily_partial_tuple_pattern))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Imprecise_kind_annotation
           (F (F p))
           (S (F p))
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Imprecise_kind_annotation x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D220.Untagged_external_small_int_return))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Redundant_kind_modifier
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Redundant_kind_modifier x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Ignored_kind_modifier
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Ignored_kind_modifier x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unmutated_mutable
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unmutated_mutable x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Incompatible_with_upstream
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Incompatible_with_upstream x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D220.Unerasable_position_argument))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Probe_name_too_long
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Probe_name_too_long x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unused_kind_declaration
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unused_kind_declaration x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Zero_alloc_all_hidden_arrow
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Zero_alloc_all_hidden_arrow x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret
      (@D220.Unchecked_zero_alloc_attribute))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Unboxing_impossible))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Redundant_modifier
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Redundant_modifier x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Atomic_float_record_boxed))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Implied_attribute
           (F p)
           (S p)))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Implied_attribute x1 x2 => Some (x1, x2)
              | _ => None
              end))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Use_during_borrowing))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Lpoly_in_letrec))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Useless_valpoly))
  ).
Check (fun c : call =>
c = mk_call _ _ (fun _ : unit => ret (@D220.Redundant_modality))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun p =>
         ret (@D220.Unused_alert_disable
           p))
  ).
Check (fun c : call =>
c = mk_call _ _
      (fun r : D220.t =>
         ret (match r with
              | D220.Unused_alert_disable x1 => Some x1
              | _ => None
              end))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D222.array_empty (dEl A))))
  ).
Fail Check (fun c : call =>
c = mk_call _ _ (fun p => D222.print_fatal_message (F p) (S p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D222.mk_ref (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D222.get (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D222.set (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D222.force (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D222.array_singleton (dEl A) p))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D222.poly_equal (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D222.poly_not_equal (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D222.poly_compare (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D222.phys_equal (dEl A) (F p) (S p)))
  ).
Check (fun c : call =>
(exists (A : dcode),
     c = mk_call _ _ (fun p => @D222.phys_not_equal (dEl A) (F p) (S p)))
  ).
