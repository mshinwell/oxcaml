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

From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyReachedSpec.

Require Simplify.decl.Alloc_mode.
Require Simplify.decl.Apply_cont_expr.
Require Simplify.decl.Apply_cont_rewrite.
Require Simplify.decl.Apply_cont_rewrite_id.
Require Simplify.decl.Apply_expr.
Require Simplify.decl.Are_lifting_conts.
Require Simplify.decl.Are_rebuilding_terms.
Require Simplify.decl.Array.
Require Simplify.decl.ArrayLabels.
Require Simplify.decl.Asttypes.
Require Simplify.decl.Bool.
Require Simplify.decl.Bound_name.
Require Simplify.decl.Bound_parameter.
Require Simplify.decl.Bound_parameters.
Require Simplify.decl.Bound_pattern.
Require Simplify.decl.Bound_static.
Require Simplify.decl.Bound_var.
Require Simplify.decl.Branch_annotations.
Require Simplify.decl.Build_unboxing_denv.
Require Simplify.decl.Call_kind.
Require Simplify.decl.Call_site_inlining_decision.
Require Simplify.decl.Call_site_inlining_decision_type.
Require Simplify.decl.Clflags.
Require Simplify.decl.Closure_info.
Require Simplify.decl.Code.
Require Simplify.decl.Code0.
Require Simplify.decl.Code_id.
Require Simplify.decl.Code_id_or_symbol.
Require Simplify.decl.Code_metadata.
Require Simplify.decl.Code_or_metadata.
Require Simplify.decl.Code_size.
Require Simplify.decl.Coeffects.
Require Simplify.decl.Coercion.
Require Simplify.decl.Common_subexpression_elimination.
Require Simplify.decl.Common_subexpression_elimination__local.
Require Simplify.decl.Comparison_result.
Require Simplify.decl.Compilation_unit.
Require Simplify.decl.Container_types.
Require Simplify.decl.Continuation.
Require Simplify.decl.Continuation_callsite_map.
Require Simplify.decl.Continuation_extra_params_and_args.
Require Simplify.decl.Continuation_in_env.
Require Simplify.decl.Continuation_shortcut.
Require Simplify.decl.Continuation_use_kind.
Require Simplify.decl.Continuation_uses.
Require Simplify.decl.Continuation_uses_env.
Require Simplify.decl.Continuation_uses_env_intf.
Require Simplify.decl.Control_flow_graph.
Require Simplify.decl.Control_flow_graph__local.
Require Simplify.decl.Cost_metrics.
Require Simplify.decl.Current_unit.
Require Simplify.decl.Data_flow_graph.
Require Simplify.decl.Debuginfo.
Require Simplify.decl.Dominator_graph.
Require Simplify.decl.Dominator_graph__local.
Require Simplify.decl.Downwards_acc.
Require Simplify.decl.Downwards_env.
Require Simplify.decl.Dwarf_flags.
Require Simplify.decl.Effects.
Require Simplify.decl.Empty_array_kind.
Require Simplify.decl.Exn_continuation.
Require Simplify.decl.Exported_code.
Require Simplify.decl.Expr_builder.
Require Simplify.decl.First_complex_local_param.
Require Simplify.decl.Flambda.
Require Simplify.decl.Flambda2_types.
Require Simplify.decl.Flambda_arity.
Require Simplify.decl.Flambda_cmx.
Require Simplify.decl.Flambda_colours.
Require Simplify.decl.Flambda_debug_uid.
Require Simplify.decl.Flambda_features.
Require Simplify.decl.Flambda_kind.
Require Simplify.decl.Flambda_primitive.
Require Simplify.decl.Flambda_unit.
Require Simplify.decl.Float.
Require Simplify.decl.Flow.
Require Simplify.decl.Flow_acc.
Require Simplify.decl.Flow_analysis.
Require Simplify.decl.Flow_types.
Require Simplify.decl.Format.
Require Simplify.decl.Format_doc.
Require Simplify.decl.Function_decl_inlining_decision.
Require Simplify.decl.Function_decl_inlining_decision_type.
Require Simplify.decl.Function_declarations.
Require Simplify.decl.Function_slot.
Require Simplify.decl.Hashtbl.
Require Simplify.decl.Inline_attribute.
Require Simplify.decl.Inlined_attribute.
Require Simplify.decl.Inlined_debuginfo.
Require Simplify.decl.Inlining_arguments.
Require Simplify.decl.Inlining_helpers.
Require Simplify.decl.Inlining_history.
Require Simplify.decl.Inlining_report.
Require Simplify.decl.Inlining_state.
Require Simplify.decl.Inlining_transforms.
Require Simplify.decl.Int.
Require Simplify.decl.Int32.
Require Simplify.decl.Int64.
Require Simplify.decl.Int_ids.
Require Simplify.decl.Is_unboxing_beneficial.
Require Simplify.decl.Join_points.
Require Simplify.decl.Lambda.
Require Simplify.decl.Lazy.
Require Simplify.decl.Lifted_constant.
Require Simplify.decl.Lifted_constant_state.
Require Simplify.decl.Lifted_constant_state__local.
Require Simplify.decl.Lifted_cont_params.
Require Simplify.decl.Likelihood.
Require Simplify.decl.Linkage_name.
Require Simplify.decl.List.
Require Simplify.decl.ListLabels.
Require Simplify.decl.Location.
Require Simplify.decl.Loopify_attribute.
Require Simplify.decl.Loopify_state.
Require Simplify.decl.Misc.
Require Simplify.decl.Mutability.
Require Simplify.decl.Mutable_unboxing.
Require Simplify.decl.Name.
Require Simplify.decl.Name_mode.
Require Simplify.decl.Name_occurrences.
Require Simplify.decl.Named_rewrite.
Require Simplify.decl.Named_rewrite_id.
Require Simplify.decl.Non_constructed_code.
Require Simplify.decl.Non_recursive_handler.
Require Simplify.decl.Num_occurrences.
Require Simplify.decl.Number_adjuncts.
Require Simplify.decl.Number_adjuncts__local.
Require Simplify.decl.Numeric_types.
Require Simplify.decl.One_continuation_use.
Require Simplify.decl.One_recursive_handler.
Require Simplify.decl.Optimistic_unboxing_decision.
Require Simplify.decl.Option.
Require Simplify.decl.Or_bottom.
Require Simplify.decl.Or_infinity.
Require Simplify.decl.Or_invalid.
Require Simplify.decl.Or_null.
Require Simplify.decl.Or_unknown.
Require Simplify.decl.Or_unknown_or_bottom.
Require Simplify.decl.Or_variable.
Require Simplify.decl.Original_handlers.
Require Simplify.decl.Oxcaml_args.
Require Simplify.decl.Oxcaml_flags.
Require Simplify.decl.Poll_attribute.
Require Simplify.decl.Printexc.
Require Simplify.decl.Printf.
Require Simplify.decl.Probe.
Require Simplify.decl.Profile.
Require Simplify.decl.Queue.
Require Simplify.decl.Rebuilt_expr.
Require Simplify.decl.Rebuilt_expr__local.
Require Simplify.decl.Rebuilt_static_const.
Require Simplify.decl.Rec_info_expr.
Require Simplify.decl.Recursive.
Require Simplify.decl.Reg_width_const.
Require Simplify.decl.Regalloc_attribute.
Require Simplify.decl.Regalloc_param_attribute.
Require Simplify.decl.Reification.
Require Simplify.decl.Removed_operations.
Require Simplify.decl.Renaming.
Require Simplify.decl.Replay_history.
Require Simplify.decl.Result_types.
Require Simplify.decl.Scalar.
Require Simplify.decl.Scope.
Require Simplify.decl.Seq.
Require Simplify.decl.Set_of_closures.
Require Simplify.decl.Simple.
Require Simplify.decl.Simplified_expr.
Require Simplify.decl.Simplified_named.
Require Simplify.decl.Simplify.
Require Simplify.decl.Simplify_apply_cont_expr.
Require Simplify.decl.Simplify_apply_expr.
Require Simplify.decl.Simplify_binary_primitive.
Require Simplify.decl.Simplify_coercion.
Require Simplify.decl.Simplify_common.
Require Simplify.decl.Simplify_expr.
Require Simplify.decl.Simplify_extcall.
Require Simplify.decl.Simplify_import.
Require Simplify.decl.Simplify_let_cont_expr.
Require Simplify.decl.Simplify_let_cont_expr__local.
Require Simplify.decl.Simplify_let_expr.
Require Simplify.decl.Simplify_named.
Require Simplify.decl.Simplify_named_result.
Require Simplify.decl.Simplify_nullary_primitive.
Require Simplify.decl.Simplify_primitive.
Require Simplify.decl.Simplify_primitive_result.
Require Simplify.decl.Simplify_quaternary_primitive.
Require Simplify.decl.Simplify_rec_info_expr.
Require Simplify.decl.Simplify_set_of_closures.
Require Simplify.decl.Simplify_set_of_closures_context.
Require Simplify.decl.Simplify_simple.
Require Simplify.decl.Simplify_static_const.
Require Simplify.decl.Simplify_switch_expr.
Require Simplify.decl.Simplify_ternary_primitive.
Require Simplify.decl.Simplify_unary_primitive.
Require Simplify.decl.Simplify_variadic_primitive.
Require Simplify.decl.Slot_offsets.
Require Simplify.decl.Specialization_cost.
Require Simplify.decl.Static_const.
Require Simplify.decl.Stdlib_.
Require Simplify.decl.String.
Require Simplify.decl.String_info.
Require Simplify.decl.Switch_arm.
Require Simplify.decl.Switch_expr.
Require Simplify.decl.Symbol.
Require Simplify.decl.Symbol_projection.
Require Simplify.decl.Tag.
Require Simplify.decl.Target_ocaml_int.
Require Simplify.decl.Target_system.
Require Simplify.decl.Targetint_32_64.
Require Simplify.decl.Trap_action.
Require Simplify.decl.Unbox_continuation_params.
Require Simplify.decl.Unboxers.
Require Simplify.decl.Unboxing_epa.
Require Simplify.decl.Unboxing_types.
Require Simplify.decl.Unit.
Require Simplify.decl.Upwards_acc.
Require Simplify.decl.Upwards_env.
Require Simplify.decl.Value_slot.
Require Simplify.decl.Variable_.
Require Simplify.decl.Vector_types.
Require Simplify.decl.Warnings.
Require Simplify.decl.Zero_alloc_attribute.
Require Simplify.Port_monad.

(* The parts of a tuple, short. *)
Definition F {A B : Type} (p : A * B) : A := fst p.
Definition S {A B : Type} (p : A * B) : B := snd p.

(* Short names of the declared modules. *)
Module D0 := Simplify.decl.Alloc_mode.
Module D1 := Simplify.decl.Apply_cont_expr.
Module D2 := Simplify.decl.Apply_cont_rewrite.
Module D3 := Simplify.decl.Apply_cont_rewrite_id.
Module D4 := Simplify.decl.Apply_expr.
Module D5 := Simplify.decl.Are_lifting_conts.
Module D6 := Simplify.decl.Are_rebuilding_terms.
Module D7 := Simplify.decl.Array.
Module D8 := Simplify.decl.ArrayLabels.
Module D9 := Simplify.decl.Asttypes.
Module D10 := Simplify.decl.Bool.
Module D11 := Simplify.decl.Bound_name.
Module D12 := Simplify.decl.Bound_parameter.
Module D13 := Simplify.decl.Bound_parameters.
Module D14 := Simplify.decl.Bound_pattern.
Module D15 := Simplify.decl.Bound_static.
Module D16 := Simplify.decl.Bound_var.
Module D17 := Simplify.decl.Branch_annotations.
Module D18 := Simplify.decl.Build_unboxing_denv.
Module D19 := Simplify.decl.Call_kind.
Module D20 := Simplify.decl.Call_site_inlining_decision.
Module D21 := Simplify.decl.Call_site_inlining_decision_type.
Module D22 := Simplify.decl.Clflags.
Module D23 := Simplify.decl.Closure_info.
Module D24 := Simplify.decl.Code.
Module D25 := Simplify.decl.Code0.
Module D26 := Simplify.decl.Code_id.
Module D27 := Simplify.decl.Code_id_or_symbol.
Module D28 := Simplify.decl.Code_metadata.
Module D29 := Simplify.decl.Code_or_metadata.
Module D30 := Simplify.decl.Code_size.
Module D31 := Simplify.decl.Coeffects.
Module D32 := Simplify.decl.Coercion.
Module D33 := Simplify.decl.Common_subexpression_elimination.
Module D34 := Simplify.decl.Common_subexpression_elimination__local.
Module D35 := Simplify.decl.Comparison_result.
Module D36 := Simplify.decl.Compilation_unit.
Module D37 := Simplify.decl.Container_types.
Module D38 := Simplify.decl.Continuation.
Module D39 := Simplify.decl.Continuation_callsite_map.
Module D40 := Simplify.decl.Continuation_extra_params_and_args.
Module D41 := Simplify.decl.Continuation_in_env.
Module D42 := Simplify.decl.Continuation_shortcut.
Module D43 := Simplify.decl.Continuation_use_kind.
Module D44 := Simplify.decl.Continuation_uses.
Module D45 := Simplify.decl.Continuation_uses_env.
Module D46 := Simplify.decl.Continuation_uses_env_intf.
Module D47 := Simplify.decl.Control_flow_graph.
Module D48 := Simplify.decl.Control_flow_graph__local.
Module D49 := Simplify.decl.Cost_metrics.
Module D50 := Simplify.decl.Current_unit.
Module D51 := Simplify.decl.Data_flow_graph.
Module D52 := Simplify.decl.Debuginfo.
Module D53 := Simplify.decl.Dominator_graph.
Module D54 := Simplify.decl.Dominator_graph__local.
Module D55 := Simplify.decl.Downwards_acc.
Module D56 := Simplify.decl.Downwards_env.
Module D57 := Simplify.decl.Dwarf_flags.
Module D58 := Simplify.decl.Effects.
Module D59 := Simplify.decl.Empty_array_kind.
Module D60 := Simplify.decl.Exn_continuation.
Module D61 := Simplify.decl.Exported_code.
Module D62 := Simplify.decl.Expr_builder.
Module D63 := Simplify.decl.First_complex_local_param.
Module D64 := Simplify.decl.Flambda.
Module D65 := Simplify.decl.Flambda2_types.
Module D66 := Simplify.decl.Flambda_arity.
Module D67 := Simplify.decl.Flambda_cmx.
Module D68 := Simplify.decl.Flambda_colours.
Module D69 := Simplify.decl.Flambda_debug_uid.
Module D70 := Simplify.decl.Flambda_features.
Module D71 := Simplify.decl.Flambda_kind.
Module D72 := Simplify.decl.Flambda_primitive.
Module D73 := Simplify.decl.Flambda_unit.
Module D74 := Simplify.decl.Float.
Module D75 := Simplify.decl.Flow.
Module D76 := Simplify.decl.Flow_acc.
Module D77 := Simplify.decl.Flow_analysis.
Module D78 := Simplify.decl.Flow_types.
Module D79 := Simplify.decl.Format.
Module D80 := Simplify.decl.Format_doc.
Module D81 := Simplify.decl.Function_decl_inlining_decision.
Module D82 := Simplify.decl.Function_decl_inlining_decision_type.
Module D83 := Simplify.decl.Function_declarations.
Module D84 := Simplify.decl.Function_slot.
Module D85 := Simplify.decl.Hashtbl.
Module D86 := Simplify.decl.Inline_attribute.
Module D87 := Simplify.decl.Inlined_attribute.
Module D88 := Simplify.decl.Inlined_debuginfo.
Module D89 := Simplify.decl.Inlining_arguments.
Module D90 := Simplify.decl.Inlining_helpers.
Module D91 := Simplify.decl.Inlining_history.
Module D92 := Simplify.decl.Inlining_report.
Module D93 := Simplify.decl.Inlining_state.
Module D94 := Simplify.decl.Inlining_transforms.
Module D95 := Simplify.decl.Int.
Module D96 := Simplify.decl.Int32.
Module D97 := Simplify.decl.Int64.
Module D98 := Simplify.decl.Int_ids.
Module D99 := Simplify.decl.Is_unboxing_beneficial.
Module D100 := Simplify.decl.Join_points.
Module D101 := Simplify.decl.Lambda.
Module D102 := Simplify.decl.Lazy.
Module D103 := Simplify.decl.Lifted_constant.
Module D104 := Simplify.decl.Lifted_constant_state.
Module D105 := Simplify.decl.Lifted_constant_state__local.
Module D106 := Simplify.decl.Lifted_cont_params.
Module D107 := Simplify.decl.Likelihood.
Module D108 := Simplify.decl.Linkage_name.
Module D109 := Simplify.decl.List.
Module D110 := Simplify.decl.ListLabels.
Module D111 := Simplify.decl.Location.
Module D112 := Simplify.decl.Loopify_attribute.
Module D113 := Simplify.decl.Loopify_state.
Module D114 := Simplify.decl.Misc.
Module D115 := Simplify.decl.Mutability.
Module D116 := Simplify.decl.Mutable_unboxing.
Module D117 := Simplify.decl.Name.
Module D118 := Simplify.decl.Name_mode.
Module D119 := Simplify.decl.Name_occurrences.
Module D120 := Simplify.decl.Named_rewrite.
Module D121 := Simplify.decl.Named_rewrite_id.
Module D122 := Simplify.decl.Non_constructed_code.
Module D123 := Simplify.decl.Non_recursive_handler.
Module D124 := Simplify.decl.Num_occurrences.
Module D125 := Simplify.decl.Number_adjuncts.
Module D126 := Simplify.decl.Number_adjuncts__local.
Module D127 := Simplify.decl.Numeric_types.
Module D128 := Simplify.decl.One_continuation_use.
Module D129 := Simplify.decl.One_recursive_handler.
Module D130 := Simplify.decl.Optimistic_unboxing_decision.
Module D131 := Simplify.decl.Option.
Module D132 := Simplify.decl.Or_bottom.
Module D133 := Simplify.decl.Or_infinity.
Module D134 := Simplify.decl.Or_invalid.
Module D135 := Simplify.decl.Or_null.
Module D136 := Simplify.decl.Or_unknown.
Module D137 := Simplify.decl.Or_unknown_or_bottom.
Module D138 := Simplify.decl.Or_variable.
Module D139 := Simplify.decl.Original_handlers.
Module D140 := Simplify.decl.Oxcaml_args.
Module D141 := Simplify.decl.Oxcaml_flags.
Module D142 := Simplify.decl.Poll_attribute.
Module D143 := Simplify.decl.Printexc.
Module D144 := Simplify.decl.Printf.
Module D145 := Simplify.decl.Probe.
Module D146 := Simplify.decl.Profile.
Module D147 := Simplify.decl.Queue.
Module D148 := Simplify.decl.Rebuilt_expr.
Module D149 := Simplify.decl.Rebuilt_expr__local.
Module D150 := Simplify.decl.Rebuilt_static_const.
Module D151 := Simplify.decl.Rec_info_expr.
Module D152 := Simplify.decl.Recursive.
Module D153 := Simplify.decl.Reg_width_const.
Module D154 := Simplify.decl.Regalloc_attribute.
Module D155 := Simplify.decl.Regalloc_param_attribute.
Module D156 := Simplify.decl.Reification.
Module D157 := Simplify.decl.Removed_operations.
Module D158 := Simplify.decl.Renaming.
Module D159 := Simplify.decl.Replay_history.
Module D160 := Simplify.decl.Result_types.
Module D161 := Simplify.decl.Scalar.
Module D162 := Simplify.decl.Scope.
Module D163 := Simplify.decl.Seq.
Module D164 := Simplify.decl.Set_of_closures.
Module D165 := Simplify.decl.Simple.
Module D166 := Simplify.decl.Simplified_expr.
Module D167 := Simplify.decl.Simplified_named.
Module D168 := Simplify.decl.Simplify.
Module D169 := Simplify.decl.Simplify_apply_cont_expr.
Module D170 := Simplify.decl.Simplify_apply_expr.
Module D171 := Simplify.decl.Simplify_binary_primitive.
Module D172 := Simplify.decl.Simplify_coercion.
Module D173 := Simplify.decl.Simplify_common.
Module D174 := Simplify.decl.Simplify_expr.
Module D175 := Simplify.decl.Simplify_extcall.
Module D176 := Simplify.decl.Simplify_import.
Module D177 := Simplify.decl.Simplify_let_cont_expr.
Module D178 := Simplify.decl.Simplify_let_cont_expr__local.
Module D179 := Simplify.decl.Simplify_let_expr.
Module D180 := Simplify.decl.Simplify_named.
Module D181 := Simplify.decl.Simplify_named_result.
Module D182 := Simplify.decl.Simplify_nullary_primitive.
Module D183 := Simplify.decl.Simplify_primitive.
Module D184 := Simplify.decl.Simplify_primitive_result.
Module D185 := Simplify.decl.Simplify_quaternary_primitive.
Module D186 := Simplify.decl.Simplify_rec_info_expr.
Module D187 := Simplify.decl.Simplify_set_of_closures.
Module D188 := Simplify.decl.Simplify_set_of_closures_context.
Module D189 := Simplify.decl.Simplify_simple.
Module D190 := Simplify.decl.Simplify_static_const.
Module D191 := Simplify.decl.Simplify_switch_expr.
Module D192 := Simplify.decl.Simplify_ternary_primitive.
Module D193 := Simplify.decl.Simplify_unary_primitive.
Module D194 := Simplify.decl.Simplify_variadic_primitive.
Module D195 := Simplify.decl.Slot_offsets.
Module D196 := Simplify.decl.Specialization_cost.
Module D197 := Simplify.decl.Static_const.
Module D198 := Simplify.decl.Stdlib_.
Module D199 := Simplify.decl.String.
Module D200 := Simplify.decl.String_info.
Module D201 := Simplify.decl.Switch_arm.
Module D202 := Simplify.decl.Switch_expr.
Module D203 := Simplify.decl.Symbol.
Module D204 := Simplify.decl.Symbol_projection.
Module D205 := Simplify.decl.Tag.
Module D206 := Simplify.decl.Target_ocaml_int.
Module D207 := Simplify.decl.Target_system.
Module D208 := Simplify.decl.Targetint_32_64.
Module D209 := Simplify.decl.Trap_action.
Module D210 := Simplify.decl.Unbox_continuation_params.
Module D211 := Simplify.decl.Unboxers.
Module D212 := Simplify.decl.Unboxing_epa.
Module D213 := Simplify.decl.Unboxing_types.
Module D214 := Simplify.decl.Unit.
Module D215 := Simplify.decl.Upwards_acc.
Module D216 := Simplify.decl.Upwards_env.
Module D217 := Simplify.decl.Value_slot.
Module D218 := Simplify.decl.Variable_.
Module D219 := Simplify.decl.Vector_types.
Module D220 := Simplify.decl.Warnings.
Module D221 := Simplify.decl.Zero_alloc_attribute.
Module D222 := Simplify.Port_monad.
Module L0 := D105.SCC_lifted_constants.
Module L1 := D149.Matching_for_unique_handler.Match_permutable_parameters.HV.

(* The values of Simplify.decl.Alloc_mode: constants, constructors made
    and taken
   apart, records made and projected. *)

