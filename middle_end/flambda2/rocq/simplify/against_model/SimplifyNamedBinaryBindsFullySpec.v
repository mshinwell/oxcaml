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


(* The two theorems here, proved in SimplifyNamedBinaryBindsFullyProofs.v,
   are about [simplify_primitive] and [simplify_named] at a binary primitive.
   README.md explains the terms reading, contract, model and Rocq text of
   Simplify.

   Each theorem takes the readings, contracts and premises of a theorem of
   the tree, [simplify_prim_binary_binds_statement]
   (SimplifyPrimitiveBinaryBindsSpec.v) and
   [simplify_named_binary_binds_statement] (SimplifyNamedBinaryBindsSpec.v),
   whose files explain them. The first concludes [binary_binds_fully_answer]
   (SimplifyBinaryBindsFullySpec.v). The second concludes, for a primitive
   with a reading in the model, [named_binds_fully]
   (SimplifyBindsFullySpec.v), which implies [named_binds_as]. For a covered
   primitive and a result that is not Invalid, both conclusions give
   [names_read] of the free names of the kept term and [binding_after] of
   the accumulator of the result; for [simplify_named], each holds if its
   getter returns.

   Each theorem also assumes the reading [U] of sets of names, the contract
   [result_names] (SimplifyBindsFullySpec.v), and four premises on the
   relation [kept]: [kept] is transitive, and [kept_by_add_variable],
   [kept_by_map_denv] and [kept_by_merge_debuginfo] hold of it. The text
   calls [DA.map_denv] with [DE.add_cse] and [DE.map_specialization_cost],
   which keep the typing environment. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_named Simplify.Simplify_primitive.
From Simplify.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Flambda Flambda2_types Flambda_kind Flambda_primitive Name
  Or_invalid Removed_operations Simple Simplified_named Simplify_common
  Simplify_named_result Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec.
From SimplifyAgainstModel Require Export SimplifyNamedBinaryBindsSpec
  SimplifyBinaryBindsFullySpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. [simplify_primitive]                                                  *)
(* ======================================================================== *)

(* [simplify_primitive] on the binary primitive [prim] of [o1] and [o2], in
   the form with more. [dacc] is the accumulator that [simplify_primitive]
   is given. *)
Definition prim_binary_binds_fully_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (U : up_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    accumulator R -> physical_equality R -> unary_makers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    simples R -> primitive_texts X -> primitive_checks kind_of ->
    Simplify.contracts.Port_monad.mk_ref_holds ->
    Simplify.contracts.Port_monad.set_holds ->
    Simplify.contracts.List.iter_is_its_text ->
    writes_no_reference ->
    result_names R U ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (prim : P.binary_primitive) (o1 o2 : Simple.t)
      (dbg : Debuginfo.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (o1_m o2_m : simple) (x_m : variable),
      (forall d1 d2 d3 : DA.t, kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
      kept_by_add_variable kept ->
      kept_by_map_denv X kept ->
      kept_by_merge_debuginfo kept ->
      accumulator_reads R dacc tenv ->
      simple_reads R o1 o1_m ->
      simple_reads R o2 o2_m ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o1_m = true ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o2_m = true ->
      types_well_formed tenv ->
      bound_variable_reads var_of x x_m ->
      (* CR-someday mshinwell: The theorem does not cover a primitive that
         [apply_cse] finds among the common subexpressions. *)
      cse_finds_nothing dacc prim o1 o2 ->
      premises_after_cse R X var_of good good' dacc prim o1 o2 dbg x tenv
        x_m o1_m o2_m ->
      if_returns (SP.simplify_primitive dacc (P.Binary prim o1 o2) dbg x)
        (fun r : SPR.t =>
           binary_binds_fully_answer R U kept good good' prim o1_m o2_m x_m
             tenv dacc r).

(* ======================================================================== *)
(* 2. [simplify_named]                                                      *)
(* ======================================================================== *)

(* What the answer of [simplify_named] gives, by the primitive:
   [named_binary_answer] (SimplifyNamedBinaryBindsSpec.v) with
   [named_binds_fully] in place of [named_binds], at [result_term_reads].
   [dacc] is the accumulator that [simplify_named] is given. *)
Definition named_binary_fully_answer (R : readings) (U : up_readings)
    (kept : DA.t -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (prim : P.binary_primitive) (o1_m o2_m : simple) (x_m : variable)
    (tenv : Typing_env.t) (pattern : Simplify.decl.Bound_pattern.t)
    (original : Named.t) (dacc : DA.t)
    (answer :
       Simplify.decl.Simplified_named.or_rewritten
         (Simplify.decl.Or_invalid.t SNR.t
          * Simplify.decl.Removed_operations.t))
    : Prop :=
  match binary_primitive_reads prim with
  | Some prim_m =>
    named_binds_fully (result_term_reads R) U kept R good good' x_m
      (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m) tenv
      (binary_term prim_m o1_m o2_m) pattern original dacc answer
  (* CR-someday mshinwell: Cover the primitives for which
     [binary_primitive_reads] returns [None]. *)
  | None => True
  end.

(* [simplify_named] given [pattern] and the defining expression [Prim] of
   the binary primitive [prim] on [o1] and [o2]. *)
Definition named_binary_binds_fully_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (U : up_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    accumulator R -> physical_equality R -> unary_makers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    simples R -> primitive_texts X -> primitive_checks kind_of ->
    Simplify.contracts.Port_monad.mk_ref_holds ->
    Simplify.contracts.Port_monad.set_holds ->
    Simplify.contracts.List.iter_is_its_text ->
    writes_no_reference -> library -> named_texts X -> named_results ->
    result_names R U ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (pattern : Simplify.decl.Bound_pattern.t)
      (prim : P.binary_primitive) (o1 o2 : Simple.t) (dbg : Debuginfo.t)
      (simplify_function_body :
         Simplify.decl.Simplify_common.simplify_function_body)
      (x : Bound_var.t) (tenv : Typing_env.t) (o1_m o2_m : simple)
      (x_m : variable),
      (forall d1 d2 d3 : DA.t, kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
      kept_by_add_variable kept ->
      kept_by_map_denv X kept ->
      kept_by_merge_debuginfo kept ->
      accumulator_reads R dacc tenv ->
      simple_reads R o1 o1_m ->
      simple_reads R o2 o2_m ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o1_m = true ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o2_m = true ->
      types_well_formed tenv ->
      pattern_binds pattern x ->
      bound_variable_reads var_of x x_m ->
      primitive_premises R X var_of good good' dacc prim o1 o2 dbg x tenv
        x_m o1_m o2_m ->
      if_returns
        (SN.simplify_named dacc pattern
           (Simplify.decl.Flambda.Prim (P.Binary prim o1 o2) dbg)
           simplify_function_body)
        (fun answer =>
           named_binary_fully_answer R U kept good good' prim o1_m o2_m x_m
             tenv pattern
             (Simplify.decl.Flambda.Prim (P.Binary prim o1 o2) dbg) dacc
             answer).
