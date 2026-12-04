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


(* [simplify_primitive] AND [simplify_named] AT A BINARY PRIMITIVE, IN
   THE FORM WITH MORE (SimplifyBindsFullySpec.v): two statements. They
   are proved (SimplifyNamedBinaryBindsFullyProofs.v).

   EACH IS A LANDED STATEMENT WITH ANOTHER CONCLUSION. The new
   statement, and the landed one that it is made from:
   - [prim_binary_binds_fully_statement], from
     [simplify_prim_binary_binds_statement] of
     SimplifyPrimitiveBinaryBindsSpec.v;
   - [named_binary_binds_fully_statement], from
     [simplify_named_binary_binds_statement] of
     SimplifyNamedBinaryBindsSpec.v.
   THE READINGS, THE GROUPS OF CLAIMS AND THE PREMISES ARE THOSE OF
   THE LANDED STATEMENT, WORD FOR WORD, with these more: the reading
   of the sets of names ([U]); ONE CLAIM, the group [result_names] of
   SimplifyBindsFullySpec.v; and FOUR PREMISES on the relation [kept]
   that the statement is of. See the head of each landed file for its
   premises, for what was observed of them on test calls, and for what
   it does not cover and does not say.

   THE FOUR PREMISES ON [kept]. It is transitive. It is kept by the
   three calls that the two functions and those that they call make on
   the accumulator, between the accumulator given and the one of the
   result: [DA.add_variable] ([kept_by_add_variable]); [DA.map_denv]
   with a function that keeps the typing environment
   ([kept_by_map_denv]: the text maps with [DE.add_cse] and with
   [DE.map_specialization_cost], which keep it);
   [DA.merge_debuginfo_rewrite] ([kept_by_merge_debuginfo]). NOT
   ASKED: that it is reflexive.

   WHAT IS CONCLUDED. Of [simplify_primitive]: the table of
   SimplifyBinaryBindsFullySpec.v ([binary_binds_fully_answer]), of
   the model's term on the two arguments, [dacc] being the accumulator
   given. Of [simplify_named]: where the primitive reads,
   [named_binds_fully] of SimplifyBindsFullySpec.v at the reading of a
   term of SimplifyResultBindsSpec.v. So the answer of
   [simplify_named] gives a [Let] what it takes ([named_binds_as], by
   the theorem of SimplifyBindsFullyProofs.v) and what it asks more of
   the binding. OF A PRIMITIVE THAT DOES NOT READ NOTHING IS SAID, as
   in the landed statements.

   WHICH STATEMENT TO TAKE. For a [Let], take
   [named_binary_binds_fully]: its conclusion gives what a statement
   of a [Let] takes of the term that is kept, and what it asks of
   the accumulator of the result (SimplifyBindsFullySpec.v). Take the
   landed [simplify_named_binary_binds] where the stronger form of
   the term is needed ([never_runs], [runs_as]).

   REACH: SAYS NOTHING OF THE COMPILER AS STATED: each of them assumes
   [make_constant_of_number] and [make_zero] of [makers];
   [make_naked_constant] of [result_makers]; [make_bool_constant] of
   [physical_equality]; [num_minus_one] of [numbers], which cannot all
   hold of the compiler, with no condition on the reading (README.md,
   the section CLAIMS THAT DO NOT HOLD OF THE COMPILER).

   ON RUNS: reach not shown. No count of the premises of these two
   statements on runs of Simplify is recorded (version 10 of the table
   of reach has no row of [simplify_primitive] nor of
   [simplify_named]); the heads of the two landed files say what was
   observed on test calls.

   This file follows no file of the compiler: it names the functions
   of the Rocq text of Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_named SimplifyPort.Simplify_primitive.
From SimplifyPort.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Flambda Flambda2_types Flambda_kind Flambda_primitive Name
  Or_invalid Removed_operations Simple Simplified_named Simplify_common
  Simplify_named_result Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec.
From SimplifyPortAgainstModel Require Export SimplifyNamedBinaryBindsSpec
  SimplifyBinaryBindsFullySpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. [simplify_primitive]                                                  *)
(* ======================================================================== *)

(* The statement of SimplifyPrimitiveBinaryBindsSpec.v, in the form
   with more. [dacc] is the accumulator that [simplify_primitive] is
   given. *)
Definition prim_binary_binds_fully_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (U : up_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    accumulator R -> physical_equality R -> unary_makers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    simples R -> primitive_texts X -> primitive_checks kind_of ->
    SimplifyPort.contracts.Port_monad.mk_ref_holds ->
    SimplifyPort.contracts.Port_monad.set_holds ->
    SimplifyPort.contracts.List.iter_is_its_text ->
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

(* BY WHAT THE PRIMITIVE READS AS: [named_binary_answer] of
   SimplifyNamedBinaryBindsSpec.v, with [named_binds_fully] in the
   place of [named_binds], at the reading of a term of
   SimplifyResultBindsSpec.v. [dacc] is the accumulator that
   [simplify_named] is given. OF A PRIMITIVE THAT DOES NOT READ
   NOTHING IS SAID. *)
Definition named_binary_fully_answer (R : readings) (U : up_readings)
    (kept : DA.t -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (prim : P.binary_primitive) (o1_m o2_m : simple) (x_m : variable)
    (tenv : Typing_env.t) (pattern : SimplifyPort.decl.Bound_pattern.t)
    (original : Named.t) (dacc : DA.t)
    (answer :
       SimplifyPort.decl.Simplified_named.or_rewritten
         (SimplifyPort.decl.Or_invalid.t SNR.t
          * SimplifyPort.decl.Removed_operations.t))
    : Prop :=
  match binary_primitive_reads prim with
  | Some prim_m =>
    named_binds_fully (result_term_reads R) U kept R good good' x_m
      (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m) tenv
      (binary_term prim_m o1_m o2_m) pattern original dacc answer
  | None => True
  end.

(* The statement of SimplifyNamedBinaryBindsSpec.v, in the form with
   more. *)
Definition named_binary_binds_fully_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (U : up_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    accumulator R -> physical_equality R -> unary_makers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    simples R -> primitive_texts X -> primitive_checks kind_of ->
    SimplifyPort.contracts.Port_monad.mk_ref_holds ->
    SimplifyPort.contracts.Port_monad.set_holds ->
    SimplifyPort.contracts.List.iter_is_its_text ->
    writes_no_reference -> library -> named_texts X -> named_results ->
    result_names R U ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (pattern : SimplifyPort.decl.Bound_pattern.t)
      (prim : P.binary_primitive) (o1 o2 : Simple.t) (dbg : Debuginfo.t)
      (simplify_function_body :
         SimplifyPort.decl.Simplify_common.simplify_function_body)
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
           (SimplifyPort.decl.Flambda.Prim (P.Binary prim o1 o2) dbg)
           simplify_function_body)
        (fun answer =>
           named_binary_fully_answer R U kept good good' prim o1_m o2_m x_m
             tenv pattern
             (SimplifyPort.decl.Flambda.Prim (P.Binary prim o1 o2) dbg) dacc
             answer).
