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


(* The theorem here, proved in SimplifyNamedBinaryBindsProofs.v, is about
   [simplify_named] at a binary primitive. Its text in Simplify_named.v follows
   lines 69 to 250 and 317 to 333 of simplify/simplify_named.ml, and it calls
   [simplify_primitive] (SimplifyPrimitiveBinaryBindsSpec.v). README.md explains
   the terms reading, contract, model and Rocq text.

   If [simplify_named] returns an answer, [named_binary_answer] holds of it. For
   the arithmetic and the comparison of tagged immediates and for physical
   equality, this is [named_binds] for the model's term of the primitive on
   [o1_m] and [o2_m], the readings of its arguments. The answer is not
   [Rewritten], and [never_runs] holds of the term if the answer is Invalid.
   Otherwise, if [bindings_to_place] returns, it gives one binding, whose term
   has a reading related to the model's term by [runs_as]; if [SNR.dacc] returns
   an accumulator, there is a [tenv'] such that [accumulator_reads] holds of the
   two and [let_starts] relates [tenv] to [tenv']. For any other primitive the
   conclusion is [True].

   The theorem assumes the twenty groups of contracts and four further premises
   that the theorem of SimplifyPrimitiveBinaryBindsSpec.v assumes, [library]
   (SimplifyExprContractsSpec.v), and [named_texts] and [named_results],
   declared here. It assumes that [dacc] has [tenv] as a reading
   ([accumulator_reads]); that [tenv] has well formed types and has [o1_m] and
   [o2_m] at the normal name mode; that the result variable [x] has the reading
   [x_m] at the normal name mode; and the premises on calls [pattern_binds] and
   [primitive_premises], below. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_named Simplify.Simplify_primitive.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda2_types Flambda_kind
  Flambda_primitive Name Name_mode Or_invalid Removed_operations
  Simple Simplified_named Simplify_common Simplify_named_result
  Simplify_primitive Simplify_primitive_result Specialization_cost
  Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec.
From SimplifyAgainstModel Require Export
  SimplifyPrimitiveBinaryBindsSpec.
Import ListNotations.

(* These are short names for the module of the Rocq text of [simplify_named] and
   for the declared module of its results. *)
Module SN := Simplify.Simplify_named.
Module SNR := Simplify.decl.Simplify_named_result.

(* ======================================================================== *)
(* 1. Two declared functions run as their texts                             *)
(* ======================================================================== *)

Record named_texts (X : expr_readings) : Prop := {
  (* [Simplify_primitive.simplify_primitive] runs as its text
     ([runs_as_text], SimplifyExprContractsSpec.v): the whole function, for
     a primitive of every arity, with the functions of the file that it
     calls. *)
  (* This is assumed. The text is at lines 153 to 339 and 46 to 150 of
     Simplify_primitive.v, from simplify/simplify_primitive.ml lines 23 to
     235. *)
  text_simplify_primitive :
    forall (dacc : DA.t) (prim : P.t) (dbg : Debuginfo.t) (x : Bound_var.t),
      runs_as_text
        (Simplify.decl.Simplify_primitive.simplify_primitive dacc prim
           dbg x)
        (fun r => r)
        (Simplify.Simplify_primitive.simplify_primitive dacc prim dbg x);
  (* [DE.map_specialization_cost] runs as its text. The claim compares
     results through [de_text]. *)
  (* This is assumed. The text is at lines 2291 to 2295 of
     env/Downwards_env.v, from simplify/env/downwards_env.ml lines 892 to
     894. *)
  text_de_map_specialization_cost :
    forall
      (f : Simplify.decl.Specialization_cost.t ->
           M Simplify.decl.Specialization_cost.t)
      (denv : Simplify.decl.Downwards_env.t),
      runs_as_text
        (Simplify.decl.Downwards_env.map_specialization_cost f denv)
        (de_text X)
        (Simplify.env.Downwards_env.map_specialization_cost f
           (de_text X denv))
}.

(* ======================================================================== *)
(* 2. The result that [simplify_named] makes                                *)
(* ======================================================================== *)

Record named_results : Prop := {
  (* For each result of [Simplify_named_result.create], every returning call of
     [bindings_to_place] on that result gives the singleton list containing the
     supplied binding. *)
  (* This is assumed, after a reading of simplify/simplify_named_result.ml,
     lines 25 to 31, where the record holds the accumulator and the list of
     the one binding, and line 61, where the getter is the field. *)
  created_bindings :
    forall (dacc : DA.t)
      (binding : Simplify.decl.Simplified_named.binding_to_place),
      if_returns (SNR.create dacc binding)
        (fun result =>
           if_returns (SNR.bindings_to_place result)
             (fun bindings => bindings = [binding]));
  (* For each result of [Simplify_named_result.create], every returning call of
     [SNR.dacc] on that result gives the supplied accumulator. *)
  (* This is assumed, after a reading of simplify/simplify_named_result.ml,
     lines 25 to 31 and 56. *)
  created_dacc :
    forall (dacc : DA.t)
      (binding : Simplify.decl.Simplified_named.binding_to_place),
      if_returns (SNR.create dacc binding)
        (fun result =>
           if_returns (SNR.dacc result) (fun dacc' => dacc' = dacc))
}.

(* ======================================================================== *)
(* 3. The premises on what the calls return                                 *)
(* ======================================================================== *)

(* For each mode returned for the pattern, [Name_mode.is_normal] must answer
   true if it returns. Independently, any result of
   [Bound_pattern.must_be_singleton] must be [x]. *)
Definition pattern_binds (pattern : Simplify.decl.Bound_pattern.t)
    (x : Bound_var.t) : Prop :=
  if_returns (Simplify.decl.Bound_pattern.name_mode pattern)
    (fun mode =>
       if_returns (Simplify.decl.Name_mode.is_normal mode)
         (fun normal => normal = true))
  /\ if_returns (Simplify.decl.Bound_pattern.must_be_singleton pattern)
       (fun v => v = x).

(* The calls of [DA.map_denv], which notes the cost of specialization of the
   primitive, and of [DE.add_inlined_debuginfo] make the accumulator and the
   debugging information that [simplify_primitive] is given. For whatever they
   return, [cse_finds_nothing] and [premises_after_cse]
   (SimplifyPrimitiveBinaryBindsSpec.v) hold. *)
Definition primitive_premises (R : readings) (X : expr_readings)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (prim : P.binary_primitive) (o1 o2 : Simple.t) (dbg : Debuginfo.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
    (o1_m o2_m : simple) : Prop :=
  if_returns
    (Simplify.decl.Downwards_acc.map_denv dacc
       (Simplify.decl.Downwards_env.map_specialization_cost
          (Simplify.decl.Specialization_cost.add_prim x
             (P.Binary prim o1 o2))))
    (fun dacc1 =>
       if_returns (Simplify.decl.Downwards_acc.denv dacc1)
         (fun denv1 =>
            if_returns
              (Simplify.decl.Downwards_env.add_inlined_debuginfo denv1
                 dbg)
              (fun dbg1 =>
                 cse_finds_nothing dacc1 prim o1 o2
                 /\ premises_after_cse R X var_of good good' dacc1 prim o1
                      o2 dbg1 x tenv x_m o1_m o2_m))).

(* ======================================================================== *)
(* 4. What the answer gives the [Let]                                       *)
(* ======================================================================== *)

(* [d] is the defining expression of the [Let] in the model, [x_m] its variable
   and [kind] its kind; [pattern] and [original] are the pattern and the
   defining expression that [simplify_named] is given. The conditions are those
   of [result_binds] (SimplifyResultBindsSpec.v), with two differences for an
   answer [Ok]. The term and the accumulator come from the getters
   [bindings_to_place] and [SNR.dacc], each asked about separately and only if
   it returns. The list of bindings must be one [Keep_binding] of [pattern] with
   [original] as its original. *)
Definition named_binds (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (pattern : Simplify.decl.Bound_pattern.t) (original : Named.t)
    (answer :
       Simplify.decl.Simplified_named.or_rewritten
         (Simplify.decl.Or_invalid.t SNR.t
          * Simplify.decl.Removed_operations.t))
    : Prop :=
  match answer with
  | Simplify.decl.Simplified_named.Rewritten _ => False
  | Simplify.decl.Simplified_named.Simplified (outcome, _) =>
    match outcome with
    | Simplify.decl.Or_invalid.Invalid => never_runs tenv d
    | Simplify.decl.Or_invalid.Ok named_result =>
      if_returns (SNR.bindings_to_place named_result)
        (fun bindings =>
           exists (sn : Simplify.decl.Simplified_named.t) (d' : named),
             bindings
             = [Simplify.decl.Simplified_named.Keep_binding pattern sn
                  (Some original)]
             /\ result_term_reads R
                  (Simplify.decl.Simplified_named.named sn) d'
             /\ runs_as tenv d d')
      /\ if_returns (SNR.dacc named_result)
           (fun dacc' =>
              exists tenv' : Typing_env.t,
                accumulator_reads R dacc' tenv'
                /\ let_starts good good' tenv x_m kind d tenv')
    end
  end.

(* For the primitives to which [binary_primitive_reads]
   (SimplifyResultBindsSpec.v) gives a model counterpart, this is [named_binds]
   of the model's term of the primitive on the two arguments, at the kind of its
   results. *)
Definition named_binary_answer (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (prim : P.binary_primitive) (o1_m o2_m : simple) (x_m : variable)
    (tenv : Typing_env.t) (pattern : Simplify.decl.Bound_pattern.t)
    (original : Named.t)
    (answer :
       Simplify.decl.Simplified_named.or_rewritten
         (Simplify.decl.Or_invalid.t SNR.t
          * Simplify.decl.Removed_operations.t))
    : Prop :=
  match binary_primitive_reads prim with
  | Some prim_m =>
    named_binds R good good' x_m
      (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m) tenv
      (binary_term prim_m o1_m o2_m) pattern original answer
  (* CR-someday mshinwell: When [binary_primitive_reads] returns [None] the
     conclusion is [True]: nothing is shown of a [Rewritten] answer, or of
     reification and the constants that it lifts. *)
  | None => True
  end.

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

(* The defining expression is [prim] on [o1] and [o2], with the debugging
   information [dbg]. The theorem assumes that [o1] and [o2] have the
   readings [o1_m] and [o2_m]. It assumes [pattern_binds pattern x] and
   [bound_variable_reads var_of x x_m]. Nothing is assumed of
   [simplify_function_body], the function that [simplify_named] passes to
   the sets of closures. *)

(* CR-someday mshinwell: No witness yet shows that the premises on what calls
   return, such as [pattern_binds] and [primitive_premises], can hold, nor
   that all the premises can hold together. SimplifyBindsWitnessSpec.v
   shows only that the premises about the model hold together, of two
   closed instances. *)
Definition simplify_named_binary_binds_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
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
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (pattern : Simplify.decl.Bound_pattern.t)
      (prim : P.binary_primitive) (o1 o2 : Simple.t) (dbg : Debuginfo.t)
      (simplify_function_body :
         Simplify.decl.Simplify_common.simplify_function_body)
      (x : Bound_var.t) (tenv : Typing_env.t) (o1_m o2_m : simple)
      (x_m : variable),
      accumulator_reads R dacc tenv ->
      simple_reads R o1 o1_m ->
      simple_reads R o2 o2_m ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o1_m = true ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o2_m = true ->
      types_well_formed tenv ->
      (* CR-someday mshinwell: Cover the non-normal name mode branch of
         Simplify_named.v. In that branch the text simplifies the arguments
         without calling [simplify_primitive]. *)
      pattern_binds pattern x ->
      bound_variable_reads var_of x x_m ->
      primitive_premises R X var_of good good' dacc prim o1 o2 dbg x tenv
        x_m o1_m o2_m ->
      if_returns
        (SN.simplify_named dacc pattern
           (Simplify.decl.Flambda.Prim (P.Binary prim o1 o2) dbg)
           simplify_function_body)
        (fun answer =>
           named_binary_answer R good good' prim o1_m o2_m x_m tenv pattern
             (Simplify.decl.Flambda.Prim (P.Binary prim o1 o2) dbg)
             answer).
