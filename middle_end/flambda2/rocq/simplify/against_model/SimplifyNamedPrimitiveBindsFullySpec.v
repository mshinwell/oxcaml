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

(* The theorem here, proved in SimplifyNamedPrimitiveBindsFullyProofs.v, is
   about [simplify_named] (Simplify_named.v) where the defining expression is
   a primitive [prim] of any arity and the pattern binds one variable at the
   normal name mode. README.md explains the terms reading, contract, model
   and Rocq text of Simplify. At a primitive, the text (Simplify_named.v
   lines 143 to 244 and 401 to 425) notes the cost of specialization in the
   accumulator and calls the declared [simplify_primitive]; for a result
   with a term that passes the check of invariants, it calls the declared
   [try_to_reify] if the flag [try_reify] is true.

   If [simplify_named] returns, [named_binds_fully] (SimplifyBindsFullySpec.v)
   holds of its answer, at the reading [rd] of the terms of results and with
   [dacc] as the accumulator given.

   The theorem uses no theorem about [simplify_primitive]. The premise
   [primitive_calls] asks of its result [result_binds_fully] and either
   [does_not_reify] or [reifies_by_keeping] (SimplifyReifiesSpec.v), under
   which reification keeps the term and the accumulator; so the theorem is
   about no particular primitive. It also assumes that [kept] is transitive
   and holds across [DA.map_denv] with a function that keeps the typing
   environment ([kept_by_map_denv]), [accumulator_reads] of [dacc] and
   [tenv], and [pattern_binds]. It assumes six groups of contracts, which
   are unproved claims: [texts], [library], [named_results], [cost_texts],
   [reification_text] and [or_invalid_map]. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_named Simplify.lifting.Reification.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda2_types Flambda_kind
  Flambda_primitive Name Name_mode Or_invalid Reification
  Removed_operations Simple Simplified_named Simplify_common
  Simplify_named_result Simplify_primitive Simplify_primitive_result
  Specialization_cost Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaMeetSpec.
From SimplifyAgainstModel Require Export SimplifyReifiesSpec
  SimplifyOrInvalidMapContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Three declared functions run as their texts                           *)
(* ======================================================================== *)

(* These are the two claims of text by which the accumulator notes the cost
   of specialization. Each is a field of another group, word for word, so
   that the theorem takes no group that says that [simplify_primitive] runs
   as its text. *)
Record cost_texts (X : expr_readings) : Prop := {
  (* [DA.map_denv] runs as its text (env/Downwards_acc.v lines 234 to 237;
     simplify/env/downwards_acc.ml line 122). It is [text_da_map_denv] of
     [primitive_texts] (SimplifyPrimitiveBinaryBindsSpec.v), word for word. *)
  map_denv_is_its_text :
    forall (dacc : Simplify.decl.Downwards_acc.t)
      (f : Simplify.decl.Downwards_env.t ->
           M Simplify.decl.Downwards_env.t),
      runs_as_text (Simplify.decl.Downwards_acc.map_denv dacc f)
        (da_text X)
        (Simplify.env.Downwards_acc.map_denv (da_text X dacc) f);
  (* [DE.map_specialization_cost] runs as its text (env/Downwards_env.v
     lines 2291 to 2295; simplify/env/downwards_env.ml lines 892 to 894). It
     is [text_de_map_specialization_cost] of [named_texts]
     (SimplifyNamedBinaryBindsSpec.v), word for word. *)
  map_specialization_cost_is_its_text :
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

Record reification_text : Prop := {
  (* [Reification.try_to_reify] runs as its text: the whole function, with
     the two functions of its file that it calls where it lifts a constant
     (lifting/Reification.v lines 281 to 333, with 46 to 278; the original:
     simplify/lifting/reification.ml lines 19 to 199). *)
  text_try_to_reify :
    forall (dacc : DA.t) (dbg : Debuginfo.t)
      (term : Simplify.decl.Simplified_named.t) (x : Bound_var.t)
      (kind : K.t) (allow_lifting : bool),
      runs_as_text
        (Simplify.decl.Reification.try_to_reify dacc dbg term x kind
           allow_lifting)
        (fun out => out)
        (Simplify.lifting.Reification.try_to_reify dacc dbg term x kind
           allow_lifting)
}.

(* ======================================================================== *)
(* 2. The premise on what the calls return                                  *)
(* ======================================================================== *)

(* The premise on the declared calls up to [simplify_primitive], in the form
   of [primitive_premises] (SimplifyNamedBinaryBindsSpec.v): if [DA.map_denv]
   returns [dacc1] with [accumulator_reads] of [dacc1] and [tenv], and the
   later calls return, [holds] is asked of [dacc1] and the result. *)
Definition primitive_calls (R : readings) (dacc : DA.t) (prim : P.t)
    (dbg : Debuginfo.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (holds : DA.t -> SPR.t -> Prop) : Prop :=
  if_returns
    (Simplify.decl.Downwards_acc.map_denv dacc
       (Simplify.decl.Downwards_env.map_specialization_cost
          (Simplify.decl.Specialization_cost.add_prim x prim)))
    (fun dacc1 =>
       accumulator_reads R dacc1 tenv ->
       if_returns (Simplify.decl.Downwards_acc.denv dacc1)
         (fun denv1 =>
            if_returns
              (Simplify.decl.Downwards_env.add_inlined_debuginfo denv1
                 dbg)
              (fun dbg1 =>
                 if_returns
                   (Simplify.decl.Simplify_primitive.simplify_primitive
                      dacc1 prim dbg1 x)
                   (holds dacc1)))).

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* [prim] with [dbg] is the defining expression, [d] the defining expression
   in the model, [x_m] the variable of the [Let] and [kind] its kind; the
   pattern binds [x]. Nothing is asked of [simplify_function_body]. *)
Definition named_primitive_keeps_fully_statement : Prop :=
  forall
    (rd : Simplify.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (R : readings) (X : expr_readings) (U : up_readings),
    texts X -> library -> named_results -> cost_texts X ->
    reification_text -> or_invalid_map ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (pattern : Simplify.decl.Bound_pattern.t)
      (prim : P.t) (dbg : Debuginfo.t)
      (simplify_function_body :
         Simplify.decl.Simplify_common.simplify_function_body)
      (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (kind : flambda_kind) (d : named),
      (forall dacc1 dacc2 dacc3 : DA.t,
         kept dacc1 dacc2 -> kept dacc2 dacc3 -> kept dacc1 dacc3) ->
      kept_by_map_denv X kept ->
      accumulator_reads R dacc tenv ->
      pattern_binds pattern x ->
      (* CR-someday mshinwell: This premise leaves out results of
         [simplify_primitive] with the flag [try_reify] true where
         reification answers another simple or Invalid, or lifts a constant:
         [reifies_by_keeping] asks that it keep the term and the
         accumulator. *)
      primitive_calls R dacc prim dbg x tenv
        (fun (dacc1 : DA.t) (r : SPR.t) =>
           result_binds_fully rd U kept good good' R x_m kind tenv d dacc1
             r
           /\ (does_not_reify r \/ reifies_by_keeping prim x r)) ->
      if_returns
        (SN.simplify_named dacc pattern
           (Simplify.decl.Flambda.Prim prim dbg) simplify_function_body)
        (fun answer =>
           named_binds_fully rd U kept R good good' x_m kind tenv d pattern
             (Simplify.decl.Flambda.Prim prim dbg) dacc answer).
