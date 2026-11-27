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


(* THE READINGS OF A HANDLER INLINED AT ITS ONE USE, for the unit of the
   way up of an [Apply_cont] whose continuation is
   [Linearly_used_and_inlinable] in the upwards environment. They
   continue SimplifyExprUpReadingsSpec.v and change nothing of it.

   1. THE RECORD [inline_readings] holds what Rocq cannot define: the
      parameters of a handler in their order, the variable of a
      parameter and of a bound variable, a variable as the model's and
      its kind, the name mode of a bound variable, and whether a value
      of [Are_rebuilding_terms.t] rebuilds terms. Each field is a
      FUNCTION, or a property.
   2. DEFINED: the parameters of a handler read as the model's
      variables; the MASK that Simplify's text makes, [own_mask] (a
      parameter has its [Let] unless its argument is the variable of
      that same parameter); what the upwards environment holds for a
      continuation whose handler is inlined; that an accumulator
      rebuilds terms.

   WHAT IS READ. The entry [Linearly_used_and_inlinable] reads with its
   parameters, their kinds (the kinds of their variables), the rebuilt
   handler and its free names. Nothing here says that the rebuilt
   handler is a rebuilding of the handler of the model: that is a
   premise of the theorem that uses these readings.

   THE READING OF A REBUILT [Let] ([rebuilt_of] of
   SimplifyExprReadingsSpec.v, which this file does not change): for the
   claim [re_create_let] to be true, it must read the binder of a [Let]
   AS IT IS STORED in the term, the variable that [RE.create_let] was
   given, and not open it with a fresh name (the compiler's
   [Let.pattern_match] does; [Let.pattern_match_for_printing] does not);
   and it must take the kind of the [Let] from that variable. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaBindersSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Are_rebuilding_terms Bound_parameter
  Bound_parameters Bound_var Continuation Continuation_in_env Name_mode
  Upwards_acc Variable_.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprUpReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

Record inline_readings : Type := {
  (* The parameters of a handler, in their order. If it is read
     wrongly, the claim of [Bound_parameters.to_list] is false. *)
  bps_list :
    SimplifyPort.decl.Bound_parameters.t ->
    list SimplifyPort.decl.Bound_parameter.t;
  (* The variable of a parameter. The same, of [BP.var_and_uid]. *)
  bp_var :
    SimplifyPort.decl.Bound_parameter.t -> SimplifyPort.decl.Variable_.t;
  (* A variable of the compiler as the model's variable, if it reads. If
     two variables read as one, the claim of [Name_occurrences.remove_var]
     is false. If none reads, no parameter reads. *)
  var_of :
    SimplifyPort.decl.Variable_.t -> option FlambdaModel.variable;
  (* The kind of a variable, as the model's. MEANT: the kind that the
     compiler gives the variable ([Variable.kind]). The reading of a
     rebuilt [Let] has it ([re_create_let]). *)
  var_kind :
    SimplifyPort.decl.Variable_.t -> FlambdaKindModel.flambda_kind;
  (* The variable and the name mode of a bound variable. If they are
     read wrongly, the claim of [Bound_var.create] is false. *)
  bv_var : SimplifyPort.decl.Bound_var.t -> SimplifyPort.decl.Variable_.t;
  bv_mode : SimplifyPort.decl.Bound_var.t -> SimplifyPort.decl.Name_mode.t;
  (* A value of [Are_rebuilding_terms.t] that says that terms are
     rebuilt. If it holds of one that says that they are not, the claim
     of [RE.create_let] is false. *)
  art_rebuilds : SimplifyPort.decl.Are_rebuilding_terms.t -> Prop
}.

(* ======================================================================== *)
(* 2. What is defined                                                       *)
(* ======================================================================== *)

(* The parameters of a handler read as [params]. *)
Definition params_read (I : inline_readings)
    (bp : SimplifyPort.decl.Bound_parameters.t)
    (params : list FlambdaModel.variable) : Prop :=
  Forall2 (fun p x => var_of I (bp_var I p) = Some x) (bps_list I bp) params.

(* The kinds of the parameters of a handler: those of their variables. *)
Definition params_kinds (I : inline_readings)
    (bp : SimplifyPort.decl.Bound_parameters.t)
    : list FlambdaKindModel.flambda_kind :=
  map (fun p => var_kind I (bp_var I p)) (bps_list I bp).

(* The argument [a] is the variable [x]. *)
Definition is_own (x : FlambdaModel.variable) (a : FlambdaModel.simple)
    : bool :=
  match a with
  | FlambdaModel.Var y => Pos.eqb x y
  | _ => false
  end.

(* THE MASK OF SIMPLIFY'S TEXT: [true] where the parameter has its
   [Let], [false] exactly where its argument is the variable of that
   same parameter (Simplify_apply_cont_expr.v,
   inline_linearly_used_continuation: [Delete_binding] where
   [Simple.equal arg (Simple.var param_var)]). *)
Definition own_mask (params : list FlambdaModel.variable)
    (args : list FlambdaModel.simple) : list bool :=
  map (fun xa => negb (is_own (fst xa) (snd xa))) (combine params args).

(* The upwards environment has for [k] a handler to inline at its one
   use: its parameters read as [params], with the kinds [kinds]; the
   rebuilt handler reads as [handler']; its free names read as those of
   [handler']. *)
Definition inlined_to (X : expr_readings) (U : up_readings)
    (I : inline_readings) (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t)
    (params : list FlambdaModel.variable)
    (kinds : list FlambdaKindModel.flambda_kind)
    (handler' : FlambdaModel.expr) : Prop :=
  exists (bp : SimplifyPort.decl.Bound_parameters.t)
    (re : SimplifyPort.decl.Rebuilt_expr.t)
    (fno : SimplifyPort.decl.Name_occurrences.t)
    (cm : SimplifyPort.decl.Cost_metrics.t),
    cont_in_env X uacc k
    = Some (SimplifyPort.decl.Continuation_in_env.Linearly_used_and_inlinable
              bp re fno cm)
    /\ params_read I bp params
    /\ params_kinds I bp = kinds
    /\ rebuilt_reads X re handler'
    /\ names_read U fno (FlambdaBindersSpec.free_variables_of_expr handler').

(* The accumulator rebuilds terms: what the text of
   [UA.are_rebuilding_terms] answers of it, if it returns. *)
Definition uacc_rebuilds (X : expr_readings) (I : inline_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t) : Prop :=
  if_returns
    (SimplifyPort.env.Upwards_acc.are_rebuilding_terms (ua_text X uacc))
    (art_rebuilds I).
