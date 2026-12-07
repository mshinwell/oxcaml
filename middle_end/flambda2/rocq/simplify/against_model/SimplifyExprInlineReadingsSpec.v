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


(* The readings of a handler that Simplify inlines at its one use, on the way
   up of an [Apply_cont] whose continuation is [Linearly_used_and_inlinable]
   in the upwards environment; they extend SimplifyExprUpReadingsSpec.v.
   README.md explains the terms reading, model and Rocq text of Simplify.

   The record [inline_readings] gives readings of parameters, variables and
   the flag for rebuilding terms, used by [inlined_to] and [uacc_rebuilds];
   [own_mask] says which parameters of an inlined handler keep their [Let].

   Under the premises of [re_create_let] (SimplifyExprInlineContractsSpec.v),
   the reading [rebuilt_of] must give the [Let] that [RE.create_let] returns
   the binder as it is stored and the kind of its variable ([var_kind]). The
   compiler's [Let.pattern_match_for_printing] shows that binder;
   [Let.pattern_match] gives it a fresh name. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind FlambdaBindersSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Are_rebuilding_terms Bound_parameter
  Bound_parameters Bound_var Continuation Continuation_in_env Name_mode
  Upwards_acc Variable_.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec.
From SimplifyAgainstModel Require Export SimplifyExprUpReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

Record inline_readings : Type := {
  (* The parameters of a handler, in their order. The contract on
     [Bound_parameters.to_list] is false if they are given wrongly. *)
  bps_list :
    Simplify.decl.Bound_parameters.t ->
    list Simplify.decl.Bound_parameter.t;
  (* The variable of a parameter. The contract on [BP.var_and_uid] requires
     it as the first component of the result. *)
  bp_var :
    Simplify.decl.Bound_parameter.t -> Simplify.decl.Variable_.t;
  (* The model's variable for a variable of the compiler, if it has one.
     The contract on [Name_occurrences.remove_var] can fail if two
     variables have the same reading. *)
  var_of :
    Simplify.decl.Variable_.t -> option FlambdaIdentifiers.variable;
  (* The kind of a variable in the model, meant to be the kind that the
     compiler gives it ([Variable.kind]). Under its premises,
     [re_create_let] requires this kind for the resulting [Let]. *)
  var_kind :
    Simplify.decl.Variable_.t -> FlambdaKind.flambda_kind;
  (* The variable and the name mode of a bound variable. The contract on
     [Bound_var.create] is false if they are given wrongly. *)
  bv_var : Simplify.decl.Bound_var.t -> Simplify.decl.Variable_.t;
  bv_mode : Simplify.decl.Bound_var.t -> Simplify.decl.Name_mode.t;
  (* Holds of a value of [Are_rebuilding_terms.t] that says that terms are
     rebuilt. The contract on [RE.create_let] can fail if it holds of one
     that says that they are not. *)
  art_rebuilds : Simplify.decl.Are_rebuilding_terms.t -> Prop
}.

(* ======================================================================== *)
(* 2. What is defined                                                       *)
(* ======================================================================== *)

(* The parameters of a handler have the readings [params], in order. *)
Definition params_read (I : inline_readings)
    (bp : Simplify.decl.Bound_parameters.t)
    (params : list FlambdaIdentifiers.variable) : Prop :=
  Forall2 (fun p x => var_of I (bp_var I p) = Some x) (bps_list I bp) params.

(* The kinds of the parameters of a handler: those of their variables. *)
Definition params_kinds (I : inline_readings)
    (bp : Simplify.decl.Bound_parameters.t)
    : list FlambdaKind.flambda_kind :=
  map (fun p => var_kind I (bp_var I p)) (bps_list I bp).

(* The argument [a] is the variable [x]. *)
Definition is_own (x : FlambdaIdentifiers.variable) (a : FlambdaIdentifiers.simple)
    : bool :=
  match a with
  | FlambdaIdentifiers.Var y => Pos.eqb x y
  | _ => false
  end.

(* A parameter keeps its [Let] unless its argument is its own variable. This
   models inline_linearly_used_continuation (Simplify_apply_cont_expr.v):
   [Delete_binding] where [Simple.equal arg (Simple.var param_var)]. *)
Definition own_mask (params : list FlambdaIdentifiers.variable)
    (args : list FlambdaIdentifiers.simple) : list bool :=
  map (fun xa => negb (is_own (fst xa) (snd xa))) (combine params args).

(* [k] has in the upwards environment a handler to inline: its parameters
   have the readings [params] and kinds [kinds], the rebuilt handler has the
   reading [handler'], and its free names give its free variables. *)
Definition inlined_to (X : expr_readings) (U : up_readings)
    (I : inline_readings) (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t)
    (params : list FlambdaIdentifiers.variable)
    (kinds : list FlambdaKind.flambda_kind)
    (handler' : FlambdaTermLanguage.expr) : Prop :=
  exists (bp : Simplify.decl.Bound_parameters.t)
    (re : Simplify.decl.Rebuilt_expr.t)
    (fno : Simplify.decl.Name_occurrences.t)
    (cm : Simplify.decl.Cost_metrics.t),
    cont_in_env X uacc k
    = Some (Simplify.decl.Continuation_in_env.Linearly_used_and_inlinable
              bp re fno cm)
    /\ params_read I bp params
    /\ params_kinds I bp = kinds
    /\ rebuilt_reads X re handler'
    /\ names_read U fno (FlambdaBindersSpec.free_variables_of_expr handler').

(* The accumulator rebuilds terms: if the text of [UA.are_rebuilding_terms]
   returns for it, [art_rebuilds] holds of the answer. *)
Definition uacc_rebuilds (X : expr_readings) (I : inline_readings)
    (uacc : Simplify.decl.Upwards_acc.t) : Prop :=
  if_returns
    (Simplify.env.Upwards_acc.are_rebuilding_terms (ua_text X uacc))
    (art_rebuilds I).
