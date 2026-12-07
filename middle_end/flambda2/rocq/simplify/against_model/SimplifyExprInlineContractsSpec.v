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


(* This file holds the contracts of the theorem about the way up of an
   [Apply_cont] whose handler is inlined at its one use, under the readings
   of SimplifyExprReadingsSpec.v, SimplifyExprUpReadingsSpec.v and
   SimplifyExprInlineReadingsSpec.v. README.md explains the terms contract,
   reading and Rocq text of Simplify, and [if_returns]. Every field of the
   two groups below, and the claim of section 3, is an unproved claim about
   the compiler.

   [inline_texts] says that seven declared functions of Simplify run as
   their Rocq texts, in the form [runs_as_text]. [inline_terms] holds twenty
   claims about the functions of the compiler's terms, names and lists that
   those texts and [inline_linearly_used_continuation] call.

   [simple_equal_is_equality], about [Simple.equal], stands under its own
   name: a statement that takes it names it, and a statement that takes
   [inline_terms] does not take it with that group. The theorem also takes
   [create_simple_is_simple] (FlambdaPortIntArithOtherSideResultSpec.v) by
   its name; the group [makers] of SimplifyContractsSpec.v holds it as
   [make_simple]. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaBindersSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Expr_builder Simplify.env.Upwards_acc.
From Simplify.decl Require Are_rebuilding_terms Bound_parameter
  Bound_parameters Bound_pattern Bound_var Cost_metrics Expr_builder Flambda
  Flambda_debug_uid List ListLabels Name_mode Name_occurrences Rebuilt_expr
  Simple Simplified_named Target_system Upwards_acc Variable_.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyContractsSpec.
From SimplifyAgainstModel Require Export SimplifyExprUpContractsSpec
  SimplifyExprInlineReadingsSpec.
Import ListNotations.

(* [a] is an answer of [m]: some run of [m] returns it. The same definition
   is in SimplifySwitchUpContractsSpec.v. *)
Definition answer_of {A : Type} (m : M A) (a : A) : Prop :=
  exists (n : nat) (s s' : ocaml_state), run m n s = Returned a s'.

(* ======================================================================== *)
(* 1. The declared functions of Simplify                                    *)
(* ======================================================================== *)

(* Declared functions of Simplify that run as their Rocq texts. [X] gives
   the record of the text for an accumulator ([ua_text]). *)
Record inline_texts (X : expr_readings) : Prop := {
  (* [EB.make_new_let_bindings] runs as its text, Expr_builder.v lines 240 to
     293, which follows simplify/expr_builder.ml lines 164 to 202. *)
  text_eb_make_new_let_bindings :
    forall (uacc : Simplify.decl.Upwards_acc.t)
      (bs : list Simplify.decl.Simplified_named.binding_to_place)
      (body : Simplify.decl.Rebuilt_expr.t),
      runs_as_text
        (Simplify.decl.Expr_builder.make_new_let_bindings uacc bs body)
        (fun r => r)
        (Simplify.Expr_builder.make_new_let_bindings uacc bs body);
  (* [UA.name_occurrences] is the projection of its field of the text
     (env/Upwards_acc.v lines 46 to 56; simplify/env/upwards_acc.ml,
     name_occurrences). *)
  text_ua_name_occurrences :
    forall uacc : Simplify.decl.Upwards_acc.t,
      runs_as_text (Simplify.decl.Upwards_acc.name_occurrences uacc)
        (fun no => no)
        (ret (Simplify.env.Upwards_acc.name_occurrences (ua_text X uacc)));
  (* [UA.cost_metrics] is the projection of its field
     (simplify/env/upwards_acc.ml, cost_metrics). *)
  text_ua_cost_metrics :
    forall uacc : Simplify.decl.Upwards_acc.t,
      runs_as_text (Simplify.decl.Upwards_acc.cost_metrics uacc)
        (fun cm => cm)
        (ret (Simplify.env.Upwards_acc.cost_metrics (ua_text X uacc)));
  (* [UA.with_name_occurrences] runs as its text, env/Upwards_acc.v lines 239
     to 242, which follows simplify/env/upwards_acc.ml lines 119 to 122. *)
  text_ua_with_name_occurrences :
    forall (uacc : Simplify.decl.Upwards_acc.t)
      (no : Simplify.decl.Name_occurrences.t),
      runs_as_text
        (Simplify.decl.Upwards_acc.with_name_occurrences uacc no)
        (ua_text X)
        (Simplify.env.Upwards_acc.with_name_occurrences (ua_text X uacc)
           no);
  (* [UA.with_cost_metrics] runs as its text, env/Upwards_acc.v lines 294 to
     296, which follows simplify/env/upwards_acc.ml line 143. *)
  text_ua_with_cost_metrics :
    forall (cm : Simplify.decl.Cost_metrics.t)
      (uacc : Simplify.decl.Upwards_acc.t),
      runs_as_text (Simplify.decl.Upwards_acc.with_cost_metrics cm uacc)
        (ua_text X)
        (Simplify.env.Upwards_acc.with_cost_metrics cm (ua_text X uacc));
  (* [UA.add_cost_metrics_and_with_name_occurrences] runs as its text,
     env/Upwards_acc.v lines 337 to 343, which follows
     simplify/env/upwards_acc.ml lines 156 to 160. *)
  text_ua_add_cost_metrics_and_with_name_occurrences :
    forall (uacc : Simplify.decl.Upwards_acc.t)
      (cm : Simplify.decl.Cost_metrics.t)
      (no : Simplify.decl.Name_occurrences.t),
      runs_as_text
        (Simplify.decl.Upwards_acc
           .add_cost_metrics_and_with_name_occurrences uacc cm no)
        (ua_text X)
        (Simplify.env.Upwards_acc
           .add_cost_metrics_and_with_name_occurrences (ua_text X uacc) cm no);
  (* [UA.are_rebuilding_terms] runs as its text, env/Upwards_acc.v lines 152
     to 154, which follows simplify/env/upwards_acc.ml line 95. This is word
     for word the field of this name of the group [switches_up]
     (SimplifySwitchUpContractsSpec.v), stated again so that the theorem
     does not take that whole group. *)
  text_ua_are_rebuilding_terms :
    forall uacc : Simplify.decl.Upwards_acc.t,
      runs_as_text (Simplify.decl.Upwards_acc.are_rebuilding_terms uacc)
        (fun a => a)
        (Simplify.env.Upwards_acc.are_rebuilding_terms (ua_text X uacc))
}.

(* ======================================================================== *)
(* 2. The terms, names and lists                                            *)
(* ======================================================================== *)

(* Claims about the functions of the compiler's terms, names and lists. *)
Record inline_terms (R : readings) (X : expr_readings) (U : up_readings)
    (I : inline_readings) : Prop := {
  (* Two sets of name occurrences that are physically equal are equal
     (OCaml's physical equality). *)
  phys_equal_names :
    forall a b : Simplify.decl.Name_occurrences.t,
      if_returns (phys_equal a b) (fun e => e = true -> a = b);
  (* [Bound_parameters.to_list] answers the parameters in their order, as
     [bps_list] gives them (nominal/bound_parameters.ml, to_list). *)
  bps_to_list :
    forall bp : Simplify.decl.Bound_parameters.t,
      runs_as_text (Simplify.decl.Bound_parameters.to_list bp)
        (fun l => l) (ret (bps_list I bp));
  (* The first component returned by [Bound_parameter.var_and_uid] is the
     parameter's variable, as [bp_var] gives it (nominal/bound_parameter.ml,
     var_and_uid). *)
  bp_var_and_uid :
    forall p : Simplify.decl.Bound_parameter.t,
      if_returns (Simplify.decl.Bound_parameter.var_and_uid p)
        (fun vu => fst vu = bp_var I p);
  (* [Simple.var] of a variable with the reading [x] has the reading [Var x]
     (identifiers/int_ids.ml, Simple.var). *)
  simple_var :
    forall (v : Simplify.decl.Variable_.t) (x : FlambdaIdentifiers.variable),
      var_of I v = Some x ->
      if_returns (Simplify.decl.Simple.var v)
        (fun s => simple_reads R s (FlambdaIdentifiers.Var x));
  (* [Bound_var.create] gives a bound variable with the variable and the name
     mode given (nominal/bound_var.ml, create). *)
  bound_var_create :
    forall (v : Simplify.decl.Variable_.t)
      (uid : Simplify.decl.Flambda_debug_uid.t)
      (nm : Simplify.decl.Name_mode.t),
      if_returns (Simplify.decl.Bound_var.create v uid nm)
        (fun bv => bv_var I bv = v /\ bv_mode I bv = nm);
  (* [Bound_var.var] answers the variable (nominal/bound_var.ml, var). *)
  bound_var_var :
    forall bv : Simplify.decl.Bound_var.t,
      if_returns (Simplify.decl.Bound_var.var bv)
        (fun v => v = bv_var I bv);
  (* [Bound_pattern.singleton] is the constructor [Singleton]
     (nominal/bound_pattern.ml, singleton). *)
  bound_pattern_singleton :
    forall bv : Simplify.decl.Bound_var.t,
      if_returns (Simplify.decl.Bound_pattern.singleton bv)
        (fun p => p = Simplify.decl.Bound_pattern.Singleton bv);
  (* The name mode of a [Singleton] is that of its variable
     (nominal/bound_pattern.ml, name_mode). *)
  bound_pattern_name_mode :
    forall bv : Simplify.decl.Bound_var.t,
      if_returns
        (Simplify.decl.Bound_pattern.name_mode
           (Simplify.decl.Bound_pattern.Singleton bv))
        (fun nm => nm = bv_mode I bv);
  (* The fold of the bound variables of a [Singleton] runs as the function
     on its variable (nominal/bound_pattern.ml, fold_all_bound_vars). *)
  bound_pattern_fold_singleton :
    forall (A : Type) (bv : Simplify.decl.Bound_var.t) (a : A)
      (f : A -> Simplify.decl.Bound_var.t -> M A),
      runs_as_text
        (Simplify.decl.Bound_pattern.fold_all_bound_vars
           (Simplify.decl.Bound_pattern.Singleton bv) a f)
        (fun r => r) (f a bv);
  (* The name mode [normal] is not phantom (nominal/name_mode.ml,
     is_phantom). *)
  name_mode_normal :
    if_returns
      (Simplify.decl.Name_mode.is_phantom
         Simplify.decl.Name_mode.normal)
      (fun b => b = false);
  (* [Simplified_named.create] of a simple with the reading [a] gives that
     simple, and free names that [names_read] relates to the free variables
     of [a] (simplify/simplified_named.ml and Simplified_named.v, create). *)
  sn_create_simple :
    forall (mw : Simplify.decl.Target_system.Machine_width.t)
      (s : Simplify.decl.Simple.t) (a : FlambdaIdentifiers.simple),
      simple_reads R s a ->
      if_returns
        (Simplify.decl.Simplified_named.create mw
           (Simplify.decl.Flambda.Simple s))
        (fun r =>
           Simplify.decl.Simplified_named.named r
           = Simplify.decl.Simplified_named.Simple s
           /\ names_read U (Simplify.decl.Simplified_named.free_names r)
                (FlambdaBindersSpec.free_variables_of_simple a));
  (* [Simplified_named.to_named] of a simple is the simple
     (simplify/simplified_named.ml and Simplified_named.v, to_named). *)
  sn_to_named_simple :
    forall s : Simplify.decl.Simple.t,
      if_returns
        (Simplify.decl.Simplified_named.to_named
           (Simplify.decl.Simplified_named.Simple s))
        (fun n => n = Simplify.decl.Flambda.Simple s);
  (* [Name_occurrences.remove_var] removes the variable with the reading [x]
     (nominal/name_occurrences.ml, remove_var). *)
  names_remove_var :
    forall (no : Simplify.decl.Name_occurrences.t)
      (v : Simplify.decl.Variable_.t) (x : FlambdaIdentifiers.variable),
      var_of I v = Some x ->
      if_returns (Simplify.decl.Name_occurrences.remove_var no v)
        (fun c =>
           forall y : FlambdaIdentifiers.variable,
             In y (names_of U c) <-> In y (names_of U no) /\ y <> x);
  (* The fold of the code and sets of closures of a simple answers its start
     value (terms/flambda.ml, Named.fold_code_and_sets_of_closures). *)
  named_fold_simple :
    forall (A : Type) (s : Simplify.decl.Simple.t) (a : A) f g,
      if_returns
        (Simplify.decl.Flambda.Import_.Named.fold_code_and_sets_of_closures
           (Simplify.decl.Flambda.Simple s) a f g)
        (fun r => r = a);
  (* Where terms are rebuilt, [RE.create_let] of a [Singleton] bound to a
     simple has as a reading the model's [Let] at the kind of the variable,
     which may differ from that of the simple (simplify/rebuilt_expr.ml,
     create_let; terms/flambda.ml, Let.create). The binder in the model's
     [Let] must be the reading of the given variable. *)
  re_create_let :
    forall (art : Simplify.decl.Are_rebuilding_terms.t)
      (bv : Simplify.decl.Bound_var.t) (s : Simplify.decl.Simple.t)
      (body : Simplify.decl.Rebuilt_expr.t)
      (fnb : Simplify.decl.Name_occurrences.t)
      (x : FlambdaIdentifiers.variable) (a : FlambdaIdentifiers.simple)
      (b : FlambdaTermLanguage.expr),
      art_rebuilds I art ->
      var_of I (bv_var I bv) = Some x ->
      simple_reads R s a ->
      rebuilt_reads X body b ->
      if_returns
        (Simplify.decl.Rebuilt_expr.create_let art
           (Simplify.decl.Bound_pattern.Singleton bv)
           (Simplify.decl.Flambda.Simple s) body fnb)
        (fun re =>
           rebuilt_reads X re
             (FlambdaTermLanguage.Let x (var_kind I (bv_var I bv))
                (FlambdaTermLanguage.Simple a) b));
  (* [RE.mark_as_cold] keeps the reading of the term
     (simplify/rebuilt_expr.ml, mark_as_cold). *)
  re_mark_as_cold :
    forall (re : Simplify.decl.Rebuilt_expr.t) (e : FlambdaTermLanguage.expr),
      rebuilt_reads X re e ->
      if_returns (Simplify.decl.Rebuilt_expr.mark_as_cold re)
        (fun re' => rebuilt_reads X re' e);
  (* [List.rev] reverses (stdlib/list.ml, rev). *)
  list_rev :
    forall (A : Type) (l : list A),
      runs_as_text (Simplify.decl.List.rev l) (fun r => r) (ret (rev l));
  (* [ListLabels.fold_left] is the fold of the list (stdlib/list.ml,
     fold_left). *)
  listlabels_fold_left :
    forall (Acc A : Type) (f : Acc -> A -> M Acc) (a : Acc) (l : list A),
      runs_as_text (Simplify.decl.ListLabels.fold_left f a l)
        (fun r => r) (fold_of_list (fun e acc => f acc e) l a);
  (* Each element of an answer of [ListLabels.map2] is an answer of the
     function on the elements of the two lists at its place, and the answer
     has the length of both lists. This is [list_map2_answers]
     (SimplifySwitchUpContractsSpec.v) said of [ListLabels], with the
     lengths. Where the lengths differ, the claim says that the call does not
     return (stdlib/list.ml, map2). *)
  listlabels_map2 :
    forall (A B C : Type) (f : A -> B -> M C) (l1 : list A) (l2 : list B),
      if_returns (Simplify.decl.ListLabels.map2 f l1 l2)
        (fun l' =>
           length l' = length l1 /\ length l' = length l2
           /\ forall (j : nat) (c : C),
                nth_error l' j = Some c ->
                exists (a : A) (b : B),
                  nth_error l1 j = Some a /\ nth_error l2 j = Some b
                  /\ answer_of (f a b) c);
  (* [List.compare_lengths] answers 0 exactly where the two lists have the
     same length (stdlib/list.ml, compare_lengths). *)
  list_compare_lengths :
    forall (A B : Type) (l1 : list A) (l2 : list B),
      if_returns (Simplify.decl.List.compare_lengths l1 l2)
        (fun c => c = 0%Z <-> length l1 = length l2)
}.

(* ======================================================================== *)
(* 3. The equality of two simples: a claim under its own name               *)
(* ======================================================================== *)

(* If two simples have the readings [a] and [b], [Simple.equal] of them
   answers true exactly where [a = b] (identifiers/int_ids.ml, Simple.equal).
   It is false if two different simples have one reading, for example under
   a reading that forgets a coercion, or that gives two variables one
   reading. It is a separate premise from [inline_terms]. It is word for
   word the field [simples_equal] of the group [reification]
   (SimplifyReifyContractsSpec.v). *)
(* CR mshinwell: this claim is the sentence of the field [simples_equal] of
   [reification], and is false of the compiler for a reading that covers the
   witness that the CR at that field (SimplifyReifyContractsSpec.v)
   describes. *)
Definition simple_equal_is_equality (R : readings) : Prop :=
  forall (s t : Simplify.decl.Simple.t) (a b : FlambdaIdentifiers.simple),
    simple_reads R s a -> simple_reads R t b ->
    if_returns (Simplify.decl.Simple.equal s t)
      (fun e => e = true <-> a = b).
