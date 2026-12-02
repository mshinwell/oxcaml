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


(* THE CONTRACTS OF A HANDLER INLINED AT ITS ONE USE: the claims about
   the compiler that the theorem of the way up of an [Apply_cont] whose
   handler is put in its place takes, under the readings of
   SimplifyExprReadingsSpec.v, SimplifyExprUpReadingsSpec.v and
   SimplifyExprInlineReadingsSpec.v. TWO NEW GROUPS: [inline_texts]
   (declared functions of Simplify that run as their Rocq texts) and
   [inline_terms] (the functions of the compiler's terms, names and
   lists that those texts and [inline_linearly_used_continuation]
   call), 7 and 20 fields. They change no other group.

   TWO CLAIMS ARE THOSE OF OTHER FILES. [Named.create_simple] is not a
   field here: the theorem takes the proposition
   [create_simple_is_simple] of FlambdaPortIntArithOtherSideResultSpec.v
   by its name, the claim that the group [makers] of
   SimplifyContractsSpec.v holds as [make_simple]. The field
   [text_ua_are_rebuilding_terms] IS STATED TWICE: it is word for word
   the field of that name of the group [switches_up]
   (SimplifySwitchUpContractsSpec.v). It cannot be taken from there
   without that whole group, whose other claims and two readings the
   theorem of this unit does not use; one claim, written in two
   records.

   ONE CLAIM IS BESIDE THE GROUPS, UNDER ITS OWN NAME:
   [simple_equal_is_equality] (section 3: [Simple.equal] of two simples
   that read is the equality of what they read as). It was the field
   [simple_equal] of [inline_terms]. A CASE IS KNOWN in which it does
   not hold (said at it). One lemma uses it; the statements over that
   lemma take it by its name, as they take [create_simple_is_simple],
   and a statement that takes [inline_terms] does not take it with
   that group.

   WHAT WAS TESTED: 25 of the 27 fields, and the claim
   [simple_equal_is_equality], were run by tests outside this
   tree (the compiler's functions against the extracted texts, word for
   word, on a 64-bit target; the claims on terms and names on the
   compiler's side, and those on simples and names also under the
   converter of the tests), and none fails; [bps_to_list] and
   [bound_var_var] are true by the reading of the test and were not
   run. Each field says what was run. (The case that is known against
   [simple_equal_is_equality] is from a reading of the compiler's
   text, not from these tests.) THREE THINGS FOUND, each said at
   its field: [re_create_let] holds where the reading takes the binder
   of a [Let] as it is stored, and is false of a reading that opens it
   with a fresh name; [listlabels_map2] says what an answer of the
   function is, a property of the call, and at two lengths the
   function does not return;
   [re_mark_as_cold] is false of a reading that reads the temperature.
   LIMITS of that evidence: one OCaml state, the inputs tried, the
   extraction trusted; no accumulator that does not rebuild terms; the
   model's side of [re_create_let] and [re_mark_as_cold] (no reader of
   terms ran); the inside of a function value. Under an ARBITRARY
   reading nothing is shown, and every field STAYS ASSUMED.

   A CONTRACT IS ASSUMED, NOT PROVED. The form [runs_as_text] and what
   can make a claim of a text false are in the head of
   SimplifyExprContractsSpec.v. LIMITS: those of
   SimplifyContractsSpec.v. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaBindersSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Expr_builder SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Are_rebuilding_terms Bound_parameter
  Bound_parameters Bound_pattern Bound_var Cost_metrics Expr_builder Flambda
  Flambda_debug_uid List ListLabels Name_mode Name_occurrences Rebuilt_expr
  Simple Simplified_named Target_system Upwards_acc Variable_.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyContractsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprUpContractsSpec
  SimplifyExprInlineReadingsSpec.
Import ListNotations.

(* [a] is an answer of [m]: a run of [m] returns it. (A repeat of
   [answer_of] of SimplifySwitchUpContractsSpec.v, word for word.) *)
Definition answer_of {A : Type} (m : M A) (a : A) : Prop :=
  exists (n : nat) (s s' : ocaml_state), run m n s = Returned a s'.

(* ======================================================================== *)
(* 1. The declared functions of Simplify                                    *)
(* ======================================================================== *)

Record inline_texts (X : expr_readings) : Prop := {
  (* [EB.make_new_let_bindings] runs as its text. *)
  (* ASSUMED. Text: Expr_builder.v 240 to 293; the original:
     simplify/expr_builder.ml 164 to 202. MAY FAIL IF the text no longer follows
     the original. Tested outside this tree, against the extracted text, word
     for word: 360 inputs, none against it; a control (the text on another
     body, where a binding is kept) differs in 210 of 210. *)
  text_eb_make_new_let_bindings :
    forall (uacc : SimplifyPort.decl.Upwards_acc.t)
      (bs : list SimplifyPort.decl.Simplified_named.binding_to_place)
      (body : SimplifyPort.decl.Rebuilt_expr.t),
      runs_as_text
        (SimplifyPort.decl.Expr_builder.make_new_let_bindings uacc bs body)
        (fun r => r)
        (SimplifyPort.Expr_builder.make_new_let_bindings uacc bs body);
  (* [UA.name_occurrences] is the projection of its field. *)
  (* ASSUMED. Text: env/Upwards_acc.v 46 to 56 (the projection); the
     original: simplify/env/upwards_acc.ml (name_occurrences). MAY FAIL IF the
     reading of the declared type as the text's record is not the compiler's
     value field for field. Tested outside this tree: 34 inputs, none against
     it. *)
  text_ua_name_occurrences :
    forall uacc : SimplifyPort.decl.Upwards_acc.t,
      runs_as_text (SimplifyPort.decl.Upwards_acc.name_occurrences uacc)
        (fun no => no)
        (ret (SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc)));
  (* [UA.cost_metrics] is the projection of its field. *)
  (* ASSUMED. As the field before (cost_metrics). Tested outside this tree:
     34 inputs, none against it. *)
  text_ua_cost_metrics :
    forall uacc : SimplifyPort.decl.Upwards_acc.t,
      runs_as_text (SimplifyPort.decl.Upwards_acc.cost_metrics uacc)
        (fun cm => cm)
        (ret (SimplifyPort.env.Upwards_acc.cost_metrics (ua_text X uacc)));
  (* [UA.with_name_occurrences] runs as its text. *)
  (* ASSUMED. Text: env/Upwards_acc.v 239 to 242; the original:
     simplify/env/upwards_acc.ml 119 to 122. MAY FAIL IF as above, or if the
     text no longer follows the original. Tested outside this tree: 170
     inputs, none against it; a control differs in 34 of 34. *)
  text_ua_with_name_occurrences :
    forall (uacc : SimplifyPort.decl.Upwards_acc.t)
      (no : SimplifyPort.decl.Name_occurrences.t),
      runs_as_text
        (SimplifyPort.decl.Upwards_acc.with_name_occurrences uacc no)
        (ua_text X)
        (SimplifyPort.env.Upwards_acc.with_name_occurrences (ua_text X uacc)
           no);
  (* [UA.with_cost_metrics] runs as its text. *)
  (* ASSUMED. Text: env/Upwards_acc.v 294 to 296; the original:
     simplify/env/upwards_acc.ml 143. MAY FAIL IF as above. Tested outside this
     tree: 102 inputs, none against it; a control differs in 34 of 34. *)
  text_ua_with_cost_metrics :
    forall (cm : SimplifyPort.decl.Cost_metrics.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t),
      runs_as_text (SimplifyPort.decl.Upwards_acc.with_cost_metrics cm uacc)
        (ua_text X)
        (SimplifyPort.env.Upwards_acc.with_cost_metrics cm (ua_text X uacc));
  (* [UA.add_cost_metrics_and_with_name_occurrences] runs as its text. *)
  (* ASSUMED. Text: env/Upwards_acc.v 337 to 343; the original:
     simplify/env/upwards_acc.ml 156 to 160. MAY FAIL IF as above. Tested
     outside this tree: 510 inputs, none against it; a control differs in 34
     of 34. *)
  text_ua_add_cost_metrics_and_with_name_occurrences :
    forall (uacc : SimplifyPort.decl.Upwards_acc.t)
      (cm : SimplifyPort.decl.Cost_metrics.t)
      (no : SimplifyPort.decl.Name_occurrences.t),
      runs_as_text
        (SimplifyPort.decl.Upwards_acc
           .add_cost_metrics_and_with_name_occurrences uacc cm no)
        (ua_text X)
        (SimplifyPort.env.Upwards_acc
           .add_cost_metrics_and_with_name_occurrences (ua_text X uacc) cm no);
  (* [UA.are_rebuilding_terms] runs as its text. *)
  (* ASSUMED. Text: env/Upwards_acc.v 152 to 154; the original:
     simplify/env/upwards_acc.ml 95. MAY FAIL IF as above. Tested outside this
     tree: 34 inputs, none against it (the run of the field of [switches_up]
     serves both); every accumulator tried rebuilds terms. *)
  text_ua_are_rebuilding_terms :
    forall uacc : SimplifyPort.decl.Upwards_acc.t,
      runs_as_text (SimplifyPort.decl.Upwards_acc.are_rebuilding_terms uacc)
        (fun a => a)
        (SimplifyPort.env.Upwards_acc.are_rebuilding_terms (ua_text X uacc))
}.

(* ======================================================================== *)
(* 2. The terms, names and lists                                            *)
(* ======================================================================== *)

Record inline_terms (R : readings) (X : expr_readings) (U : up_readings)
    (I : inline_readings) : Prop := {
  (* Two sets of name occurrences that are physically equal are
     equal. *)
  (* ASSUMED. Read: OCaml's [==]. Tested outside this tree: 49 inputs, none
     against it. *)
  phys_equal_names :
    forall a b : SimplifyPort.decl.Name_occurrences.t,
      if_returns (phys_equal a b) (fun e => e = true -> a = b);
  (* [Bound_parameters.to_list] answers the parameters in their
     order. *)
  (* ASSUMED. Read: nominal/bound_parameters.ml (to_list). NOT RUN: true by
     the reading of the test (the compiler's [to_list]). *)
  bps_to_list :
    forall bp : SimplifyPort.decl.Bound_parameters.t,
      runs_as_text (SimplifyPort.decl.Bound_parameters.to_list bp)
        (fun l => l) (ret (bps_list I bp));
  (* [BP.var_and_uid] answers the variable of the parameter. *)
  (* ASSUMED. Read: nominal/bound_parameter.ml (var_and_uid). Tested outside
     this tree: 40 inputs, none against it. *)
  bp_var_and_uid :
    forall p : SimplifyPort.decl.Bound_parameter.t,
      if_returns (SimplifyPort.decl.Bound_parameter.var_and_uid p)
        (fun vu => fst vu = bp_var I p);
  (* [Simple.var] of a variable that reads is the model's [Var]. *)
  (* ASSUMED. Read: identifiers/int_ids.ml (Simple.var). MAY FAIL IF the reading
     of simples and that of variables disagree. Tested outside this tree: 30
     inputs on the compiler's side, and 30 under the converter of the tests,
     none against it. *)
  simple_var :
    forall (v : SimplifyPort.decl.Variable_.t) (x : FlambdaModel.variable),
      var_of I v = Some x ->
      if_returns (SimplifyPort.decl.Simple.var v)
        (fun s => simple_reads R s (FlambdaModel.Var x));
  (* [Bound_var.create] has the variable and the name mode given. *)
  (* ASSUMED. Read: nominal/bound_var.ml (create). Tested outside this tree:
     90 inputs, none against it. *)
  bound_var_create :
    forall (v : SimplifyPort.decl.Variable_.t)
      (uid : SimplifyPort.decl.Flambda_debug_uid.t)
      (nm : SimplifyPort.decl.Name_mode.t),
      if_returns (SimplifyPort.decl.Bound_var.create v uid nm)
        (fun bv => bv_var I bv = v /\ bv_mode I bv = nm);
  (* [Bound_var.var] answers the variable. *)
  (* ASSUMED. Read: nominal/bound_var.ml (var). NOT RUN: true by the reading
     of the test (the compiler's [Bound_var.var]). *)
  bound_var_var :
    forall bv : SimplifyPort.decl.Bound_var.t,
      if_returns (SimplifyPort.decl.Bound_var.var bv)
        (fun v => v = bv_var I bv);
  (* [Bound_pattern.singleton] is the constructor [Singleton]. *)
  (* ASSUMED. Read: nominal/bound_pattern.ml (singleton). Tested outside this
     tree: 90 inputs, none against it. *)
  bound_pattern_singleton :
    forall bv : SimplifyPort.decl.Bound_var.t,
      if_returns (SimplifyPort.decl.Bound_pattern.singleton bv)
        (fun p => p = SimplifyPort.decl.Bound_pattern.Singleton bv);
  (* The name mode of a [Singleton] is that of its variable. *)
  (* ASSUMED. Read: nominal/bound_pattern.ml (name_mode). Tested outside this
     tree: 90 inputs, none against it. *)
  bound_pattern_name_mode :
    forall bv : SimplifyPort.decl.Bound_var.t,
      if_returns
        (SimplifyPort.decl.Bound_pattern.name_mode
           (SimplifyPort.decl.Bound_pattern.Singleton bv))
        (fun nm => nm = bv_mode I bv);
  (* The fold of the bound variables of a [Singleton] is the function
     on its variable. *)
  (* ASSUMED. Read: nominal/bound_pattern.ml (fold_all_bound_vars). Tested
     outside this tree: 60 inputs, none against it. *)
  bound_pattern_fold_singleton :
    forall (A : Type) (bv : SimplifyPort.decl.Bound_var.t) (a : A)
      (f : A -> SimplifyPort.decl.Bound_var.t -> M A),
      runs_as_text
        (SimplifyPort.decl.Bound_pattern.fold_all_bound_vars
           (SimplifyPort.decl.Bound_pattern.Singleton bv) a f)
        (fun r => r) (f a bv);
  (* The name mode [normal] is not phantom. *)
  (* ASSUMED. Read: nominal/name_mode.ml (is_phantom). Tested outside this
     tree: 1 input, none against it. *)
  name_mode_normal :
    if_returns
      (SimplifyPort.decl.Name_mode.is_phantom
         SimplifyPort.decl.Name_mode.normal)
      (fun b => b = false);
  (* [Simplified_named.create] of a simple: the simple, and its free
     names. *)
  (* ASSUMED. Read: simplify/simplified_named.ml (create); text:
     Simplified_named.v (create). MAY FAIL IF the reading of the names of a
     simple is not its variable. Tested outside this tree: 9 inputs on the
     compiler's side, and 12 under the converter of the tests, none against
     it. *)
  sn_create_simple :
    forall (mw : SimplifyPort.decl.Target_system.Machine_width.t)
      (s : SimplifyPort.decl.Simple.t) (a : FlambdaModel.simple),
      simple_reads R s a ->
      if_returns
        (SimplifyPort.decl.Simplified_named.create mw
           (SimplifyPort.decl.Flambda.Simple s))
        (fun r =>
           SimplifyPort.decl.Simplified_named.named r
           = SimplifyPort.decl.Simplified_named.Simple s
           /\ names_read U (SimplifyPort.decl.Simplified_named.free_names r)
                (FlambdaBindersSpec.free_variables_of_simple a));
  (* [Simplified_named.to_named] of a simple is the simple. *)
  (* ASSUMED. Read: simplify/simplified_named.ml (to_named); text:
     Simplified_named.v (to_named). Tested outside this tree: 9 inputs, none
     against it. *)
  sn_to_named_simple :
    forall s : SimplifyPort.decl.Simple.t,
      if_returns
        (SimplifyPort.decl.Simplified_named.to_named
           (SimplifyPort.decl.Simplified_named.Simple s))
        (fun n => n = SimplifyPort.decl.Flambda.Simple s);
  (* [Name_occurrences.remove_var] removes the variable. *)
  (* ASSUMED. Read: nominal/name_occurrences.ml (remove_var). MAY FAIL IF
     another variable reads as the same variable of the model. Tested outside
     this tree: 28 inputs on the compiler's side, and 40 under the converter
     of the tests, none against it. *)
  names_remove_var :
    forall (no : SimplifyPort.decl.Name_occurrences.t)
      (v : SimplifyPort.decl.Variable_.t) (x : FlambdaModel.variable),
      var_of I v = Some x ->
      if_returns (SimplifyPort.decl.Name_occurrences.remove_var no v)
        (fun c =>
           forall y : FlambdaModel.variable,
             In y (names_of U c) <-> In y (names_of U no) /\ y <> x);
  (* The fold of the code and sets of closures of a simple is its
     start. *)
  (* ASSUMED. Read: terms/flambda.ml (Named.fold_code_and_sets_of_closures).
     Tested outside this tree: 9 inputs, none against it. *)
  named_fold_simple :
    forall (A : Type) (s : SimplifyPort.decl.Simple.t) (a : A) f g,
      if_returns
        (SimplifyPort.decl.Flambda.Import_.Named.fold_code_and_sets_of_closures
           (SimplifyPort.decl.Flambda.Simple s) a f g)
        (fun r => r = a);
  (* [RE.create_let] of a [Singleton] bound to a simple, where terms are
     rebuilt, is the model's [Let] at the kind of the variable. *)
  (* ASSUMED. Read: simplify/rebuilt_expr.ml (create_let); terms/flambda.ml
     (Let.create). MAY FAIL IF the reading of a rebuilt [Let] does not take the
     kind of its variable. MAY FAIL IF the reading opens the binder with a fresh
     name. Tested outside this tree: 288 inputs, none against it, the binder
     read as stored ([Let.pattern_match_for_printing]); a reading that opens
     the [Let] by [Let.pattern_match] sees another, fresh variable in 288 of
     288, and the field is false of it. In 104 of the 288 the kind of the
     variable is not that of the simple, and the term is the [Let] of the
     variable. Where terms are not rebuilt (the field claims nothing),
     [RE.create_let] returns a value whose term cannot be read (288 of 288). *)
  re_create_let :
    forall (art : SimplifyPort.decl.Are_rebuilding_terms.t)
      (bv : SimplifyPort.decl.Bound_var.t) (s : SimplifyPort.decl.Simple.t)
      (body : SimplifyPort.decl.Rebuilt_expr.t)
      (fnb : SimplifyPort.decl.Name_occurrences.t)
      (x : FlambdaModel.variable) (a : FlambdaModel.simple)
      (b : FlambdaModel.expr),
      art_rebuilds I art ->
      var_of I (bv_var I bv) = Some x ->
      simple_reads R s a ->
      rebuilt_reads X body b ->
      if_returns
        (SimplifyPort.decl.Rebuilt_expr.create_let art
           (SimplifyPort.decl.Bound_pattern.Singleton bv)
           (SimplifyPort.decl.Flambda.Simple s) body fnb)
        (fun re =>
           rebuilt_reads X re
             (FlambdaModel.Let x (var_kind I (bv_var I bv))
                (FlambdaModel.Simple a) b));
  (* [RE.mark_as_cold] keeps the term. *)
  (* ASSUMED. Read: simplify/rebuilt_expr.ml (mark_as_cold). MAY FAIL IF the
     reading of a rebuilt term reads its temperature. Tested outside this
     tree: 31 inputs, none against it (the term is kept); [RE.is_cold] is
     true after in 31 and was true before in 15, so a reading that read the
     temperature would fail in 16. *)
  re_mark_as_cold :
    forall (re : SimplifyPort.decl.Rebuilt_expr.t) (e : FlambdaModel.expr),
      rebuilt_reads X re e ->
      if_returns (SimplifyPort.decl.Rebuilt_expr.mark_as_cold re)
        (fun re' => rebuilt_reads X re' e);
  (* [List.rev] reverses. *)
  (* ASSUMED. Read: stdlib/list.ml (rev). Tested outside this tree: 6 inputs,
     none against it. *)
  list_rev :
    forall (A : Type) (l : list A),
      runs_as_text (SimplifyPort.decl.List.rev l) (fun r => r) (ret (rev l));
  (* [ListLabels.fold_left] is the fold of the list. *)
  (* ASSUMED. Read: stdlib/list.ml (fold_left). Tested outside this tree: 36
     inputs, none against it. *)
  listlabels_fold_left :
    forall (Acc A : Type) (f : Acc -> A -> M Acc) (a : Acc) (l : list A),
      runs_as_text (SimplifyPort.decl.ListLabels.fold_left f a l)
        (fun r => r) (fold_of_list (fun e acc => f acc e) l a);
  (* [ListLabels.map2] calls the function on the elements at each
     place: each element of the answer is an answer of the function on
     the elements of the two lists at its place, and the answer has the
     length of both lists. (The words of [list_map2_answers] of
     SimplifySwitchUpContractsSpec.v, said of [ListLabels], with the
     lengths.) *)
  (* ASSUMED. Read: stdlib/list.ml (map2: it raises [Invalid_argument]
     where the lengths differ). Tested outside this tree: 18 inputs of
     lists of one length, none against it. AT TWO LENGTHS the field
     says that the function does not return (an answer would have both
     lengths), not how it fails; the test agrees (90 of 90:
     [Invalid_argument], or the function raises first). *)
  listlabels_map2 :
    forall (A B C : Type) (f : A -> B -> M C) (l1 : list A) (l2 : list B),
      if_returns (SimplifyPort.decl.ListLabels.map2 f l1 l2)
        (fun l' =>
           length l' = length l1 /\ length l' = length l2
           /\ forall (j : nat) (c : C),
                nth_error l' j = Some c ->
                exists (a : A) (b : B),
                  nth_error l1 j = Some a /\ nth_error l2 j = Some b
                  /\ answer_of (f a b) c);
  (* [List.compare_lengths] answers 0 exactly where the lengths are
     one. *)
  (* ASSUMED. Read: stdlib/list.ml (compare_lengths). Tested outside this
     tree: 36 inputs, none against it. *)
  list_compare_lengths :
    forall (A B : Type) (l1 : list A) (l2 : list B),
      if_returns (SimplifyPort.decl.List.compare_lengths l1 l2)
        (fun c => c = 0%Z <-> length l1 = length l2)
}.

(* ======================================================================== *)
(* 3. The equality of two simples: a claim under its own name               *)
(* ======================================================================== *)

(* [Simple.equal] of two simples that read is the equality of what
   they read as. IT IS NOT A FIELD OF A GROUP: a statement that takes
   it names it. It was the field [simple_equal] of [inline_terms], of
   each pair of simples as it is here; it is out of that group so that
   a statement that takes the group does not take it with the group.
   TAKEN BY the three statements whose proofs call the one lemma that
   uses it ([inline_core], SimplifyApplyContInlineProofs.v):
   [rebuild_apply_cont_inlined_statement] (SimplifyApplyContInlineSpec.v),
   [rebuild_ac_dropped_inlined_statement]
   (SimplifyApplyContDropInlineSpec.v) and
   [simplify_apply_cont_up_correct_statement]
   (SimplifyApplyContUpCorrectSpec.v). The same sentence is also,
   word for word, the field [simples_equal] of the group [reification]
   (SimplifyReifyContractsSpec.v), at the reading [R] of that group;
   the statements that take that group take it with the group. *)
(* ASSUMED. Read: identifiers/int_ids.ml (Simple.equal). MAY FAIL IF two
   simples that differ read as one simple of the model (a reading that
   forgets a coercion, or two variables that read as one). Tested outside
   this tree: 81 pairs on the compiler's side, none against it; under the
   converter of the tests, 144 pairs, none against it (52 outside the
   premise: the converter refuses a simple with a coercion); a control, a
   reading that forgets the coercion, fails in 4 of 196. A CASE IS KNOWN,
   under a coverage (README.md, the section CLAIMS THAT DO NOT HOLD OF THE
   COMPILER, the entry THE EQUALITY OF SIMPLES THAT READ AS POISON): at 64
   bits, from a valid initialized constant table with fewer than 2^30
   entries, the compiler's own calls make two poisons of kind Value with
   different strings; on the ordinary returning paths their simples have
   different identifiers, and [Simple.equal] returns false. A fixed
   reading that covers both at that same state as [Const (Poison Value)]
   makes this claim assert that false is true. The tests above did not
   establish the claim for every pair, and are not contradicted. *)
Definition simple_equal_is_equality (R : readings) : Prop :=
  forall (s t : SimplifyPort.decl.Simple.t) (a b : FlambdaModel.simple),
    simple_reads R s a -> simple_reads R t b ->
    if_returns (SimplifyPort.decl.Simple.equal s t)
      (fun e => e = true <-> a = b).
