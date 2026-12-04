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


(* CR mshinwell: one definition of this file writes the calls of a
   function of the library in their order: [list_map_text] calls its
   function on the head of the list, then maps the tail, the order of
   the calls of [List.map] of stdlib/list.ml (lines 86 to 94, which take
   two elements at a time; [list_map_text] takes one). It is the text
   that the claim [text_list_map] says [List.map] runs as, not a
   transcription of those lines (PROVENANCE.md has the row). The rest
   names declared functions and the texts of the port. This file has the
   MIT header of an original file: are more credits owed? *)

(* THE WALK OF [rebuild_let] OF ONE BINDING, IN THE RUN FORM: one
   statement of the declared [Simplify_let_expr.rebuild_let] (run as its
   Rocq text, Simplify_let_expr.v, lines 40 to 346 of the original), with
   [EB.make_new_let_bindings] and [create_let] (Expr_builder.v), at a
   simplified [Let] of one binding of one variable, over the states of
   record. Statements only; the proofs are in
   SimplifyLetRebuildProofs.v. It is the piece of the way up of a [Let]
   in the induction over a term; it names no choice of the induction.

   WHAT IT SAYS ([rebuild_let_one_binding_statement]). From a state of
   record with [ok] that holds the simplified [Let] [sde], the rebuilt
   body [re_b] (which reads as [e_b]) and the upwards accumulator
   [uacc] that the rebuilding of the body handed back, where the run of
   [rebuild_let] RETURNS [out] at [s']: [out] and [s'] are what a run of
   the function [after_rebuild] returns, at the same fuel of the run,
   from a state of record with [ok] that the state at which
   [rebuild_let] is called stays to (that state or one after it), on a
   rebuilt term [re] and an accumulator [uacc'] that are held there;
   [uacc'] has the upwards environment
   and the creation accumulator of [uacc], and [acc_text_ok]; and
   EITHER the binding is kept: [re] reads as the model's [Let] of [x],
   at the kind that the variable reads with, of [d'] (what the kept term
   reads as) and of [e_b], and the names of [uacc'] are those of [uacc]
   but [x], with those of [d']; OR it is dropped: [re] reads as [e_b],
   [d'] changes no heap, [x] is not among the names of [uacc], and the
   names of [uacc'] are those of [uacc]. Nothing is said where the run
   raises or is out of fuel. The statement does not say that
   [rebuild_let] called [after_rebuild], nor how often.

   WHAT IT TAKES, beside the claims: the binding is
   [Keep_binding (Singleton xb) sn _]; its variable reads as [x] at the
   normal mode; the kept term [sn] reads as [d'] by
   [result_term_reads] (a [Simple] or a [Prim]) and its free names as
   those of [d']; no lifted constant comes from the defining expression;
   [acc_text_ok] of [uacc] (no lifted constant is in it and the
   unboxing rewrites no [Let]); no phantom [Let] is made (the flag is
   off, and no variable of the names of [uacc] is at the phantom mode);
   terms are rebuilt. A REWRITE OF THE DEBUGGING INFORMATION of the
   variable (recorded at a primitive) is walked: the primitive is made
   again with the new debugging information, and reads as before. That
   the kept term is no end of a region, and that where it is dropped it
   changes no heap, follow from its reading (no term that reads is an
   end of a region or a primitive of the heap: a [Simple], or a unary
   or binary primitive of the model).

   THE CLAIMS. The landed groups [inline_texts] and [inline_terms]
   (SimplifyExprInlineContractsSpec.v), and ONE NEW GROUP,
   [let_rebuild_claims], 22 fields, each ASSUMED, NOT PROVED; two of
   them repeat landed fields word for word ([text_ua_notify_removed] of
   the group [switches_up], SimplifySwitchUpContractsSpec.v, and
   [names_union] of the group [up_terms], SimplifyExprUpContractsSpec.v),
   so that this statement does not take those groups for one field
   each. IN THE COMPILER'S TERMS, one line each:
   - [text_rebuild_let]: [Simplify_let_expr.rebuild_let] is the
     function of simplify_let_expr.ml 40 to 346;
   - [text_list_map]: [List.map] calls its function on each element in
     the order of the list and returns the list of the answers;
   - [lcs_fold_empty]: the fold of the empty set of lifted constants
     returns its start and calls nothing;
   - [lcs_is_empty_empty]: the empty set of lifted constants is empty;
   - [text_ua_no_lifted_constants], [text_ua_mutable_unboxing_result],
     [text_ua_generate_phantom_lets], [text_ua_creation_dacc]: four
     functions of [Upwards_acc] are those of upwards_acc.ml;
   - [text_ua_notify_removed]: [Upwards_acc.notify_removed] is the
     function of upwards_acc.ml (repeated);
   - [map_find_empty]: [Named_rewrite_id.Map.find] in the empty map
     raises [Not_found] and writes nothing;
   - [singleton_opt]: [Bound_pattern.must_be_singleton_opt] of a
     [Singleton] is its variable;
   - [exists_singleton]: [Bound_pattern.exists_all_bound_vars] of a
     [Singleton] is its function on the variable;
   - [with_normal_mode]: [Bound_pattern.with_name_mode] of a
     [Singleton] at the normal mode keeps the variable, at that mode;
   - [greatest_mode]: [Name_occurrences.greatest_name_mode_var] answers
     [Absent] exactly where the variable is not among the names read;
   - [or_absent_is_present]: [Name_mode.Or_absent.is_present] is true
     exactly of a mode that is present;
   - [names_union]: the union of name occurrences has the names of both
     (repeated);
   - [named_fold_no_code]: [Named.fold_code_and_sets_of_closures] of a
     [Simple] or a primitive returns its start and calls nothing;
   - [named_create_prim], [sn_create_prim], [sn_to_named_prim]:
     [Named.create_prim] is the constructor [Prim]; [Simplified_named.
     create] of a primitive keeps it and its free names read as those
     of what it reads as; [Simplified_named.to_named] of a primitive is
     it;
   - [end_region_read]: a primitive that reads is no end of a region;
   - [re_create_let_named]: [Rebuilt_expr.create_let] of a [Singleton]
     bound to the defining expression of a kept term that reads, where
     terms are rebuilt, is the model's [Let] of the variable as stored,
     at its kind, of what the kept term reads as.
   THE CALLS OF THE LIST OF RECORD that the walk makes keep the states
   (proved, SimplifyReachedProofs.v); the calls of the walk that take a
   function ([List.map] twice, the fold of the lifted constants,
   [Bound_pattern.exists_all_bound_vars],
   [Bound_pattern.fold_all_bound_vars], [ListLabels.fold_left],
   [Named.fold_code_and_sets_of_closures]) are walked through their
   texts (claims), so no claim says that a call keeps the states.

   This file follows no file of the compiler: it names functions of the
   Rocq text of Simplify and writes out none of them, but for the order
   of the calls of [List.map] ([list_map_text]; the CR above). *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2 Require FlambdaBindersSpec FlambdaHeapSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_let_expr SimplifyPort.Expr_builder
  SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda_primitive Flow_types
  Lifted_constant Lifted_constant_state List Name_mode Name_occurrences
  Named_rewrite_id Rebuilt_expr Simplified_expr Simplified_named
  Simplify_common Simplify_let_expr Target_system Upwards_acc Variable_.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyReachedSpec SimplifyTextCallsSpec SimplifyResultBindsSpec.
From SimplifyPortAgainstModel Require Export
  SimplifyExprInlineContractsSpec.
Import ListNotations.

Module UAt := SimplifyPort.env.Upwards_acc.
Module SEd := SimplifyPort.decl.Simplified_expr.
Module SNd := SimplifyPort.decl.Simplified_named.
Module BPd := SimplifyPort.decl.Bound_pattern.
Module LCSd := SimplifyPort.decl.Lifted_constant_state.

(* ======================================================================== *)
(* 1. Two texts                                                             *)
(* ======================================================================== *)

(* OCaml's [List.map] (stdlib/list.ml): the function on the head, then
   the map of the tail. *)
Fixpoint list_map_text {A B : Type} (f : A -> M B) (l : list A)
    : M (list B) :=
  match l with
  | [] => ret []
  | a :: l' =>
    bind (f a) (fun r => bind (list_map_text f l') (fun rs => ret (r :: rs)))
  end.

(* THE TEXT OF AN UPWARDS ACCUMULATOR HAS NO LIFTED CONSTANT, AND THE
   UNBOXING REWRITES NO [Let]: the two fields are the empty ones. *)
Definition acc_text_ok (X : expr_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t) : Prop :=
  UAt.lifted_constants (ua_text X uacc) = LCSd.empty
  /\ SimplifyPort.decl.Flow_types.Mutable_unboxing_result.let_rewrites
       (SimplifyPort.decl.Flow_types.Flow_result.mutable_unboxing_result
          (UAt.flow_result (ua_text X uacc)))
     = SimplifyPort.decl.Named_rewrite_id.Map.empty.

(* ======================================================================== *)
(* 2. The claims                                                            *)
(* ======================================================================== *)

Record let_rebuild_claims (R : readings) (X : expr_readings)
    (U : up_readings) (I : inline_readings) : Prop := {
  (* [Simplify_let_expr.rebuild_let] runs as its text. *)
  (* ASSUMED. Text: Simplify_let_expr.v 44 to 346; the original:
     simplify/simplify_let_expr.ml 40 to 346. MAY FAIL IF the text no
     longer follows the original. Not tested. *)
  text_rebuild_let :
    forall (arg : SEd.simplified_defining_expr
                  * SimplifyPort.decl.Rebuilt_expr.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild),
      runs_as_text
        (SimplifyPort.decl.Simplify_let_expr.rebuild_let arg uacc
           after_rebuild)
        (fun r => r)
        (SimplifyPort.Simplify_let_expr.rebuild_let arg uacc after_rebuild);
  (* [List.map] runs as its text. *)
  (* ASSUMED. Read: stdlib/list.ml (map). Not tested. *)
  text_list_map :
    forall (A B : Type) (f : A -> M B) (l : list A),
      runs_as_text (SimplifyPort.decl.List.map f l) (fun r => r)
        (list_map_text f l);
  (* The fold of the empty set of lifted constants is its start. *)
  (* ASSUMED. Read: simplify/lifting/lifted_constant_state.ml (fold).
     Not tested. *)
  lcs_fold_empty :
    forall (A : Type) (a : A)
      (f : A -> SimplifyPort.decl.Lifted_constant.t -> M A),
      runs_as_text (LCSd.fold LCSd.empty a f) (fun r => r) (ret a);
  (* The empty set of lifted constants is empty. *)
  (* ASSUMED. Read: as the field before (is_empty, empty). Not
     tested. *)
  lcs_is_empty_empty :
    if_returns (LCSd.is_empty LCSd.empty) (fun b => b = true);
  (* [UA.no_lifted_constants] runs as its text. *)
  (* ASSUMED. Text: env/Upwards_acc.v (no_lifted_constants); the
     original: simplify/env/upwards_acc.ml. MAY FAIL IF the reading of the
     declared type as the text's record is not the compiler's value field
     for field. Not tested. *)
  text_ua_no_lifted_constants :
    forall uacc : SimplifyPort.decl.Upwards_acc.t,
      runs_as_text (SimplifyPort.decl.Upwards_acc.no_lifted_constants uacc)
        (fun b => b) (UAt.no_lifted_constants (ua_text X uacc));
  (* [UA.mutable_unboxing_result] runs as its text. *)
  (* ASSUMED. As the field before (mutable_unboxing_result). Not
     tested. *)
  text_ua_mutable_unboxing_result :
    forall uacc : SimplifyPort.decl.Upwards_acc.t,
      runs_as_text
        (SimplifyPort.decl.Upwards_acc.mutable_unboxing_result uacc)
        (fun r => r) (UAt.mutable_unboxing_result (ua_text X uacc));
  (* [UA.generate_phantom_lets] runs as its text. *)
  (* ASSUMED. As the field before (generate_phantom_lets). Not
     tested. *)
  text_ua_generate_phantom_lets :
    forall uacc : SimplifyPort.decl.Upwards_acc.t,
      runs_as_text (SimplifyPort.decl.Upwards_acc.generate_phantom_lets uacc)
        (fun b => b) (UAt.generate_phantom_lets (ua_text X uacc));
  (* [UA.creation_dacc] is the projection of its field. *)
  (* ASSUMED. As the field before (creation_dacc). Not tested. *)
  text_ua_creation_dacc :
    forall uacc : SimplifyPort.decl.Upwards_acc.t,
      runs_as_text (SimplifyPort.decl.Upwards_acc.creation_dacc uacc)
        (fun d => d) (ret (UAt.creation_dacc (ua_text X uacc)));
  (* [UA.notify_removed] runs as its text. THE FIELD OF THAT NAME OF THE
     GROUP [switches_up] (SimplifySwitchUpContractsSpec.v), REPEATED. *)
  (* ASSUMED. Text: env/Upwards_acc.v (notify_removed); the original:
     simplify/env/upwards_acc.ml. Tested outside this tree with that
     group. *)
  text_ua_notify_removed :
    forall (op : SimplifyPort.decl.Removed_operations.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t),
      runs_as_text (SimplifyPort.decl.Upwards_acc.notify_removed op uacc)
        (ua_text X)
        (UAt.notify_removed op (ua_text X uacc));
  (* [Named_rewrite_id.Map.find] in the empty map raises [Not_found]
     and writes nothing. *)
  (* ASSUMED. Read: stdlib/map.ml (find). Not tested. *)
  map_find_empty :
    forall (A : Type) (id : SimplifyPort.decl.Named_rewrite_id.t) (n : nat)
      (s : ocaml_state),
      run
        (SimplifyPort.decl.Named_rewrite_id.Map.find id
           (SimplifyPort.decl.Named_rewrite_id.Map.empty (A := A)))
        n s
      = Raised (exn_make Not_found tt) s;
  (* [Bound_pattern.must_be_singleton_opt] of a [Singleton] is its
     variable. *)
  (* ASSUMED. Read: nominal/bound_pattern.ml (must_be_singleton_opt). Not
     tested. *)
  singleton_opt :
    forall bv : SimplifyPort.decl.Bound_var.t,
      if_returns (BPd.must_be_singleton_opt (BPd.Singleton bv))
        (fun o => o = Some bv);
  (* [Bound_pattern.exists_all_bound_vars] of a [Singleton] is its
     function on the variable. *)
  (* ASSUMED. Read: nominal/bound_pattern.ml (exists_all_bound_vars). Not
     tested. *)
  exists_singleton :
    forall (bv : SimplifyPort.decl.Bound_var.t)
      (f : SimplifyPort.decl.Bound_var.t -> M bool),
      runs_as_text (BPd.exists_all_bound_vars (BPd.Singleton bv) f)
        (fun b => b) (f bv);
  (* [Bound_pattern.with_name_mode] of a [Singleton] at the normal mode
     is a [Singleton] of the same variable at that mode. *)
  (* ASSUMED. Read: nominal/bound_pattern.ml (with_name_mode). Not
     tested. *)
  with_normal_mode :
    forall bv : SimplifyPort.decl.Bound_var.t,
      if_returns
        (BPd.with_name_mode (BPd.Singleton bv)
           SimplifyPort.decl.Name_mode.normal)
        (fun p =>
           exists bv' : SimplifyPort.decl.Bound_var.t,
             p = BPd.Singleton bv' /\ bv_var I bv' = bv_var I bv
             /\ bv_mode I bv' = SimplifyPort.decl.Name_mode.normal);
  (* [Name_occurrences.greatest_name_mode_var] answers [Absent] exactly
     where the variable is not among the names read. *)
  (* ASSUMED. Read: nominal/name_occurrences.ml (greatest_name_mode_var).
     MAY FAIL IF the reading [names_of] keeps a variable whose counts are
     all zero (the head of SimplifyExprUpReadingsSpec.v). Not tested. *)
  greatest_mode :
    forall (no : SimplifyPort.decl.Name_occurrences.t)
      (v : SimplifyPort.decl.Variable_.t) (x : variable),
      var_of I v = Some x ->
      if_returns
        (SimplifyPort.decl.Name_occurrences.greatest_name_mode_var no v)
        (fun m =>
           m = SimplifyPort.decl.Name_mode.Or_absent.Absent
           <-> ~ In x (names_of U no));
  (* [Name_mode.Or_absent.is_present] answers [true] exactly of a
     [Present]. *)
  (* ASSUMED. Read: nominal/name_mode.ml (Or_absent.is_present). Not
     tested. *)
  or_absent_is_present :
    forall m : SimplifyPort.decl.Name_mode.Or_absent.t,
      if_returns (SimplifyPort.decl.Name_mode.Or_absent.is_present m)
        (fun b =>
           b = true <-> m <> SimplifyPort.decl.Name_mode.Or_absent.Absent);
  (* The union of name occurrences has the variables of both. THE FIELD
     OF THAT NAME OF THE GROUP [up_terms]
     (SimplifyExprUpContractsSpec.v), REPEATED. *)
  (* ASSUMED. Read: nominal/name_occurrences.ml (union). Tested outside
     this tree with that group. *)
  names_union :
    forall a b : SimplifyPort.decl.Name_occurrences.t,
      if_returns (SimplifyPort.decl.Name_occurrences.union a b)
        (fun c =>
           forall y : variable,
             In y (names_of U c)
             <-> In y (names_of U a) \/ In y (names_of U b));
  (* The fold of the code and the sets of closures of the defining
     expression of a [Simple] or of a primitive is its start. *)
  (* ASSUMED. Read: terms/flambda.ml (Named.fold_code_and_sets_of_closures).
     Not tested. *)
  named_fold_no_code :
    forall (A : Type) (sn : SimplifyPort.decl.Simplified_named.t)
      (d : FlambdaModel.named)
      (nm : SimplifyPort.decl.Flambda.Import_.Named.t) (a : A)
      f g,
      result_term_reads R (SNd.named sn) d ->
      answer_of (SNd.to_named (SNd.named sn)) nm ->
      runs_as_text
        (SimplifyPort.decl.Flambda.Import_.Named.fold_code_and_sets_of_closures
           nm a f g)
        (fun r => r) (ret a);
  (* [Named.create_prim] is the constructor [Prim]. *)
  (* ASSUMED. Read: terms/flambda.ml (Named.create_prim). Not
     tested. *)
  named_create_prim :
    forall (prim : SimplifyPort.decl.Flambda_primitive.t)
      (dbg : SimplifyPort.decl.Debuginfo.t),
      if_returns (SimplifyPort.decl.Flambda.Named.create_prim prim dbg)
        (fun nm => nm = SimplifyPort.decl.Flambda.Prim prim dbg);
  (* [Simplified_named.create] of a primitive keeps it; its free names
     read as those of what the primitive reads as. *)
  (* ASSUMED. Read: simplify/simplified_named.ml (create). MAY FAIL IF
     the reading of the names of a primitive is not that of its
     arguments. Not tested. *)
  sn_create_prim :
    forall (mw : SimplifyPort.decl.Target_system.Machine_width.t)
      (prim : SimplifyPort.decl.Flambda_primitive.t)
      (dbg : SimplifyPort.decl.Debuginfo.t) (d : FlambdaModel.named),
      result_term_reads R (SNd.Prim prim dbg) d ->
      if_returns
        (SNd.create mw (SimplifyPort.decl.Flambda.Prim prim dbg))
        (fun r =>
           SNd.named r = SNd.Prim prim dbg
           /\ names_read U (SNd.free_names r)
                (FlambdaBindersSpec.free_variables_of_named d));
  (* [Simplified_named.to_named] of a primitive is the primitive. *)
  (* ASSUMED. Read: simplify/simplified_named.ml (to_named). Not
     tested. *)
  sn_to_named_prim :
    forall (prim : SimplifyPort.decl.Flambda_primitive.t)
      (dbg : SimplifyPort.decl.Debuginfo.t),
      if_returns (SNd.to_named (SNd.Prim prim dbg))
        (fun nm => nm = SimplifyPort.decl.Flambda.Prim prim dbg);
  (* A primitive that reads is no end of a region. *)
  (* ASSUMED. Read: terms/flambda_primitive.ml (is_end_region: only
     [End_region] and [End_try_region], of which none reads). Not
     tested. *)
  end_region_read :
    forall (prim : SimplifyPort.decl.Flambda_primitive.t)
      (dbg : SimplifyPort.decl.Debuginfo.t) (d : FlambdaModel.named),
      result_term_reads R (SNd.Prim prim dbg) d ->
      if_returns (SimplifyPort.decl.Flambda_primitive.is_end_region prim)
        (fun o => o = None);
  (* [Rebuilt_expr.create_let] of a [Singleton] bound to the defining
     expression of a kept term that reads, where terms are rebuilt, is
     the model's [Let] of the variable as stored, at its kind. *)
  (* ASSUMED. Read: simplify/rebuilt_expr.ml (create_let); terms/
     flambda.ml (Let.create). MAY FAIL IF the reading of a rebuilt [Let]
     does not take the kind of its variable, or opens the binder with a
     fresh name (as the landed [re_create_let] of the group
     [inline_terms], which says it of a [Simple]). Not tested. *)
  re_create_let_named :
    forall (art : SimplifyPort.decl.Are_rebuilding_terms.t)
      (bv : SimplifyPort.decl.Bound_var.t)
      (sn : SimplifyPort.decl.Simplified_named.t)
      (nm : SimplifyPort.decl.Flambda.Import_.Named.t)
      (body : SimplifyPort.decl.Rebuilt_expr.t)
      (fnb : SimplifyPort.decl.Name_occurrences.t) (x : variable)
      (d : FlambdaModel.named) (b : FlambdaModel.expr),
      art_rebuilds I art ->
      var_of I (bv_var I bv) = Some x ->
      result_term_reads R (SNd.named sn) d ->
      answer_of (SNd.to_named (SNd.named sn)) nm ->
      rebuilt_reads X body b ->
      if_returns
        (SimplifyPort.decl.Rebuilt_expr.create_let art (BPd.Singleton bv) nm
           body fnb)
        (fun re =>
           rebuilt_reads X re (Let x (var_kind I (bv_var I bv)) d b))
}.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* The names of the name occurrences of the text of an accumulator. *)
Definition acc_names (X : expr_readings) (U : up_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t) : list variable :=
  names_of U (UAt.name_occurrences (ua_text X uacc)).

Definition rebuild_let_one_binding_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (U : up_readings) (I : inline_readings),
    let_rebuild_claims R X U I -> inline_texts X -> inline_terms R X U I ->
    forall (sde : SEd.simplified_defining_expr)
      (xb : SimplifyPort.decl.Bound_var.t)
      (sn : SimplifyPort.decl.Simplified_named.t)
      (original : option SimplifyPort.decl.Flambda.Import_.Named.t)
      (x : variable) (d' : FlambdaModel.named)
      (re_b : SimplifyPort.decl.Rebuilt_expr.t)
      (e_b : FlambdaModel.expr) (uacc : SimplifyPort.decl.Upwards_acc.t)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
      (n : nat) (s : ocaml_state)
      (out : SimplifyPort.decl.Rebuilt_expr.t
             * SimplifyPort.decl.Upwards_acc.t)
      (s' : ocaml_state),
      SimplifyStatesSpec.ok (record_states starts) s ->
      held (record_states starts) s (sde, re_b, uacc) ->
      SEd.bindings_to_place sde
      = [SNd.Keep_binding (BPd.Singleton xb) sn original] ->
      SEd.lifted_constants_from_defining_expr sde = LCSd.empty ->
      var_of I (bv_var I xb) = Some x ->
      bv_mode I xb = SimplifyPort.decl.Name_mode.normal ->
      result_term_reads R (SNd.named sn) d' ->
      names_read U (SNd.free_names sn)
        (FlambdaBindersSpec.free_variables_of_named d') ->
      acc_text_ok X uacc ->
      if_returns (UAt.generate_phantom_lets (ua_text X uacc))
        (fun b => b = false) ->
      if_returns (UAt.are_rebuilding_terms (ua_text X uacc)) (art_rebuilds I) ->
      if_returns
        (SimplifyPort.decl.Name_occurrences.greatest_name_mode_var
           (UAt.name_occurrences (ua_text X uacc)) (bv_var I xb))
        (fun m =>
           m = SimplifyPort.decl.Name_mode.Or_absent.Absent
           \/ m = SimplifyPort.decl.Name_mode.Or_absent.Present
                    SimplifyPort.decl.Name_mode.normal) ->
      rebuilt_reads X re_b e_b ->
      run
        (SimplifyPort.decl.Simplify_let_expr.rebuild_let (sde, re_b) uacc
           after_rebuild)
        n s
      = Returned out s' ->
      exists (s1 : ocaml_state) (re : SimplifyPort.decl.Rebuilt_expr.t)
        (uacc' : SimplifyPort.decl.Upwards_acc.t),
        SimplifyStatesSpec.ok (record_states starts) s1
        /\ SimplifyStatesSpec.stays (record_states starts) s s1
        /\ held (record_states starts) s1 (re, uacc')
        /\ ue_of X uacc' = ue_of X uacc
        /\ UAt.creation_dacc (ua_text X uacc')
           = UAt.creation_dacc (ua_text X uacc)
        /\ acc_text_ok X uacc'
        /\ ((rebuilt_reads X re (Let x (var_kind I (bv_var I xb)) d' e_b)
             /\ forall y : variable,
                  In y (acc_names X U uacc')
                  <-> (In y (acc_names X U uacc) /\ y <> x)
                      \/ In y (FlambdaBindersSpec.free_variables_of_named d'))
            \/ (rebuilt_reads X re e_b
                /\ FlambdaHeapLawsSpec.named_changes_heap d' = false
                /\ ~ In x (acc_names X U uacc)
                /\ forall y : variable,
                     In y (acc_names X U uacc') <-> In y (acc_names X U uacc)))
        /\ run (after_rebuild re uacc') n s1 = Returned out s'.
