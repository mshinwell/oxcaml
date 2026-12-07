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

(* The theorem here, proved in SimplifyLetRebuildProofs.v, is about the
   declared [Simplify_let_expr.rebuild_let] with [EB.make_new_let_bindings]
   and [create_let] (Expr_builder.v), on the way up of a [Let] of one
   binding of one variable, at the states of record. README.md explains the
   terms reading, contract and states of record.

   Take a state of record with [ok] that holds the simplified defining
   expression [sde], the rebuilt body [re_b] and the upwards accumulator
   [uacc]. If [rebuild_let] returns there, it returns what [after_rebuild]
   returns at the same fuel from a later state with [ok], on a rebuilt term
   [re] and an accumulator [uacc'] held there. [uacc'] keeps the upwards
   environment and the creation accumulator of [uacc], and [acc_text_ok]
   holds of it. Either the binding is kept and [re] has as reading the
   model's [Let] of [x] to [d'] in [e_b], or it is dropped, [re] has the
   reading [e_b], [d'] changes no heap and [x] is not among the names of
   [uacc].

   The theorem assumes three groups of unproved claims: [inline_texts] and
   [inline_terms] (SimplifyExprInlineContractsSpec.v), and [let_rebuild_claims]
   below. The kept binding has a variable with the reading [x] at the normal
   name mode; the kept term has the reading [d'], whose free variables are
   the reading of its free names; [re_b] has the reading [e_b]; the defining
   expression lifts no constant; [acc_text_ok] holds of [uacc]. If the calls
   return, the flag of phantom [Let]s is false, terms are rebuilt and the
   greatest mode of the bound variable is absent or normal. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage.
From OxCamlFlambda2 Require FlambdaBindersSpec FlambdaHeapSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_let_expr Simplify.Expr_builder
  Simplify.env.Upwards_acc.
From Simplify.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda_primitive Flow_types
  Lifted_constant Lifted_constant_state List Name_mode Name_occurrences
  Named_rewrite_id Rebuilt_expr Simplified_expr Simplified_named
  Simplify_common Simplify_let_expr Target_system Upwards_acc Variable_.
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyReachedSpec SimplifyTextCallsSpec SimplifyResultBindsSpec.
From SimplifyAgainstModel Require Export
  SimplifyExprInlineContractsSpec.
Import ListNotations.

Module UAt := Simplify.env.Upwards_acc.
Module SEd := Simplify.decl.Simplified_expr.
Module SNd := Simplify.decl.Simplified_named.
Module BPd := Simplify.decl.Bound_pattern.
Module LCSd := Simplify.decl.Lifted_constant_state.

(* ======================================================================== *)
(* 1. Two texts                                                             *)
(* ======================================================================== *)

(* The order of the calls of OCaml's [List.map] (stdlib/list.ml, lines 86
   to 94): the function on the head, then the map of the tail. Those lines
   take two elements at a time; this text takes one. *)
Fixpoint list_map_text {A B : Type} (f : A -> M B) (l : list A)
    : M (list B) :=
  match l with
  | [] => ret []
  | a :: l' =>
    bind (f a) (fun r => bind (list_map_text f l') (fun rs => ret (r :: rs)))
  end.

(* The text of an upwards accumulator has no lifted constant, and the result
   of the mutable unboxing rewrites no [Let]: both fields are empty. *)
Definition acc_text_ok (X : expr_readings)
    (uacc : Simplify.decl.Upwards_acc.t) : Prop :=
  (* CR-someday mshinwell: As a premise, this leaves out an accumulator with
     lifted constants or with a map of let rewrites of the mutable unboxing
     that is not empty. *)
  UAt.lifted_constants (ua_text X uacc) = LCSd.empty
  /\ Simplify.decl.Flow_types.Mutable_unboxing_result.let_rewrites
       (Simplify.decl.Flow_types.Flow_result.mutable_unboxing_result
          (UAt.flow_result (ua_text X uacc)))
     = Simplify.decl.Named_rewrite_id.Map.empty.

(* ======================================================================== *)
(* 2. The claims                                                            *)
(* ======================================================================== *)

Record let_rebuild_claims (R : readings) (X : expr_readings)
    (U : up_readings) (I : inline_readings) : Prop := {
  (* [Simplify_let_expr.rebuild_let] runs as its text, Simplify_let_expr.v
     lines 74 to 440, which follows simplify/simplify_let_expr.ml lines 40 to
     346. *)
  text_rebuild_let :
    forall (arg : SEd.simplified_defining_expr
                  * Simplify.decl.Rebuilt_expr.t)
      (uacc : Simplify.decl.Upwards_acc.t)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild),
      runs_as_text
        (Simplify.decl.Simplify_let_expr.rebuild_let arg uacc
           after_rebuild)
        (fun r => r)
        (Simplify.Simplify_let_expr.rebuild_let arg uacc after_rebuild);
  (* [List.map] runs as [list_map_text]. From stdlib/list.ml (map). *)
  text_list_map :
    forall (A B : Type) (f : A -> M B) (l : list A),
      runs_as_text (Simplify.decl.List.map f l) (fun r => r)
        (list_map_text f l);
  (* The fold of the empty set of lifted constants runs as [ret a], where
     [a] is its start. From simplify/lifting/lifted_constant_state.ml (fold). *)
  lcs_fold_empty :
    forall (A : Type) (a : A)
      (f : A -> Simplify.decl.Lifted_constant.t -> M A),
      runs_as_text (LCSd.fold LCSd.empty a f) (fun r => r) (ret a);
  (* The empty set of lifted constants is empty. From the same file
     (is_empty, empty). *)
  lcs_is_empty_empty :
    if_returns (LCSd.is_empty LCSd.empty) (fun b => b = true);
  (* [UA.no_lifted_constants] runs as its text, env/Upwards_acc.v, which
     follows simplify/env/upwards_acc.ml. *)
  text_ua_no_lifted_constants :
    forall uacc : Simplify.decl.Upwards_acc.t,
      runs_as_text (Simplify.decl.Upwards_acc.no_lifted_constants uacc)
        (fun b => b) (UAt.no_lifted_constants (ua_text X uacc));
  (* [UA.mutable_unboxing_result] runs as its text, as in the field before. *)
  text_ua_mutable_unboxing_result :
    forall uacc : Simplify.decl.Upwards_acc.t,
      runs_as_text
        (Simplify.decl.Upwards_acc.mutable_unboxing_result uacc)
        (fun r => r) (UAt.mutable_unboxing_result (ua_text X uacc));
  (* [UA.generate_phantom_lets] runs as its text, as in the field before. *)
  text_ua_generate_phantom_lets :
    forall uacc : Simplify.decl.Upwards_acc.t,
      runs_as_text (Simplify.decl.Upwards_acc.generate_phantom_lets uacc)
        (fun b => b) (UAt.generate_phantom_lets (ua_text X uacc));
  (* [UA.creation_dacc] returns the field of that name of the text of the
     accumulator. *)
  text_ua_creation_dacc :
    forall uacc : Simplify.decl.Upwards_acc.t,
      runs_as_text (Simplify.decl.Upwards_acc.creation_dacc uacc)
        (fun d => d) (ret (UAt.creation_dacc (ua_text X uacc)));
  (* [UA.notify_removed] runs as its text, env/Upwards_acc.v, which follows
     simplify/env/upwards_acc.ml. The field of that name of the group
     [switches_up] (SimplifySwitchUpContractsSpec.v) is the same claim. *)
  text_ua_notify_removed :
    forall (op : Simplify.decl.Removed_operations.t)
      (uacc : Simplify.decl.Upwards_acc.t),
      runs_as_text (Simplify.decl.Upwards_acc.notify_removed op uacc)
        (ua_text X)
        (UAt.notify_removed op (ua_text X uacc));
  (* [Named_rewrite_id.Map.find] in the empty map raises [Not_found] and
     leaves the state as it was. From stdlib/map.ml (find). *)
  map_find_empty :
    forall (A : Type) (id : Simplify.decl.Named_rewrite_id.t) (n : nat)
      (s : ocaml_state),
      run
        (Simplify.decl.Named_rewrite_id.Map.find id
           (Simplify.decl.Named_rewrite_id.Map.empty (A := A)))
        n s
      = Raised (exn_make Not_found tt) s;
  (* [Bound_pattern.must_be_singleton_opt] of a [Singleton] returns
     [Some bv] if it returns, where [bv] is its variable. From
     nominal/bound_pattern.ml. *)
  singleton_opt :
    forall bv : Simplify.decl.Bound_var.t,
      if_returns (BPd.must_be_singleton_opt (BPd.Singleton bv))
        (fun o => o = Some bv);
  (* [Bound_pattern.exists_all_bound_vars] of a [Singleton] is its function
     on the variable. From nominal/bound_pattern.ml. *)
  exists_singleton :
    forall (bv : Simplify.decl.Bound_var.t)
      (f : Simplify.decl.Bound_var.t -> M bool),
      runs_as_text (BPd.exists_all_bound_vars (BPd.Singleton bv) f)
        (fun b => b) (f bv);
  (* [Bound_pattern.with_name_mode] of a [Singleton] at the normal mode is a
     [Singleton] of the same variable at that mode. From
     nominal/bound_pattern.ml. *)
  with_normal_mode :
    forall bv : Simplify.decl.Bound_var.t,
      if_returns
        (BPd.with_name_mode (BPd.Singleton bv)
           Simplify.decl.Name_mode.normal)
        (fun p =>
           exists bv' : Simplify.decl.Bound_var.t,
             p = BPd.Singleton bv' /\ bv_var I bv' = bv_var I bv
             /\ bv_mode I bv' = Simplify.decl.Name_mode.normal);
  (* [Name_occurrences.greatest_name_mode_var] answers [Absent] exactly
     where [names_of] of the set does not have the variable. From
     nominal/name_occurrences.ml. *)
  greatest_mode :
    forall (no : Simplify.decl.Name_occurrences.t)
      (v : Simplify.decl.Variable_.t) (x : variable),
      var_of I v = Some x ->
      if_returns
        (Simplify.decl.Name_occurrences.greatest_name_mode_var no v)
        (fun m =>
           m = Simplify.decl.Name_mode.Or_absent.Absent
           <-> ~ In x (names_of U no));
  (* [Name_mode.Or_absent.is_present] answers [true] exactly of a mode that
     is not [Absent]. From nominal/name_mode.ml. *)
  or_absent_is_present :
    forall m : Simplify.decl.Name_mode.Or_absent.t,
      if_returns (Simplify.decl.Name_mode.Or_absent.is_present m)
        (fun b =>
           b = true <-> m <> Simplify.decl.Name_mode.Or_absent.Absent);
  (* The variables of the union of two sets of name occurrences are those of
     both. From nominal/name_occurrences.ml (union). The field of that name of
     the group [up_terms] (SimplifyExprUpContractsSpec.v) is the same claim. *)
  names_union :
    forall a b : Simplify.decl.Name_occurrences.t,
      if_returns (Simplify.decl.Name_occurrences.union a b)
        (fun c =>
           forall y : variable,
             In y (names_of U c)
             <-> In y (names_of U a) \/ In y (names_of U b));
  (* If the kept term has a reading and [to_named] returns [nm],
     [Named.fold_code_and_sets_of_closures] of [nm] runs as [ret a], where
     [a] is its start. From terms/flambda.ml. *)
  named_fold_no_code :
    forall (A : Type) (sn : Simplify.decl.Simplified_named.t)
      (d : FlambdaTermLanguage.named)
      (nm : Simplify.decl.Flambda.Import_.Named.t) (a : A)
      f g,
      result_term_reads R (SNd.named sn) d ->
      answer_of (SNd.to_named (SNd.named sn)) nm ->
      runs_as_text
        (Simplify.decl.Flambda.Import_.Named.fold_code_and_sets_of_closures
           nm a f g)
        (fun r => r) (ret a);
  (* [Named.create_prim] is the constructor [Prim]. From terms/flambda.ml. *)
  named_create_prim :
    forall (prim : Simplify.decl.Flambda_primitive.t)
      (dbg : Simplify.decl.Debuginfo.t),
      if_returns (Simplify.decl.Flambda.Named.create_prim prim dbg)
        (fun nm => nm = Simplify.decl.Flambda.Prim prim dbg);
  (* [Simplified_named.create] of a primitive keeps it, and its free names
     have as reading the free variables of the primitive's reading. From
     simplify/simplified_named.ml (create). *)
  sn_create_prim :
    forall (mw : Simplify.decl.Target_system.Machine_width.t)
      (prim : Simplify.decl.Flambda_primitive.t)
      (dbg : Simplify.decl.Debuginfo.t) (d : FlambdaTermLanguage.named),
      result_term_reads R (SNd.Prim prim dbg) d ->
      if_returns
        (SNd.create mw (Simplify.decl.Flambda.Prim prim dbg))
        (fun r =>
           SNd.named r = SNd.Prim prim dbg
           /\ names_read U (SNd.free_names r)
                (FlambdaBindersSpec.free_variables_of_named d));
  (* [Simplified_named.to_named] of a primitive is the primitive. From
     simplify/simplified_named.ml. *)
  sn_to_named_prim :
    forall (prim : Simplify.decl.Flambda_primitive.t)
      (dbg : Simplify.decl.Debuginfo.t),
      if_returns (SNd.to_named (SNd.Prim prim dbg))
        (fun nm => nm = Simplify.decl.Flambda.Prim prim dbg);
  (* For a primitive with a reading, [is_end_region] returns [None] if it
     returns. From terms/flambda_primitive.ml. *)
  end_region_read :
    forall (prim : Simplify.decl.Flambda_primitive.t)
      (dbg : Simplify.decl.Debuginfo.t) (d : FlambdaTermLanguage.named),
      result_term_reads R (SNd.Prim prim dbg) d ->
      if_returns (Simplify.decl.Flambda_primitive.is_end_region prim)
        (fun o => o = None);
  (* Where terms are rebuilt, [Rebuilt_expr.create_let] of a [Singleton] has
     as reading the model's [Let] of the stored variable at its kind, of the
     kept term's reading and of the body's reading. From
     simplify/rebuilt_expr.ml and terms/flambda.ml. *)
  re_create_let_named :
    forall (art : Simplify.decl.Are_rebuilding_terms.t)
      (bv : Simplify.decl.Bound_var.t)
      (sn : Simplify.decl.Simplified_named.t)
      (nm : Simplify.decl.Flambda.Import_.Named.t)
      (body : Simplify.decl.Rebuilt_expr.t)
      (fnb : Simplify.decl.Name_occurrences.t) (x : variable)
      (d : FlambdaTermLanguage.named) (b : FlambdaTermLanguage.expr),
      art_rebuilds I art ->
      var_of I (bv_var I bv) = Some x ->
      result_term_reads R (SNd.named sn) d ->
      answer_of (SNd.to_named (SNd.named sn)) nm ->
      rebuilt_reads X body b ->
      if_returns
        (Simplify.decl.Rebuilt_expr.create_let art (BPd.Singleton bv) nm
           body fnb)
        (fun re =>
           rebuilt_reads X re (Let x (var_kind I (bv_var I bv)) d b))
}.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* The variables of the name occurrences of the text of an accumulator. *)
Definition acc_names (X : expr_readings) (U : up_readings)
    (uacc : Simplify.decl.Upwards_acc.t) : list variable :=
  names_of U (UAt.name_occurrences (ua_text X uacc)).

Definition rebuild_let_one_binding_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (U : up_readings) (I : inline_readings),
    let_rebuild_claims R X U I -> inline_texts X -> inline_terms R X U I ->
    forall (sde : SEd.simplified_defining_expr)
      (xb : Simplify.decl.Bound_var.t)
      (sn : Simplify.decl.Simplified_named.t)
      (original : option Simplify.decl.Flambda.Import_.Named.t)
      (x : variable) (d' : FlambdaTermLanguage.named)
      (re_b : Simplify.decl.Rebuilt_expr.t)
      (e_b : FlambdaTermLanguage.expr) (uacc : Simplify.decl.Upwards_acc.t)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (n : nat) (s : ocaml_state)
      (out : Simplify.decl.Rebuilt_expr.t
             * Simplify.decl.Upwards_acc.t)
      (s' : ocaml_state),
      SimplifyStatesSpec.ok (record_states starts) s ->
      held (record_states starts) s (sde, re_b, uacc) ->
      (* CR-someday mshinwell: These two premises leave out a [Let] whose
         bindings to place are not one kept binding of a [Singleton], and a
         defining expression that lifts constants. *)
      SEd.bindings_to_place sde
      = [SNd.Keep_binding (BPd.Singleton xb) sn original] ->
      SEd.lifted_constants_from_defining_expr sde = LCSd.empty ->
      var_of I (bv_var I xb) = Some x ->
      (* CR-someday mshinwell: These two premises leave out a bound variable
         at a name mode other than normal, and a kept term that is a set of
         closures or a [Rec_info], of which [result_term_reads] is [False]. *)
      bv_mode I xb = Simplify.decl.Name_mode.normal ->
      result_term_reads R (SNd.named sn) d' ->
      names_read U (SNd.free_names sn)
        (FlambdaBindersSpec.free_variables_of_named d') ->
      acc_text_ok X uacc ->
      (* CR-someday mshinwell: These premises leave out a flag of phantom
         [Let]s that is true, terms that are not rebuilt, and a greatest
         mode of the bound variable other than absent or normal. *)
      if_returns (UAt.generate_phantom_lets (ua_text X uacc))
        (fun b => b = false) ->
      if_returns (UAt.are_rebuilding_terms (ua_text X uacc)) (art_rebuilds I) ->
      if_returns
        (Simplify.decl.Name_occurrences.greatest_name_mode_var
           (UAt.name_occurrences (ua_text X uacc)) (bv_var I xb))
        (fun m =>
           m = Simplify.decl.Name_mode.Or_absent.Absent
           \/ m = Simplify.decl.Name_mode.Or_absent.Present
                    Simplify.decl.Name_mode.normal) ->
      rebuilt_reads X re_b e_b ->
      run
        (Simplify.decl.Simplify_let_expr.rebuild_let (sde, re_b) uacc
           after_rebuild)
        n s
      = Returned out s' ->
      exists (s1 : ocaml_state) (re : Simplify.decl.Rebuilt_expr.t)
        (uacc' : Simplify.decl.Upwards_acc.t),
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
