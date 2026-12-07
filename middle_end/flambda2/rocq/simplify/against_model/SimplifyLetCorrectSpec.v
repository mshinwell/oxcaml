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


(* CR mshinwell: three claims of this file write text of the compiler as
   it has it. [let_opens_as] says what [Flambda.Let.pattern_match] does:
   the binder is opened, then [f] is applied to the pattern and the body
   (middle_end/flambda2/terms/flambda.ml, lines 1093 to 1096).
   [map_flow_acc_keeps] writes the callback that [simplify_let0] gives
   [DA.map_flow_acc]: [update_data_flow] applied to all its arguments but
   the last (simplify/simplify_let_expr.ml, lines 435 to 438).
   [simplify_named_keeps] writes the call of
   [Simplify_named.simplify_named] with the function for the bodies of
   functions that the text passes (the same file, lines 387 to 389).
   They are claims of these proofs, not a transcription of that text as
   a function (PROVENANCE.md has the row). The rest names declared
   functions and the texts of the port. This file has the MIT header of
   an original file: are more credits owed? *)

(* This file states the cases of a [Let] in the induction over a term, at
   the choice of SimplifyExprCorrectSpec.v; the proofs are in
   SimplifyLetCorrectProofs.v. README.md explains the terms way down, way
   up, induction over a term, choice, states of record, keeps the states,
   held, reading and Rocq text of Simplify.

   [simplify_let_down_correct_statement] concludes [correct_down_case] at
   [is_let]: the way down at every smaller fuel and the way up at every fuel
   ([down_below]) give the way down of [simplify_expr] at a [Let]. It
   assumes [let_texts], [let_results] and [let_run_claims].
   [simplify_let_up_correct_statement] concludes [correct_up_case] at
   [is_let]: the way up at every smaller fuel ([up_below]) gives the way up
   of [rebuild_expr] at a [Let]. It assumes [let_rebuild_claims],
   [inline_texts], [inline_terms], [simplified_eliminator], [let_up_claims]
   and the case of [Invalid]. The statements ending in _gen_statement state
   the same at every choice of the clauses at a direct call.

   The fields of [let_run_claims] and [let_up_claims] are unproved claims
   that these statements assume at the states of record. On the way down
   the choice covers a [Let] of one variable, and only the answers of
   [simplify_named] that satisfy [named_binds_as]
   (SimplifyNamedBindsAsSpec.v). On the way up it asks [let_asks_up_arm]
   (SimplifyLetClausesSpec.v), which excludes phantom [Let]s. The file
   follows no file of the compiler, except for what three claims write of
   its text (the CR above). *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_expr.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Bound_pattern Closure_info Downwards_acc
  Flambda Lifted_constant_state Name_mode Name_occurrences Named_rewrite_id
  Removed_operations Simplified_expr Simplified_named Simplify_named
  Simplify_named_result Upwards_acc Variable_.
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyReachedSpec SimplifyExprFormsSpec SimplifyExprCorrectSpec
  SimplifyLetDownSpec SimplifyLetClausesSpec SimplifyLetRebuildSpec.
From SimplifyAgainstModel Require SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec SimplifyExprExtraUseReadingsSpec.
From SimplifyAgainstModel Require SimplifyExprGeneralChoiceSpec.

(* Six claims about calls on the way down of a [Let], for a record of
   states [St]. None of these claims follows from the list of record, whose
   calls keep the states but need not return at the state of the call. *)
Record let_run_claims (St : states) : Prop := {
  (* From a state with [ok], at every fuel and for every function [f],
     [Let.pattern_match] runs as [open_let] followed by [f] on the pattern
     and the body. Read: flambda.ml, Let_expr.pattern_match. *)
  let_opens_as :
    forall (B : Type) (le : Simplify.decl.Flambda.Let.t)
      (f : Simplify.decl.Bound_pattern.t ->
           Simplify.decl.Flambda.Expr.t -> M B)
      (n : nat) (s : ocaml_state),
      ok St s ->
      run (Simplify.decl.Flambda.Let.pattern_match le f) n s
      = run (bind (open_let le) (fun opened => f (fst opened) (snd opened)))
          n s;
  (* [open_let le] keeps the states. *)
  open_let_keeps :
    forall le : Simplify.decl.Flambda.Let.t,
      call_keeps St le (open_let le);
  (* The declared [simplify_named], given the function of the text for the
     bodies of functions at any fuel, keeps the states, where the inputs are
     the accumulator, the pattern and the defining expression. For a
     primitive, the list of record lacks the [List.exists_] call in
     [removed_operations] (Simplify_named.v). *)
  simplify_named_keeps :
    forall (dacc : DA.t) (pattern : Simplify.decl.Bound_pattern.t)
      (named : Simplify.decl.Flambda.Named.t) (f : fuel),
      call_keeps St (dacc, pattern, named)
        (Simplify.decl.Simplify_named.simplify_named dacc pattern named
           (Simplify.Simplify_expr.simplify_function_body f));
  (* [DA.map_flow_acc], given [update_data_flow] (Simplify_let_expr.v)
     applied to all its arguments but the last, keeps the states, where the
     inputs are those five arguments. *)
  map_flow_acc_keeps :
    forall (dacc : DA.t) (closure_info : Simplify.decl.Closure_info.t)
      (lifted : Simplify.decl.Lifted_constant_state.t)
      (r : Simplify.decl.Simplify_named_result.t)
      (rewrite_id : Simplify.decl.Named_rewrite_id.t),
      call_keeps St (dacc, closure_info, lifted, r, rewrite_id)
        (Simplify.decl.Downwards_acc.map_flow_acc dacc
           (fun data_flow =>
              Simplify.Simplify_let_expr.update_data_flow dacc
                closure_info lifted r rewrite_id data_flow));
  (* From a state with [ok], at every fuel, if [SNR.bindings_to_place]
     returns, it returns at the state at which it is called. Read:
     simplify/simplify_named_result.ml (a field of a record). *)
  bindings_to_place_same :
    forall (r : Simplify.decl.Simplify_named_result.t) (n : nat)
      (s : ocaml_state)
      (bindings : list Simplify.decl.Simplified_named.binding_to_place)
      (s' : ocaml_state),
      ok St s ->
      run (Simplify.decl.Simplify_named_result.bindings_to_place r) n s
      = Returned bindings s' ->
      s' = s;
  (* From a state with [ok], at every fuel, if [SE.simplified_let] returns,
     it returns at the state at which it is called. Read:
     simplify/simplified_expr.ml lines 130 to 144 (a record is made). *)
  simplified_let_same :
    forall
      (bindings : list Simplify.decl.Simplified_named.binding_to_place)
      (removed : Simplify.decl.Removed_operations.t)
      (lifted : Simplify.decl.Lifted_constant_state.t)
      (at_unit_toplevel : bool)
      (closure_info : Simplify.decl.Closure_info.t)
      (rewrite_id : Simplify.decl.Named_rewrite_id.t)
      (se_body : Simplify.decl.Simplified_expr.t) (n : nat)
      (s : ocaml_state) (se : Simplify.decl.Simplified_expr.t)
      (s' : ocaml_state),
      ok St s ->
      run
        (Simplify.decl.Simplified_expr.simplified_let bindings removed
           lifted at_unit_toplevel closure_info rewrite_id se_body)
        n s
      = Returned se s' ->
      s' = s
}.

(* At the choice, the groups [let_texts] and [let_results] at the readings
   of every state, and [let_run_claims] at the states of record, give the
   premise of the way down at a [Let] ([correct_down_case] at [is_let]). *)
Definition simplify_let_down_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, let_texts (Xs s)) ->
    (forall s : ocaml_state, let_results (Xs s)) ->
    let_run_claims (record_states starts) ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let.

(* This is the statement above at every choice [D] of the clauses at a
   direct call (SimplifyExprGeneralChoiceSpec.v), with the arms of a [Let]
   set to those of [D_none] by [with_landed_let]. Its premises are the
   same, and at [D_none] it is the statement above. *)
Definition simplify_let_down_correct_gen_statement : Prop :=
  forall (D : SimplifyExprGeneralChoiceSpec.direct_clauses)
    (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, let_texts (Xs s)) ->
    (forall s : ocaml_state, let_results (Xs s)) ->
    let_run_claims (record_states starts) ->
    SimplifyExprGeneralChoiceSpec.correct_down_case_gen
      (SimplifyExprGeneralChoiceSpec.with_landed_let D) starts Rs Xs Ss Gs Us
      Ws Is Iu Ps PRp PRt good
      is_let.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* At a state [s] with [ok] that holds [se], if the first part of
   [se_parts X se] is [SEd.Simplified_let sde rest], then [s] holds [sde].
   The field [let_parts_held] has this type; the way up of a
   [Let_static] (SimplifyLetStaticCorrectSpec.v) takes it alone. Read:
   simplify/simplified_expr.ml (the parts are fields of the value). *)
Definition let_parts_held_law (St : states) (X : expr_readings) : Prop :=
  forall (s : ocaml_state) (se : Simplify.decl.Simplified_expr.t)
    (sde : SEd.simplified_defining_expr)
    (rest : SEd.simplified_lets_and_let_conts_)
    (terminator : SEd.simplified_terminator_)
    (removed : Simplify.decl.Removed_operations.t) (is_cold : bool),
    SimplifyStatesSpec.ok St s -> held St s se ->
    se_parts X se = (SEd.Simplified_let sde rest, terminator, removed,
                     is_cold) ->
    held St s sde.

(* Two claims about the states of record on the way up of a [Let]. *)
Record let_up_claims (St : states) (X : expr_readings) (U : up_readings)
    (I : inline_readings) : Prop := {
  (* As [let_parts_held_law]. *)
  let_parts_held : let_parts_held_law St X;
  (* Take a state with [ok], an upwards accumulator [u] held there, and a
     simplified [Let] from [se_parts] whose bindings to place are one kept
     binding of the singleton pattern of the bound variable [xb]. If the
     flag of phantom [Let]s of [u] is off where it returns, the greatest
     mode of the variable of [xb] in the name occurrences of [u]
     ([greatest_name_mode_var]), if it returns, is absent or normal. Read:
     simplify/expr_builder.ml (create_let downgrades occurrences only at a
     phantom [Let]) and simplify/simplify_let_expr.ml lines 225 to 242 (the
     phantom mode is given only where [generate_phantom_lets] and
     [can_phantomise] hold). In terms/code_metadata.ml lines 446 to 450,
     names in code result types occur at the in-types mode. Names in [u]
     can come from code outside the body of the [Let]; whether the result
     types of such code can name the variable of [xb] is not settled. *)
  no_phantom_occurrences :
    forall (s : ocaml_state) (u : Simplify.decl.Upwards_acc.t)
      (se : Simplify.decl.Simplified_expr.t)
      (sde : SEd.simplified_defining_expr)
      (rest : SEd.simplified_lets_and_let_conts_)
      (terminator : SEd.simplified_terminator_)
      (removed : Simplify.decl.Removed_operations.t) (is_cold : bool)
      (xb : Simplify.decl.Bound_var.t)
      (sn : Simplify.decl.Simplified_named.t)
      (original : option Simplify.decl.Flambda.Named.t),
      SimplifyStatesSpec.ok St s -> held St s u ->
      se_parts X se = (SEd.Simplified_let sde rest, terminator, removed,
                       is_cold) ->
      SEd.bindings_to_place sde
      = [SNd.Keep_binding (BPd.Singleton xb) sn original] ->
      if_returns (UAt.generate_phantom_lets (ua_text X u))
        (fun g => g = false) ->
      if_returns
        (Simplify.decl.Name_occurrences.greatest_name_mode_var
           (UAt.name_occurrences (ua_text X u)) (bv_var I xb))
        (fun m =>
           m = Simplify.decl.Name_mode.Or_absent.Absent
           \/ m = Simplify.decl.Name_mode.Or_absent.Present
                    Simplify.decl.Name_mode.normal)
}.

(* At the choice, with the readings [R], [X], [S], [U], [W] and [I] the
   same at every state, the premise of the way up at a [Let]
   ([correct_up_case] at [is_let]) follows from the groups
   [let_rebuild_claims], [inline_texts], [inline_terms] and
   [simplified_eliminator], from [let_up_claims] at the states of record,
   and from the premise of the way up at [Invalid]. *)
Definition simplify_let_up_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (W : rewrite_readings)
    (I : inline_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    let_rebuild_claims R X U I -> inline_texts X -> inline_terms R X U I ->
    simplified_eliminator X -> let_up_claims (record_states starts) X U I ->
    correct_up_case starts (fun _ => R) (fun _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good is_invalid ->
    correct_up_case starts (fun _ => R) (fun _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good is_let.

(* The statement above at every choice [D] of the clauses at a direct call
   (SimplifyExprGeneralChoiceSpec.v), under the same premises. At [D_none]
   it is the statement above. *)
Definition simplify_let_up_correct_gen_statement : Prop :=
  forall (D : SimplifyExprGeneralChoiceSpec.direct_clauses)
    (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (W : rewrite_readings)
    (I : inline_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    let_rebuild_claims R X U I -> inline_texts X -> inline_terms R X U I ->
    simplified_eliminator X -> let_up_claims (record_states starts) X U I ->
    SimplifyExprGeneralChoiceSpec.correct_up_case_gen D starts (fun _ => R) (fun
      _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good is_invalid ->
    SimplifyExprGeneralChoiceSpec.correct_up_case_gen D starts (fun _ => R) (fun
      _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good is_let.
