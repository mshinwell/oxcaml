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


(* This file states the way down of a [Switch] in the induction over a term of
   SimplifyExprCorrectSpec.v, [correct_down_case] at [is_switch], at the choice
   that file names and at every choice of the clauses at a direct call. The
   proofs are in SimplifySwitchCorrectProofs.v. README.md explains reading,
   contract, declared function, states of record, claim of text and walk owed.

   At a [Switch], [simplify_expr] calls [Expr.descr] and then the declared
   [Simplify_switch_expr.simplify_switch], which by [text_simplify_switch] runs
   as its text. If exactly one arm survives the meets, the text gives the
   declared [simplify_apply_cont] a callback that calls [down_to_up]; otherwise
   it calls [down_to_up] directly. Given the way down at smaller fuels and the
   way up at every fuel, [correct_down_case] concludes [down_at]
   (SimplifyExprInductionSpec.v). Suppose [simplify_expr] returns from a state
   [s] that is [ok] in [record_states] and satisfies [down_pre], including
   [asks_switch]. Then at a state [s1] at or after [s], also [ok], [down_post]
   holds of an accumulator and a simplified expression: for each continuation
   held at [s], [uses_read_wide] at [s1] gives its new uses followed by its old
   ones. From [s1], [down_to_up] applied to them returns the same result and
   state at the same fuel of the run.

   The theorem assumes nine groups of contracts, the laws [good_meet_valued]
   and [good_kept_by_meets] of [good] (SimplifyApplyContSpec.v), the claim
   [text_simplify_switch] and the walk owed [switch_text_keeps]. [R], [X] and
   [S] are the same at every state, as the contracts and lemmas are about one
   reading of each. This file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_switch_expr.
From Simplify.decl Require Name Flambda Simplified_expr Simplify_common
  Simplify_switch_expr.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyAgainstModel Require SimplifyApplyContSpec
  SimplifySwitchContractsSpec.
From SimplifyAgainstModel Require Export SimplifyExprCorrectSpec.
From SimplifyAgainstModel Require SimplifyExprGeneralChoiceSpec.

(* [answer_pair] returns the simplified expression and the accumulator that
   it is given, in that order. *)
Definition answer_pair : Simplify.decl.Simplify_common.down_to_up
    Simplify.decl.Simplified_expr.t :=
  fun dacc se => ret (se, dacc).

(* An assumed claim of text: the declared
   [Simplify_switch_expr.simplify_switch] runs as its text, with every
   [down_to_up]. The text is Simplify_switch_expr.v 1667 to 1754, following
   simplify/simplify_switch_expr.ml 1040 to 1096 ([simplify_switch]). *)
Definition text_simplify_switch : Prop :=
  forall (dacc : DA.t) (sw : Simplify.decl.Flambda.Switch.t)
    (down_to_up :
       Simplify.decl.Simplify_common.down_to_up
         Simplify.decl.Simplified_expr.t),
    runs_as_text
      (Simplify.decl.Simplify_switch_expr.simplify_switch dacc sw
         down_to_up)
      (fun p => p)
      (Simplify.Simplify_switch_expr.simplify_switch dacc sw down_to_up).

(* The walk owed: from a state with [ok] in [record_states] that holds the
   accumulator and the [Switch], wherever the text with [answer_pair] returns,
   it ends at a state with [ok] that holds the answer and comes after the state
   of the call. Its proof needs entries in the list of record for the calls of
   the text that take a function, at Simplify_switch_expr.v 1677 to 1687, 1706
   to 1707, 1715 to 1717, and 1641 to 1664 through the call at 1726. *)
Definition switch_text_keeps (starts : run_start -> Prop) : Prop :=
  forall (dacc : DA.t) (sw : Simplify.decl.Flambda.Switch.t) (n : nat)
    (s : ocaml_state),
    ok (record_states starts) s ->
    held (record_states starts) s (dacc, sw) ->
    wp (Simplify.Simplify_switch_expr.simplify_switch dacc sw
          answer_pair)
      (fun p s1 =>
         ok (record_states starts) s1
         /\ held (record_states starts) s1 (snd p, fst p)
         /\ SimplifyStatesSpec.stays (record_states starts) s s1)
      any_exn n s.

Definition simplify_switch_down_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type)
    (name_of :
       Simplify.decl.Name.t -> option FlambdaTypeGrammar.name),
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    simples R -> library -> SimplifySwitchContractsSpec.switches R X S ->
    environments R name_of (subkind_of X) ->
    good_meet_valued good -> good_kept_by_meets good ->
    text_simplify_switch ->
    switch_text_keeps starts ->
    correct_down_case starts (fun _ => R) (fun _ => X) (fun _ => S) Gs Us Ws
      Is Iu Ps PRp PRt good is_switch.

(* This is the statement above at every record [D] of clauses at a direct
   call (SimplifyExprGeneralChoiceSpec.v), with the same premises. At
   [D_none], which picks no call, it is the statement above. *)
Definition simplify_switch_down_correct_gen_statement : Prop :=
  forall (D : SimplifyExprGeneralChoiceSpec.direct_clauses)
    (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> Simplify.decl.Flambda_primitive.t ->
           FlambdaTermLanguage.named -> Prop)
    (PRt : ocaml_state -> Simplify.decl.Flambda.Named.t ->
           FlambdaTermLanguage.named -> Prop)
    (good : good_type)
    (name_of :
       Simplify.decl.Name.t -> option FlambdaTypeGrammar.name),
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    simples R -> library -> SimplifySwitchContractsSpec.switches R X S ->
    environments R name_of (subkind_of X) ->
    good_meet_valued good -> good_kept_by_meets good ->
    text_simplify_switch ->
    switch_text_keeps starts ->
    SimplifyExprGeneralChoiceSpec.correct_down_case_gen D starts (fun _ => R)
      (fun _ => X) (fun _ => S) Gs Us Ws
      Is Iu Ps PRp PRt good is_switch.
