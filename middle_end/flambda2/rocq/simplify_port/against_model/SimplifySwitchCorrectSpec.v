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


(* THE WAY DOWN OF A [Switch] OF THE INDUCTION OVER A TERM, AT THE ONE
   CHOICE (SimplifyExprCorrectSpec.v): the premise [correct_down_case] at
   [is_switch]. Below, the same at every choice of the clauses at a direct
   call. Statements only; the proofs are in SimplifySwitchCorrectProofs.v.

   THE READINGS. The statement gives [correct_down_case] the readings
   [R], [X] and [S] at every state ([fun _ => R], [fun _ => X],
   [fun _ => S]); [Gs], [Us], [Ws], [Is], [Iu], [Ps], [PRp] and [PRt]
   are families of the state, given as they are.

   At a term read as a [Switch], the text of [simplify_expr] asks
   [Expr.descr], which answers [Switch sw], then the declared
   [Simplify_switch_expr.simplify_switch], which runs as its text (the
   claim [text_simplify_switch]). That text calls [down_to_up] at
   its end, in each branch: in the branch of one arm, through the
   declared [simplify_apply_cont] (the landed claim [text_simplify_apply_cont]
   of [switches]) and [SE.notify_removed]; in the branch of several arms or
   none, on the accumulator after the arms and the simplified [Switch]. What it
   is given is what the landed [simplify_switch_down_within] says, with the old
   uses of the choice ([the_uses_of], which is [uses_read_wide] of
   SimplifyApplyClausesSpec.v: the proof of [simplify_switch_down_correct_gen],
   whose instance at the choice that picks no call is the landed theorem,
   copies the landed proof of the walk with that reading of the old uses,
   SimplifySwitchCorrectProofs.v), at the relation [kept] that
   holds of every two accumulators (the choice's [the_kept]).
   THE PREMISES: the landed groups that [simplify_switch_down_within]
   takes ([texts], [cmaps], [apply_conts], [simplified],
   [accumulator], [simples], [library], [switches], [environments]),
   and the two laws of [good] that it takes:
   - [good_meet_valued] (SimplifyApplyContSpec.v): [good] holds only
     where the static environment is valid and no name under a
     [Get_tag] relation of the environment holds an immediate, which
     is where the claims of [T.meet] speak of the valuation;
   - [good_kept_by_meets] (the same file): a meet keeps [good]: from
     an environment to one that keeps it, in which the same simples
     may occur in terms, and from a valuation to one that agrees with
     it on what the first environment knew, satisfies the second
     strictly, and in which no name under a [Get_tag] relation of the
     second holds an immediate, [good] of the first gives [good] of
     the second;
   what the start asks is the choice's [asks_switch]; and two more:
   - [text_simplify_switch], A CLAIM ABOUT THE COMPILER, in the form of
     [text_simplify_apply_cont]: the declared [simplify_switch] runs as
     its text, with every [down_to_up];
   - [switch_text_keeps], A WALK OWED: the text, with the [down_to_up]
     that answers what it is given ([answer_pair]), from a state of
     record that holds the accumulator and the [Switch], where it
     returns, ends at a state of record that holds what it answers,
     after the state of the call. It is to be proved as
     [apply_cont_text_keeps] (SimplifyApplyContCorrectProofs.v), call by
     call, WHEN THE LIST OF RECORD HAS THE CALLS OF THE TEXT THAT TAKE
     A FUNCTION: [TI.Map.filter_map] at the meet of each arm
     (Simplify_switch_expr.v 1677 to 1687), [TI.Map.fold] at
     [simplify_arm] (1706 to 1707), [DA.map_flow_acc] at
     [Flow.Acc.add_used_in_current_handler] (1715 to 1717) and the
     text's [decide_continuation_specialization] (1726; its
     [Profile.record_with_counters] takes two functions, 1641 to
     1664). The declared [simplify_apply_cont] of the branch of one arm
     needs no entry: its text is walked ([apply_cont_text_keeps]).
   THE RESTRICTION: [R], [X] AND [S] ARE OF NO STATE. The landed groups
   and lemmas are of one reading; the case is stated at those three
   readings fixed, and at the eight others as families of the state.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_switch_expr.
From SimplifyPort.decl Require Name Flambda Simplified_expr Simplify_common
  Simplify_switch_expr.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyPortAgainstModel Require SimplifyApplyContSpec
  SimplifySwitchContractsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectSpec.
From SimplifyPortAgainstModel Require SimplifyExprGeneralChoiceSpec.

(* The [down_to_up] that answers what it is given. *)
Definition answer_pair : SimplifyPort.decl.Simplify_common.down_to_up
    SimplifyPort.decl.Simplified_expr.t :=
  fun dacc se => ret (se, dacc).

(* THE CLAIM: the declared [Simplify_switch_expr.simplify_switch] runs as
   its text, with every [down_to_up]. *)
(* ASSUMED. Text: Simplify_switch_expr.v 1667 to 1754; the original:
   simplify/simplify_switch_expr.ml 1040 to 1096 (simplify_switch).
   Not tested. *)
Definition text_simplify_switch : Prop :=
  forall (dacc : DA.t) (sw : SimplifyPort.decl.Flambda.Switch.t)
    (down_to_up :
       SimplifyPort.decl.Simplify_common.down_to_up
         SimplifyPort.decl.Simplified_expr.t),
    runs_as_text
      (SimplifyPort.decl.Simplify_switch_expr.simplify_switch dacc sw
         down_to_up)
      (fun p => p)
      (SimplifyPort.Simplify_switch_expr.simplify_switch dacc sw down_to_up).

(* THE WALK OWED: the text with [answer_pair] keeps the states of
   record. *)
Definition switch_text_keeps (starts : run_start -> Prop) : Prop :=
  forall (dacc : DA.t) (sw : SimplifyPort.decl.Flambda.Switch.t) (n : nat)
    (s : ocaml_state),
    ok (record_states starts) s ->
    held (record_states starts) s (dacc, sw) ->
    wp (SimplifyPort.Simplify_switch_expr.simplify_switch dacc sw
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
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type)
    (name_of :
       SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name),
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    simples R -> library -> SimplifySwitchContractsSpec.switches R X S ->
    environments R name_of (subkind_of X) ->
    good_meet_valued good -> good_kept_by_meets good ->
    text_simplify_switch ->
    switch_text_keeps starts ->
    correct_down_case starts (fun _ => R) (fun _ => X) (fun _ => S) Gs Us Ws
      Is Iu Ps PRp PRt good is_switch.

(* The statement above at every choice of the clauses at a direct
   call (SimplifyExprGeneralChoiceSpec.v), with the same premises; at
   [D_none], the statement above. *)
Definition simplify_switch_down_correct_gen_statement : Prop :=
  forall (D : SimplifyExprGeneralChoiceSpec.direct_clauses)
    (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type)
    (name_of :
       SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name),
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    simples R -> library -> SimplifySwitchContractsSpec.switches R X S ->
    environments R name_of (subkind_of X) ->
    good_meet_valued good -> good_kept_by_meets good ->
    text_simplify_switch ->
    switch_text_keeps starts ->
    SimplifyExprGeneralChoiceSpec.correct_down_case_gen D starts (fun _ => R)
      (fun _ => X) (fun _ => S) Gs Us Ws
      Is Iu Ps PRp PRt good is_switch.
