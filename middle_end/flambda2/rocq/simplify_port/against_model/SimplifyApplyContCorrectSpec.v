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


(* THE WAY DOWN OF AN [Apply_cont] OF THE INDUCTION OVER A TERM, AT THE
   ONE CHOICE (SimplifyExprCorrectSpec.v): the premise
   [correct_down_case] at [is_apply_cont], with [R], [X] and [S] each
   one reading, the same at every state ([fun _ => R] and so on), and
   [Gs], [Us], [Ws], [Is], [Iu], [Ps], [PRp] and [PRt] any families of the
   state. Below, the same at every choice of the clauses at a direct call.
   Statements only; the proofs are in SimplifyApplyContCorrectProofs.v.

   At a term read as an [Apply_cont], the text of [simplify_expr] asks
   [Expr.descr], which answers [Apply_cont ac], then the declared
   [Simplify_apply_cont_expr.simplify_apply_cont], which runs as its
   text (the landed claim [text_simplify_apply_cont] of [switches]).
   That text calls [down_to_up] at its end, on the accumulator after
   the use is recorded and the simplified [Apply_cont]: what the landed
   [simplify_apply_cont_within] says it is given, with the old uses of
   the choice ([uses_read_wide], SimplifyApplyClausesSpec.v: the proof of
   [simplify_apply_cont_down_correct_gen], whose instance at the choice that
   picks no call is the landed theorem, copies the landed lemmas of the walk
   with that reading of the old uses, SimplifyApplyContCorrectProofs.v). The
   calls of the text are of the list of record. So, where the run of
   [simplify_expr] RETURNS [out] at [s'], [out] and [s'] are what a run of the
   [down_to_up] given returns, at the same fuel of the run, from a state of the
   record with [ok] that the state at which [simplify_expr] is called stays to
   (that state or one after it), which holds what it is given. The statement
   does not say that [simplify_expr] called the [down_to_up], nor how often.
   THE PREMISES: the landed groups that [simplify_apply_cont_within]
   takes ([texts], [cmaps], [apply_conts], [simplified], [accumulator],
   [simples], [library], [environments], and the two laws of [good]),
   and the landed group [switches] for [text_simplify_apply_cont]; what
   the start asks is the choice's [asks_apply_cont]. The two laws of
   [good] (SimplifyApplyContSpec.v): [good_meet_valued], [good] holds
   only where the static environment is valid and no name under a
   [Get_tag] relation of the environment holds an immediate; and
   [good_kept_by_meets], a meet keeps [good]: from [tenv] to a [tenv']
   that keeps it with the same simples bound at the normal mode, and
   from a valuation to one extended from it that satisfies [tenv']
   strictly with no immediate under a [Get_tag] relation of [tenv'],
   [good] at the first gives [good] at the second.
   THE RESTRICTION: [R], [X] AND [S] OF NO STATE. The landed groups and
   lemmas are of one reading of each; the case is stated with those
   three constant, and every other reading a family of the state, as
   the choice has it.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Name.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyPortAgainstModel Require SimplifyApplyContSpec
  SimplifySwitchContractsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectSpec.
From SimplifyPortAgainstModel Require SimplifyExprGeneralChoiceSpec.

Definition simplify_apply_cont_down_correct_statement : Prop :=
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
    simples R -> library -> environments R name_of (subkind_of X) ->
    SimplifySwitchContractsSpec.switches R X S ->
    good_meet_valued good -> good_kept_by_meets good ->
    correct_down_case starts (fun _ => R) (fun _ => X) (fun _ => S) Gs Us Ws
      Is Iu Ps PRp PRt good is_apply_cont.

(* The statement above at every choice of the clauses at a direct
   call (SimplifyExprGeneralChoiceSpec.v), with the same premises; at
   [D_none], the statement above. *)
Definition simplify_apply_cont_down_correct_gen_statement : Prop :=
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
    simples R -> library -> environments R name_of (subkind_of X) ->
    SimplifySwitchContractsSpec.switches R X S ->
    good_meet_valued good -> good_kept_by_meets good ->
    SimplifyExprGeneralChoiceSpec.correct_down_case_gen D starts (fun _ => R)
      (fun _ => X) (fun _ => S) Gs Us Ws
      Is Iu Ps PRp PRt good is_apply_cont.
