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


(* This file states the way down of an [Apply_cont] in the induction over a term
   of SimplifyExprCorrectSpec.v: the premise [correct_down_case] at
   [is_apply_cont], at the choice that file names and at every choice of the
   clauses at a direct call. The proofs are in SimplifyApplyContCorrectProofs.v.
   README.md explains reading, contract, declared function and accumulator.

   At an [Apply_cont], [simplify_expr] calls the declared
   [Simplify_apply_cont_expr.simplify_apply_cont], which by the contract
   [text_simplify_apply_cont] runs as its text. The text ends with a call of
   [down_to_up] on the accumulator in which the use is recorded and on the
   simplified [Apply_cont]. Given the way down at smaller fuels and the way up
   at every fuel, [correct_down_case] concludes [down_at]
   (SimplifyExprInductionSpec.v). Suppose [simplify_expr] returns from a state
   [s] that is [ok] in [record_states] (the calls of [list_of_record] reach it)
   and satisfies [down_pre], including [asks_apply_cont]. Then at a state [s1]
   at or after [s], also [ok], [down_post] holds of the arguments of
   [down_to_up], and from [s1] it returns the same result and state at the same
   fuel of the run. The old uses have the readings of [uses_read_wide].

   The theorem assumes the groups of contracts [texts], [cmaps], [apply_conts],
   [simplified], [accumulator], [simples], [library], [environments] and
   [switches], and the laws [good_meet_valued] and [good_kept_by_meets] of
   [good] (SimplifyApplyContSpec.v). [R], [X] and [S] are the same at every
   state, as the contracts and lemmas are about one reading of each. This file
   follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Name.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyAgainstModel Require SimplifyApplyContSpec
  SimplifySwitchContractsSpec.
From SimplifyAgainstModel Require Export SimplifyExprCorrectSpec.
From SimplifyAgainstModel Require SimplifyExprGeneralChoiceSpec.

Definition simplify_apply_cont_down_correct_statement : Prop :=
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
    simples R -> library -> environments R name_of (subkind_of X) ->
    SimplifySwitchContractsSpec.switches R X S ->
    good_meet_valued good -> good_kept_by_meets good ->
    correct_down_case starts (fun _ => R) (fun _ => X) (fun _ => S) Gs Us Ws
      Is Iu Ps PRp PRt good is_apply_cont.

(* This is the statement above at every record [D] of clauses at a direct
   call (SimplifyExprGeneralChoiceSpec.v), with the same premises. At
   [D_none], which picks no call, it is the statement above. *)
Definition simplify_apply_cont_down_correct_gen_statement : Prop :=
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
    simples R -> library -> environments R name_of (subkind_of X) ->
    SimplifySwitchContractsSpec.switches R X S ->
    good_meet_valued good -> good_kept_by_meets good ->
    SimplifyExprGeneralChoiceSpec.correct_down_case_gen D starts (fun _ => R)
      (fun _ => X) (fun _ => S) Gs Us Ws
      Is Iu Ps PRp PRt good is_apply_cont.
