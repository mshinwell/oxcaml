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

(* This file states [simplify_expr_correct_gen_statement] for every record
   [D] of type [direct_clauses] (SimplifyExprGeneralChoiceSpec.v). It takes
   the 16 case premises and the conclusion of [simplify_expr_correct_statement]
   (SimplifyExprCorrectSpec.v) at the choice specified by [D]. [D] gives the
   clauses of the [Apply] terms whose call [d_is D] picks, and the arms of a
   [Let] on the way down. At [D_none], which picks no call, the families of
   the choice are those of [simplify_expr_correct_statement]. The proof is in
   SimplifyExprGeneralCorrectProofs.v. README.md explains the terms the
   choice, the way down and the way up.

   This file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From SimplifyAgainstModel Require Import SimplifyExprCorrectSpec
  SimplifyExprGeneralChoiceSpec.
From SimplifyAgainstModel Require SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec SimplifyExprExtraUseReadingsSpec.

Local Abbreviation GRt := SimplifyLetStaticCaseSpec.static_readings.
Local Abbreviation IUt := SimplifyExprInlineUseReadingsSpec.inline_use_readings.
Local Abbreviation PUt := SimplifyExprExtraUseReadingsSpec.extra_use_readings.
Local Abbreviation PRPt :=
  (Simplify.decl.Flambda_primitive.t -> FlambdaTermLanguage.named -> Prop).
Local Abbreviation PRTt :=
  (Simplify.decl.Flambda.Named.t -> FlambdaTermLanguage.named -> Prop).

(* This is [both_at] (SimplifyExprInductionSpec.v) for [simplify_expr] and
   [rebuild_expr] at the fuel [f], at the choice specified by [D]. *)
Definition correct_both_at_gen (D : direct_clauses)
    (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type) (f : fuel)
    : Prop :=
  both_at (record_states starts) Rs Xs Ss
    (the_work_gen D (record_states starts) Rs Xs Ss Gs good) Us Ws Is
    good the_covered (the_uses_of Rs Xs) the_kept
    (the_reads_gen D (record_states starts) Rs Xs Ss Gs)
    (the_asks_gen D (record_states starts) Rs Xs Ss Gs good)
    (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
    (the_asks_up_gen D (record_states starts) Rs Xs Ss Gs Us Ws Is Iu Ps PRp
       PRt good)
    (the_acc_ok Xs) f.

(* The induction at the choice specified by [D]: the premises of both ways
   at the eight constructors give [correct_both_at_gen] at every fuel. *)
Definition simplify_expr_correct_gen_statement : Prop :=
  forall (D : direct_clauses) (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type),
    correct_down_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let ->
    correct_down_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont ->
    correct_down_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont_recursive ->
    correct_down_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_apply ->
    correct_down_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_apply_cont ->
    correct_down_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_switch ->
    correct_down_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_invalid ->
    correct_down_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_static ->
    correct_up_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let ->
    correct_up_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont ->
    correct_up_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont_recursive ->
    correct_up_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_apply ->
    correct_up_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_apply_cont ->
    correct_up_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_switch ->
    correct_up_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_invalid ->
    correct_up_case_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_static ->
    forall f : fuel,
      correct_both_at_gen D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good f.
