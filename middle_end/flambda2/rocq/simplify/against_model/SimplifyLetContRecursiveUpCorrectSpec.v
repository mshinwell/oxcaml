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

(* This file states the way up of a recursive [Let_cont] in the induction
   over a term: the premise [correct_up_case] at [is_let_cont_recursive], at
   the choice of SimplifyExprCorrectSpec.v. The statement follows from the
   theorem of the case, [let_cont_rec_up] (SimplifyLetContRecursiveUpProofs.v),
   and its proof is in SimplifyLetContRecursiveUpCorrectProofs.v. README.md
   explains the terms way up, induction over a term, choice and contract.

   At the choice, [asks_up] asks of a recursive [Let_cont] the clause
   [let_cont_rec_asks_up_clause], and its data are [let_cont_rec_data_of]
   (SimplifyLetContRecursiveUpClausesSpec.v), which require a simplified
   [Let_cont] with one recursive group of handlers. At the end of the way up,
   for each reading of the rebuilt body that satisfies [rebuilt_under] and
   [uacc_names], if every turn of the loop over the handlers satisfies
   [rec_up_turn_post], [rec_up_end_asks] asks [entries_admit] and a reading
   of the result as a recursive [Let_cont] around that body whose group
   satisfies [handlers_rebuilt] (FlambdaModelExitsSpec.v): each handler whose
   continuation had a turn keeps its continuation, parameters and metadata,
   and its body is rebuilt under that turn's environment.

   The theorem assumes five contracts: [match_t_parts] of the group
   [simplified_eliminator] (SimplifyExprFormsSpec.v) at the readings of every
   state, the two claims of [let_cont_eliminators] and the claim
   [rebuild_let_cont_text] (SimplifyLetContRebuildCallsSpec.v), and
   [simplified_handler_made] (SimplifyLetContRecursiveRebuildCallsSpec.v).
   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require SimplifyLetContRebuildCallsSpec
  SimplifyLetContRecursiveRebuildCallsSpec.
From Simplify.decl Require Flambda Flambda_primitive.
From SimplifyAgainstModel Require SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec SimplifyExprExtraUseReadingsSpec.
From SimplifyAgainstModel Require Export SimplifyExprCorrectSpec.

(* This is [correct_up_case] at [is_let_cont_recursive], under the five
   contracts. *)
Definition simplify_let_cont_recursive_up_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu :
       ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp :
       ocaml_state -> Simplify.decl.Flambda_primitive.t ->
       FlambdaTermLanguage.named -> Prop)
    (PRt :
       ocaml_state -> Simplify.decl.Flambda.Named.t ->
       FlambdaTermLanguage.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    SimplifyLetContRebuildCallsSpec.let_cont_eliminators ->
    SimplifyLetContRebuildCallsSpec.rebuild_let_cont_text ->
    SimplifyLetContRecursiveRebuildCallsSpec.simplified_handler_made ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont_recursive.
