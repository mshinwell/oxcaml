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

(* THE WAY DOWN OF A RECURSIVE [Let_cont], AT THE ONE CHOICE OF THE
   INDUCTION OVER A TERM (SimplifyExprCorrectSpec.v): the premise
   [correct_down_case] at [is_let_cont_recursive], from the theorem
   of the case ([let_cont_rec_down],
   SimplifyLetContRecursiveDownProofs.v). The statement only; the
   proof is in SimplifyLetContRecursiveCorrectProofs.v.

   WHAT THE CHOICE GIVES: its arms of the recursive [Let_cont] on the
   way down are the clauses of the case ([let_cont_rec_reads_clause],
   [let_cont_rec_asks_clause] of
   SimplifyLetContRecursiveClausesSpec.v), so the premises of the
   theorem on [reads] and [asks] hold at the choice.

   WHAT THE STATEMENT STILL TAKES, the other premises of the theorem:
   a continuation held at a state reads, at every state that comes
   after it, as it reads there ([reading_follows], of the states of
   record and the reading [cont_of]); TWO CLAIMS, ASSUMED
   ([let_cont_rec_text] of SimplifyLetContRecursiveDownSpec.v;
   [create_recursive_answers_constructor] of
   SimplifyLetContRecursiveCallsSpec.v).

   WHAT THE CLAUSE OF [asks] ASKS AND NOTHING SHOWS. The whole is the
   definition ([let_cont_rec_asks_clause],
   SimplifyLetContRecursiveClausesSpec.v) and the head of that
   file. HERE: the clause WHOLE AT ITS FIRST LEVEL, where a predicate
   that it names is named and not described; then PARTS of what the
   predicates named ask, under the words "among what", which are
   not the whole.
   The clause is two parts (whole):
   - NO USE AT THE OUTER CALL: whatever [uses_of] says is recorded,
     at the state and in the accumulator of the outer call, for a
     continuation held at that state, is no use;
   - from every state with [ok] that comes after the state of the
     outer call and holds the expression, where [Expr.descr] returns
     a recursive [Let_cont], at the state after it, for every fuel:
     [still_recording_at]; and, at whatever [rec_prefix_station] and
     [rec_body_station] have the computations to the body return,
     of some opening ([rec_opening]): [rec_body_asks] and
     [rec_after_body_asks].
   AMONG WHAT THOSE PREDICATES ASK (parts; the whole is the
   definitions):
   - FOUR CONDITIONS THAT SELECT THE BRANCH, each of a declared call
     where it returns: [still_recording_at] (above);
     [not_lifting_out_at] (in [rec_after_body_asks]); and, at each
     call of the loop ([rec_loop_asks]), [no_lifted_continuation_at]
     and [no_specialization_at]. A run of another branch is not
     covered;
   - CONDITIONS OF THE CLASS OF TERMS: in [rec_body_asks], the
     continuations of the group of the opening are distinct
     ([NoDup]), the body of the opening is covered, and the
     environment of the outer call is well formed
     ([typing_env_well_formed]); in [rec_turn_asks], the term of the
     handler of each continuation that the loop takes is covered;
     and in [rec_end_asks], WHERE EVERY TURN HAS ITS [rec_turn_post],
     [code_closed] of the recursive [Let_cont] of the group after
     the turns ([handlers_after]) around the variant of the body
     that the body's [down_post] is of;
   - THE ENVIRONMENT OF EACH HANDLER THAT THE LOOP TAKES, in
     [rec_turn_asks]: [accumulator_reads] of the accumulator of the
     call on the handler and it; [typing_env_kept] from the
     environment of the outer call to it; and every simple that may
     occur in terms under the environment of the outer call may
     under it;
   - AT THE END, in [rec_end_asks], WHERE EVERY TURN HAS ITS
     [rec_turn_post]: [term_data] of that recursive [Let_cont] under
     the environment of the outer call, at the expression made;
     and, for every list of outer places with [outers_known] under
     the environment of the outer call, [entries_admit], at
     [within_all] of [good] and the list, of the environment of the
     outer call, the environments of the turns ([target_after]),
     the group after the turns and that variant of the body.

   ONE BRANCH. The data of a recursive [Let_cont] at this choice are
   [let_cont_rec_data_of] (SimplifyLetContRecursiveUpClausesSpec.v),
   which is three parts (whole): the parts of the simplified
   expression ([se_parts]) are, in front of a rest, what
   [one_recursive_group] makes, the [Let_cont] of ONE RECURSIVE
   GROUP; some simplified expression reads as that rest with the
   three other parts; and that expression has the data of the body
   under the environment. The clause of [asks] asks them of the
   expression made at the end of the way down, where every turn has
   its [rec_turn_post] (in [rec_end_asks], above). A [Let_cont]
   whose handlers simplified the compiler sorts into several
   groups, or into a group that is not recursive, is not covered.

   THE WAY UP of a recursive [Let_cont] at the choice is in
   SimplifyLetContRecursiveUpCorrectSpec.v.

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaModel.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require SimplifyExprStateLawsSpec
  SimplifyLetContRecursiveCallsSpec SimplifyLetContRecursiveDownSpec.
From SimplifyPort.decl Require Flambda Flambda_primitive.
From SimplifyPortAgainstModel Require SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec SimplifyExprExtraUseReadingsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectSpec.

(* THE WAY DOWN, at the choice. *)
Definition simplify_let_cont_recursive_down_correct_statement : Prop :=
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
       ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
       FlambdaModel.named -> Prop)
    (PRt :
       ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
       FlambdaModel.named -> Prop)
    (good : good_type),
    SimplifyExprStateLawsSpec.reading_follows (record_states starts)
      (fun s => cont_of (Xs s)) ->
    SimplifyLetContRecursiveDownSpec.let_cont_rec_text
      (record_states starts) ->
    SimplifyLetContRecursiveCallsSpec.create_recursive_answers_constructor ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont_recursive.
