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


(* SIMPLIFY_EXPR IS CORRECT, AT THE ONE CHOICE OF THE INDUCTION OVER A
   TERM. The statement of the induction (SimplifyExprInductionSpec.v)
   is for every [covered], [reads], [asks], [uses_of], [kept],
   [answers_of], [answers_ok], [asks_up],
   [acc_ok] and data of a [Let], a [Let_cont], an [Apply] and a
   [Let_static] ([in_work]); its 16 premises meet only where they are
   proved at ONE choice of them. THIS FILE NAMES THAT CHOICE, the same
   for the 16, and states the induction at it
   ([simplify_expr_correct_statement]). Every case is proved at this
   choice. The readings ([Rs], [Xs], [Ss], [Gs] of the statics of the
   case of [Let_static], [Us], [Ws], [Is], [Iu] of the use of an
   entry to inline, [Ps] of the uses of a continuation whose rewrite
   adds extra arguments, [PRp] and [PRt] of a primitive and a term that
   such a use binds) and the property [good] of the exits stay
   arguments: a case takes the groups of claims on them that its
   landed theorem takes.

   WHICH JOIN AND WHICH MEET. The model has the n-way join and the meet of
   types/meet_and_n_way_join.ml only. So this file's statements and the cases
   they are made of, where they are about a join or a meet of types, or about an
   equation added to a typing environment, are about Simplify as it runs them,
   which it does together where Flambda_features.join_algorithm () answers
   N_way: for example with -flambda2-join-algorithm n-way, or with
   -flambda2-match-in-match. THE DEFAULT FLAGS, at every optimisation level, run
   instead the binary join (types/join_levels_old.ml) and the meet of
   types/meet_and_join.ml; the model has neither, and these statements are not
   about the compiler run that way. NO STATEMENT HAS THE CHOICE OF THE JOIN
   ALGORITHM AS A PREMISE: the statements take premises on the calls of
   [T.meet], [T.Typing_env.add_equation] and [T.cut_and_n_way_join], and what
   can give those premises is the model's meet and join. TWO STATEMENTS OF THIS
   FOLDER, NOT CASES OF THIS FILE, ARE, WHERE A JOIN IS MADE, OF A RETURN OF THE
   JOIN WITH NO ANALYSIS, WHICH THE N-WAY JOIN DOES NOT GIVE: [join_points_join]
   and [compute_handler_env_at_fork]; under the join that the model has they say
   nothing of such a return (the heads of SimplifyJoinPointsJoinSpec.v and
   SimplifyJoinHandlerJoinSpec.v).

   HOW THIS HEAD SPEAKS OF WHAT A NAMED PREDICATE, CLAUSE OR CLAIM ASKS
   OR GIVES: it names SOME OF WHAT IT ASKS OR GIVES, NOT ALL, unless it
   says that it names all; the whole is the definition. Where a comment
   above a definition of this file says what it asks, it names the
   whole of it, conjunct by conjunct, or says which parts it names.

   WHERE THE CASES FIT TOGETHER. A [Let_cont] that is not recursive has
   three forms, on the way down and on the way up: the branch of a single
   inlinable use (the handler put at its one use, no [Let_cont] left), the
   [Let_cont] kept, and the [Let_cont] kept whose handler has extra
   parameters (below) ([the_asks] and [the_work] hold the three;
   [the_asks_up] holds the first and, in one clause, the other two). The
   [Apply_cont] at the one use of the first is in the way up of an
   [Apply_cont] where its rewrite reads as a mask and its use is the one
   that the relation names ([inlined_here]); the relation
   ([the_answers_of]) owes, for the handler, a start at the parameters
   that the mask keeps (SimplifyLetContAnswersAtUseSpec.v). An
   [Apply_cont] to the continuation of the second is in it where the
   rewrite of that continuation (by a reading of the text one is recorded)
   reads as a mask. An [Apply_cont] to a continuation whose rewrite adds
   extra arguments (by a reading of the text, the unboxing of the
   parameters of a [Let_cont] kept, and the flow analysis, record such
   rewrites) is in the way up of an [Apply_cont] where that continuation
   stays or is unreachable ([extra_here]); there the relation
   ([the_answers_of], SimplifyLetContAnswersExtraSpec.v; its part
   [extra_answers_related] of SimplifyExprExtraUseReadingsSpec.v, at each
   continuation whose rewrite reads as two masks) owes, WHERE THE
   CONTINUATION STAYS ([stays_kept]), for some metadata, some [passes]
   and some answers, answers of the model's leaf with extra arguments
   ([answers_masked_at]) weaker than those given and, at each use that
   the reading [Ps] names, what may be passed for the extra parameters
   there ([passes_at_use]), with [passes] and those answers stable at
   each variable of the [Let]s of that use; and WHERE IT IS UNREACHABLE
   ([unreachable_kept]), answers that permit every ending at the exits by
   it. THAT IS NOT SHOWN AT ANY
   ACCUMULATOR: it is owed where the answers of a [Let_cont] with extra
   parameters are made, by a statement of what the extra arguments are
   (the aliases of the flow analysis; the unboxing). A DISCHARGE OF
   [extra_here] WHERE THE CONTINUATION STAYS ALSO OWES, ON THE RUN, WHAT
   NOTHING SHOWS: that the canonical elements of the environment of the
   application have their values also under the environment inside the
   [Let]s (where it is unreachable, this is not asked). ITS REACH: of the
   primitives of a [New_let_binding], only an immutable [Block_load] of
   [Values] is read by a reading of the tree ([block_load_reads]); at the
   calls of [make_rewrite] the primitives are mostly [Untag_immediate] (by
   a count on the standard library and the tests). A [Let_cont] kept whose
   handler has extra parameters is a third form: on the way down
   [let_cont_kept_extra_asks_clause]
   (SimplifyLetContKeptExtraClausesSpec.v), in [the_work]
   [let_cont_kept_extra_data_of]
   (SimplifyLetContKeptExtraUpClausesSpec.v), and on the way up
   [let_cont_kept_or_extra_asks_up_clause]
   (SimplifyLetContKeptOrExtraUpClausesSpec.v) IN THE PLACE of the clause
   of the kept form: the kept clause with the data of the kept form, or
   the clause with extra parameters. ONE DIRECTION ONLY, AND UNDER
   PREMISES ([let_cont_two_clauses_give_statement], the same file): with
   the claim of the eliminators ([let_cont_eliminators]), where at the
   state the data of every [Let_cont] of [Wks] are those of the inlined
   form or of the kept form ([let_cont_data_of] or
   [let_cont_kept_data_of]), and the simplified expression has the data
   of the term ([term_data]), the inlined clause and the clause of the
   kept form, at that [Wks], give the inlined clause and this clause. It
   gives no converse and discharges neither clause. What the environment
   of the handler admits at the exits by the continuation, with what may
   be passed for the extra parameters ([exits_admit_masked]), is ASKED
   there and shown nowhere. They fit together also on the terms made of a [Let]
   of a simple or a primitive, a [Let_static] of the class of its case
   (one symbol, one constant that is no code, kept), a recursive
   [Let_cont] of one group, a kept [Apply], an [Apply_cont] to a
   continuation that stays, a [Switch] and [Invalid]. Where the body of a
   [Let_cont] lifts a constant, the handler's environment may know the
   symbol of the constant where the environment of the use does not (by a
   count on the standard library and the tests, only where the [Let_cont]
   is not at the top level of the unit; at 45 of 10212 calls of the form
   of a single inlinable use in the standard library): there the condition
   that this form asks of the handler's environment ([use_made]: it knows
   the names of the use and the parameters and no other) cannot be had,
   since a premise of the statement that gives it fails (that adding the
   constants lifted after the fork keeps every earlier reading), and such
   a term is outside that form. For the kept form, at the calls that make
   a join, the handler's environment may also know the symbol of a
   constant lifted after the fork, which the environment at the fork does
   not know, and at some of them no environment of a use knows it (by a
   count on the same runs). The condition that this form asks of the
   handler's environment ([exits_admit], FlambdaModelExitsSpec.v, asked by
   SimplifyLetContKeptClausesSpec.v) is that at every exit of the body by
   the continuation a valuation satisfies it at the static environment of
   that exit. Nothing here shows that the static environment of such an
   exit binds the symbol as the handler's environment says; where it does
   not, the condition is not had, and the term is outside the kept form.
   The condition is not tested on such a run.

   WHAT THE CHOICE SHUTS OUT TODAY, the terms that the theorem does
   not cover yet:
   - [the_covered]: every term of the model but [Let_set_of_closures]
     and a [Let_static] out of [let_static_class]
     (SimplifyLetStaticCaseSpec.v: one symbol bound to a block, a boxed
     number, an immutable string or an immutable array of values), AT
     THE ROOT. HEREDITARILY: [reads_clause], [asks_clause] and
     [asks_up_clause] are False at [Let_set_of_closures], so a clause
     that asks [A] of a term inside (the body of a [Let], say) shuts out
     such a term inside;
   - [the_reads] ([reads_clause]): an expression reads as an
     [Apply_cont], a [Switch] or [Invalid] of the model where
     [Expr.descr] answers that constructor and its parts read by the
     landed readings ([apply_cont_reads], [switch_reads]; any message
     of [Invalid]); as an [Apply] by [reads_apply]
     (SimplifyApplyClausesSpec.v: its call reads, of the kind
     [Indirect_unknown_arity] or [Indirect_known_arity] of no code id:
     no direct call, no method call, no C call); as a [Let] by
     [let_reads_arm] (SimplifyLetClausesSpec.v: one bound variable,
     read at the normal mode, and the body, through the opening, of a
     variant of the term); as a [Let_static] by [let_static_reads_arm]
     (SimplifyLetStaticCaseSpec.v: the pattern [Static] and a group of
     [Static_consts] that read as the bindings, of the class, and the
     body); as a [Let_cont] that is not recursive by
     [let_cont_reads_clause] (SimplifyLetContClausesSpec.v: [Expr.descr]
     answers a non-recursive [Let_cont]; its parts are read in its
     asks); as a recursive [Let_cont] by [let_cont_rec_reads_clause]
     (SimplifyLetContRecursiveClausesSpec.v: [Expr.descr] answers a
     recursive [Let_cont]);
   - [the_asks] of a recursive [Let_cont] ([let_cont_rec_asks_clause],
     SimplifyLetContRecursiveClausesSpec.v): of each continuation held
     at the state of the outer call, no use is recorded at that call;
     the replay answers [Still_recording]; and an opening has
     [rec_body_asks] and [rec_after_body_asks] (the head of that file);
   - [the_asks] of a [Let_cont] that is not recursive
     ([let_cont_asks_clause], SimplifyLetContClausesSpec.v): of each
     continuation held at the state of the outer call, no use is
     recorded at that call; the replay answers [Still_recording]; and
     every first trace of the text, from the call to the body, the
     handler and the end, has [trace_asks], with the body and the
     handler asking [A]; it shuts out a use recorded at the call of a
     continuation held at its state, a Replayed or lifted [Let_cont],
     no use, two uses or more, or one use not inlinable, a sort other
     than Normal_or_exn, continuations lifted after the handler,
     specialisation (the head of that file); it does not ask that the
     handler be no exception handler (its traces carry the flag), and
     [to_handler_same_run_statement] (SimplifyLetContToHandlerTraceSpec.v)
     concludes, under its premises, of a run whose callback of the body
     returned, that the handler is not one; THE
     ENVIRONMENT OF THE HANDLER IS A CONDITION TO BE DISCHARGED (the
     landed [use_made] of the one use, to be derived from a theorem of
     [compute_handler_env]); OR [let_cont_kept_asks_clause]
     (SimplifyLetContKeptClausesSpec.v): the same (of each continuation
     held at the state of the outer call, no use recorded at that
     call), with [kept_trace_asks] in the place of [trace_asks]: in the
     place of the one use, an environment of the handler at which the
     exits of the body by the continuation are accepted, and the data
     at the end around that body, ASKED (the head of that file); it
     shuts out an exception handler kept; OR
     [let_cont_kept_extra_asks_clause]
     (SimplifyLetContKeptExtraClausesSpec.v: the kept clause, with the
     same of the uses at the outer call, and with [exits_admit_masked]
     in the place of [exits_admit], at some extra parameters and what
     may be passed for them, ASKED);
   - [the_asks] of a [Let] ([let_asks_arm], SimplifyLetClausesSpec.v):
     what [simplify_named] answers binds as the model's binding
     ([named_binds_as]); after a result, [let_after_result]: the
     accumulator that goes to the body reads as one environment that
     follows the [Let], and the body asks [A]; after an Invalid answer,
     the uses read the same at every later state;
   - [the_asks] of a [Let_static] ([let_static_asks_arm],
     SimplifyLetStaticCaseSpec.v): what [simplify_named] answers is a
     result, and after it [let_static_after_result]: claim (1) of that
     file (the group rebuilt to one of the same values), the
     accumulator that goes to the body at the toplevel of the unit and
     reading as one environment at which claim (2) holds (the
     environment follows the group), and the body asks [A];
   - [the_asks] of an [Apply] ([asks_apply], SimplifyApplyClausesSpec.v:
     [kept_class]): an indirect call, of unknown arity or of a known
     arity with no code id; the callee and the arguments in the
     environment; the callee's type gives nothing (its meets need a
     meet: [callee_type_gives_nothing]); the arities recorded for its
     return and its exception continuation read as the metadata of
     their handlers, of the kinds of the call;
   - [the_asks] of a [Switch] ([asks_switch]): what the landed
     [simplify_switch_down_within] takes of its start (the scrutinee
     and the arguments of the arms in the environment, the scrutinee a
     naked immediate, the arity of each arm recorded as its handler's,
     the arms of the run, no extension in the environment);
   RESTRICTIONS OF THE PROVED CASES, as their statements read: the ways
   down of a [Let] and of a [Let_static] are at readings indexed by the
   state, as here (SimplifyLetCorrectSpec.v,
   SimplifyLetStaticCorrectSpec.v); the ways down of an [Apply_cont]
   and of a [Switch] fix [Rs], [Xs] and [Ss] each to one reading, the
   same at every state, and keep [Gs], [Us], [Ws], [Is], [Iu], [Ps],
   [PRp] and [PRt] indexed (SimplifyApplyContCorrectSpec.v,
   SimplifySwitchCorrectSpec.v); the ways up of a [Let], an [Apply], an
   [Apply_cont] and a [Switch] fix [Rs], [Xs], [Ss], [Us], [Ws] and
   [Is] so, and keep [Gs], [Iu], [Ps], [PRp] and [PRt] indexed
   (SimplifyLetCorrectSpec.v, where the way up of a [Let] is from that
   of [Invalid] at the same readings, SimplifyApplyUpCorrectSpec.v,
   SimplifyApplyContUpCorrectSpec.v, where the way up of an
   [Apply_cont] asks [extra_let_texts] at [PRp] and [PRt] of every
   state, SimplifySwitchUpCorrectSpec.v); the way up of a [Let_static]
   fixes [Gs] also, and keeps [Iu], [Ps], [PRp] and [PRt] indexed
   (SimplifyLetStaticCorrectSpec.v). The other readings that a case
   takes are as its own statement has them. The statement
   [simplify_expr_correct_statement] is of every family of readings,
   from the 16 premises at that family; neither it nor the statements
   of the cases give one family at which the 16 are all had.
   PROVISIONAL CLAUSES, each to be replaced in this file by the clause
   of its case (and each proved case proved again where it changes):
   - [the_asks]: the [Apply_cont] asks what the landed
     [simplify_apply_cont_within] takes of its start; [Invalid] asks
     nothing;
   - [the_asks_up] of an [Apply] ([asks_up_apply],
     SimplifyApplyClausesSpec.v): a simplified [Apply] and nothing
     around it, with a use id, its return continuation staying or with
     a rewrite that keeps every parameter and adds none
     ([return_stays]), that use specialised to no continuation, its
     exception continuation staying, terms rebuilt;
   - [the_asks_up] of an [Apply_cont] ([asks_up_apply_cont]): no trap
     action, no use specialised, and what the landed
     [rebuild_apply_cont_up] takes of the run, or the landed
     [rebuild_ac_dropped_inlined] ([inlined_here]: the handler inlined
     at this use, under a rewrite that reads as a mask, the use linked
     to the entry by its rewrite identifier), or the landed
     [rebuild_apply_cont_dropping] (a continuation that stays or is
     unreachable, with a rewrite that reads as a mask), or
     [rebuild_apply_cont_extra_lets] (SimplifyApplyContExtraLetSpec.v)
     or [rebuild_apply_cont_extra_unreachable]
     (SimplifyApplyContExtraSpec.v) ([extra_here]: a continuation that
     stays or is unreachable, with a rewrite that adds extra arguments):
     A TRAP ACTION, A SHORTCUT, A REWRITE THAT READS AS NEITHER, A
     HANDLER INLINED WITH NO REWRITE OR UNDER A REWRITE THAT ADDS EXTRA
     ARGUMENTS, AN UNREACHABLE CONTINUATION WITH AN EXTRA ARGUMENT THAT
     IS A NEW [Let], AN EXTRA ARGUMENT THAT IS A NEW [Let] UNUSED (kept
     for another extra argument), ONE WITH NAMED ARGUMENTS, A PARAMETER
     OR AN EXTRA PARAMETER USED AS AN INVARIANT, AND A NEW [Let] OF A
     PRIMITIVE THAT [PRp] DOES NOT READ ARE SHUT OUT;
   - [the_asks_up] of a [Switch] ([asks_up_switch]): what the landed
     [rebuild_switch_kept] takes of the run; THE [Switch] SIMPLIFIED TO
     THE [Apply_cont] OF ITS ONE ARM IS SHUT OUT (PROVISIONAL, to come
     with the way up of an [Apply_cont]);
   - [the_asks_up] of a [Let] ([let_asks_up_arm],
     SimplifyLetClausesSpec.v), where the simplified expression has the
     shape [Simplified_let] (of another shape the arm asks nothing),
     whatever the bindings to place: the variable is not among the
     names of the accumulator, no constant is lifted from the defining
     expression, no phantom [Let] is made, terms are rebuilt, and the
     body asks [A] at every environment that the [Let] starts
     ([let_starts]); and, only where the bindings to place are one kept
     binding of one variable, its variable reads as the [Let]'s at the
     normal mode and of its kind, and the free names of its term read.
     Dropping does not free a [Let] of the arm: of that shape, all of it
     but the reading of the one kept binding is asked, whatever the
     bindings to place. [rebuild_let_one_binding_statement]
     (SimplifyLetRebuildSpec.v) is of one kept binding of one variable
     only: where the run of [rebuild_let] returns, it gives the [Let]
     rebuilt or its body alone, the latter where the term does not
     change the heap ([named_changes_heap] false) and the variable is
     not among the names of the accumulator;
   - [the_asks_up] of a [Let_static] ([let_static_asks_up_arm],
     SimplifyLetStaticCaseSpec.v), where the simplified expression has
     the shape [Simplified_let]: for every reading [bs'] of the
     constants lifted from the defining expression and every
     accumulator whose text has the flow result of the accumulator at
     which the rebuilding starts, the fold of
     [keep_lifted_constant_only_if_used] at that accumulator, where it
     returns, returns what reads as [bs'] (THE DROPPED [Let_static] IS
     SHUT OUT; of a fold that does not return nothing is asked); and,
     apart from it, terms are rebuilt, and the body asks [A] at every
     environment at which claim (2) of that file holds
     ([env_follows_group]);
   - [the_asks_up] of a recursive [Let_cont]
     ([let_cont_rec_asks_up_clause],
     SimplifyLetContRecursiveUpClausesSpec.v; the head of that file
     says what it asks of a run) and of a [Let_cont] that is not
     recursive, its two clauses: [let_cont_asks_up_clause]
     (SimplifyLetContUpClausesSpec.v: code is closed in the body, and
     [up_handler_asks] of what the first calls return; one handler with
     the mark "a single inlinable use", a count of zero of the
     continuation in the rebuilt body; the reading of the accumulator in
     which the text has entered the rebuilt handler is A CONDITION TO BE
     DISCHARGED) and [let_cont_kept_or_extra_asks_up_clause]
     (SimplifyLetContKeptOrExtraUpClausesSpec.v: the clause
     [let_cont_kept_asks_up_clause] of SimplifyLetContKeptUpClausesSpec.v
     with the data of the kept form, or the clause with extra parameters
     [let_cont_kept_extra_asks_up_clause] of
     SimplifyLetContKeptExtraUpClausesSpec.v; their heads say what they
     ask of a run);
   - [the_asks_up] of [Invalid]: nothing (True); of
     [Let_set_of_closures]: False;
   - [the_kept]: every two accumulators, True in the post (the landed
     theorems take any [kept] that their calls keep);
   - [the_answers_of]: [answers_related_extra]
     (SimplifyLetContAnswersExtraSpec.v), which is
     [extra_answers_related] (SimplifyExprExtraUseReadingsSpec.v: at a
     continuation whose rewrite reads as two masks, where it stays, for
     some metadata, some [passes] and some answers, the answers of the
     model's leaf [answers_masked_at] weaker than those given and, at
     each use that the reading [Ps] names, what may be passed there,
     with [passes] and those answers stable at each variable of the
     [Let]s of that use; where it is unreachable, every ending at the
     exits by it; the link of that use to the [Apply_cont] is
     [extra_here]) and
     [answers_related_at_use] (SimplifyLetContAnswersAtUseSpec.v):
     [answers_related_unchanged]
     (SimplifyLetContAnswersUnchangedSpec.v: the landed [uacc_relates]
     with the case of a rewrite that keeps every parameter and adds
     none, [uacc_relates_unchanged] of SimplifyExprRewriteUnchangedSpec.v)
     and, of each inlinable entry, for SOME environment [target] of the
     handler and SOME environment of a use [tenv_use] and arguments:
     the application at [tenv_use] and those arguments starts the
     handler at [target], and the term of the entry is a rebuilding of
     the handler's body under [target]; where the reading of uses [Iu]
     names a use of the entry, the application at that use starts the
     handler at the same [target]; where the rewrite reads as a mask,
     the parameters and kinds of the entry are those that it keeps,
     and, for each mask that it reads as, for SOME environment
     [target_k] of that mask (chosen before the use that [Iu] names),
     the term of the entry is a rebuilding of the handler's body under
     [target_k], and the application at the use that [Iu] names, at the
     arguments that the mask keeps, starts the handler at the
     parameters kept, at [target_k]. The link of that use to the [Apply_cont]
     rebuilt at its own way up is [inlined_here];
   NOT PROVISIONAL: [the_answers_ok] (the answers permit every ending
   where the run fails, are stable at every list of variables that the
   term binds and avoid every continuation that it binds);
   [the_uses_of], the landed [uses_read] widened by
   the use of a call ([uses_read_wide], SimplifyApplyClausesSpec.v),
   at the readings of the state; [the_acc_ok]: the text of the
   accumulator has no lifted constant and the unboxing rewrites no
   [Let] ([acc_text_ok], SimplifyLetRebuildSpec.v); [the_work]: of a
   [Let], [let_data_at] (SimplifyLetClausesSpec.v); of an [Apply],
   [apply_kept_data] (SimplifyApplyClausesSpec.v); of a [Let_static],
   [let_static_data_at] (SimplifyLetStaticCaseSpec.v); of a [Let_cont]
   that is not recursive, [let_cont_data_of], [let_cont_kept_data_of] or
   [let_cont_kept_extra_data_of] (SimplifyLetContUpClausesSpec.v,
   SimplifyLetContKeptUpClausesSpec.v,
   SimplifyLetContKeptExtraUpClausesSpec.v);
   of a recursive one, [let_cont_rec_data_of]
   (SimplifyLetContRecursiveUpClausesSpec.v: the simplified expression
   reads as one recursive group and the rest, with the data of the
   body).

   THE RECURSION. In [reads_clause], the arms of a [Let] and of a
   [Let_static] take the predicate for the terms inside ([A], of the
   body); in [asks_clause] and [asks_up_clause], so do those of a
   [Let], a [Let_static], the two [Let_cont]s and the recursive
   [Let_cont]; the others take none. What a term asks and
   how it reads speak of the terms inside it (the body of a [Let] asks
   what it asks at the state where it is simplified), and a term inside
   is read through an opening:
   not a sub-term of the term, so not a [Fixpoint]. [the_reads],
   [the_asks] and [the_asks_up] are each the GREATEST predicate that
   satisfies its clauses ([gfp]: the union of the predicates that
   their clauses keep); a clause takes the predicate for the terms
   inside as its argument. Where the clauses are monotone (proved for
   each, SimplifyExprCorrectProofs.v), the predicate is a fixed point of
   them ([gfp_unfold_statement], [gfp_fold_statement]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypingEnv FlambdaBindingTime
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvRefinementSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Apply_cont_rewrite Continuation Downwards_acc
  Flambda Flambda_primitive Simplified_expr Upwards_acc.
From OxCamlFlambda2 Require FlambdaMapSpec FlambdaNominalSpec
  FlambdaUnusedParamsSpec.
From SimplifyPortAgainstModel Require SimplifyExprInlineReadingsSpec
  SimplifyExprRewriteReadingsSpec SimplifyLetContKeptUpClausesSpec
  SimplifyLetContKeptClausesSpec.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  SimplifyApplyClausesSpec SimplifyLetClausesSpec
  SimplifyLetContClausesSpec SimplifyLetContUpClausesSpec SimplifySwitchSpec
  SimplifyLetContAnswersUnchangedSpec SimplifyLetContAnswersAtUseSpec
  SimplifyLetStaticCaseSpec SimplifyExprInlineUseReadingsSpec
  SimplifyLetContRecursiveClausesSpec SimplifyLetContRecursiveUpClausesSpec
  SimplifyTypingEnvContractsSpec SimplifySwitchUpSpec SimplifySwitchKeptSpec
  SimplifyApplyContExtraSpec SimplifyApplyContExtraLetSpec
  SimplifyExprExtraUseReadingsSpec SimplifyLetContAnswersExtraSpec
  SimplifyLetContKeptExtraClausesSpec SimplifyLetContKeptExtraUpClausesSpec
  SimplifyLetContKeptOrExtraUpClausesSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectBaseSpec.
Import ListNotations.

(* The readings of the statics of the case of [Let_static], and of
   the use of an entry to inline. *)
Local Abbreviation GRt := SimplifyLetStaticCaseSpec.static_readings.
Local Abbreviation IUt := SimplifyExprInlineUseReadingsSpec.inline_use_readings.
(* The readings of the uses of a continuation whose rewrite adds extra
   arguments (SimplifyExprExtraUseReadingsSpec.v), of a primitive and of
   a term (SimplifyApplyContExtraLetSpec.v), and the [Let]s of the
   model. *)
Local Abbreviation PUt := SimplifyExprExtraUseReadingsSpec.extra_use_readings.
Local Abbreviation PRPt :=
  (SimplifyPort.decl.Flambda_primitive.t -> FlambdaModel.named -> Prop).
Local Abbreviation PRTt :=
  (SimplifyPort.decl.Flambda.Named.t -> FlambdaModel.named -> Prop).
Local Abbreviation Lt :=
  (FlambdaModel.variable * FlambdaKindModel.flambda_kind
   * FlambdaModel.named)%type.

(* ======================================================================== *)
(* 1. The greatest predicate that satisfies its clauses                     *)
(* ======================================================================== *)

(* The union of the predicates that [F] keeps. *)
Definition gfp {T : Type} (F : (T -> Prop) -> T -> Prop) (t : T) : Prop :=
  exists P : T -> Prop, (forall u : T, P u -> F P u) /\ P t.

(* [F] gives more of a larger predicate. *)
Definition clauses_monotone {T : Type} (F : (T -> Prop) -> T -> Prop) : Prop :=
  forall P P' : T -> Prop,
    (forall u : T, P u -> P' u) -> forall u : T, F P u -> F P' u.

(* Where [F] is monotone ([clauses_monotone]: it gives more of a larger
   predicate), [gfp F] satisfies its clauses... *)
Definition gfp_unfold_statement : Prop :=
  forall (T : Type) (F : (T -> Prop) -> T -> Prop),
    clauses_monotone F -> forall t : T, gfp F t -> F (gfp F) t.

(* ... and, where [F] is monotone ([clauses_monotone]), holds where its
   clauses hold of it. *)
Definition gfp_fold_statement : Prop :=
  forall (T : Type) (F : (T -> Prop) -> T -> Prop),
    clauses_monotone F -> forall t : T, F (gfp F) t -> gfp F t.

(* ======================================================================== *)
(* 2. The terms covered                                                     *)
(* ======================================================================== *)

Definition the_covered (e_m : FlambdaModel.expr) : Prop :=
  match e_m with
  | FlambdaModel.Let_set_of_closures _ _ _ _ => False
  (* The class of the case of [Let_static]
     (SimplifyLetStaticCaseSpec.v). *)
  | FlambdaModel.Let_static bs _ =>
    SimplifyLetStaticCaseSpec.let_static_class bs
  | _ => True
  end.

(* They are of the eight constructors. *)
Definition the_covered_in_eight_statement : Prop := in_eight the_covered.

(* ======================================================================== *)
(* 3. The reading of an expression                                          *)
(* ======================================================================== *)

(* THE CLAUSES, by the constructor of the term; [A] reads the terms
   inside. *)
Definition reads_clause (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (A : reads_type)
    (s : ocaml_state) (expr : SimplifyPort.decl.Flambda.Expr.t)
    (e_m : FlambdaModel.expr) : Prop :=
  match e_m with
  | FlambdaModel.Apply_cont ac_m =>
    descr_then St s expr (fun d s1 =>
      exists ac : SimplifyPort.decl.Apply_cont_expr.t,
        d = SimplifyPort.decl.Flambda.Apply_cont ac
        /\ apply_cont_reads (Rs s1) (Xs s1) ac ac_m)
  | FlambdaModel.Switch s_m arms_m =>
    descr_then St s expr (fun d s1 =>
      exists sw : SimplifyPort.decl.Flambda.Switch.t,
        d = SimplifyPort.decl.Flambda.Switch sw
        /\ switch_reads (Rs s1) (Xs s1) (Ss s1) sw s_m arms_m)
  | FlambdaModel.Invalid =>
    descr_then St s expr (fun d _ =>
      exists message : string, d = SimplifyPort.decl.Flambda.Invalid message)
  (* The clause of the [Let] (SimplifyLetClausesSpec.v). *)
  | FlambdaModel.Let x kind d b =>
    SimplifyLetClausesSpec.let_reads_arm St Rs A s expr x kind d b
  (* The clause of the [Let_cont]s
     (SimplifyLetContClausesSpec.v). *)
  | FlambdaModel.Let_cont_non_recursive _ _ _ =>
    SimplifyLetContClausesSpec.let_cont_reads_clause St s expr
  (* The clause of the [Let_cont]s
     (SimplifyLetContRecursiveClausesSpec.v). *)
  | FlambdaModel.Let_cont_recursive _ _ =>
    SimplifyLetContRecursiveClausesSpec.let_cont_rec_reads_clause St s expr
  (* The clause of the [Apply]
     (SimplifyApplyClausesSpec.v). *)
  | FlambdaModel.Apply ap_m =>
    SimplifyApplyClausesSpec.reads_apply St Rs Xs s expr ap_m
  | FlambdaModel.Let_set_of_closures _ _ _ _ => False
  (* The clause of the [Let_static]
     (SimplifyLetStaticCaseSpec.v). *)
  | FlambdaModel.Let_static bs b =>
    SimplifyLetStaticCaseSpec.let_static_reads_arm St Gs A s expr bs b
  end.

Definition reads_step (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt)
    (P : ocaml_state * SimplifyPort.decl.Flambda.Expr.t * FlambdaModel.expr ->
         Prop)
    (a : ocaml_state * SimplifyPort.decl.Flambda.Expr.t * FlambdaModel.expr)
    : Prop :=
  let '(s, expr, e_m) := a in
  reads_clause St Rs Xs Ss Gs (fun s' expr' e_m' => P (s', expr', e_m')) s
    expr e_m.

Definition the_reads (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (s : ocaml_state)
    (expr : SimplifyPort.decl.Flambda.Expr.t) (e_m : FlambdaModel.expr)
    : Prop :=
  gfp (reads_step St Rs Xs Ss Gs) (s, expr, e_m).

(* ======================================================================== *)
(* 4. What a term asks of its run, on the way down                          *)
(* ======================================================================== *)

(* The data of a [Let], a [Let_cont], an [Apply] and a [Let_static]: of
   the [Let], [let_data_at] (SimplifyLetClausesSpec.v); of the [Apply],
   [apply_kept_data] (SimplifyApplyClausesSpec.v); of a [Let_cont] that is
   not recursive, [let_cont_data_of] (SimplifyLetContUpClausesSpec.v),
   [let_cont_kept_data_of] (SimplifyLetContKeptUpClausesSpec.v) or
   [let_cont_kept_extra_data_of]
   (SimplifyLetContKeptExtraUpClausesSpec.v); of a recursive [Let_cont],
   [let_cont_rec_data_of] (SimplifyLetContRecursiveUpClausesSpec.v); of a
   [Let_static], [let_static_data_at] (SimplifyLetStaticCaseSpec.v). *)
Definition the_work (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Gs : ocaml_state -> GRt) (good : good_type)
    (s : ocaml_state) : in_work :=
  {| let_data := SimplifyLetClausesSpec.let_data_at St s (Rs s) (Xs s) good;
     let_cont_data :=
       fun D_h D_b tenv k h body se =>
         SimplifyLetContUpClausesSpec.let_cont_data_of (Xs s) D_h D_b tenv k
           h body se
         \/ SimplifyLetContKeptUpClausesSpec.let_cont_kept_data_of (Xs s) good
              D_h D_b tenv k h body se
         \/ SimplifyLetContKeptExtraUpClausesSpec.let_cont_kept_extra_data_of
              (Xs s) D_h D_b tenv k se;
     let_cont_recursive_data :=
       SimplifyLetContRecursiveUpClausesSpec.let_cont_rec_data_of (Xs s);
     apply_data := SimplifyApplyClausesSpec.apply_kept_data St Rs Xs good s;
     let_static_data :=
       SimplifyLetStaticCaseSpec.let_static_data_at St s (Xs s) (Gs s) good
  |}.

Definition asks_args : Type :=
  ocaml_state * DA.t * FlambdaTypingEnv.Typing_env.t
  * (SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
  * SimplifyPort.decl.Flambda.Expr.t * FlambdaModel.expr.

(* THE CLAUSE OF AN [Apply_cont]: what the landed
   [simplify_apply_cont_within] takes of its start, read at the state
   after [Expr.descr], of the [Apply_cont] that it answers. Its five
   conjuncts (where one is named, these words name some of what it asks;
   the whole is its definition): the machine of the run is of 64 bits
   ([use_width_is_64]); every argument of the model's term is in the
   environment at the normal mode; the arity recorded for the
   continuation reads as the kinds and the subkinds of the parameters of
   its metadata ([arity_recorded_as]); the arguments are of the kinds of
   those parameters ([args_of_kinds]); the meets of the types of the
   arguments with the subkinds of that arity keep them
   ([fold_meets_keep]). *)
Definition asks_apply_cont (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (expr : SimplifyPort.decl.Flambda.Expr.t)
    (ac_m : FlambdaModel.apply_cont) : Prop :=
  descr_then St s expr (fun d s1 =>
    forall ac : SimplifyPort.decl.Apply_cont_expr.t,
      d = SimplifyPort.decl.Flambda.Apply_cont ac ->
      use_width_is_64 (Xs s1) dacc
      /\ Forall
           (fun arg_m =>
              FlambdaTypingEnv.Typing_env.mem_simple
                (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
              = true)
           (FlambdaModel.ac_args ac_m)
      /\ arity_recorded_as (Xs s1) dacc (fst (fst (ac_parts (Xs s1) ac)))
           (metadata_of (fst (fst (ac_parts (Xs s1) ac))))
      /\ args_of_kinds tenv (FlambdaModel.ac_args ac_m)
           (FlambdaModel.hm_params_kinds
              (metadata_of (fst (fst (ac_parts (Xs s1) ac)))))
      /\ fold_meets_keep (Rs s1) (Xs s1) dacc ac).

(* THE CLAUSE OF A [Switch]: what the landed
   [simplify_switch_down_within] (SimplifySwitchWithinSpec.v) takes of
   its start beyond what the start of every term gives and the premises
   on its relation [kept] (which [fun _ _ => True] has), read at the
   state after [Expr.descr], of the [Switch] that it answers. Its six
   conjuncts (where one is named, these words name some of what it asks;
   the whole is its definition): no extension in the environment
   ([no_extensions]); the scrutinee in the environment at the normal
   mode; the scrutinee a naked immediate; the arguments of every arm of
   the model in the environment at the normal mode; the arity recorded
   for the continuation of each arm of the [Switch] read as that of its
   metadata ([arity_recorded_as]); the arms of the run ([arms_run_ok],
   SimplifySwitchSpec.v). *)
Definition asks_switch (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (expr : SimplifyPort.decl.Flambda.Expr.t) (s_m : FlambdaModel.simple)
    (arms_m : list (Z * FlambdaModel.apply_cont)) : Prop :=
  descr_then St s expr (fun d s1 =>
    forall sw : SimplifyPort.decl.Flambda.Switch.t,
      d = SimplifyPort.decl.Flambda.Switch sw ->
      SimplifyTypingEnvContractsSpec.no_extensions tenv
      /\ FlambdaTypingEnv.Typing_env.mem_simple
           (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
         = true
      /\ FlambdaTypingEnvKindedSpec.simple_of_kind tenv s_m
           (FlambdaKindModel.Naked_number
              FlambdaKindModel.Kind_naked_immediate)
      /\ (forall (d : Z) (ac_m : FlambdaModel.apply_cont),
            In (d, ac_m) arms_m ->
            Forall
              (fun arg_m =>
                 FlambdaTypingEnv.Typing_env.mem_simple
                   (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                 = true)
              (FlambdaModel.ac_args ac_m))
      /\ (forall arm,
            In arm (ti_bindings (Ss s1) _ (snd (switch_parts (Ss s1) sw))) ->
            arity_recorded_as (Xs s1) dacc
              (SimplifySwitchSpec.arm_continuation (Xs s1) (Ss s1) (snd arm))
              (metadata_of
                 (SimplifySwitchSpec.arm_continuation (Xs s1) (Ss s1)
                    (snd arm))))
      /\ SimplifySwitchSpec.arms_run_ok (Rs s1) (Xs s1) (Ss s1) dacc sw
           metadata_of).

(* THE CLAUSES; [A] is what the terms inside ask. *)
Definition asks_clause (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type)
    (A : asks_type) (s : ocaml_state)
    (dacc : DA.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (expr : SimplifyPort.decl.Flambda.Expr.t) (e_m : FlambdaModel.expr)
    : Prop :=
  match e_m with
  | FlambdaModel.Apply_cont ac_m =>
    asks_apply_cont St Rs Xs s dacc tenv metadata_of expr ac_m
  | FlambdaModel.Invalid => True
  | FlambdaModel.Switch s_m arms_m =>
    asks_switch St Rs Xs Ss s dacc tenv metadata_of expr s_m arms_m
  (* The clause of the [Let] (SimplifyLetClausesSpec.v). *)
  | FlambdaModel.Let x kind d b =>
    SimplifyLetClausesSpec.let_asks_arm St Rs Xs good A s dacc tenv
      metadata_of expr x kind d b
  (* The clause of the [Let_cont]s
     (SimplifyLetContClausesSpec.v). *)
  | FlambdaModel.Let_cont_non_recursive k h b =>
    SimplifyLetContClausesSpec.let_cont_asks_clause St Rs Xs Ss
      (the_work St Rs Xs Gs good) good the_covered (the_uses_of Rs Xs)
      the_kept (the_reads St Rs Xs Ss Gs) A s dacc tenv metadata_of expr k h b
    (* The clause of the kept form
       (SimplifyLetContKeptClausesSpec.v). *)
    \/ SimplifyLetContKeptClausesSpec.let_cont_kept_asks_clause St Rs Xs Ss
         (the_work St Rs Xs Gs good) good the_covered (the_uses_of Rs Xs)
         the_kept (the_reads St Rs Xs Ss Gs) A s dacc tenv metadata_of expr k
         h b
    (* The clause of the kept form with extra parameters
       (SimplifyLetContKeptExtraClausesSpec.v). *)
    \/ SimplifyLetContKeptExtraClausesSpec.let_cont_kept_extra_asks_clause St
         Rs Xs Ss (the_work St Rs Xs Gs good) good the_covered
         (the_uses_of Rs Xs) the_kept (the_reads St Rs Xs Ss Gs) A s dacc tenv
         metadata_of expr k h b
  (* The clause of the [Let_cont]s
     (SimplifyLetContRecursiveClausesSpec.v). *)
  | FlambdaModel.Let_cont_recursive hs b =>
    SimplifyLetContRecursiveClausesSpec.let_cont_rec_asks_clause St Rs Xs Ss
      (the_work St Rs Xs Gs good) good the_covered (the_uses_of Rs Xs)
      the_kept (the_reads St Rs Xs Ss Gs) A s dacc tenv metadata_of expr hs b
  (* The clause of the [Apply]
     (SimplifyApplyClausesSpec.v). *)
  | FlambdaModel.Apply ap_m =>
    SimplifyApplyClausesSpec.asks_apply St Xs s dacc tenv metadata_of expr
      ap_m
  | FlambdaModel.Let_set_of_closures _ _ _ _ => False
  (* The clause of the [Let_static]
     (SimplifyLetStaticCaseSpec.v). *)
  | FlambdaModel.Let_static bs b =>
    SimplifyLetStaticCaseSpec.let_static_asks_arm St Rs Xs Gs good A s dacc
      tenv metadata_of expr bs b
  end.

Definition asks_step (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type)
    (P : asks_args -> Prop)
    (a : asks_args) : Prop :=
  let '(s, dacc, tenv, metadata_of, expr, e_m) := a in
  asks_clause St Rs Xs Ss Gs good
    (fun s' dacc' tenv' metadata_of' expr' e_m' =>
       P (s', dacc', tenv', metadata_of', expr', e_m'))
    s dacc tenv metadata_of expr e_m.

Definition the_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type)
    (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (expr : SimplifyPort.decl.Flambda.Expr.t) (e_m : FlambdaModel.expr)
    : Prop :=
  gfp (asks_step St Rs Xs Ss Gs good)
    (s, dacc, tenv, metadata_of, expr, e_m).

(* ======================================================================== *)
(* 5. What a term asks of its run, on the way up                            *)
(* ======================================================================== *)

Definition asks_up_args : Type :=
  ocaml_state * SimplifyPort.decl.Upwards_acc.t
  * FlambdaTypingEnv.Typing_env.t * SimplifyPort.decl.Simplified_expr.t
  * FlambdaModel.expr.

(* THE RELATION OF AN UPWARDS ACCUMULATOR AND THE ANSWERS:
   [answers_related_extra] (SimplifyLetContAnswersExtraSpec.v), which is
   [answers_related_at_use] and [extra_answers_related], at the readings
   of the state.
   [extra_answers_related] (SimplifyExprExtraUseReadingsSpec.v): at each
   continuation whose rewrite reads as two masks, of the original and of
   the extra parameters ([rewrite_reads_extra]): WHERE IT STAYS
   ([stays_kept]), for some metadata, some [passes] and some answers,
   the answers of the model's leaf ([answers_masked_at]) weaker than
   those given and, at each use that [Ps] names, what may be passed
   there ([passes_at_use]), with [passes] and those answers stable at
   each variable of the [Let]s of that use; WHERE IT IS UNREACHABLE
   ([unreachable_kept]), answers that permit every ending at the exits
   by it.
   [answers_related_at_use] (SimplifyLetContAnswersAtUseSpec.v): for
   some map [handler_of] of the continuations to handlers of the model,
   [uacc_relates_unchanged] at it (SimplifyExprRewriteUnchangedSpec.v:
   the landed relation [uacc_relates] and, at a continuation whose
   rewrite keeps every parameter and adds none, the relation of the case
   of [Switch]; these words name some of what it asks, the
   whole is its definition); and, of each inlinable entry
   ([inlined_to]: its parameters, their kinds and its rebuilt handler),
   for SOME environment [target] of the handler and SOME environment of
   a use and arguments: the application at them starts the handler at
   [target]; the answers are stable at the handler's parameters; the
   term of the entry is a rebuilding of the handler's body under
   [target]; where no rewrite is recorded for the continuation, the
   parameters and the kinds of the entry are the handler's; where the
   rewrite reads as a mask, they are those that the mask keeps; where
   the reading of uses [Iu] names a use of the entry, the application
   at that use starts the handler at [target]; and, for each mask that
   the rewrite reads as, for SOME metadata that the mask keeps and SOME
   environment [target_k]: the handler's parameters are distinct, the
   answers are stable at the parameters kept, the term of the entry is
   a rebuilding of the handler's body under [target_k], and the
   application at the use that [Iu] names, at the arguments that the
   mask keeps, starts the handler at the parameters kept, with that
   metadata, under [target_k]. The link of a use that [Iu] names to the
   [Apply_cont] is [inlined_here]; that of a use that [Ps] names,
   [extra_here]. *)
Definition the_answers_of (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt) (good : good_type)
    (s : ocaml_state) (uacc : SimplifyPort.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  SimplifyLetContAnswersExtraSpec.answers_related_extra Rs Xs Us Ws Is Iu Ps
    good s uacc tenv after.

(* THE CLAUSE OF A [Switch] ON THE WAY UP: the simplified expression is
   a [Switch] and nothing around it, with data [data] (PROVISIONAL: THIS
   SHUTS OUT THE [Switch] SIMPLIFIED TO THE [Apply_cont] OF ITS ONE ARM,
   to come with the way up of an [Apply_cont]); and what the landed
   [rebuild_switch_kept] (SimplifySwitchKeptSpec.v) takes of the run
   beyond the readings, the data and the accumulator, all of it:
   - no arm of the model has a trap action;
   - [arm_up_kept_ok] (SimplifySwitchKeptSpec.v) of each arm of the
     data, which asks four things of an arm whose [Apply_cont] goes to
     [k]: no use of it is specialised ([specialised_to] of [k] and of
     the arm's rewrite identifier is [None]); [k] stays (it is not
     inlinable, or a return or exception continuation) or is
     unreachable ([Invalid]), with no shortcut, and with no rewrite or
     with one that reads as a mask ([stays_kept], [unreachable_kept]);
     every mask that the rewrite of
     [k] reads as ([rewrite_mask]) has the length of the arguments of
     the arm's [Apply_cont] (of the masks that there are; not that there
     is one); and, for every handler, where [k] is in the environment as
     [Non_inlinable_zero_arity] of [Known handler] ([cont_in_env]),
     [Rebuilt_expr.to_apply_cont] of that handler answers [None]
     wherever it returns (not that it returns);
   - [merge_fails_kept] (the same file) of the data: of the arms of the
     data that stay ([stays_kept_filtered]), in their order, where there
     is one at least and all go to one continuation, of the arguments
     that their rewrites keep as the merge makes them
     ([merge_args_kept]), and of every machine width and every set of
     required names that the two getters may answer ([answer_of]):
     either some argument is one that [recognize_mergeable_argument]
     answers [None] for wherever it returns, or there are fewer than
     three such arms, there is an argument, and of each argument it
     answers, wherever it returns, [None], an affine argument or a
     lookup table;
   - [rebuilds_terms] (SimplifySwitchUpSpec.v) of the accumulator:
     wherever the text of [UA.are_rebuilding_terms] returns for it, and
     then wherever [do_rebuild_terms] returns on what it answered, the
     answer is [true] (an obligation on every answer, not that the
     calls return). *)
Definition asks_up_switch (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings) (s : ocaml_state)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (se : SimplifyPort.decl.Simplified_expr.t)
    (arms_m : list (Z * FlambdaModel.apply_cont)) : Prop :=
  exists (data : SimplifyPort.decl.Simplified_expr.simplified_switch_)
    (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool),
    se_parts (Xs s) se
    = (SimplifyPort.decl.Simplified_expr.Simplified_terminator,
       SimplifyPort.decl.Simplified_expr.Simplified_switch data, removed,
       is_cold)
    /\ (forall (d : Z) (ac_m : FlambdaModel.apply_cont),
          In (d, ac_m) arms_m -> FlambdaModel.ac_trap_action ac_m = None)
    /\ (forall arm,
          In arm
            (ti_bindings (Ss s) _
               (SimplifyPort.decl.Simplified_expr.arms data)) ->
          SimplifySwitchKeptSpec.arm_up_kept_ok (Xs s) (Us s) (Ws s) uacc
            (snd arm))
    /\ SimplifySwitchKeptSpec.merge_fails_kept (Xs s) (Ws s) (Ss s) uacc data
    /\ SimplifySwitchUpSpec.rebuilds_terms (Xs s) uacc.

(* THE HANDLER OF [k] IS INLINED AT THIS USE, with a rewrite that reads
   as a mask: what the landed [rebuild_ac_dropped_inlined]
   (SimplifyApplyContDropInlineSpec.v) takes of the run beyond the
   readings, the data, the accumulator and what the relation gives:
   no shortcut; the use of the entry that the reading of uses names is
   this [Apply_cont] (its rewrite identifier, the environment [tenv]
   and the arguments of the model's term); the accumulator rebuilds
   terms ([uacc_rebuilds]); and, for some mask, parameters, kinds and
   handler: the rewrite reads as the mask ([rewrite_mask]); the upwards
   environment has for [k] a handler to inline at its one use, whose
   parameters read as those, of those kinds, rebuilt as that handler,
   its free names read ([inlined_to]); the mask has an entry for each
   argument of the model's term; the parameters are distinct; and,
   wherever the arguments that the mask keeps read as simples of the
   model, no parameter that has its [Let] (its argument is not its own
   variable: [own_mask]) is free in an argument that has its [Let]. *)
Definition inlined_here (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (Iu : ocaml_state -> IUt)
    (s : ocaml_state) (uacc : SimplifyPort.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (k : SimplifyPort.decl.Continuation.t)
    (args : list SimplifyPort.decl.Simple.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (ac_m : FlambdaModel.apply_cont) : Prop :=
  shortcut_of (Xs s) uacc k = None
  /\ SimplifyExprInlineUseReadingsSpec.inlined_use (Iu s) uacc k
     = Some (id, tenv, FlambdaModel.ac_args ac_m)
  /\ SimplifyExprInlineReadingsSpec.uacc_rebuilds (Xs s) (Is s) uacc
  /\ exists (mask : list bool) (params : list FlambdaModel.variable)
       (kinds : list FlambdaKindModel.flambda_kind)
       (handler' : FlambdaModel.expr),
       SimplifyExprRewriteReadingsSpec.rewrite_mask (Xs s) (Ws s) uacc k mask
       /\ SimplifyExprInlineReadingsSpec.inlined_to (Xs s) (Us s) (Is s) uacc
            k params kinds handler'
       /\ length (FlambdaModel.ac_args ac_m) = length mask
       /\ FlambdaMapSpec.distinct params = true
       /\ (forall args_m : list FlambdaModel.simple,
             Forall2 (simple_reads (Rs s))
               (FlambdaUnusedParamsSpec.keep mask args) args_m ->
             forall x : FlambdaModel.variable,
               In x
                 (FlambdaUnusedParamsSpec.keep
                    (SimplifyExprInlineReadingsSpec.own_mask params args_m)
                    params) ->
               ~ FlambdaNominalSpec.var_free_in_simples x
                   (FlambdaUnusedParamsSpec.keep
                      (SimplifyExprInlineReadingsSpec.own_mask params args_m)
                      args_m)).

(* THE [Apply_cont] WHOSE CONTINUATION HAS A REWRITE THAT ADDS EXTRA
   ARGUMENTS: no shortcut; and, for some rewrite, masks [mask] and
   [extra_mask] and extra arguments [extra_m] of the model: the rewrite
   of the continuation is that one and reads as [mask], one for each
   original parameter, and [extra_mask], one for each extra one, each
   usage used or unused, none an invariant ([rewrite_reads_extra]); the
   arguments of the model's term are as many as [mask], and [extra_m]
   as [extra_mask]; and EITHER, for some [Let]s and environment
   [tenv_in], the continuation stays ([stays_kept]: it is not
   inlinable, or a return or exception continuation), the extra
   arguments of this use read ([use_extra_lets]: for the use the
   rewrite records extra arguments, not Invalid, one for each of
   [extra_m]: each a simple in scope that reads as it, with no [Let],
   or a new variable bound to a primitive that [PRp] reads, the
   variable passed and its [Let] given; the [Let]s are those, in their
   order; each that has a [Let] is kept by [extra_mask]; none with
   named arguments), the accumulator rebuilds terms, the reading of the
   uses at this continuation and identifier ([extra_use]) is this use
   (the environment [tenv_in] inside the [Let]s, the arguments, the
   extra arguments and the [Let]s), the [Let]s start [tenv_in] from
   [tenv] ([lets_start], the last outermost: each gives a value of its
   kind and starts the next environment), the canonical elements of
   [tenv] have their values also under [tenv_in] (A CONDITION ON THE
   RUN THAT NOTHING SHOWS), and no variable of a [Let] is free in the
   application (what [rebuild_apply_cont_extra_lets] of
   SimplifyApplyContExtraLetSpec.v takes of the run beyond the
   readings, the accumulator and the relation); OR the continuation is
   unreachable ([unreachable_kept]: it is [Invalid] in the environment)
   and every extra argument of this use is in scope ([use_extras]: for
   the use the rewrite records extra arguments, not Invalid, one for
   each of [extra_m], each in scope and reading as it; what
   [rebuild_apply_cont_extra_unreachable] of SimplifyApplyContExtraSpec.v
   takes). What may be passed for the extra parameters, the answers of
   the model's leaf and the answers where the continuation is
   unreachable are the relation's ([extra_answers_related]). *)
Definition extra_here (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (good : good_type) (s : ocaml_state)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (k : SimplifyPort.decl.Continuation.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (ac_m : FlambdaModel.apply_cont) : Prop :=
  shortcut_of (Xs s) uacc k = None
  /\ exists (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
       (mask extra_mask : list bool) (extra_m : list FlambdaModel.simple),
       rewrite_of (Xs s) uacc k = Some rw
       /\ SimplifyApplyContExtraSpec.rewrite_reads_extra (Ws s) rw mask
            extra_mask
       /\ length (FlambdaModel.ac_args ac_m) = length mask
       /\ length extra_m = length extra_mask
       /\ ((exists (lets : list Lt) (tenv_in : FlambdaTypingEnv.Typing_env.t),
              SimplifyApplyContExtraSpec.stays_kept (Xs s) uacc k
              /\ SimplifyApplyContExtraLetSpec.use_extra_lets (Rs s) (Is s)
                   (PRp s) (Ws s) rw id extra_mask extra_m lets
              /\ SimplifyExprInlineReadingsSpec.uacc_rebuilds (Xs s) (Is s)
                   uacc
              /\ SimplifyExprExtraUseReadingsSpec.extra_use (Ps s) uacc k id
                 = Some (tenv_in, FlambdaModel.ac_args ac_m, extra_m, lets)
              /\ SimplifyApplyContExtraLetSpec.lets_start good tenv (rev lets)
                   tenv_in
              /\ (forall s1 s2 : FlambdaModel.simple,
                    FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv s1
                      s2 ->
                    FlambdaModelExitsSpec.simple_as good tenv_in s1 s2)
              /\ (forall (x : FlambdaModel.variable)
                    (kind : FlambdaKindModel.flambda_kind)
                    (d : FlambdaModel.named),
                    In (x, kind, d) lets ->
                    ~ FlambdaNominalSpec.var_free_in_expr x
                        (FlambdaModel.Apply_cont ac_m)))
           \/ (SimplifyApplyContExtraSpec.unreachable_kept (Xs s) uacc k
               /\ SimplifyApplyContExtraSpec.use_extras (Rs s) (Ws s) rw id
                    extra_m)).

(* THE CLAUSE OF AN [Apply_cont] ON THE WAY UP: what the landed
   [rebuild_apply_cont_up] (SimplifyApplyContUpSpec.v), the landed
   [rebuild_apply_cont_dropping] (SimplifyApplyContDropSpec.v), the
   landed [rebuild_ac_dropped_inlined], [rebuild_apply_cont_extra_lets]
   (SimplifyApplyContExtraLetSpec.v) or
   [rebuild_apply_cont_extra_unreachable] (SimplifyApplyContExtraSpec.v)
   takes of the run beyond the readings, the data and the accumulator:
   no trap action; and of every [Apply_cont] that the simplified
   expression is, with nothing around it, at its arguments and rewrite
   identifier ([is_simplified_apply_cont]): no use of it is specialised
   ([specialised_to] of its continuation and that identifier is
   [None]), and its continuation stays (it is not inlinable, or a
   return or exception continuation) or is unreachable ([Invalid]),
   with no shortcut and no rewrite ([stays], [unreachable]), or does so
   with no shortcut and a rewrite that reads as a mask
   ([stays_dropping], [unreachable_dropping]), or has its handler
   inlined at this use ([inlined_here]), or has a rewrite that adds
   extra arguments ([extra_here]) (THIS SHUTS
   OUT A TRAP ACTION, A SHORTCUT, A REWRITE THAT READS AS NEITHER, A
   HANDLER INLINED WITH NO REWRITE OR UNDER A REWRITE THAT ADDS EXTRA
   ARGUMENTS, AN UNREACHABLE CONTINUATION WITH AN EXTRA ARGUMENT THAT
   IS A [New_let_binding], AND AN EXTRA ARGUMENT OF ANOTHER KIND: what
   [use_extra_lets] does not read). *)
Definition asks_up_apply_cont (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (Iu : ocaml_state -> IUt)
    (Ps : ocaml_state -> PUt) (PRp : ocaml_state -> PRPt)
    (good : good_type) (s : ocaml_state)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (se : SimplifyPort.decl.Simplified_expr.t)
    (ac_m : FlambdaModel.apply_cont) : Prop :=
  FlambdaModel.ac_trap_action ac_m = None
  /\ forall (ac : SimplifyPort.decl.Apply_cont_expr.t)
       (args : list SimplifyPort.decl.Simple.t)
       (id : SimplifyPort.decl.Apply_cont_rewrite_id.t),
       is_simplified_apply_cont (Xs s) se ac args id ->
       specialised_to (Xs s) (Us s) uacc (fst (fst (ac_parts (Xs s) ac))) id
       = None
       /\ (stays (Xs s) uacc (fst (fst (ac_parts (Xs s) ac)))
           \/ unreachable (Xs s) uacc (fst (fst (ac_parts (Xs s) ac)))
           \/ (exists mask : list bool,
                 SimplifyExprRewriteReadingsSpec.stays_dropping (Xs s) (Ws s)
                   uacc (fst (fst (ac_parts (Xs s) ac))) mask
                 \/ SimplifyExprRewriteReadingsSpec.unreachable_dropping (Xs s)
                      (Ws s) uacc (fst (fst (ac_parts (Xs s) ac))) mask)
           \/ inlined_here Rs Xs Us Ws Is Iu s uacc tenv
                 (fst (fst (ac_parts (Xs s) ac))) args id ac_m
           \/ extra_here Rs Xs Ws Is Ps PRp good s uacc tenv
                 (fst (fst (ac_parts (Xs s) ac))) id ac_m).

(* THE CLAUSES; [A] is what the terms inside ask. PROVISIONAL, each but
   those of the [Let], the [Let_static], the two [Let_cont]s, the
   [Apply], the [Apply_cont] and the [Switch]: the clause of the case
   ([Invalid]: True). *)
Definition asks_up_clause (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type)
    (A : asks_up_type) (s : ocaml_state)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (se : SimplifyPort.decl.Simplified_expr.t) (e_m : FlambdaModel.expr)
    : Prop :=
  match e_m with
  (* The clause of the [Let_cont]s
     (SimplifyLetContUpClausesSpec.v). *)
  | FlambdaModel.Let_cont_non_recursive k h b =>
    SimplifyLetContUpClausesSpec.let_cont_asks_up_clause St Rs Xs Ss
      (the_work St Rs Xs Gs good) Us good the_covered
      (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok (the_acc_ok Xs)
      A s uacc tenv se k h b
    (* The clause of the kept form, with or without extra parameters
       (SimplifyLetContKeptOrExtraUpClausesSpec.v). *)
    /\ SimplifyLetContKeptOrExtraUpClausesSpec
         .let_cont_kept_or_extra_asks_up_clause St Rs Xs
         Ss (the_work St Rs Xs Gs good) Us good the_covered
         (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
         (the_acc_ok Xs)
         A s uacc tenv se k h b
  (* The clause of the [Let_cont]s
     (SimplifyLetContRecursiveUpClausesSpec.v). *)
  | FlambdaModel.Let_cont_recursive hs b =>
    SimplifyLetContRecursiveUpClausesSpec.let_cont_rec_asks_up_clause St Rs
      Xs Ss (the_work St Rs Xs Gs good) Us good the_covered
      (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok (the_acc_ok Xs)
      A
      s uacc tenv se hs b
  | FlambdaModel.Switch _ arms_m => asks_up_switch Xs Ss Us Ws s uacc se arms_m
  | FlambdaModel.Apply_cont ac_m =>
    asks_up_apply_cont Rs Xs Us Ws Is Iu Ps PRp good s uacc tenv se ac_m
  (* The clause of the [Apply] (SimplifyApplyClausesSpec.v). *)
  | FlambdaModel.Apply ap_m =>
    SimplifyApplyClausesSpec.asks_up_apply Xs Us Ws s uacc se ap_m
  (* The clause of the [Let] (SimplifyLetClausesSpec.v). *)
  | FlambdaModel.Let x kind d b =>
    SimplifyLetClausesSpec.let_asks_up_arm (Rs s) (Xs s) (Us s) (Is s) good A
      s uacc tenv se x kind d b
  (* The clause of the [Let_static]
     (SimplifyLetStaticCaseSpec.v). *)
  | FlambdaModel.Let_static bs b =>
    SimplifyLetStaticCaseSpec.let_static_asks_up_arm (Xs s) (Gs s) (Is s) good
      A s uacc tenv se bs b
  | FlambdaModel.Let_set_of_closures _ _ _ _ => False
  | _ => True
  end.

Definition asks_up_step (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type)
    (P : asks_up_args -> Prop) (a : asks_up_args) : Prop :=
  let '(s, uacc, tenv, se, e_m) := a in
  asks_up_clause St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
    (fun s' uacc' tenv' se' e_m' => P (s', uacc', tenv', se', e_m'))
    s uacc tenv se e_m.

Definition the_asks_up (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type)
    (s : ocaml_state)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (se : SimplifyPort.decl.Simplified_expr.t) (e_m : FlambdaModel.expr)
    : Prop :=
  gfp (asks_up_step St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good)
    (s, uacc, tenv, se, e_m).

(* ======================================================================== *)
(* 6. The rest of the choice                                                *)
(* ======================================================================== *)



(* ======================================================================== *)
(* 7. The induction at the one choice                                       *)
(* ======================================================================== *)

(* NO CLOSED CHECK OF THE PRE-CONDITION. This is said of every statement
   of this folder that concludes [correct_down_case] or
   [correct_up_case] below. No Rocq check in this folder shows that the
   whole pre-condition of such a statement holds of some state at which
   it is used, and none can be made here: the pre-condition asks that
   values of declared types be held ([DA.t], [UA.t], [Flambda.Expr.t],
   [Simplified_expr.t]: Parameters of decl/ with no closed value), and
   it speaks of runs of declared functions ([Expr.descr], [DA.denv],
   ...) that Rocq does not compute. Of its clauses, two have a closed
   check in the tree: [typing_env_fits], at environments of the model
   (FlambdaModelFitsWitnessProofs.v), and [the_answers_ok], at
   [answers_same] (FlambdaModelExitsProofs.v). *)

(* The premise of the way down at one constructor, at the choice. *)
Definition correct_down_case (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type)
    (is_c : FlambdaModel.expr -> Prop) : Prop :=
  down_case (record_states starts) Rs Xs Ss
    (the_work (record_states starts) Rs Xs Gs good) Us Ws Is good
    the_covered (the_uses_of Rs Xs) the_kept
    (the_reads (record_states starts) Rs Xs Ss Gs)
    (the_asks (record_states starts) Rs Xs Ss Gs good)
    (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
    (the_asks_up (record_states starts) Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good)
    (the_acc_ok Xs) is_c.

(* The premise of the way up at one constructor, at the choice. *)
Definition correct_up_case (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type)
    (is_c : FlambdaModel.expr -> Prop) : Prop :=
  up_case (record_states starts) Rs Xs Ss
    (the_work (record_states starts) Rs Xs Gs good) Us Ws Is good
    the_covered (the_uses_of Rs Xs) the_kept
    (the_reads (record_states starts) Rs Xs Ss Gs)
    (the_asks (record_states starts) Rs Xs Ss Gs good)
    (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
    (the_asks_up (record_states starts) Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good)
    (the_acc_ok Xs) is_c.

(* The two ways at one fuel, at the choice. *)
Definition correct_both_at (starts : run_start -> Prop)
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
    (the_work (record_states starts) Rs Xs Gs good) Us Ws Is good
    the_covered (the_uses_of Rs Xs) the_kept
    (the_reads (record_states starts) Rs Xs Ss Gs)
    (the_asks (record_states starts) Rs Xs Ss Gs good)
    (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
    (the_asks_up (record_states starts) Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good)
    (the_acc_ok Xs) f.

(* THE INDUCTION AT THE ONE CHOICE: from the 16 premises at it, the two
   ways at every fuel. The premises: [correct_down_case] (the premise of
   the way down at one constructor, at the choice) and [correct_up_case]
   (that of the way up), each at the eight constructors [is_let],
   [is_let_cont], [is_let_cont_recursive], [is_apply], [is_apply_cont],
   [is_switch], [is_invalid] and [is_let_static]. *)
Definition simplify_expr_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type),
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont_recursive ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_apply ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_apply_cont ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_switch ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_invalid ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_static ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont_recursive ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_apply ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_apply_cont ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_switch ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_invalid ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_static ->
    forall f : fuel,
      correct_both_at starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good f.

(* ======================================================================== *)
(* 8. The clauses are monotone                                              *)
(* ======================================================================== *)

Definition reads_step_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt),
    clauses_monotone (reads_step St Rs Xs Ss Gs).

Definition asks_step_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type),
    clauses_monotone (asks_step St Rs Xs Ss Gs good).

Definition asks_up_step_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type),
    clauses_monotone (asks_up_step St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good).
