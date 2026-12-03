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

(* CR mshinwell: the clause [let_cont_asks_clause], with [body_asks] and
   the definitions after it, is a nest over the way of the text of
   [simplify_let_cont] (Simplify_let_cont_expr.v): the call
   [Expr.descr], then the three traces of the files
   SimplifyLetContTo*TraceSpec.v, taken by name, in the order of the
   compiler's text. It writes out no call of that way itself. It is a
   predicate of these proofs, and not a transcription of that text as a
   function (PROVENANCE.md has the row). This file has the MIT header of
   an original file: are more credits owed? *)

(* THE CLAUSES OF A [Let_cont] THAT IS NOT RECURSIVE IN THE ONE CHOICE OF
   THE INDUCTION OVER A TERM (SimplifyExprInductionSpec.v): how such a
   term reads ([let_cont_reads_clause]) and what it asks of its run on
   the way down ([let_cont_asks_clause]). Definitions, and one
   statement: the clause of [asks] gives more of a larger predicate
   for the terms inside ([let_cont_asks_monotone_statement], proved in
   SimplifyLetContClausesProofs.v). The case of the induction at these
   clauses is stated in SimplifyLetContDownSpec.v.

   THE CLAUSE OF [reads]: [Expr.descr] answers a [Let_cont] that is
   not recursive. The parts are read where they are simplified, in
   the clause of [asks].

   THE CLAUSE OF [asks] IS A NEST OVER THE CALLS OF THE PATH OF THE
   TEXT, asked from the state of the outer call. The path: the text of
   [simplify_let_cont] opens the binders and calls the simplifier on
   THE BODY (the first part of the walk,
   SimplifyLetContToBodyTraceSpec.v); the callback of the body reads
   the uses of the continuation, calls
   [Join_points.compute_handler_env] and calls the simplifier on THE
   HANDLER (the second part, SimplifyLetContToHandlerTraceSpec.v);
   the callback of the handler ends at the [down_to_up] given (the
   third part, SimplifyLetContToEndTraceSpec.v). ONE BRANCH OF THE
   TEXT: the continuation has one use, and the handler is simplified
   under the environment of that use. The nest is no record of one
   run: it says, of EVERY trace (the computations returned as the
   trace says), what holds where the trace ends; it does not say
   that there is a trace.
   - AT THE CALL ON THE BODY ([body_asks]), of every first trace from
     the state after [Expr.descr] on the [Let_cont] that it
     answered: the opening reads as a variant of the term
     ([lc_opening]), whose continuation is the reading of the one
     made; the parameters have no repeat and the kinds of the
     metadata; the body and the handler are covered; code is closed
     in every variant of the body; the free variables of every
     variant of the handler may occur in terms under the environment;
     the environment is well formed and is still what the accumulator
     reads as; NO USE IS RECORDED; and the pre-condition of the body
     ([reads] and the predicate for the terms inside, under a
     metadata that has the handler's at the continuation made).
   - AT WHATEVER THE BODY'S [down_post] HANDS ITS CALLBACK
     ([after_body_asks]): the four conditions of the second part of
     the walk, each of which selects a branch of the run.
   - AT THE CALL ON THE HANDLER ([handler_asks]), of every second
     trace: whatever is recorded for the continuation made is ONE
     use; its environment knows no parameter; THE ACCUMULATOR OF THE
     HANDLER READS AS AN ENVIRONMENT MADE OF THAT USE (the landed
     [use_made], SimplifyJoinUseEnvSpec.v); no use is recorded; and
     the pre-condition of the handler under that environment.
   - AT WHATEVER THE HANDLER'S [down_post] HANDS ITS CALLBACK
     ([after_handler_asks]): the two conditions of the third part of
     the walk.
   - AT THE CALL OF THE [down_to_up] ([end_asks]), of every third
     trace: the state has [ok], is one that the state where the
     handler's [down_post] handed stays to, and holds what is handed;
     the uses of a continuation held at the outer call are
     those after the body and then those after the handler; [kept]
     holds from the outer call; and the simplified expression has the
     data of the [Let_cont] of the opening around the variants of
     which the two simplified expressions have the data.

   WHAT THE CLAUSE TAKES AND DOES NOT SHOW. Each is asked of the calls
   of the run from the outer state; none is shown of a run of the
   compiler here:
   - the seven conditions that select the branch: the replay answers
     [Still_recording] ([let_cont_asks_clause]); not lifting out of
     a continuation, the uses are recorded, the sort is
     [Normal_or_exn], the join's answer says "a single inlinable
     use" ([after_body_asks]); no lifted continuation, no
     specialization ([after_handler_asks]). A run of another branch
     is left out;
   - NO USE IS RECORDED AT THE OUTER CALL for a continuation held
     there ([let_cont_asks_clause]): a condition on the caller;
   - the two claims on declared constructors of the second part
     ([create_answers_record],
     [create_non_recursive_answers_constructor]);
   - THE ENVIRONMENT OF THE HANDLER, A CONDITION TO BE DISCHARGED.
     That the accumulator of the handler's call reads as an
     environment made of the one use is what the theorem of
     [compute_handler_env] at one inlinable use concludes of the
     environment that it answers
     (SimplifyJoinHandlerOneUseMadeSpec.v, over the contracts). That
     theorem at the states of record is [handler_one_use_made]
     (SimplifyJoinHandlerOneUseMadeStatesSpec.v). NOTHING HERE APPLIES
     IT: the conclusion is taken as a condition of the call, to be
     derived from that theorem; the clause is then to ask it no longer;
   - every reading of the model in the nest: of the opening, of the
     uses, of the accumulators, and THE DATA OF THE [Let_cont] at the
     end, which is of every [in_work] (the data of a [Let_cont] is
     not fixed here).

   This file follows no file of the compiler: it names functions of
   the Rocq text of Simplify and writes out none of them.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Num_occurrences Or_unknown Simplified_expr Simplify_common.
From SimplifyPortAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyJoinUseEnvSpec SimplifyExprInductionSpec.
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToEndTraceSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation FlE := SimplifyPort.decl.Flambda.Expr.t.
Local Abbreviation NRHt :=
  SimplifyPort.decl.Flambda.Non_recursive_let_cont_handler.t.
Local Abbreviation OCCt :=
  (SimplifyPort.decl.Or_unknown.t SimplifyPort.decl.Num_occurrences.t).
Local Abbreviation dtu_type :=
  (SimplifyPort.decl.Simplify_common.down_to_up SEt).
Local Abbreviation uses_of_type :=
  (ocaml_state -> DAt -> Kc -> uses_type -> Prop).
Local Abbreviation kept_type :=
  (ocaml_state -> DAt -> ocaml_state -> DAt -> Prop).
Local Abbreviation reads_type :=
  (ocaml_state -> FlE -> FlambdaModel.expr -> Prop).
Local Abbreviation asks_type :=
  (ocaml_state -> DAt -> Typing_env.t -> (Kc -> handler_metadata) -> FlE ->
   FlambdaModel.expr -> Prop).

(* ======================================================================== *)
(* 1. The clause of [reads]                                                 *)
(* ======================================================================== *)

(* THE CLAUSE OF [reads] AT A [Let_cont] THAT IS NOT RECURSIVE: from
   the states with [ok] after [s] that hold the expression, what
   [Expr.descr] answers is a [Let_cont] that is not recursive. The
   parts are read where they are simplified: in the clause of
   [asks]. *)
Definition let_cont_reads_clause (St : states) (s : ocaml_state)
    (expr : FlE) : Prop :=
  later_ok St s expr (SimplifyPort.decl.Flambda.Expr.descr expr)
    (fun _ d _ =>
       exists (handler : NRHt) (occurrences : OCCt)
         (traps can_be_lifted : bool),
         d
         = SimplifyPort.decl.Flambda.Let_cont
             (lc_term handler occurrences traps can_be_lifted)).

(* ======================================================================== *)
(* 2. What the opening reads as                                             *)
(* ======================================================================== *)

(* WHAT THE OPENING OF THE [Let_cont] READS AS: the continuation, the
   parameters with their kinds, the metadata and the term of the
   handler, the body; and the metadata under which the body is
   simplified. *)
Record lc_opening : Type := {
  lo_k : continuation;
  lo_params : list variable;
  lo_kinds : list (flambda_kind * param_subkind);
  lo_metadata : handler_metadata;
  lo_handler : FlambdaModel.expr;
  lo_body : FlambdaModel.expr;
  lo_metadata_of : Kc -> handler_metadata
}.

(* The [Let_cont] of an opening, around a handler and a body. *)
Definition lo_term (o : lc_opening) (handler body : FlambdaModel.expr)
    : FlambdaModel.expr :=
  Let_cont_non_recursive (lo_k o)
    (Handler (lo_params o) (lo_metadata o) handler) body.

(* WHAT THE BODY IS SIMPLIFIED AT: the body of the opening, under the
   environment of the outer call, no use recorded, the metadata of
   the opening. *)
Definition body_world (tenv : Typing_env.t) (o : lc_opening) : down_world :=
  {| dw_term := lo_body o; dw_tenv := tenv; dw_old := fun _ => [];
     dw_metadata_of := lo_metadata_of o |}.

(* WHAT THE HANDLER IS SIMPLIFIED AT: the handler of the opening,
   under an environment [target], no use recorded, a metadata. *)
Definition handler_world (target : Typing_env.t) (o : lc_opening)
    (metadata_h : Kc -> handler_metadata) : down_world :=
  {| dw_term := lo_handler o; dw_tenv := target; dw_old := fun _ => [];
     dw_metadata_of := metadata_h |}.

(* ======================================================================== *)
(* 3. The nest of the clause of [asks]                                      *)
(* ======================================================================== *)

(* AT THE CALL OF THE [down_to_up], of a third trace [et]: after the
   body handed [s0], [dacc0], [se0] and the handler, simplified
   under [target], handed [s3], [dacc3], [se3]. The state where the
   trace ends has [ok], is one that [s3] stays to, and holds what is
   handed;
   THE USES of a continuation held at the outer call are those after
   the body and then those after the handler; [kept] holds from the
   outer call; THE DATA of the [Let_cont] of the opening, around the
   variants of which the two simplified expressions have the data. *)
Definition end_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t) (o : lc_opening)
    (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt) (target : Typing_env.t)
    (s3 : ocaml_state) (dacc3 : DAt) (se3 : SEt) (et : end_trace) : Prop :=
  let e := trace_end_handed et in
  ok St (hd_s e)
  /\ stays St s3 (hd_s e)
  /\ held St (hd_s e) (hd_dacc e, hd_se e)
  /\ (forall (k : Kc) (us_b us_h : uses_type),
        held St s k ->
        uses_of s0 dacc0 k us_b ->
        uses_of s3 dacc3 k us_h ->
        uses_of (hd_s e) (hd_dacc e) k (us_b ++ us_h))
  /\ kept s dacc (hd_s e) (hd_dacc e)
  /\ forall body'' handler'' : FlambdaModel.expr,
       variant (lo_body o) body'' ->
       variant (lo_handler o) handler'' ->
       term_data (Rs s0) (Xs s0) (Ss s0) (Wks s0) good body'' tenv se0 ->
       term_data (Rs s3) (Xs s3) (Ss s3) (Wks s3) good handler'' target se3 ->
       term_data (Rs (hd_s e)) (Xs (hd_s e)) (Ss (hd_s e)) (Wks (hd_s e))
         good (lo_term o handler'' body'') tenv (hd_se e).

(* AT WHATEVER THE HANDLER'S [down_post] HANDS ITS CALLBACK, after a
   first trace [tr] and a second trace [ht]: the two conditions of the
   third part of the walk, at the fuel of the first trace; and
   [end_asks] of every third trace from there. *)
Definition after_handler_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t) (tr : body_trace)
    (o : lc_opening) (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt)
    (ht : handler_trace) (target : Typing_env.t)
    (metadata_h : Kc -> handler_metadata) : Prop :=
  let n := th_n (bt_head tr) in
  forall (s3 : ocaml_state) (dacc3 : DAt) (se3 : SEt),
    ok St s3 ->
    stays St (ht_u34 ht) s3 ->
    down_post St Rs Xs Ss Wks good uses_of kept
      (handler_world target o metadata_h) (ht_u34 ht) (ht_dacc_h ht)
      (th_hexpr (bt_head tr)) s3 dacc3 se3 ->
    no_lifted_at tr ht n dacc3 se3 s3
    /\ not_specializing_at tr ht n dacc3 se3 s3
    /\ forall et : end_trace,
         end_head_from (em_head (et_mid et)) n dacc3 se3 s3 ->
         end_trace_holds tr ht et ->
         end_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv o s0 dacc0
           se0 target s3 dacc3 se3 et.

(* AT THE CALL ON THE HANDLER, of a second trace [ht], after the body
   handed [s0], [dacc0], [se0]. For a use (an environment and
   arguments), an environment [target] and a metadata: WHATEVER
   [uses_of] SAYS IS RECORDED FOR THE CONTINUATION MADE, in the
   accumulator handed, IS THAT ONE USE; its environment knows no
   parameter; [target] IS MADE OF THE USE ([use_made]); the handler
   reads; THE ACCUMULATOR OF THE CALL READS AS [target], which fits;
   no use is recorded; the terms inside ask ([A]) under a metadata
   that has the given one at every continuation held at the outer
   call; and [after_handler_asks]. *)
Definition handler_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) (s0 : ocaml_state) (dacc0 : DAt)
    (se0 : SEt) (ht : handler_trace) : Prop :=
  exists (tenv_use : Typing_env.t) (args : list simple)
    (target : Typing_env.t) (metadata_h : Kc -> handler_metadata),
    (forall us : uses_type,
       uses_of s0 dacc0 (th_cont (bt_head tr)) us ->
       us = [(tenv_use, args)])
    /\ Forall
         (fun x => Typing_env.mem None tenv_use (Name_var x) = false)
         (lo_params o)
    /\ use_made good tenv_use (lo_params o) (lo_kinds o) args target
    /\ reads (ht_u34 ht) (th_hexpr (bt_head tr)) (lo_handler o)
    /\ accumulator_reads (Rs (ht_u34 ht)) (ht_dacc_h ht) target
    /\ typing_env_fits target
    /\ (forall k : Kc, uses_of (ht_u34 ht) (ht_dacc_h ht) k [])
    /\ A (ht_u34 ht) (ht_dacc_h ht) target metadata_h
         (th_hexpr (bt_head tr)) (lo_handler o)
    /\ (forall k : Kc, held St s k -> metadata_h k = metadata_of k)
    /\ after_handler_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv tr o
         s0 dacc0 se0 ht target metadata_h.

(* AT WHATEVER THE BODY'S [down_post] HANDS ITS CALLBACK, after a first
   trace [tr]: the four conditions of the second part of the walk, at
   the fuel of the first trace; and [handler_asks] of every second
   trace from there. *)
Definition after_body_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) : Prop :=
  let n := th_n (bt_head tr) in
  forall (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt),
    ok St s0 ->
    stays St (bt_t26 tr) s0 ->
    down_post St Rs Xs Ss Wks good uses_of kept (body_world tenv o)
      (bt_t26 tr) (bt_dacc_body tr) (th_body (bt_head tr)) s0 dacc0 se0 ->
    not_lifting_at n dacc0 s0
    /\ uses_recorded_at tr n dacc0 se0 s0
    /\ sort_normal_at tr n dacc0 se0 s0
    /\ single_inlinable_at tr n dacc0 se0 s0
    /\ forall ht : handler_trace,
         head_from (hm_head (hp_mid (ht_prep ht))) n dacc0 se0 s0 ->
         handler_trace_holds St tr ht ->
         handler_end_held St tr ht ->
         handler_asks St Rs Xs Ss Wks good uses_of kept reads A s dacc tenv
           metadata_of tr o s0 dacc0 se0 ht.

(* AT THE CALL ON THE BODY, of a first trace [tr] of the outer call at
   the state [s]: THE OPENING READS AS A VARIANT OF THE TERM, whose
   continuation is the reading of the one made; the parameters have no
   repeat and the kinds of the metadata; the body and the handler are
   covered, the body reads; code is closed in every variant of the
   body; the free variables of every variant of the handler may occur
   in terms under [tenv]; [tenv] is well formed and is still what the
   accumulator reads as; NO USE IS RECORDED; the terms inside ask
   ([A]) of the body, under a metadata that has the handler's at the
   continuation made and the given one at every continuation held at
   the outer call. *)
Definition body_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (covered : FlambdaModel.expr -> Prop) (uses_of : uses_of_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (e_m : FlambdaModel.expr) (tr : body_trace) (o : lc_opening) : Prop :=
  variant e_m (lo_term o (lo_handler o) (lo_body o))
  /\ cont_of (Xs (bt_t26 tr)) (th_cont (bt_head tr)) = lo_k o
  /\ NoDup (lo_params o)
  /\ hm_params_kinds (lo_metadata o) = map fst (lo_kinds o)
  /\ hm_params_subkinds (lo_metadata o) = map snd (lo_kinds o)
  /\ covered (lo_body o)
  /\ covered (lo_handler o)
  /\ reads (bt_t26 tr) (th_body (bt_head tr)) (lo_body o)
  /\ (forall body'' : FlambdaModel.expr,
        variant (lo_body o) body'' -> code_closed body'' = true)
  /\ (forall (handler'' : FlambdaModel.expr) (x : variable),
        variant (lo_handler o) handler'' ->
        var_free_in_handler x
          (Handler (lo_params o) (lo_metadata o) handler'') ->
        in_scope_in_terms tenv x)
  /\ typing_env_well_formed tenv = true
  /\ accumulator_reads (Rs (bt_t26 tr)) (bt_dacc_body tr) tenv
  /\ (forall k : Kc, uses_of (bt_t26 tr) (bt_dacc_body tr) k [])
  /\ A (bt_t26 tr) (bt_dacc_body tr) tenv (lo_metadata_of o)
       (th_body (bt_head tr)) (lo_body o)
  /\ lo_metadata_of o (th_cont (bt_head tr)) = lo_metadata o
  /\ forall k : Kc, held St s k -> lo_metadata_of o k = metadata_of k.

(* OF A FIRST TRACE, WHOLE: the two claims on declared constructors of
   the second part of the walk; and, for some opening, [body_asks] and
   [after_body_asks]. *)
Definition trace_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (e_m : FlambdaModel.expr)
    (tr : body_trace) : Prop :=
  create_answers_record tr
  /\ create_non_recursive_answers_constructor tr
  /\ exists o : lc_opening,
       body_asks St Rs Xs covered uses_of reads A s tenv metadata_of e_m tr o
       /\ after_body_asks St Rs Xs Ss Wks good uses_of kept reads A s dacc
            tenv metadata_of tr o.

(* ======================================================================== *)
(* 4. The clause of [asks]                                                  *)
(* ======================================================================== *)

(* THE CLAUSE OF [asks] AT A [Let_cont] THAT IS NOT RECURSIVE; [A] is
   what the terms inside ask. NO USE IS RECORDED AT THE OUTER CALL:
   whatever [uses_of] says is recorded there, for a continuation held
   there, is no use. And from the states with [ok] after [s] that
   hold the expression, where [Expr.descr] answers a [Let_cont] that
   is not recursive, at the state [s1] after it, for every
   [down_to_up] and every fuel: the replay answers [Still_recording]
   ([still_recording_from]); and every first trace at that fuel, from
   [s1], on that [Let_cont], with [trace_holds] and
   [trace_end_held], has [trace_asks]. *)
Definition let_cont_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (expr : FlE) (k_m : continuation)
    (h_m : continuation_handler) (body_m : FlambdaModel.expr) : Prop :=
  (forall (k : Kc) (us : uses_type),
     held St s k -> uses_of s dacc k us -> us = [])
  /\ later_ok St s expr (SimplifyPort.decl.Flambda.Expr.descr expr)
       (fun _ d s1 =>
          forall (handler : NRHt) (occurrences : OCCt)
            (traps can_be_lifted : bool) (down_to_up : dtu_type) (n : nat),
            d
            = SimplifyPort.decl.Flambda.Let_cont
                (lc_term handler occurrences traps can_be_lifted) ->
            let c := {| en_s := s; en_dacc := dacc; en_dtu := down_to_up |} in
            still_recording_from St c n s1
              (lc_term handler occurrences traps can_be_lifted)
            /\ forall tr : body_trace,
                 th_n (bt_head tr) = n ->
                 th_s1 (bt_head tr) = s1 ->
                 th_let_cont (bt_head tr)
                 = lc_term handler occurrences traps can_be_lifted ->
                 trace_holds St c tr ->
                 trace_end_held St c tr ->
                 trace_asks St Rs Xs Ss Wks good covered uses_of kept reads A
                   s dacc tenv metadata_of
                   (Let_cont_non_recursive k_m h_m body_m) tr).

(* THE CLAUSE GIVES MORE OF A LARGER [A]: [A] occurs in it at the body and at
   the handler only, and only positively, not in an implication antecedent. *)
Definition let_cont_asks_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A A' : asks_type),
    (forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
       (metadata_of : Kc -> handler_metadata) (expr : FlE)
       (e_m : FlambdaModel.expr),
       A s dacc tenv metadata_of expr e_m ->
       A' s dacc tenv metadata_of expr e_m) ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaModel.expr),
      let_cont_asks_clause St Rs Xs Ss Wks good covered uses_of kept reads A
        s dacc tenv metadata_of expr k_m h_m body_m ->
      let_cont_asks_clause St Rs Xs Ss Wks good covered uses_of kept reads A'
        s dacc tenv metadata_of expr k_m h_m body_m.
