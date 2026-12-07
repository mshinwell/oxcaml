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

(* This file defines the clauses of the induction over a term
   (SimplifyExprInductionSpec.v) at a [Let_cont] that is not recursive, at
   the one choice of its parameters: the clause of [reads]
   ([let_cont_reads_clause]) and the clause of [asks]
   ([let_cont_asks_clause]). SimplifyLetContDownSpec.v states the case of
   the induction at these clauses. README.md explains the terms reading,
   the way down, the choice, nest of premises on calls and covered.

   The clause of [asks] is a nest over the calls of [simplify_let_cont]
   (Simplify_let_cont_expr.v) on one branch of its text: the continuation
   has one inlinable use, and the handler is simplified under the
   environment of that use. The nest follows the text in the compiler's
   order: [Expr.descr], then the three traces of
   SimplifyLetContToBodyTraceSpec.v (up to the call on the body),
   SimplifyLetContToHandlerTraceSpec.v (up to the call on the handler) and
   SimplifyLetContToEndTraceSpec.v (up to the call of the [down_to_up]),
   taken by name. It writes out no call of the text itself. For every
   trace, it says what holds where the trace ends. The outer call is the
   call of the way down on the [Let_cont], at the state [s]; the
   continuation made is the one that the text gets by opening the binders
   of the [Let_cont].

   [let_cont_asks_monotone_statement], proved in
   SimplifyLetContClausesProofs.v, says that the clause of [asks] is
   monotone in [A], what it asks of the terms inside. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Num_occurrences Or_unknown Simplified_expr Simplify_common.
From SimplifyAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyJoinUseEnvSpec SimplifyExprInductionSpec.
From SimplifyAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToEndTraceSpec.
(* The files that define the states are imported last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.
Local Abbreviation NRHt :=
  Simplify.decl.Flambda.Non_recursive_let_cont_handler.t.
Local Abbreviation OCCt :=
  (Simplify.decl.Or_unknown.t Simplify.decl.Num_occurrences.t).
Local Abbreviation dtu_type :=
  (Simplify.decl.Simplify_common.down_to_up SEt).
Local Abbreviation uses_of_type :=
  (ocaml_state -> DAt -> Kc -> uses_type -> Prop).
Local Abbreviation kept_type :=
  (ocaml_state -> DAt -> ocaml_state -> DAt -> Prop).
Local Abbreviation reads_type :=
  (ocaml_state -> FlE -> FlambdaTermLanguage.expr -> Prop).
Local Abbreviation asks_type :=
  (ocaml_state -> DAt -> Typing_env.t -> (Kc -> handler_metadata) -> FlE ->
   FlambdaTermLanguage.expr -> Prop).

(* ======================================================================== *)
(* 1. The clause of [reads]                                                 *)
(* ======================================================================== *)

(* The clause of [reads] at a [Let_cont] that is not recursive: from the
   states with [ok] after [s] that hold the expression, if [Expr.descr]
   returns, it answers a [Let_cont] that is not recursive. The readings of
   the parts are asked where they are simplified, in the clause of
   [asks]. *)
Definition let_cont_reads_clause (St : states) (s : ocaml_state)
    (expr : FlE) : Prop :=
  later_ok St s expr (Simplify.decl.Flambda.Expr.descr expr)
    (fun _ d _ =>
       exists (handler : NRHt) (occurrences : OCCt)
         (traps can_be_lifted : bool),
         d
         = Simplify.decl.Flambda.Let_cont
             (lc_term handler occurrences traps can_be_lifted)).

(* ======================================================================== *)
(* 2. The opening of the [Let_cont]                                         *)
(* ======================================================================== *)

(* The parts of the opening of the [Let_cont], as terms and values of the
   model: the continuation, the parameters with their kinds and subkinds,
   the metadata and the term of the handler, the body, and the metadata of
   the handlers under which the body is simplified. *)
Record lc_opening : Type := {
  lo_k : continuation;
  lo_params : list variable;
  lo_kinds : list (flambda_kind * param_subkind);
  lo_metadata : handler_metadata;
  lo_handler : FlambdaTermLanguage.expr;
  lo_body : FlambdaTermLanguage.expr;
  lo_metadata_of : Kc -> handler_metadata
}.

(* The [Let_cont] of an opening, around a handler and a body. *)
Definition lo_term (o : lc_opening) (handler body : FlambdaTermLanguage.expr)
    : FlambdaTermLanguage.expr :=
  Let_cont_non_recursive (lo_k o)
    (Handler (lo_params o) (lo_metadata o) handler) body.

(* What the way down is given for the body: the body of the opening, the
   typing environment [tenv] of the outer call, no recorded use, and the
   metadata of the opening. *)
Definition body_world (tenv : Typing_env.t) (o : lc_opening) : down_world :=
  {| dw_term := lo_body o; dw_tenv := tenv; dw_old := fun _ => [];
     dw_metadata_of := lo_metadata_of o |}.

(* What the way down is given for the handler: the handler of the opening,
   a typing environment [target], no recorded use, and the metadata
   [metadata_h]. *)
Definition handler_world (target : Typing_env.t) (o : lc_opening)
    (metadata_h : Kc -> handler_metadata) : down_world :=
  {| dw_term := lo_handler o; dw_tenv := target; dw_old := fun _ => [];
     dw_metadata_of := metadata_h |}.

(* ======================================================================== *)
(* 3. The nest of the clause of [asks]                                      *)
(* ======================================================================== *)

(* At the call of the [down_to_up], after a third trace [et]; [s0], [dacc0]
   and [se0] are what the body handed its callback, and [s3], [dacc3] and
   [se3] what the handler, simplified under [target], handed. The state where
   [et] ends has [ok], comes after [s3] and holds what is handed. If
   [uses_of] gives a continuation held at [s] the uses [us_b] after the body
   and [us_h] after the handler, it gives it [us_b] followed by [us_h] where
   [et] ends. [kept] holds from the outer call. For all variants
   (alpha-equivalent terms, [variant]) of the body and the handler of which
   the two simplified expressions have the data ([term_data]), the
   expression handed has the data of their [Let_cont]. *)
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
  /\ forall body'' handler'' : FlambdaTermLanguage.expr,
       variant (lo_body o) body'' ->
       variant (lo_handler o) handler'' ->
       term_data (Rs s0) (Xs s0) (Ss s0) (Wks s0) good body'' tenv se0 ->
       term_data (Rs s3) (Xs s3) (Ss s3) (Wks s3) good handler'' target se3 ->
       term_data (Rs (hd_s e)) (Xs (hd_s e)) (Ss (hd_s e)) (Wks (hd_s e))
         good (lo_term o handler'' body'') tenv (hd_se e).

(* For what the way down on the handler may hand its callback
   ([down_post]), after a first trace [tr] and a second trace [ht]: the two
   conditions of the third trace that select the branch, at the fuel of
   [tr], and [end_asks] of every third trace from there. *)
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
    (* CR-someday mshinwell: [no_lifted_at] and [not_specializing_at] leave
       out the runs in which the callback finds lifted continuations after
       the handler, or takes the branch of specialization. *)
    no_lifted_at tr ht n dacc3 se3 s3
    /\ not_specializing_at tr ht n dacc3 se3 s3
    /\ forall et : end_trace,
         end_head_from (em_head (et_mid et)) n dacc3 se3 s3 ->
         end_trace_holds tr ht et ->
         end_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv o s0 dacc0
           se0 target s3 dacc3 se3 et.

(* At the call on the handler, after a second trace [ht], for some use (an
   environment [tenv_use] and arguments [args]), environment [target] and
   metadata [metadata_h]: every list of uses that [uses_of] gives, after
   the body, for the continuation made is that one use; [tenv_use] does not
   bind the parameters; [target] is made of the use ([use_made],
   SimplifyJoinUseEnvSpec.v); the handler has a reading; the accumulator of
   the call has [target] as a reading, of which [typing_env_fits] holds, and
   records no use; [A] holds of the handler under [metadata_h], which agrees
   with [metadata_of] at the continuations held at [s]; and
   [after_handler_asks] holds. *)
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

(* For what the way down on the body may hand its callback ([down_post]),
   after a first trace [tr]: the four conditions of the second trace that
   select the branch, at the fuel of [tr], and [handler_asks] of every
   second trace from there. *)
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
    (* CR-someday mshinwell: [not_lifting_at], [uses_recorded_at],
       [sort_normal_at] and [single_inlinable_at] leave out the runs in
       which Simplify is lifting out of a continuation, the lookup of the
       uses returns [None], the sort is not [Normal_or_exn], or the join
       does not report a single inlinable use. *)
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

(* At the call on the body, after a first trace [tr] of the outer call:
   [e_m] is a variant of the [Let_cont] of the opening [o], and [lo_k] of
   [o] is the reading of the continuation made. The names of the parameters
   are distinct, and the kinds and subkinds of [lo_kinds] are those of the
   metadata; the body and the handler are covered; code is closed in every
   variant of the body; the free variables of every variant of the handler
   may occur in terms under [tenv]; [tenv] is well formed, and the
   accumulator of the body has it as a reading and records no use; the body
   has a reading, and [A] holds of it under [lo_metadata_of], which gives the
   handler's metadata at the continuation made and agrees with [metadata_of]
   at those held at [s]. *)
Definition body_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (covered : FlambdaTermLanguage.expr -> Prop) (uses_of : uses_of_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (e_m : FlambdaTermLanguage.expr) (tr : body_trace) (o : lc_opening) : Prop :=
  variant e_m (lo_term o (lo_handler o) (lo_body o))
  /\ cont_of (Xs (bt_t26 tr)) (th_cont (bt_head tr)) = lo_k o
  /\ NoDup (lo_params o)
  /\ hm_params_kinds (lo_metadata o) = map fst (lo_kinds o)
  /\ hm_params_subkinds (lo_metadata o) = map snd (lo_kinds o)
  /\ covered (lo_body o)
  /\ covered (lo_handler o)
  /\ reads (bt_t26 tr) (th_body (bt_head tr)) (lo_body o)
  /\ (forall body'' : FlambdaTermLanguage.expr,
        variant (lo_body o) body'' -> code_closed body'' = true)
  /\ (forall (handler'' : FlambdaTermLanguage.expr) (x : variable),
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

(* What the clause asks of a first trace: the two claims on declared
   constructors [create_answers_record] and
   [create_non_recursive_answers_constructor], and, for some opening,
   [body_asks] and [after_body_asks]. *)
Definition trace_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (e_m : FlambdaTermLanguage.expr)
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

(* The clause of [asks] at a [Let_cont] that is not recursive; [A] is what
   the terms inside ask. Every list of uses that [uses_of] gives a
   continuation held at [s] at the outer call is empty. From the states with
   [ok] after [s] that hold the expression, if [Expr.descr] answers a
   [Let_cont] that is not recursive, then at the state [s1] after it, for
   every [down_to_up] and fuel, if the trace reaches the call of the replay
   and it returns, its answer is [Still_recording] ([still_recording_from]),
   and every first trace from [s1] at that fuel on
   that [Let_cont], with [trace_holds] and [trace_end_held], satisfies
   [trace_asks]. No statement of this folder gives this clause of a run of
   the compiler. *)
Definition let_cont_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (expr : FlE) (k_m : continuation)
    (h_m : continuation_handler) (body_m : FlambdaTermLanguage.expr) : Prop :=
  (* CR-someday mshinwell: This conjunct leaves out the outer calls at which
     [uses_of] gives a continuation held at [s] a list of uses that is not
     empty. *)
  (forall (k : Kc) (us : uses_type),
     held St s k -> uses_of s dacc k us -> us = [])
  /\ later_ok St s expr (Simplify.decl.Flambda.Expr.descr expr)
       (fun _ d s1 =>
          forall (handler : NRHt) (occurrences : OCCt)
            (traps can_be_lifted : bool) (down_to_up : dtu_type) (n : nat),
            d
            = Simplify.decl.Flambda.Let_cont
                (lc_term handler occurrences traps can_be_lifted) ->
            let c := {| en_s := s; en_dacc := dacc; en_dtu := down_to_up |} in
            (* CR-someday mshinwell: [still_recording_from] leaves out the
               runs in which the replay answers [Replayed]. *)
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

(* The clause of [asks] is monotone in [A]: [A] occurs in it only at the
   body and the handler, and only positively. *)
Definition let_cont_asks_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A A' : asks_type),
    (forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
       (metadata_of : Kc -> handler_metadata) (expr : FlE)
       (e_m : FlambdaTermLanguage.expr),
       A s dacc tenv metadata_of expr e_m ->
       A' s dacc tenv metadata_of expr e_m) ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaTermLanguage.expr),
      let_cont_asks_clause St Rs Xs Ss Wks good covered uses_of kept reads A
        s dacc tenv metadata_of expr k_m h_m body_m ->
      let_cont_asks_clause St Rs Xs Ss Wks good covered uses_of kept reads A'
        s dacc tenv metadata_of expr k_m h_m body_m.
