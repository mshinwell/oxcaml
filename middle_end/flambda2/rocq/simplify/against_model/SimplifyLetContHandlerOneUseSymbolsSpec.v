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

(* CR mshinwell: the clause [let_cont_one_use_symbols_asks_clause], with
   [trace_one_use_symbols_asks] and the two definitions of the nest
   before it ([handler_of_one_use_symbols_asks],
   [after_body_one_use_symbols_asks]), is a nest over the way of the
   text of [simplify_let_cont] (Simplify_let_cont_expr.v): the call
   [Expr.descr], then the three traces of the files
   SimplifyLetContToBodyTraceSpec.v,
   SimplifyLetContToHandlerTraceSpec.v and
   SimplifyLetContToEndTraceSpec.v, taken by name, in the order of
   that text. It writes out no call of that text itself (the calls
   are in the traces, whose files have their own CR). It is a
   predicate of these proofs, and no transcription of that text as a
   function.
   That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* The theorems here link the statement of [compute_handler_env] with the
   symbols of the constants lifted after the fork
   ([handler_one_use_made_with_symbols_statement],
   SimplifyJoinHandlerOneUseMadeWithStatesSpec.v) to the way down of a
   [Let_cont] that is not recursive and whose handler is simplified under the
   environment of its one inlinable use. Their proofs are in
   SimplifyLetContHandlerOneUseSymbolsProofs.v. README.md explains the terms
   reading, contract, states of record and Rocq text of Simplify, and which
   join and which meet this file means.

   - [one_use_symbols_at_trace_statement]: that statement at the declared
     call of the join in a second trace (SimplifyLetContToHandlerTraceSpec.v).
   - [let_cont_one_use_symbols_asks_gives_statement]: the clause
     [let_cont_one_use_symbols_asks_clause], which asks the premises of that
     statement at that call, gives [let_cont_symbols_asks_clause].
   - [let_cont_one_use_symbols_asks_monotone_statement]: monotone in [A].

   The first two theorems assume the contract [handler_env_texts]
   (SimplifyJoinHandlerTextSpec.v), that the declared [compute_handler_env]
   runs as its text, the claims and the law of [one_use_groups]
   (SimplifyLetContHandlerOneUseSpec.v), and that [good] gives [use_good].
   The first also assumes [symbols_hold_where]. The second also assumes the
   premises of [handler_accumulator_reads_statement]
   (SimplifyLetContHandlerReadsSpec.v), which give it a reading of the
   accumulator of the call on the handler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Num_occurrences One_continuation_use Or_unknown Simplified_expr
  Simplify_common.
From SimplifyAgainstModel Require Import SimplifyJoinUseEnvSpec
  SimplifyJoinHandlerOneUseStatesSpec SimplifyJoinHandlerOneUseMadeWithSpec
  SimplifyJoinHandlerOneUseMadeWithStatesSpec SimplifyJoinHandlerTextSpec.
From SimplifyAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyAgainstModel Require Import SimplifyReadingsSpec
  SimplifyJoinUseEnvTextsSpec SimplifyValueTextsStatesSpec.
From SimplifyAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToEndTraceSpec
  SimplifyLetContClausesSpec SimplifyLetContHandlerOneUseSpec
  SimplifyLetContHandlerEnvCallsSpec SimplifyLetContHandlerStatesSpec
  SimplifyLetContHandlerReadsSpec SimplifyLetContSymbolsClausesSpec.
(* The names of the states, last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.
Local Abbreviation Ut := Simplify.decl.One_continuation_use.t.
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
(* 1. The statement of the function with the symbols, at the declared call  *)
(*    of a trace                                                            *)
(* ======================================================================== *)

(* The conditions on the caller of
   [handler_one_use_made_with_symbols_statement] at the call of the join of a
   preparation [pp], from its state [hp_u18 pp]: [handler_one_use_asks]
   (SimplifyLetContHandlerOneUseSpec.v), with [one_use_asks_symbols_calls] in
   the place of [one_use_asks_calls]. *)
Definition handler_one_use_symbols_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (tr : body_trace) (o : lc_opening) (pp : handler_prep) (use : Ut)
    (tenv_use : Typing_env.t) (args : list simple)
    (symbols : list (symbol * flambda_type)) : Prop :=
  let md := hp_mid pp in
  hm_use_list md = [use]
  /\ port_use_env_whole_premise_with_definition St Rs X Xs J tv vr tnm nmr Vs
       None (th_params (bt_head tr)) use tenv_use args (lo_params o)
       (lo_kinds o) (hp_u18 pp)
  /\ use_inlinable_from St use (hp_u18 pp)
  /\ no_extra_params_from St J (hp_lifted_epa pp) (hp_u18 pp)
  /\ one_use_asks_symbols_calls St Rs Xs None (th_params (bt_head tr)) use
       (hh_consts (hm_head md)) symbols (hp_u18 pp).

(* For every static environment at which [good] holds of some typing
   environment and valuation, [symbols_hold]
   (SimplifyJoinHandlerOneUseMadeWithSpec.v) holds of the symbols in every
   valuation. *)
Definition symbols_hold_where (good : good_type)
    (symbols : list (symbol * flambda_type)) : Prop :=
  forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
    good tenv statics valuation ->
    forall valuation' : env, symbols_hold symbols statics valuation'.

(* The statement with the symbols at the declared call of the join in a
   second trace [ht], at the states of record. The typing environment that
   [port_de_te] takes from the returned handler environment has, at the
   state [ht_u19 ht] after the call, a reading of which [use_made_with]
   holds for the use and the symbols, with no extra parameter. The premises
   on the trace give that the state of the call has [ok] and holds the
   inputs of the call. *)
Definition one_use_symbols_at_trace_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (good : good_type) (tr : body_trace) (o : lc_opening)
    (ht : handler_trace) (use : Ut) (tenv_use : Typing_env.t)
    (args : list simple) (symbols : list (symbol * flambda_type)),
    let St := record_states starts in
    handler_env_texts ->
    one_use_groups St Xs J ->
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       good tenv statics valuation -> use_good tenv statics valuation) ->
    symbols_hold_where good symbols ->
    handler_trace_holds St tr ht ->
    handler_end_held St tr ht ->
    handler_one_use_symbols_asks St Rs X Xs J tv vr tnm nmr Vs tr o
      (ht_prep ht) use tenv_use args symbols ->
    exists target : Typing_env.t,
      env_reads (Rs (ht_u19 ht))
        (port_de_te Xs (ht_u19 ht) (JPd.handler_env (ht_join ht))) target
      /\ use_made_with good tenv_use (lo_params o) [] (lo_kinds o) args
           symbols target.

(* ======================================================================== *)
(* 2. The nest of the clause of [asks], with the conditions of that         *)
(*    statement                                                             *)
(* ======================================================================== *)

(* What is asked at the call on the handler of a second trace [ht]. For some
   use, readings [tenv_use] and [args] of its environment and arguments,
   symbols and metadata [metadata_h], [handler_one_use_symbols_asks] and
   [symbols_hold_where] hold, with three conditions on the uses, the
   parameters and the metadata. For every reading [target] of the typing
   environment that [port_de_te] takes from the returned handler environment
   at [ht_u19 ht], of which [use_made_with] holds, [reads] holds of the
   handler, [uses_of] relates every continuation to the empty list, and [A]
   and [after_handler_asks] hold. It does not ask that the
   accumulator of the call on the handler has [target] as a reading. *)
Definition handler_of_one_use_symbols_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) (s0 : ocaml_state) (dacc0 : DAt)
    (se0 : SEt) (ht : handler_trace) : Prop :=
  exists (use : Ut) (tenv_use : Typing_env.t) (args : list simple)
    (symbols : list (symbol * flambda_type))
    (metadata_h : Kc -> handler_metadata),
    handler_one_use_symbols_asks St Rs X Xs J tv vr tnm nmr Vs tr o
      (ht_prep ht) use tenv_use args symbols
    (* CR-someday mshinwell: This conjunct asks [symbols_hold_where] of the
       symbols of the call, and this file does not establish it for the
       symbols that Simplify makes for constants lifted after the fork. The
       model's rules bind symbols only at a [Let_static] ([rule_let_static],
       FlambdaEvalSpec.v), no [Let_static] of the source binds these symbols,
       and nothing says that the start of a run binds them. *)
    /\ symbols_hold_where good symbols
    /\ (forall us : uses_type,
          uses_of s0 dacc0 (th_cont (bt_head tr)) us ->
          us = [(tenv_use, args)])
    /\ Forall
         (fun x => Typing_env.mem None tenv_use (Name_var x) = false)
         (lo_params o)
    /\ (forall k : Kc, held St s k -> metadata_h k = metadata_of k)
    /\ forall target : Typing_env.t,
         env_reads (Rs (ht_u19 ht))
           (port_de_te Xs (ht_u19 ht) (JPd.handler_env (ht_join ht))) target ->
         use_made_with good tenv_use (lo_params o) [] (lo_kinds o) args
           symbols target ->
         reads (ht_u34 ht) (th_hexpr (bt_head tr)) (lo_handler o)
         /\ (forall k : Kc, uses_of (ht_u34 ht) (ht_dacc_h ht) k [])
         /\ A (ht_u34 ht) (ht_dacc_h ht) target metadata_h
              (th_hexpr (bt_head tr)) (lo_handler o)
         /\ after_handler_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv
              tr o s0 dacc0 se0 ht target metadata_h.

(* What is asked of whatever the body's [down_post] hands its callback:
   [after_body_asks] (SimplifyLetContClausesSpec.v) with
   [handler_of_one_use_symbols_asks] in the place of [handler_asks]. *)
Definition after_body_one_use_symbols_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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
         handler_of_one_use_symbols_asks St Rs X Xs J tv vr tnm nmr Vs Ss Wks
           good uses_of kept reads A s dacc tenv metadata_of tr o s0 dacc0
           se0 ht.

(* What is asked of a first trace: [trace_asks] with
   [after_body_one_use_symbols_asks] in the place of [after_body_asks]. *)
Definition trace_one_use_symbols_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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
       /\ after_body_one_use_symbols_asks St Rs X Xs J tv vr tnm nmr Vs Ss
            Wks good uses_of kept reads A s dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 3. The clause of [asks]                                                  *)
(* ======================================================================== *)

(* The clause of [asks] at a [Let_cont] that is not recursive and whose
   handler is simplified under the environment of its one inlinable use:
   [let_cont_symbols_asks_clause] with [trace_one_use_symbols_asks] in the
   place of [trace_symbols_asks]. The readings [X], [J], [tv], [vr], [tnm],
   [nmr] and [Vs], which the induction over a term does not have, are its
   arguments. *)
Definition let_cont_one_use_symbols_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (expr : FlE) (k_m : continuation)
    (h_m : continuation_handler) (body_m : FlambdaTermLanguage.expr) : Prop :=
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
            still_recording_from St c n s1
              (lc_term handler occurrences traps can_be_lifted)
            /\ forall tr : body_trace,
                 th_n (bt_head tr) = n ->
                 th_s1 (bt_head tr) = s1 ->
                 th_let_cont (bt_head tr)
                 = lc_term handler occurrences traps can_be_lifted ->
                 trace_holds St c tr ->
                 trace_end_held St c tr ->
                 trace_one_use_symbols_asks St Rs X Xs J tv vr tnm nmr Vs Ss
                   Wks good covered uses_of kept reads A s dacc tenv
                   metadata_of (Let_cont_non_recursive k_m h_m body_m) tr).

(* ======================================================================== *)
(* 4. The statements of the clause                                          *)
(* ======================================================================== *)

(* At the states of record, the clause gives [let_cont_symbols_asks_clause].
   The theorem assumes the premises of [handler_accumulator_reads_statement],
   which the head of SimplifyLetContHandlerReadsSpec.v explains. *)
Definition let_cont_one_use_symbols_asks_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type),
    let St := record_states starts in
    handler_env_texts ->
    one_use_groups St Xs J ->
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       good tenv statics valuation -> use_good tenv statics valuation) ->
    expr_state_laws St Xs Us Ws ->
    type_env_follow St Rs ->
    reading_held St (port_de_te Xs) ->
    handler_denv_texts Xs ->
    handler_dacc_texts Xs ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    handler_env_claims_at St Rs Xs ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaTermLanguage.expr),
      let_cont_one_use_symbols_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss
        Wks good covered uses_of kept reads A s dacc tenv metadata_of expr
        k_m h_m body_m ->
      let_cont_symbols_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A s dacc tenv metadata_of expr k_m h_m body_m.

(* The clause for [A] gives the clause for every [A'] that [A] implies. *)
Definition let_cont_one_use_symbols_asks_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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
      let_cont_one_use_symbols_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss
        Wks good covered uses_of kept reads A s dacc tenv metadata_of expr
        k_m h_m body_m ->
      let_cont_one_use_symbols_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss
        Wks good covered uses_of kept reads A' s dacc tenv metadata_of expr
        k_m h_m body_m.
