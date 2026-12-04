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

(* THE WAY DOWN OF A [Let_cont] THAT IS NOT RECURSIVE AND WHOSE HANDLER
   IS SIMPLIFIED UNDER THE ENVIRONMENT OF ITS ONE INLINABLE USE: THE
   STATEMENT OF [compute_handler_env] WITH THE SYMBOLS OF THE CONSTANTS
   LIFTED AFTER THE FORK, APPLIED AT THE CALL OF THE TRACE. Definitions
   and three statements; the proofs are in
   SimplifyLetContHandlerOneUseSymbolsProofs.v.

   WHY. SimplifyLetContHandlerOneUseSpec.v applies the statement of
   the function at one inlinable use
   ([handler_one_use_made_statement]) at the declared call of a
   second trace. That statement concludes [use_made], and its nest
   leaves out a call where the addition of the constants lifted
   after the fork loses a reading. The statement with the symbols
   ([handler_one_use_made_with_symbols_statement],
   SimplifyJoinHandlerOneUseMadeWithStatesSpec.v) has, in the place
   of that nest, one that asks that the environment after the
   addition reads as the one before with the symbols added, and it
   concludes [use_made_with]. This file makes the same link over
   it, to the clause with the symbols
   ([let_cont_symbols_asks_clause],
   SimplifyLetContSymbolsClausesSpec.v).

   WHAT IS STATED.
   1. [one_use_symbols_at_trace_statement]: THAT STATEMENT AT THE
      DECLARED CALL OF A SECOND TRACE
      (SimplifyLetContToHandlerTraceSpec.v), by the contract that the
      declared function answers as its text ([handler_env_texts],
      SimplifyJoinHandlerTextSpec.v): the typing environment of the
      text of the environment that the join answered reads, at the
      state after the call, as an environment that has
      [use_made_with] of the one use and of the symbols. That the
      state of the call has [ok] and holds what the call is given is
      had from the trace.
   2. [let_cont_one_use_symbols_asks_gives_statement]: a clause of
      [asks] in which the conditions on the caller of that statement
      are asked at that call ([let_cont_one_use_symbols_asks_clause])
      GIVES [let_cont_symbols_asks_clause]. THE READING OF THE
      ACCUMULATOR OF THE CALL ON THE HANDLER IS NOT ASKED IN THIS
      CLAUSE: it is had from [handler_accumulator_reads_statement]
      (SimplifyLetContHandlerReadsSpec.v), under its premises.
   3. [let_cont_one_use_symbols_asks_monotone_statement].

   WHAT STAYS ASKED, of the run, at the call on the handler
   ([handler_of_one_use_symbols_asks]):
   - THE CONDITIONS ON THE CALLER OF THE STATEMENT, at the call of the
     join ([handler_one_use_symbols_asks]): the uses are one use; THE
     PACKAGED PREMISE OF THE ENVIRONMENT OF A USE, WHOLE, at the state
     of that call; the use is inlinable; there is no extra
     parameter; the nest of the addition of the lifted constants
     with the symbols ([one_use_asks_symbols_calls]);
   - THE HYPOTHESIS ON THE SYMBOLS ([symbols_hold_where]): under the
     static environment of every run that is [good], the types of
     the symbols are true of their values, in every valuation. In
     the statement of the function it is a hypothesis of the model
     alone; HERE THE CLAUSE ASKS IT, of the symbols of the call, AND
     NOTHING SHOWS IT. The head of
     SimplifyJoinHandlerOneUseMadeWithSpec.v says which question it
     is (where the type of a symbol may be used);
   - what [uses_of] says is recorded for the continuation made is
     that one use; its environment knows no parameter;
   - as in [let_cont_asks_clause]: the seven conditions that select
     the branch, every other reading, the data at the end.

   WHAT THE STATEMENTS TAKE AS PREMISES, beside the clause:
   - ONE CONTRACT, ASSUMED ([handler_env_texts]): the declared
     [compute_handler_env] answers as its text;
   - the claims and the law of the statement of the function that
     are of no call ([one_use_groups],
     SimplifyLetContHandlerOneUseSpec.v; each ASSUMED);
   - the hypothesis of the model alone that [good] gives [use_good];
   - in 2, the premises of [handler_accumulator_reads_statement]:
     three laws of the readings, FIVE CLAIMS OF TEXT, ASSUMED, the
     landed claims of text of [DA.denv] and [DE.typing_env], the two
     assumed keepings of the second trace, and THE TWO CLAIMS ON THE
     TYPING ENVIRONMENT, ASSUMED AT THE TWO CALLS OF EVERY SECOND
     TRACE ([handler_env_claims_at]); the head of
     SimplifyLetContHandlerReadsSpec.v says each.
   The readings of the statement of the function that the induction
   over a term does not have ([X], [J], the two views of the tables
   and the reading of a variable at a state) are arguments of the
   clause and of the statements.

   REACH IS NOT GAINED HERE. The packaged premise of the environment
   of a use is asked whole, as in SimplifyLetContHandlerOneUseSpec.v,
   whose head says that parts of it are recorded as false of the
   compiler in the landed form; and the hypothesis on the symbols is
   shown of no run. WHAT THE LINK IS FOR: the condition on the
   environment of the handler, with the symbols, is derived from the
   statement of the function and asked no longer.

   WHAT IS NOT SHOWN OF THE HYPOTHESIS ON THE SYMBOLS, BY A READING OF
   THE MODEL'S RULES (NO THEOREM STATES IT). The static environment of
   a run changes only where the term that runs binds symbols
   ([Let_static]; [step], FlambdaSemanticsSpec.v, and its arm
   [rule_let_static], FlambdaEvalSpec.v). A symbol that
   Simplify makes for a constant lifted after the fork is in no
   [Let_static] of the source. So no step of a run of the source
   binds it, and nothing says that the start of a run does. NOTHING
   HERE ESTABLISHES THE HYPOTHESIS FOR SUCH SYMBOLS. THESE FILES SUPPLY
   NO INITIAL-BINDING OR TYPE ARGUMENT THAT DISCHARGES IT. THIS DOES
   NOT SAY THAT THE CLAUSE EXCLUDES EVERY CALL WITH SUCH A SYMBOL. With
   no symbol at all [use_made_with] is [use_made], and the clause of
   SimplifyLetContClausesSpec.v covers such a call already.

   NOT COVERED, as that statement: extra parameters.

   This file names functions of the Rocq text of Simplify and writes
   out none of them. ITS NEST NAMES THE TRACES IN THE ORDER OF THE
   PATH OF THAT TEXT: the CR above is for that.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Num_occurrences One_continuation_use Or_unknown Simplified_expr
  Simplify_common.
From SimplifyPortAgainstModel Require Import SimplifyJoinUseEnvSpec
  SimplifyJoinHandlerOneUseStatesSpec SimplifyJoinHandlerOneUseMadeWithSpec
  SimplifyJoinHandlerOneUseMadeWithStatesSpec SimplifyJoinHandlerTextSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyPortAgainstModel Require Import SimplifyReadingsSpec
  SimplifyJoinUseEnvTextsSpec SimplifyValueTextsStatesSpec.
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToEndTraceSpec
  SimplifyLetContClausesSpec SimplifyLetContHandlerOneUseSpec
  SimplifyLetContHandlerEnvCallsSpec SimplifyLetContHandlerStatesSpec
  SimplifyLetContHandlerReadsSpec SimplifyLetContSymbolsClausesSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation FlE := SimplifyPort.decl.Flambda.Expr.t.
Local Abbreviation Ut := SimplifyPort.decl.One_continuation_use.t.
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
(* 1. The statement of the function with the symbols, at the declared call  *)
(*    of a trace                                                            *)
(* ======================================================================== *)

(* THE CONDITIONS ON THE CALLER OF THE STATEMENT WITH THE SYMBOLS
   ([handler_one_use_made_with_symbols_statement],
   SimplifyJoinHandlerOneUseMadeWithStatesSpec.v), AT THE CALL OF THE
   JOIN OF A PREPARATION, from the state [hp_u18] of that call; for a
   use, the environment and the arguments that it reads as, and a
   list of symbols with their types. [handler_one_use_asks] of
   SimplifyLetContHandlerOneUseSpec.v, word for word but for its last
   line: THE NEST OF THE ADDITION OF THE LIFTED CONSTANTS IS
   [one_use_asks_symbols_calls] (the environment after the addition
   reads as the one before with the symbols added), in the place of
   [one_use_asks_calls] (the addition loses no reading). *)
Definition handler_one_use_symbols_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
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

(* THE HYPOTHESIS OF THE MODEL ALONE OF THAT STATEMENT, on the symbols:
   under the static environment of every run that is [good], the
   types of the symbols are true of their values, in every
   valuation ([symbols_hold], SimplifyJoinHandlerOneUseMadeWithSpec.v). *)
Definition symbols_hold_where (good : good_type)
    (symbols : list (symbol * flambda_type)) : Prop :=
  forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
    good tenv statics valuation ->
    forall valuation' : env, symbols_hold symbols statics valuation'.

(* THE STATEMENT WITH THE SYMBOLS AT THE DECLARED CALL OF A SECOND TRACE,
   at the states of record. Under the contract that the declared
   [compute_handler_env] answers as its text ([handler_env_texts],
   SimplifyJoinHandlerTextSpec.v), the claims and the law of
   [one_use_groups] (SimplifyLetContHandlerOneUseSpec.v), and the two
   hypotheses of the model alone ([good] gives [use_good];
   [symbols_hold_where]): where the conditions above hold at the call
   of the join of the trace, the typing environment of the text of
   the environment that the join answered reads, at the state after
   the call, as an environment of the model that has [use_made_with]
   of the use and of the symbols, with no extra parameter. *)
Definition one_use_symbols_at_trace_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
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

(* AT THE CALL ON THE HANDLER, of a second trace [ht]. For a use, the
   environment and the arguments that it reads as, a list of symbols
   with their types, and a metadata: the conditions on the caller of
   the statement with the symbols ([handler_one_use_symbols_asks]);
   THE HYPOTHESIS ON THE SYMBOLS ([symbols_hold_where]); whatever
   [uses_of] says is recorded for the continuation made is that one
   use; its environment knows no parameter; the metadata has the
   given one at every continuation held at the outer call; and, OF
   EVERY ENVIRONMENT [target] THAT THE ANSWER OF THE JOIN READS AS, at
   the state after its call, AND THAT HAS [use_made_with] of the use
   and the symbols: the handler reads; no use is recorded; the terms
   inside ask ([A]); and [after_handler_asks]. THAT THE ACCUMULATOR OF
   THE CALL ON THE HANDLER READS AS [target] IS NOT ASKED. *)
Definition handler_of_one_use_symbols_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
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

(* AT WHATEVER THE BODY'S [down_post] HANDS ITS CALLBACK:
   [after_body_asks] with [handler_of_one_use_symbols_asks]. *)
Definition after_body_one_use_symbols_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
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

(* OF A FIRST TRACE, WHOLE: [trace_asks] with
   [after_body_one_use_symbols_asks]. *)
Definition trace_one_use_symbols_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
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
       /\ after_body_one_use_symbols_asks St Rs X Xs J tv vr tnm nmr Vs Ss
            Wks good uses_of kept reads A s dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 3. The clause of [asks]                                                  *)
(* ======================================================================== *)

(* THE CLAUSE OF [asks] AT A [Let_cont] THAT IS NOT RECURSIVE AND WHOSE
   HANDLER IS SIMPLIFIED UNDER THE ENVIRONMENT OF ITS ONE INLINABLE
   USE, WITH THE CONDITIONS OF THE STATEMENT WITH THE SYMBOLS:
   [let_cont_symbols_asks_clause] of SimplifyLetContSymbolsClausesSpec.v
   with [trace_one_use_symbols_asks] in the place of
   [trace_symbols_asks]. The readings of that statement that the
   induction does not have ([X], [J], [tv], [vr], [tnm], [nmr], [Vs])
   are arguments. *)
Definition let_cont_one_use_symbols_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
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
                 trace_one_use_symbols_asks St Rs X Xs J tv vr tnm nmr Vs Ss
                   Wks good covered uses_of kept reads A s dacc tenv
                   metadata_of (Let_cont_non_recursive k_m h_m body_m) tr).

(* ======================================================================== *)
(* 4. The statements of the clause                                          *)
(* ======================================================================== *)

(* THE CLAUSE GIVES THE CLAUSE OF THE FORM WITH THE SYMBOLS
   ([let_cont_symbols_asks_clause]), at the states of record: under
   the contract of the text of [compute_handler_env], the claims and
   the law of [one_use_groups], the hypothesis that [good] gives
   [use_good], and the premises of
   [handler_accumulator_reads_statement]
   (SimplifyLetContHandlerReadsSpec.v: three laws of the readings,
   the claims of text, the two keepings of the second trace and the
   two claims on the typing environment at the calls of the traces). *)
Definition let_cont_one_use_symbols_asks_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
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
      (body_m : FlambdaModel.expr),
      let_cont_one_use_symbols_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss
        Wks good covered uses_of kept reads A s dacc tenv metadata_of expr
        k_m h_m body_m ->
      let_cont_symbols_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A s dacc tenv metadata_of expr k_m h_m body_m.

(* THE CLAUSE GIVES MORE OF A LARGER [A]. *)
Definition let_cont_one_use_symbols_asks_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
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
      let_cont_one_use_symbols_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss
        Wks good covered uses_of kept reads A s dacc tenv metadata_of expr
        k_m h_m body_m ->
      let_cont_one_use_symbols_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss
        Wks good covered uses_of kept reads A' s dacc tenv metadata_of expr
        k_m h_m body_m.
