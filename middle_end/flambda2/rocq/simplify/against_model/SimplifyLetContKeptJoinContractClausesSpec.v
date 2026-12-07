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

(* CR mshinwell: the clause [let_cont_kept_join_contract_asks_clause],
   with [kept_trace_join_contract_asks] and the two definitions of
   the nest before it ([kept_handler_join_contract_asks],
   [kept_after_body_join_contract_asks]), is a nest over the way of
   the text of [simplify_let_cont] (Simplify_let_cont_expr.v): the
   call [Expr.descr], then the three traces of the files
   SimplifyLetContToBodyTraceSpec.v,
   SimplifyLetContToKeptHandlerTraceSpec.v and
   SimplifyLetContToEndTraceSpec.v, taken by name, in the order of
   that text. It writes out no call of that text itself (the calls
   are in the traces, whose files have their own CR). It is a
   predicate of these proofs, and no transcription of that text as a
   function. That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* This file defines a clause of [asks], the predicate that says what is
   assumed at the call on a term, for a [Let_cont] that is not recursive and
   whose handler is kept. It states two theorems about the clause, proved in
   SimplifyLetContKeptJoinContractClausesProofs.v. README.md explains the
   terms reading, model and Rocq text of Simplify, and says which join and
   which meet the file means.

   The clause is [let_cont_kept_join_asks_clause] of
   SimplifyLetContKeptJoinClausesSpec.v with two parts replaced, so that it
   names no analysis, which the binary join does not give: the contract of a
   join, [join_result_admits_uses], replaces [join_guarantees_on], and
   [target_good_of_contract] replaces [target_good]. The contract is proved
   for the n-way join, under the premises of [types_join_contract_sound]
   (SimplifyTypesJoinContractSpec.v), one of which, [meet_expanded_head_sound],
   the model's meet fails.

   - [let_cont_kept_join_contract_asks_gives_statement]: at the states that
     the calls of [list_of_record] reach from the starts ([record_states]),
     if each continuation held at a state keeps its reading at the states
     that [stays] relates to it, and [use_good] gives [good], the clause
     gives [let_cont_kept_asks_clause] (SimplifyLetContKeptClausesSpec.v).
     This gives the kept alternative of the premise on [asks] of
     [let_cont_both_down] (SimplifyLetContBothDownSpec.v).
   - [let_cont_kept_join_contract_asks_monotone_statement]: if the clause
     holds with [A], it holds with any [A'] that [A] implies. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Apply_cont_rewrite_id Continuation
  Downwards_acc Flambda Num_occurrences Or_unknown Simplified_expr
  Simplify_common.
From SimplifyAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec
  FlambdaModelJoinContractSpec FlambdaModelJoinContractExitsSpec.
From SimplifyAgainstModel Require Import SimplifyJoinDefineSpec
  SimplifyJoinUseEnvSpec SimplifyJoinHandlerNoJoinSpec.
From SimplifyAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToEndTraceSpec SimplifyLetContClausesSpec
  SimplifyLetContRecursiveClausesSpec SimplifyLetContKeptClausesSpec
  SimplifyLetContKeptJoinClausesSpec.
(* The names of the states, last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.
Local Abbreviation RIt := Simplify.decl.Apply_cont_rewrite_id.t.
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
(* 1. The parts of the clause of [asks], with the contract of a join        *)
(* ======================================================================== *)

(* The environment [target] meets the contract of a join of the environments
   made of the recorded uses ([join_result_admits_uses],
   FlambdaModelJoinContractSpec.v). [target_good_of_contract]
   (FlambdaModelJoinContractExitsSpec.v) asks [good] of every valuation of
   [target] that the contract gives, not only of those that agree with the
   definitions of an analysis. No statement of this folder gives
   [handler_env_joined_contract] of a run of the compiler. *)
Definition handler_env_joined_contract (good : good_type)
    (uses_of : uses_of_type) (tenv : Typing_env.t) (tr : body_trace)
    (o : lc_opening) (s0 : ocaml_state) (dacc0 : DAt)
    (target : Typing_env.t) : Prop :=
  exists (applications : list (Typing_env.t * list simple)) (ids : list RIt)
    (use_ms : list Typing_env.t) (avoid : list variable)
    (inputs : join_inputs RIt),
    (forall us : uses_type,
       uses_of s0 dacc0 (th_cont (bt_head tr)) us -> us = rev applications)
    /\ Forall (fun x => Typing_env.mem None tenv (Name_var x) = false)
         (lo_params o)
    /\ params_defined tenv (lo_params o) (map fst (lo_kinds o))
         (source inputs)
    /\ typing_env_well_formed (source inputs) = true
    /\ Forall2
         (fun application use_m =>
            use_made good (fst application) (lo_params o) (lo_kinds o)
              (snd application) use_m)
         applications use_ms
    /\ length ids = length use_ms
    /\ uses inputs = rev (combine ids use_ms)
    /\ join_result_admits_uses
         (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
         typing_env_invariant avoid inputs target
    /\ target_good_of_contract good use_good good (lo_params o)
         (rev applications) inputs target.

(* The conditions at the call on the handler, for a second trace [ht], are
   [kept_handler_join_asks] (SimplifyLetContKeptJoinClausesSpec.v) with
   [handler_env_joined_contract] in the place of [handler_env_joined]. Like
   [kept_handler_asks], they assume [accumulator_reads] of the handler's
   accumulator and [target], after three more functions of the text have run
   on the environment. *)
Definition kept_handler_join_contract_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) (s0 : ocaml_state) (dacc0 : DAt)
    (body'' : FlambdaTermLanguage.expr) (ht : handler_trace) : Prop :=
  exists (target : Typing_env.t) (metadata_h : Kc -> handler_metadata),
    (handler_env_joined_contract good uses_of tenv tr o s0 dacc0 target
     \/ handler_env_unjoined good uses_of tenv tr o s0 dacc0 target)
    /\ typing_env_kept tenv target
    /\ (forall sm : simple,
          Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
            tenv sm
          = true ->
          Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
            target sm
          = true)
    /\ reads (ht_u34 ht) (th_hexpr (bt_head tr)) (lo_handler o)
    /\ accumulator_reads (Rs (ht_u34 ht)) (ht_dacc_h ht) target
    /\ typing_env_fits target
    /\ (forall k : Kc, uses_of (ht_u34 ht) (ht_dacc_h ht) k [])
    /\ A (ht_u34 ht) (ht_dacc_h ht) target metadata_h
         (th_hexpr (bt_head tr)) (lo_handler o)
    /\ (forall k : Kc, held St s k -> metadata_h k = metadata_of k)
    /\ kept_after_handler_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv
         tr o s0 dacc0 body'' ht target metadata_h.

(* For every result of the body at which [down_post_at] holds, at a state
   with [ok] and [stays], the four conditions below hold, and
   [kept_handler_join_contract_asks] holds of each second trace from there.
   This is [kept_after_body_asks] (SimplifyLetContKeptClausesSpec.v) with
   [kept_handler_join_contract_asks] in the place of [kept_handler_asks]. *)
Definition kept_after_body_join_contract_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) : Prop :=
  let n := th_n (bt_head tr) in
  forall (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt)
    (body'' : FlambdaTermLanguage.expr),
    ok St s0 ->
    stays St (bt_t26 tr) s0 ->
    down_post_at St Rs Xs Ss Wks good uses_of kept (body_world tenv o)
      (bt_t26 tr) (bt_dacc_body tr) s0 dacc0 se0 body'' ->
    (* CR-someday mshinwell: These four conditions leave out runs in which
       [DA.are_lifting_conts] answers lifting out, [get_continuation_uses]
       answers [None], [Continuation.sort] answers a sort other than
       [Normal_or_exn], or the join answers a single inlinable use. *)
    not_lifting_at n dacc0 s0
    /\ uses_recorded_at tr n dacc0 se0 s0
    /\ sort_normal_at tr n dacc0 se0 s0
    /\ not_single_inlinable_at tr n dacc0 se0 s0
    /\ forall ht : handler_trace,
         head_from (hm_head (hp_mid (ht_prep ht))) n dacc0 se0 s0 ->
         kept_handler_trace_holds St tr ht ->
         handler_end_held St tr ht ->
         kept_handler_join_contract_asks St Rs Xs Ss Wks good uses_of kept
           reads A s dacc tenv metadata_of tr o s0 dacc0 body'' ht.

(* The conditions on a whole first trace are [kept_trace_asks] with
   [kept_after_body_join_contract_asks] in the place of
   [kept_after_body_asks]. *)
Definition kept_trace_join_contract_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (e_m : FlambdaTermLanguage.expr)
    (tr : body_trace) : Prop :=
  create_answers_record tr
  /\ create_non_recursive_answers_constructor tr
  (* CR-someday mshinwell: This clause leaves out a kept handler that is an
     exception handler. *)
  /\ th_is_exn (bt_head tr) = false
  /\ exists o : lc_opening,
       body_asks St Rs Xs covered uses_of reads A s tenv metadata_of e_m tr o
       /\ kept_after_body_join_contract_asks St Rs Xs Ss Wks good uses_of
            kept reads A s dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 2. The clause of [asks], with the contract of a join                     *)
(* ======================================================================== *)

(* The clause of [asks] is [let_cont_kept_asks_clause]
   (SimplifyLetContKeptClausesSpec.v) with [kept_trace_join_contract_asks]
   in the place of [kept_trace_asks]. *)
Definition let_cont_kept_join_contract_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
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
            (* CR-someday mshinwell: This leaves out runs in which
               [Replay_history.replay_continuation_mapping] answers
               [Replayed]. *)
            still_recording_from St c n s1
              (lc_term handler occurrences traps can_be_lifted)
            /\ forall tr : body_trace,
                 th_n (bt_head tr) = n ->
                 th_s1 (bt_head tr) = s1 ->
                 th_let_cont (bt_head tr)
                 = lc_term handler occurrences traps can_be_lifted ->
                 trace_holds St c tr ->
                 trace_end_held St c tr ->
                 kept_trace_join_contract_asks St Rs Xs Ss Wks good covered
                   uses_of kept reads A s dacc tenv metadata_of
                   (Let_cont_non_recursive k_m h_m body_m) tr).

(* ======================================================================== *)
(* 3. The statements                                                        *)
(* ======================================================================== *)

(* Under the premises below, the clause gives the kept clause: each exit of
   the body by the continuation admits [target], for every list of outer
   places that [outers_known] accepts. The proof uses
   [join_contract_of_uses_reversed_admits] and [handler_made_admits]. *)
Definition let_cont_kept_join_contract_asks_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type),
    let St := record_states starts in
    reading_follows St (fun s => cont_of (Xs s)) ->
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       use_good tenv statics valuation -> good tenv statics valuation) ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaTermLanguage.expr),
      let_cont_kept_join_contract_asks_clause St Rs Xs Ss Wks good covered
        uses_of kept reads A s dacc tenv metadata_of expr k_m h_m body_m ->
      let_cont_kept_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A s dacc tenv metadata_of expr k_m h_m body_m.

(* If the clause holds with [A], it holds with any [A'] that [A] implies. *)
Definition let_cont_kept_join_contract_asks_monotone_statement : Prop :=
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
      let_cont_kept_join_contract_asks_clause St Rs Xs Ss Wks good covered
        uses_of kept reads A s dacc tenv metadata_of expr k_m h_m body_m ->
      let_cont_kept_join_contract_asks_clause St Rs Xs Ss Wks good covered
        uses_of kept reads A' s dacc tenv metadata_of expr k_m h_m body_m.
