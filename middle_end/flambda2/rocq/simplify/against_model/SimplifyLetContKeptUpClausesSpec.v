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

(* This file defines the clause of [asks_up], the premise of the way up in
   the induction over a term (SimplifyExprInductionSpec.v), at a [Let_cont]
   that is not recursive and whose one handler is kept: the data of such a
   [Let_cont] ([let_cont_kept_data_of]) and what the clause asks of its
   rebuilding ([let_cont_kept_asks_up_clause]). The data of a term are what
   [term_data] (SimplifyExprFormsSpec.v) says of it. The choice admits three
   forms of data for a [Let_cont] that is not recursive; one side of
   [let_cont_kept_or_extra_asks_up_clause] asks both the kept data and this
   clause. The case of the induction is in SimplifyLetContKeptUpSpec.v.
   README.md explains the way up, the induction, the choice and reading.

   The data include [exits_admit] (FlambdaModelExitsSpec.v) for the body:
   from a [good] start under [tenv], in range and with closed static code, if
   the body exits by the continuation, the handler accepts the exit's values
   and binding the parameters to them succeeds, then a [good] start under the
   handler's environment [target] exists with those bindings.

   The clause asks what holds after each group of calls of the way up (a
   station), in the order of the Rocq text, for whatever the calls return.
   The handler is rebuilt under the answers of the [Let_cont]; a condition
   selects the branch where it stays; the body is rebuilt under
   [answers_kept_inside]; a condition selects the branch where the [Let_cont]
   is made; [up_kept_end_asks] says what is asked of it. The one theorem
   (SimplifyLetContKeptUpClausesProofs.v) says that the clause is monotone in
   [A], what is asked of the terms inside. *)

(* CR mshinwell: the clause [let_cont_kept_asks_up_clause], with
   [up_kept_handler_asks] and the two definitions before it, is a nest
   over the calls of the way up of a [Let_cont] that is not recursive
   and is kept (Simplify_let_cont_expr.v): the station
   [handler_station] of SimplifyLetContRebuildCallsSpec.v and the
   three stations and the two conditions of
   SimplifyLetContKeptRebuildCallsSpec.v, taken by name, in the order
   of the path of that text. It writes out no call of that text
   itself (the calls are in the stations, whose files have their own
   CR). ONE DEFINITION ([up_kept_end_asks]) names two functions of
   the text of the accumulator ([Upwards_acc.creation_dacc],
   [Upwards_acc.flow_result]), each in an equation. It is a predicate
   of these proofs, and no transcription of that text as a function.
   That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec
  FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.env.Upwards_acc.
From Simplify.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation Continuation_extra_params_and_args Cost_metrics
  Name_occurrences Rebuilt_expr Simplified_expr Upwards_acc Upwards_env.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelParamsDroppedSpec.
From SimplifyAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContKeptRebuildCallsSpec
  SimplifyLetContUpClausesSpec.
(* The files that name the states come last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation UAt := Simplify.decl.Upwards_acc.t.
Local Abbreviation UEt := Simplify.decl.Upwards_env.t.
Local Abbreviation REt := Simplify.decl.Rebuilt_expr.t.
Local Abbreviation NOt := Simplify.decl.Name_occurrences.t.
Local Abbreviation CMt := Simplify.decl.Cost_metrics.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation BPs := Simplify.decl.Bound_parameters.t.
Local Abbreviation EPAt :=
  Simplify.decl.Continuation_extra_params_and_args.t.
Local Abbreviation RIDs := Simplify.decl.Apply_cont_rewrite_id.Set_.t.
Local Abbreviation CHt := Simplify.decl.Rebuilt_expr.Continuation_handler.t.
Local Abbreviation asks_up_type :=
  (ocaml_state -> UAt -> Typing_env.t -> SEt -> FlambdaTermLanguage.expr -> Prop).

(* ======================================================================== *)
(* 1. The data of a [Let_cont] that is kept                                 *)
(* ======================================================================== *)

(* These are the data under the readings [X] of a state, given the data
   [D_h] of the handler's term and [D_b] of the body. The one handler is not
   recursive, is not an exception handler and does not have the mark of a
   single inlinable use; [D_h] and [D_b] hold; and [exits_admit] holds at the
   handler's environment [target], with [good] at both starts. *)
Definition let_cont_kept_data_of (X : expr_readings) (good : good_type)
    (D_h D_b : inner_data) (tenv : Typing_env.t) (k : continuation)
    (h : continuation_handler) (body : FlambdaTermLanguage.expr) (se : SEt)
    : Prop :=
  exists (rest : SEu.simplified_lets_and_let_conts_)
    (t : SEu.simplified_terminator_)
    (r : Simplify.decl.Removed_operations.t) (c at_unit_toplevel : bool)
    (cont : Kc) (params0 : BPs) (sh : SEt) (is_cold0 : bool)
    (epa0 iepa0 : EPAt) (rewrite_ids : RIDs)
    (original_invariant_params invariant_extra_params : BPs) (se_b : SEt)
    (target : Typing_env.t),
    (* CR-someday mshinwell: [let_cont_kept_data_of] leaves out a kept
       exception handler. No form of data of [the_work]
       (SimplifyExprCorrectSpec.v), and no statement of the way up in this
       folder, covers one. *)
    se_parts X se
    = (SEu.Simplified_let_cont
         (one_kept_handler at_unit_toplevel cont params0 sh is_cold0 epa0
            iepa0 rewrite_ids original_invariant_params
            invariant_extra_params)
         rest,
       t, r, c)
    /\ se_parts X se_b = (rest, t, r, c)
    /\ cont_of X cont = k
    /\ D_b tenv se_b
    /\ D_h target sh
    /\ exits_admit good good tenv body k (handler_params h)
         (handler_metadata_of h) target.

(* ======================================================================== *)
(* 2. The nest of the clause of [asks_up]                                   *)
(* ======================================================================== *)

(* The body is rebuilt under these answers. At an exit by [k] whose values
   the handler accepts, the rebuilt body must leave by [k] with the values
   that [mask] keeps ([None] keeps them all); at other exits by [k] every
   ending is permitted, and at other continuations the answers are [after].
   The handler's term is rebuilt under [after] itself. *)
Definition answers_kept_inside (k : continuation) (h : continuation_handler)
    (mask : option (list bool)) (after : answers) : answers :=
  answers_kept_at k (handler_metadata_of h) mask after.

(* What the clause asks at the end, at the state [x] where the calls of
   [kept_end_station] returned [re_e] and [uacc_e]: [x] has [ok], comes
   after [x0] and holds them; [uacc_e] has [acc_ok] and keeps the upwards
   environment, creation accumulator and flow result of [uacc]. Take
   readings [e_h'] of [re_h], a rebuilding of the handler's term under
   [target] and [after] ([rebuilt_under]), and [e_b'] of [re_b], with
   [uacc_names] of [uacc_h] at the free variables of [e_h'] and of [uacc_e0]
   at those of [e_b']. Then [re_e] has as reading the [Let_cont] of [k_m] and
   [e_b'] with a handler whose parameters are those that the mask keeps and
   whose term [handler'] is a rebuilding of the handler's term; [mask_fits],
   [metadata_kept] and [code_closed] of [e_b'] hold; and [uacc_names] holds
   of [uacc_e] at [names] and the free variables of that [Let_cont].
   [handler'] need not be [e_h']: the text puts lets and phantom bindings
   around the rebuilt handler and may mark it cold. *)
Definition up_kept_end_asks (St : states) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (acc_ok : ocaml_state -> UAt -> Prop) (s : ocaml_state) (uacc : UAt)
    (names : list variable) (k_m : continuation) (h_m : continuation_handler)
    (target : Typing_env.t) (after : answers) (mask : option (list bool))
    (v' : ocaml_state) (re_h : REt) (uacc_h : UAt) (x0 : ocaml_state)
    (re_b : REt) (uacc_e0 : UAt) (x : ocaml_state) (re_e : REt)
    (uacc_e : UAt) : Prop :=
  ok St x
  /\ stays St x0 x
  /\ held St x (re_e, uacc_e)
  /\ ue_of (Xs x) uacc_e = ue_of (Xs s) uacc
  /\ Simplify.env.Upwards_acc.creation_dacc (ua_text (Xs x) uacc_e)
     = Simplify.env.Upwards_acc.creation_dacc (ua_text (Xs s) uacc)
  /\ Simplify.env.Upwards_acc.flow_result (ua_text (Xs x) uacc_e)
     = Simplify.env.Upwards_acc.flow_result (ua_text (Xs s) uacc)
  /\ acc_ok x uacc_e
  /\ forall e_h' e_b' : FlambdaTermLanguage.expr,
       rebuilt_reads (Xs v') re_h e_h' ->
       rebuilt_under good target after (handler_term h_m) e_h' ->
       uacc_names (Xs v') (Us v') uacc_h
         ([] ++ free_variables_of_expr e_h') ->
       rebuilt_reads (Xs x0) re_b e_b' ->
       uacc_names (Xs x0) (Us x0) uacc_e0
         ([] ++ free_variables_of_expr e_b') ->
       (* CR-someday mshinwell: This form of the [Let_cont] made leaves out a
          rewrite that keeps an extra parameter: the handler made then has
          other parameters than those that a mask keeps of the handler's. *)
       exists (metadata' : handler_metadata) (handler' : FlambdaTermLanguage.expr),
         (* CR-someday mshinwell: The reading of [re_e] needs readings of the
            handler built by [Continuation_handler.create] and the expression
            built by [create_non_recursive_let_cont'] (the calls in
            SimplifyLetContKeptRebuildCallsSpec.v). No statement here gives
            those readings. *)
         rebuilt_reads (Xs x) re_e
           (Let_cont_non_recursive k_m
              (Handler (keep_all_or mask (handler_params h_m)) metadata'
                 handler')
              e_b')
         /\ mask_fits mask (handler_params h_m) handler'
         /\ metadata_kept mask (handler_metadata_of h_m) metadata'
         /\ rebuilt_under good target after (handler_term h_m) handler'
         /\ code_closed e_b' = true
         /\ uacc_names (Xs x) (Us x) uacc_e
              (names
               ++ free_variables_of_expr
                    (Let_cont_non_recursive k_m
                       (Handler (keep_all_or mask (handler_params h_m))
                          metadata' handler')
                       e_b')).

(* What the clause asks at the rebuilding of the body, at the state [w]
   where the calls of [kept_entry_station] returned [uacc_b2]. For some mask,
   [w] has [ok], comes after [v'] and holds what is given; the body is
   covered, has its data, and [A] holds of it; [uacc_b2] has [acc_ok],
   [uacc_names] at the empty list, and is related by [answers_of] to
   [answers_kept_inside] at the mask, at which [answers_ok] holds of the
   body. For every state [x0] with [ok] after [w], every result there that
   [up_post] allows, and every fuel [p], the clause asks [let_cont_made_at],
   and [up_kept_end_asks] of what the calls of [kept_end_station] return. *)
Definition up_kept_body_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaTermLanguage.expr) (target : Typing_env.t) (after : answers)
    (cont : Kc) (no1 : NOt) (cm1 : CMt) (ue1 : UEt) (se_b : SEt)
    (v' : ocaml_state) (re_h : REt) (uacc_h : UAt) (ch : CHt)
    (free_names2 : NOt) (cost : CMt) (w : ocaml_state) (uacc_b2 : UAt)
    : Prop :=
  exists mask : option (list bool),
    ok St w
    /\ stays St v' w
    /\ held St w (se_b, uacc_b2)
    /\ covered body_m
    /\ term_data (Rs w) (Xs w) (Ss w) (Wks w) good body_m tenv se_b
    /\ A w uacc_b2 tenv se_b body_m
    /\ acc_ok w uacc_b2
    /\ answers_of w uacc_b2 tenv (answers_kept_inside k_m h_m mask after)
    /\ answers_ok body_m (answers_kept_inside k_m h_m mask after)
    /\ uacc_names (Xs w) (Us w) uacc_b2 []
    /\ forall (x0 : ocaml_state) (re_b : REt) (uacc_e0 : UAt) (p : nat),
         ok St x0 ->
         stays St w x0 ->
         up_post St Xs Us good acc_ok
           (inside_world tenv (answers_kept_inside k_m h_m mask after)
              body_m)
           w se_b uacc_b2 x0 re_b uacc_e0 ->
         (* CR-someday mshinwell: [let_cont_made_at] leaves out a body in which
            the count of the continuation is zero, where the text keeps the body
            alone, and a body that [leaves_handler_test] accepts, where the text
            keeps the handler alone. *)
         let_cont_made_at cont re_b uacc_e0 p x0
         /\ forall (x : ocaml_state) (re_e : REt) (uacc_e : UAt),
              kept_end_station cont ch free_names2 cost no1 cm1 ue1 re_b
                uacc_e0 p x0 x re_e uacc_e ->
              up_kept_end_asks St Xs Us good acc_ok s uacc names k_m h_m
                target after mask v' re_h uacc_h x0 re_b uacc_e0 x re_e
                uacc_e.

(* What the clause asks at the rebuilding of the handler, at the state [v]
   where the calls of [handler_station] returned the cleared accumulator
   [uacc2]: [v] has [ok], comes after [s] and holds what is given; the
   handler's term is covered, has its data under [target], and [A] holds of
   it; [uacc2] has [acc_ok], [uacc_names] at the empty list, and is related
   by [answers_of] to [after], at which [answers_ok] holds of the handler's
   term. For every state [v'] with [ok] after [v], every result there that
   [up_post] allows, every fuel [m] and every answer of the calls of
   [entry_prefix_station], the clause asks [handler_stays_at], and
   [up_kept_body_asks] of what the calls of [kept_entry_station] return. *)
Definition up_kept_handler_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaTermLanguage.expr) (after : answers) (cont : Kc)
    (at_unit_toplevel : bool) (rewrite_ids : RIDs) (is_cold0 : bool)
    (no1 : NOt) (cm1 : CMt) (ue1 : UEt) (params : BPs) (epa : EPAt)
    (sh se_b : SEt) (target : Typing_env.t) (v : ocaml_state) (uacc2 : UAt)
    : Prop :=
  ok St v
  /\ stays St s v
  /\ held St v (sh, uacc2)
  /\ covered (handler_term h_m)
  /\ term_data (Rs v) (Xs v) (Ss v) (Wks v) good (handler_term h_m) target sh
  /\ A v uacc2 target sh (handler_term h_m)
  /\ acc_ok v uacc2
  /\ answers_of v uacc2 target after
  /\ answers_ok (handler_term h_m) after
  /\ uacc_names (Xs v) (Us v) uacc2 []
  /\ forall (v' : ocaml_state) (re_h : REt) (uacc_h : UAt) (m : nat)
       (rewrite : ACRu.t) (used : BPs) (handler3 : REt) (is_cold : bool)
       (cost : CMt) (ch : CHt) (free_names2 : NOt) (uacc5 : UAt)
       (uenv : UEt) (w20 : ocaml_state),
       ok St v' ->
       stays St v v' ->
       up_post St Xs Us good acc_ok
         (inside_world target after (handler_term h_m)) v sh uacc2 v' re_h
         uacc_h ->
       entry_prefix_station cont at_unit_toplevel rewrite_ids is_cold0
         params epa re_h uacc_h m v' rewrite used handler3 is_cold cost ch
         free_names2 uacc5 uenv w20 ->
       (* CR-someday mshinwell: [handler_stays_at] leaves out three kinds of
          rebuilt handler: one that is one application of a continuation, one
          that can be removed as invalid, and one for which
          [find_unique_continuation_handler] answers a continuation (the CR in
          [rebuild_let_cont_kept_calls_statement],
          SimplifyLetContKeptRebuildCallsSpec.v). *)
       handler_stays_at used handler3 free_names2 uacc5 uenv m w20
       /\ forall (w : ocaml_state) (uacc_b2 : UAt),
            kept_entry_station cont used handler3 is_cold free_names2 uacc5
              uenv m w20 w uacc_b2 ->
            up_kept_body_asks St Rs Xs Ss Wks Us good covered answers_of
              answers_ok acc_ok A s uacc tenv names k_m h_m body_m target
              after cont no1 cm1 ue1 se_b v' re_h uacc_h ch free_names2
              cost w uacc_b2.

(* ======================================================================== *)
(* 3. The clause of [asks_up]                                               *)
(* ======================================================================== *)

(* The clause of [asks_up] at a [Let_cont] that is not recursive and whose
   handler is kept; [A] is what is asked of the terms inside. It asks that
   code is closed in the body. Then it takes parts of the simplified
   expression of the form [one_kept_handler] whose continuation has the
   reading [k_m], data of the body under [tenv] and of the handler's term
   under an environment [target] at which [exits_admit] holds, answers
   [after] related to the accumulator by [answers_of] and satisfying
   [answers_ok] for the whole [Let_cont], a list [names] satisfying
   [uacc_names] for that accumulator, and a fuel [n]. Given [acc_ok] for the
   accumulator, it asks
   [up_kept_handler_asks] of what the calls of [handler_station] return. No
   statement of this folder gives this clause, or its final conditions
   [up_kept_end_asks], of a run of the compiler. *)
Definition let_cont_kept_asks_up_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
    (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaTermLanguage.expr) : Prop :=
  (* CR-someday mshinwell: This conjunct leaves out a [Let_cont] whose body
     holds code that is not closed ([code_closed], FlambdaBindersSpec.v). *)
  code_closed body_m = true
  /\ forall (rest : SEu.simplified_lets_and_let_conts_)
       (t : SEu.simplified_terminator_)
       (r : Simplify.decl.Removed_operations.t)
       (c at_unit_toplevel : bool) (cont : Kc) (params0 : BPs) (sh : SEt)
       (is_cold0 : bool) (epa0 iepa0 : EPAt) (rewrite_ids : RIDs)
       (original_invariant_params invariant_extra_params : BPs) (se_b : SEt)
       (target : Typing_env.t) (after : answers) (names : list variable)
       (n : nat) (no1 : NOt) (cm1 : CMt) (ue1 : UEt) (params : BPs)
       (epa : EPAt) (v : ocaml_state) (uacc2 : UAt),
       se_parts (Xs s) se
       = (SEu.Simplified_let_cont
            (one_kept_handler at_unit_toplevel cont params0 sh is_cold0 epa0
               iepa0 rewrite_ids original_invariant_params
               invariant_extra_params)
            rest,
          t, r, c) ->
       se_parts (Xs s) se_b = (rest, t, r, c) ->
       cont_of (Xs s) cont = k_m ->
       term_data (Rs s) (Xs s) (Ss s) (Wks s) good body_m tenv se_b ->
       term_data (Rs s) (Xs s) (Ss s) (Wks s) good (handler_term h_m) target
         sh ->
       exits_admit good good tenv body_m k_m (handler_params h_m)
         (handler_metadata_of h_m) target ->
       answers_of s uacc tenv after ->
       answers_ok (Let_cont_non_recursive k_m h_m body_m) after ->
       acc_ok s uacc ->
       uacc_names (Xs s) (Us s) uacc names ->
       handler_station uacc original_invariant_params params0 epa0 iepa0 n s
         no1 cm1 ue1 params epa v uacc2 ->
       up_kept_handler_asks St Rs Xs Ss Wks Us good covered answers_of
         answers_ok acc_ok A s uacc tenv names k_m h_m body_m after cont
         at_unit_toplevel rewrite_ids is_cold0 no1 cm1 ue1 params epa sh
         se_b target v uacc2.

(* If [A] implies [A'], the clause at [A] implies the clause at [A']: [A]
   occurs in it only at the handler and at the body, and only positively. *)
Definition let_cont_kept_asks_up_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A A' : asks_up_type),
    (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
       (e_m : FlambdaTermLanguage.expr),
       A s uacc tenv se e_m -> A' s uacc tenv se e_m) ->
    forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaTermLanguage.expr),
      let_cont_kept_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
        answers_ok acc_ok A s uacc tenv se k_m h_m body_m ->
      let_cont_kept_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
        answers_ok acc_ok A' s uacc tenv se k_m h_m body_m.
