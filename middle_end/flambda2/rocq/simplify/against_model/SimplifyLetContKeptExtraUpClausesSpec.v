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

(* CR mshinwell: the clause [let_cont_kept_extra_asks_up_clause], with
   [up_kept_extra_handler_asks] and the two definitions before it, is
   a nest over the calls of the way up of a [Let_cont] that is not
   recursive and is kept (Simplify_let_cont_expr.v): the station
   [handler_station] of SimplifyLetContRebuildCallsSpec.v and the
   three stations and the two conditions of
   SimplifyLetContKeptRebuildCallsSpec.v, taken by name, in the order
   of the path of that text. It writes out no call of that text
   itself (the calls are in the stations, whose files have their own
   CR). ONE DEFINITION ([up_kept_extra_end_asks]) names two functions
   of the text of the accumulator ([Upwards_acc.creation_dacc],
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

(* This file defines the clauses of the way up (Simplify's upward pass) for a
   [Let_cont] that is not recursive and whose handler is kept and may gain
   extra parameters, for the induction of SimplifyExprInductionSpec.v. They
   are the data of such a [Let_cont] ([let_cont_kept_extra_data_of]) and what
   is asked of its rebuilding ([let_cont_kept_extra_asks_up_clause]). The
   case of the induction at these clauses is in
   SimplifyLetContKeptExtraUpSpec.v. README.md explains the terms reading,
   model and Rocq text of Simplify.

   The kept clause (SimplifyLetContKeptUpClausesSpec.v) asks that the handler
   made has the parameters that a mask keeps of the handler's. This clause
   follows instead the model's rule for a handler that loses parameters and
   gains extra ones ([let_cont_masked_rebuilt_statement],
   FlambdaModelLetContExtraMaskedSpec.v), with two masks, the places of the
   parameters and extra parameters that stay, and what may be passed for the
   extra ones. At the rebuilding of the body it asks [exits_admit_masked] at
   some environment [target_up], and at the end it asks that the term of the
   handler made is a rebuilding of the handler's term under [target_up].
   [target_up] need not be [target], the environment under which the
   handler's term has its data on the way down.

   The file states that the data of the kept form give these data, and that
   if [A] implies [A'], the clause at [A] implies the clause at [A']. The
   proofs are in SimplifyLetContKeptExtraUpClausesProofs.v. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.env.Upwards_acc.
From Simplify.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation Continuation_extra_params_and_args Cost_metrics
  Name_occurrences Rebuilt_expr Simplified_expr Upwards_acc Upwards_env.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelParamsDroppedSpec FlambdaModelLetContExtraSpec
  FlambdaModelLetContExtraMaskedSpec.
From SimplifyAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContKeptRebuildCallsSpec
  SimplifyLetContUpClausesSpec SimplifyLetContKeptUpClausesSpec.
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
Local Abbreviation passes_type :=
  (env -> exit_world -> list value -> Prop).

(* ======================================================================== *)
(* 1. The data of a [Let_cont] that is kept, with extra parameters          *)
(* ======================================================================== *)

(* The data under the readings [X] of a state, given the data [D_h] of the
   handler's term and [D_b] of the body: [let_cont_kept_data_of]
   (SimplifyLetContKeptUpClausesSpec.v) without [exits_admit]. *)
Definition let_cont_kept_extra_data_of (X : expr_readings)
    (D_h D_b : inner_data) (tenv : Typing_env.t) (k : continuation)
    (se : SEt) : Prop :=
  exists (rest : SEu.simplified_lets_and_let_conts_)
    (t : SEu.simplified_terminator_)
    (r : Simplify.decl.Removed_operations.t) (c at_unit_toplevel : bool)
    (cont : Kc) (params0 : BPs) (sh : SEt) (is_cold0 : bool)
    (epa0 iepa0 : EPAt) (rewrite_ids : RIDs)
    (original_invariant_params invariant_extra_params : BPs) (se_b : SEt)
    (target : Typing_env.t),
    (* CR-someday mshinwell: The form [one_kept_handler]
       (SimplifyLetContKeptRebuildCallsSpec.v) leaves out a kept handler
       that is an exception handler. *)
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
    /\ D_h target sh.

(* The data of the kept form give these data. *)
Definition let_cont_kept_data_gives_extra_statement : Prop :=
  forall (X : expr_readings) (good : good_type) (D_h D_b : inner_data)
    (tenv : Typing_env.t) (k : continuation) (h : continuation_handler)
    (body : FlambdaTermLanguage.expr) (se : SEt),
    let_cont_kept_data_of X good D_h D_b tenv k h body se ->
    let_cont_kept_extra_data_of X D_h D_b tenv k se.

(* ======================================================================== *)
(* 2. The nest of the clause of [asks_up]                                   *)
(* ======================================================================== *)

(* The answers under which the body is rebuilt: those of the [Let_cont],
   changed at the exits by its continuation by [answers_masked_at]
   (FlambdaModelLetContExtraMaskedSpec.v). *)
Definition answers_masked_inside (k : continuation) (h : continuation_handler)
    (mask : option (list bool)) (places : list bool)
    (extra_mask : option (list bool)) (passes : passes_type)
    (after : answers) : answers :=
  answers_masked_at k (handler_metadata_of h) mask places extra_mask passes
    after.

(* If the handler and body accumulators record the free names of the
   corresponding term readings and the handler reading is a rebuilding under
   [target], [re_e] must have a reading with the kept parameters at [places]
   and a handler rebuilt under [target_up]. No statement of this folder shows
   that the handler that the compiler makes, with its added bindings, is a
   rebuilding under [target_up]. *)
Definition up_kept_extra_end_asks (St : states)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (good : good_type) (acc_ok : ocaml_state -> UAt -> Prop)
    (s : ocaml_state) (uacc : UAt) (names : list variable)
    (k_m : continuation) (h_m : continuation_handler)
    (target target_up : Typing_env.t) (after : answers)
    (extra : list variable) (passes : passes_type)
    (mask : option (list bool)) (places : list bool)
    (extra_mask : option (list bool)) (v' : ocaml_state) (re_h : REt)
    (uacc_h : UAt) (x0 : ocaml_state) (re_b : REt) (uacc_e0 : UAt)
    (x : ocaml_state) (re_e : REt) (uacc_e : UAt) : Prop :=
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
       exists (metadata' : handler_metadata) (handler' : FlambdaTermLanguage.expr),
         (* CR-someday mshinwell: This form leaves out a handler made whose
            parameters are in another order than [places] gives. *)
         rebuilt_reads (Xs x) re_e
           (Let_cont_non_recursive k_m
              (Handler
                 (at_places places (keep_all_or mask (handler_params h_m))
                    (keep_all_or extra_mask extra))
                 metadata' handler')
              e_b')
         /\ mask_fits mask (handler_params h_m) handler'
         /\ mask_fits extra_mask extra handler'
         /\ (forall (vars : env) (w : exit_world) (extras : list value),
               accepts (handler_metadata_of h_m) w ->
               passes vars w extras ->
               accepts metadata'
                 (world_at_places mask places (keep_all_or extra_mask extras)
                    w))
         /\ rebuilt_under good target_up after (handler_term h_m) handler'
         /\ code_closed e_b' = true
         /\ uacc_names (Xs x) (Us x) uacc_e
              (names
               ++ free_variables_of_expr
                    (Let_cont_non_recursive k_m
                       (Handler
                          (at_places places
                             (keep_all_or mask (handler_params h_m))
                             (keep_all_or extra_mask extra))
                          metadata' handler')
                       e_b')).

(* What the clause asks at the rebuilding of the body, at the state [w] where
   the calls after the handler's rebuilding returned [uacc_b2]: there are
   masks, places, extra parameters [extra], a predicate [passes] specifying
   which values may be passed for a given start environment and exit and an
   environment [target_up] such that [up_kept_body_asks] holds at
   [answers_masked_inside], with [up_kept_extra_end_asks] in place of
   [up_kept_end_asks], and four conditions on them hold, the first
   [exits_admit_masked] at [target_up]. No statement of this folder gives, of
   a run of the compiler, the relation of [uacc_b2] to the masked answers,
   [exits_admit_masked] at [target_up], or [answers_stable] at the parameters
   with [extra]. *)
(* CR-someday mshinwell: [up_kept_extra_body_asks] does not say which extra
   parameters for aliases the way up adds, nor which values are passed for
   them. *)
Definition up_kept_extra_body_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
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
  exists (mask : option (list bool)) (places : list bool)
    (extra_mask : option (list bool)) (extra : list variable)
    (passes : passes_type) (target_up : Typing_env.t),
    ok St w
    /\ stays St v' w
    /\ held St w (se_b, uacc_b2)
    /\ covered body_m
    /\ term_data (Rs w) (Xs w) (Ss w) (Wks w) good body_m tenv se_b
    /\ A w uacc_b2 tenv se_b body_m
    /\ acc_ok w uacc_b2
    /\ answers_of w uacc_b2 tenv
         (answers_masked_inside k_m h_m mask places extra_mask passes after)
    /\ answers_ok body_m
         (answers_masked_inside k_m h_m mask places extra_mask passes after)
    /\ uacc_names (Xs w) (Us w) uacc_b2 []
    /\ exits_admit_masked good good tenv body_m k_m (handler_params h_m)
         (handler_metadata_of h_m) (handler_term h_m) extra passes target_up
    /\ answers_stable (handler_params h_m ++ extra) after
    /\ places_fit places (length (keep_all_or mask (handler_params h_m)))
         (length (keep_all_or extra_mask extra))
    /\ (forall z : variable, In z extra -> ~ In z (handler_params h_m))
    /\ forall (x0 : ocaml_state) (re_b : REt) (uacc_e0 : UAt) (p : nat),
         ok St x0 ->
         stays St w x0 ->
         up_post St Xs Us good acc_ok
           (inside_world tenv
              (answers_masked_inside k_m h_m mask places extra_mask passes
                 after)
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
              up_kept_extra_end_asks St Xs Us good acc_ok s uacc names k_m
                h_m target target_up after extra passes mask places
                extra_mask v' re_h uacc_h x0 re_b uacc_e0 x re_e uacc_e.

(* At the rebuilding of the handler, at the state [v] where the first calls
   returned the cleared accumulator [uacc2]: [up_kept_handler_asks]
   (SimplifyLetContKeptUpClausesSpec.v) with [up_kept_extra_body_asks] in
   place of [up_kept_body_asks]. *)
Definition up_kept_extra_handler_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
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
            up_kept_extra_body_asks St Rs Xs Ss Wks Us good covered
              answers_of answers_ok acc_ok A s uacc tenv names k_m h_m
              body_m target after cont no1 cm1 ue1 se_b v' re_h uacc_h ch
              free_names2 cost w uacc_b2.

(* ======================================================================== *)
(* 3. The clause of [asks_up]                                               *)
(* ======================================================================== *)

(* The clause; [A] is what is asked of the terms inside. It is
   [let_cont_kept_asks_up_clause] (SimplifyLetContKeptUpClausesSpec.v)
   with nothing assumed of the exits of the body, and with
   [up_kept_extra_handler_asks] in place of [up_kept_handler_asks]. No
   statement of this folder gives this clause of a run of the compiler. *)
Definition let_cont_kept_extra_asks_up_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
    (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaTermLanguage.expr) : Prop :=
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
       answers_of s uacc tenv after ->
       answers_ok (Let_cont_non_recursive k_m h_m body_m) after ->
       acc_ok s uacc ->
       uacc_names (Xs s) (Us s) uacc names ->
       handler_station uacc original_invariant_params params0 epa0 iepa0 n s
         no1 cm1 ue1 params epa v uacc2 ->
       up_kept_extra_handler_asks St Rs Xs Ss Wks Us good covered answers_of
         answers_ok acc_ok A s uacc tenv names k_m h_m body_m after cont
         at_unit_toplevel rewrite_ids is_cold0 no1 cm1 ue1 params epa sh
         se_b target v uacc2.

(* If [A] implies [A'], the clause at [A] implies the clause at [A']: [A]
   occurs in it only at the handler and at the body, and only positively. *)
Definition let_cont_kept_extra_asks_up_monotone_statement : Prop :=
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
      let_cont_kept_extra_asks_up_clause St Rs Xs Ss Wks Us good covered
        answers_of answers_ok acc_ok A s uacc tenv se k_m h_m body_m ->
      let_cont_kept_extra_asks_up_clause St Rs Xs Ss Wks Us good covered
        answers_of answers_ok acc_ok A' s uacc tenv se k_m h_m body_m.
