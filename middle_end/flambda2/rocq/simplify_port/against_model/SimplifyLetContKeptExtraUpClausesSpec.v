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

(* THE CLAUSES OF THE WAY UP OF A [Let_cont] THAT IS NOT RECURSIVE AND
   IS KEPT, WITH EXTRA PARAMETERS, FOR THE INDUCTION OVER A TERM
   (SimplifyExprInductionSpec.v): the data of such a [Let_cont]
   ([let_cont_kept_extra_data_of]) and what it asks of its rebuilding
   ([let_cont_kept_extra_asks_up_clause]). Definitions and two
   statements; the proofs are in
   SimplifyLetContKeptExtraUpClausesProofs.v. The case of the
   induction at these clauses is stated in
   SimplifyLetContKeptExtraUpSpec.v.

   WHY. The clause of the kept form
   (SimplifyLetContKeptUpClausesSpec.v) asks that the handler made
   has the parameters that a mask keeps of the handler's, and its
   head says what that leaves out: a rewrite that keeps an extra
   parameter. The rules of the model for a handler that loses
   parameters and gains extra ones are those of
   FlambdaModelLetContExtraMaskedSpec.v
   ([let_cont_masked_rebuilt_statement]): two masks, the places of
   the parameters and of the extra parameters that stay, and what
   may be passed for the extra parameters. This clause is the kept
   one in the form of that rule.
   BY A COUNT ON THE STANDARD LIBRARY (the head of that file of the
   model has it; no file of this tree records the run): where
   the text puts a [Let] around the rebuilt handler of a handler
   that is not recursive (a binding of [lets_to_introduce]), the
   variable of the [Let] is most often an original parameter that
   the rewrite drops, bound to an extra parameter (over the standard
   library with the default flags, 1372 of 2054 such bindings; in
   665 more it is an extra parameter that the rebuilt handler has no
   more). THE DEFAULT FLAGS RUN THE BINARY JOIN AND THE MEET OF
   types/meet_and_join.ml, WHICH THE MODEL HAS NOT (README.md of
   this folder, at the words WHICH JOIN AND WHICH MEET). No count
   under the n-way join is given here.

   THE DATA ([let_cont_kept_extra_data_of]) are those of the kept form
   WITHOUT [exits_admit]: THE DATA SAY NOTHING OF THE EXITS OF THE
   BODY. The data of the kept form give them
   ([let_cont_kept_data_gives_extra_statement]).
   SO [exits_admit_masked] IS ASKED TWICE AND SHOWN NOWHERE: on the way
   down, at the environment under which the handler is simplified
   (SimplifyLetContKeptExtraClausesSpec.v: for the exits of the
   [Let_cont]); and here, on the way up, at an environment
   [target_up] (for the rule of the way up). Nothing is carried from
   the first to the second. The head of that file says by what it
   is meant to be discharged on the way down; on the way up, for
   the extra parameters that the way up adds, by rules of the model
   of which the model has a closed instance (below).

   THE CLAUSE OF [asks_up] IS THE NEST OF THE KEPT FORM, CHANGED AT THE
   REBUILDING OF THE BODY AND AT THE END.
   - AT THE REBUILDING OF THE BODY ([up_kept_extra_body_asks]): there
     are TWO MASKS, PLACES, EXTRA PARAMETERS [extra], WHAT MAY BE
     PASSED FOR THEM [passes] AND AN ENVIRONMENT [target_up] such
     that the body is rebuilt UNDER THE ANSWERS [answers_masked_at]
     of the model (at an exit by the continuation whose values the
     handler accepts, the rebuilt body leaves by it with the values
     that the first mask keeps and, at the places of the extra
     parameters that stay, those of some values that may be passed);
     EVERY EXIT OF THE BODY BY THE CONTINUATION ADMITS [target_up]
     with the parameters and all the extra parameters bound
     ([exits_admit_masked], at [good] on both sides); the answers of
     the [Let_cont] say the same with the parameters and the extra
     parameters bound ([answers_stable]); the places fit; no extra
     parameter is a parameter.
   - AT THE END ([up_kept_extra_end_asks]): the [Let_cont] made reads
     as the [Let_cont] of the continuation, a handler and the rebuilt
     body, where (1) the parameters of the handler are, at their
     places, those that the first mask keeps and the extra parameters
     that the second mask keeps; (2) the two masks fit the term of
     the handler made; (3) its metadata accept the values of an exit
     that the handler's accepted, with what may be passed at the
     places; (4) ITS TERM IS A REBUILDING OF THE HANDLER'S TERM UNDER
     [target_up] and the answers of the [Let_cont]; (5) code is
     closed in the rebuilt body.

   WHY [target_up] IS ANOTHER ENVIRONMENT THAN THE ONE OF THE DATA. The
   handler's term has its data, and is rebuilt, under the environment
   of the way down ([target]). The rule of the model judges the
   handler with ALL the extra parameters bound, and an extra
   parameter that the way up adds (an extra argument for an alias,
   from the result of the flow analysis) is no name of [target]. So
   the clause asks for an environment of which [exits_admit_masked]
   holds and under which the handler made, with the lets that the
   text puts around it, is a rebuilding of the handler's term; it
   is told that what the rebuilding of the handler handed back is
   one under [target]. The rule of the model
   ([let_cont_masked_rebuilt_statement]) needs only some environment
   under which every entry starts.

   WHAT THIS DOES NOT GIVE. This clause alone shows nothing more of a
   run. THREE THINGS ARE OWED BY OTHERS before a run is had:
   (1) THE LEAF: no theorem of an [Apply_cont] of Simplify gives the
       relation of the accumulator to [answers_masked_at] for a
       rewrite that adds an argument. The model's leaf is
       [apply_cont_masked_at_statement]; no file that this one is
       compiled against names it but the two files of the model.
   (2) WHO THE EXTRA PARAMETERS ARE AND WHAT MAY BE PASSED FOR THEM:
       the decisions of unboxing; the extra arguments for aliases;
       the parameters that a join adds.
   (3) THAT THE HANDLER MADE, WITH ITS LETS, IS A REBUILDING UNDER
       [target_up]: rules of the model for a let put around a
       handler (FlambdaModelLetAddedSpec.v) and for an environment
       that knows more. The model has a closed instance of the
       class of an alias
       (FlambdaModelLetContExtraMaskedInstance.v). Neither file is
       among those that this one is compiled against.

   WHAT THE CLAUSE TAKES AND DOES NOT SHOW. Each is asked of the calls
   of the run from the outer state, or of the model; none is shown
   of a run of the compiler here:
   - what the head of SimplifyLetContKeptUpClausesSpec.v lists: the
     two conditions that select the branch, every reading of an
     accumulator along the path, [answers_ok] of the two terms
     inside, the data at the later states, the names;
   - THAT THE ACCUMULATOR GIVEN TO THE BODY'S REBUILDING IS RELATED TO
     THE ANSWERS OF THE BODY ([answers_of] at [answers_masked_at]):
     (1) above;
   - [exits_admit_masked] at [target_up], and the two properties of
     the extra parameters and the places: OF THE MODEL, and owed by
     who says which the extra parameters are and what may be passed:
     (2) above;
   - that the answers of the [Let_cont] are stable at the parameters
     with the extra parameters: ASKED. [answers_ok] of the one
     choice gives stability at each list that the term binds (the
     parameters of a handler; the variable of a [Let]), and nothing
     here makes of that the stability at the parameters with the
     extra parameters;
   - THE FIVE THINGS OF THE [Let_cont] MADE, above all its fourth,
     which is (3) above: CONDITIONS TO BE DISCHARGED.

   NOT COVERED: an exception handler that is kept; a handler made
   whose parameters are in another order than the places give; what
   the head of FlambdaModelLetContExtraMaskedSpec.v leaves outside.

   This file names functions of the Rocq text of Simplify and writes
   out none of them.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation Continuation_extra_params_and_args Cost_metrics
  Name_occurrences Rebuilt_expr Simplified_expr Upwards_acc Upwards_env.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelParamsDroppedSpec FlambdaModelLetContExtraSpec
  FlambdaModelLetContExtraMaskedSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContKeptRebuildCallsSpec
  SimplifyLetContUpClausesSpec SimplifyLetContKeptUpClausesSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation UAt := SimplifyPort.decl.Upwards_acc.t.
Local Abbreviation UEt := SimplifyPort.decl.Upwards_env.t.
Local Abbreviation REt := SimplifyPort.decl.Rebuilt_expr.t.
Local Abbreviation NOt := SimplifyPort.decl.Name_occurrences.t.
Local Abbreviation CMt := SimplifyPort.decl.Cost_metrics.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation BPs := SimplifyPort.decl.Bound_parameters.t.
Local Abbreviation EPAt :=
  SimplifyPort.decl.Continuation_extra_params_and_args.t.
Local Abbreviation RIDs := SimplifyPort.decl.Apply_cont_rewrite_id.Set_.t.
Local Abbreviation CHt := SimplifyPort.decl.Rebuilt_expr.Continuation_handler.t.
Local Abbreviation asks_up_type :=
  (ocaml_state -> UAt -> Typing_env.t -> SEt -> FlambdaModel.expr -> Prop).
Local Abbreviation passes_type :=
  (env -> exit_world -> list value -> Prop).

(* ======================================================================== *)
(* 1. The data of a [Let_cont] that is kept, with extra parameters          *)
(* ======================================================================== *)

(* THE DATA, under the readings [X] of a state, given the data [D_h] of
   the handler's term and [D_b] of the body: as
   [let_cont_kept_data_of] (SimplifyLetContKeptUpClausesSpec.v)
   WITHOUT ITS LAST PART. The simplified expression reads as a
   [Let_cont] of one handler that is not recursive, without the mark
   "a single inlinable use", and the rest; the continuation of the
   handler reads as the continuation of the term; an expression that
   reads as the rest has the data of the body; the simplified handler
   has the data of the handler's term under some environment. NOTHING
   IS SAID OF THE EXITS OF THE BODY: the clause of the way up asks
   what it takes of them. *)
Definition let_cont_kept_extra_data_of (X : expr_readings)
    (D_h D_b : inner_data) (tenv : Typing_env.t) (k : continuation)
    (se : SEt) : Prop :=
  exists (rest : SEu.simplified_lets_and_let_conts_)
    (t : SEu.simplified_terminator_)
    (r : SimplifyPort.decl.Removed_operations.t) (c at_unit_toplevel : bool)
    (cont : Kc) (params0 : BPs) (sh : SEt) (is_cold0 : bool)
    (epa0 iepa0 : EPAt) (rewrite_ids : RIDs)
    (original_invariant_params invariant_extra_params : BPs) (se_b : SEt)
    (target : Typing_env.t),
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

(* THE DATA OF THE KEPT FORM GIVE THESE. *)
Definition let_cont_kept_data_gives_extra_statement : Prop :=
  forall (X : expr_readings) (good : good_type) (D_h D_b : inner_data)
    (tenv : Typing_env.t) (k : continuation) (h : continuation_handler)
    (body : FlambdaModel.expr) (se : SEt),
    let_cont_kept_data_of X good D_h D_b tenv k h body se ->
    let_cont_kept_extra_data_of X D_h D_b tenv k se.

(* ======================================================================== *)
(* 2. The nest of the clause of [asks_up]                                   *)
(* ======================================================================== *)

(* THE ANSWERS UNDER WHICH THE BODY IS REBUILT: those of the
   [Let_cont], but for the exits by its continuation, where the model's
   [answers_masked_at] (FlambdaModelLetContExtraMaskedSpec.v) says
   that the rebuilt body leaves by it with the values that the mask
   keeps and, at the places of the extra parameters that stay, those
   of some values of all the extra parameters that may be passed
   (where the handler accepts the values). THE HANDLER'S TERM IS
   REBUILT UNDER THE ANSWERS OF THE [Let_cont] ITSELF. *)
Definition answers_masked_inside (k : continuation) (h : continuation_handler)
    (mask : option (list bool)) (places : list bool)
    (extra_mask : option (list bool)) (passes : passes_type)
    (after : answers) : answers :=
  answers_masked_at k (handler_metadata_of h) mask places extra_mask passes
    after.

(* AT THE END, at the state [x] where the calls of the end returned the
   [Let_cont] made [re_e] and the accumulator [uacc_e]; the handler's
   rebuilding handed [re_h] and [uacc_h] at the state [v'], the
   body's handed [re_b] and [uacc_e0] at the state [x0]. As
   [up_kept_end_asks] of SimplifyLetContKeptUpClausesSpec.v, but of
   THE [Let_cont] OF THE MODEL'S RULE WITH EXTRA PARAMETERS: for every
   term that the rebuilt handler read as, a rebuilding of the
   handler's term under [target] and the answers of the [Let_cont]
   with which the accumulator had the names, and every term that the
   rebuilt body read as with which the accumulator had the names,
   [re_e] reads at [x] as the [Let_cont] of the continuation, a
   handler and that body, where: THE PARAMETERS OF THE HANDLER ARE, AT
   THEIR PLACES, THOSE THAT THE FIRST MASK KEEPS AND THE EXTRA
   PARAMETERS THAT THE SECOND MASK KEEPS; the two masks fit the
   handler's term ([mask_fits]); the metadata of the handler made
   accept the values of an exit that the handler's accepted, with
   what may be passed at the places; ITS TERM IS A REBUILDING OF THE
   HANDLER'S TERM UNDER [target_up] and the answers of the
   [Let_cont]; code is closed in the rebuilt body; and the
   accumulator has the names given with those of the [Let_cont]. *)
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
  /\ SimplifyPort.env.Upwards_acc.creation_dacc (ua_text (Xs x) uacc_e)
     = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text (Xs s) uacc)
  /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text (Xs x) uacc_e)
     = SimplifyPort.env.Upwards_acc.flow_result (ua_text (Xs s) uacc)
  /\ acc_ok x uacc_e
  /\ forall e_h' e_b' : FlambdaModel.expr,
       rebuilt_reads (Xs v') re_h e_h' ->
       rebuilt_under good target after (handler_term h_m) e_h' ->
       uacc_names (Xs v') (Us v') uacc_h
         ([] ++ free_variables_of_expr e_h') ->
       rebuilt_reads (Xs x0) re_b e_b' ->
       uacc_names (Xs x0) (Us x0) uacc_e0
         ([] ++ free_variables_of_expr e_b') ->
       exists (metadata' : handler_metadata) (handler' : FlambdaModel.expr),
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

(* AT THE REBUILDING OF THE BODY, at the state [w] where the calls
   after the handler's rebuilding returned the accumulator [uacc_b2],
   in which the text has entered the continuation as not inlinable.
   THERE ARE TWO MASKS, PLACES, EXTRA PARAMETERS, WHAT MAY BE PASSED FOR
   THEM AND AN ENVIRONMENT [target_up] such that: what
   [up_kept_body_asks] of SimplifyLetContKeptUpClausesSpec.v says
   holds, at the answers [answers_masked_inside]; EVERY EXIT OF THE
   BODY BY THE CONTINUATION ADMITS [target_up] WITH THE PARAMETERS AND
   THE EXTRA PARAMETERS BOUND (the model's [exits_admit_masked], at
   [good] on both sides); the answers of the [Let_cont] say the same
   with the parameters and the extra parameters bound
   ([answers_stable]); the places are those of the parameters and of
   the extra parameters that stay ([places_fit]); no extra parameter
   is a parameter; and at whatever the body's [up_post] hands, at
   every fuel: THE [Let_cont] IS MADE (a condition that selects a
   branch), and [up_kept_extra_end_asks] of what the calls of the end
   return. *)
Definition up_kept_extra_body_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaModel.expr) (target : Typing_env.t) (after : answers)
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
         let_cont_made_at cont re_b uacc_e0 p x0
         /\ forall (x : ocaml_state) (re_e : REt) (uacc_e : UAt),
              kept_end_station cont ch free_names2 cost no1 cm1 ue1 re_b
                uacc_e0 p x0 x re_e uacc_e ->
              up_kept_extra_end_asks St Xs Us good acc_ok s uacc names k_m
                h_m target target_up after extra passes mask places
                extra_mask v' re_h uacc_h x0 re_b uacc_e0 x re_e uacc_e.

(* AT THE REBUILDING OF THE HANDLER, at the state [v] where the first
   calls returned the cleared accumulator [uacc2]:
   [up_kept_handler_asks] of SimplifyLetContKeptUpClausesSpec.v, with
   [up_kept_extra_body_asks] in the place of [up_kept_body_asks]. *)
Definition up_kept_extra_handler_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaModel.expr) (after : answers) (cont : Kc)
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

(* THE CLAUSE OF [asks_up] AT A [Let_cont] THAT IS NOT RECURSIVE AND IS
   KEPT, WITH EXTRA PARAMETERS; [A] is what the terms inside ask. As
   [let_cont_kept_asks_up_clause] of
   SimplifyLetContKeptUpClausesSpec.v, but NOTHING IS SUPPOSED OF THE
   EXITS OF THE BODY: code is closed in the body; and for every parts
   that the simplified expression reads as (one handler without the
   mark), with the data of the two terms inside, every answers and
   names that the outer call may be given with the accumulator, and
   every fuel: [up_kept_extra_handler_asks] of what the first calls
   return. *)
Definition let_cont_kept_extra_asks_up_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
    (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaModel.expr) : Prop :=
  code_closed body_m = true
  /\ forall (rest : SEu.simplified_lets_and_let_conts_)
       (t : SEu.simplified_terminator_)
       (r : SimplifyPort.decl.Removed_operations.t)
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

(* THE CLAUSE GIVES MORE OF A LARGER [A]: [A] occurs in it at the handler and
   at the body only, and only positively, not in an implication antecedent. *)
Definition let_cont_kept_extra_asks_up_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A A' : asks_up_type),
    (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
       (e_m : FlambdaModel.expr),
       A s uacc tenv se e_m -> A' s uacc tenv se e_m) ->
    forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaModel.expr),
      let_cont_kept_extra_asks_up_clause St Rs Xs Ss Wks Us good covered
        answers_of answers_ok acc_ok A s uacc tenv se k_m h_m body_m ->
      let_cont_kept_extra_asks_up_clause St Rs Xs Ss Wks Us good covered
        answers_of answers_ok acc_ok A' s uacc tenv se k_m h_m body_m.
