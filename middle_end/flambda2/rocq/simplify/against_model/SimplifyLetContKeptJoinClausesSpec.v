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

(* CR mshinwell: the clause [let_cont_kept_join_asks_clause], with
   [kept_trace_join_asks] and the two definitions of the nest before
   it ([kept_handler_join_asks], [kept_after_body_join_asks]), is a
   nest over the way of the text of [simplify_let_cont]
   (Simplify_let_cont_expr.v): the call [Expr.descr], then the three
   traces of the files SimplifyLetContToBodyTraceSpec.v,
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

(* THE CLAUSE OF THE WAY DOWN OF A [Let_cont] THAT IS NOT RECURSIVE AND
   WHOSE HANDLER IS KEPT, WITH THE ENVIRONMENT OF THE HANDLER SAID AS
   THE STATEMENT OF [compute_handler_env] CONCLUDES IT. Definitions
   and two statements; the proofs are in
   SimplifyLetContKeptJoinClausesProofs.v.

   WHY. [let_cont_kept_asks_clause] (SimplifyLetContKeptClausesSpec.v)
   asks, at the call on the handler, [exits_admit] of the exits of
   the body at the environment of the handler. The clause here asks
   in its place what is to be had of the call of
   [Join_points.compute_handler_env]: the environment IS THE TARGET OF
   A JOIN of the environments made of the uses ([handler_env_joined])
   OR IS MADE WITH NO JOIN ([handler_env_unjoined]). The rest of the
   nest is that of the kept clause.

   WHAT IS STATED.
   1. [let_cont_kept_join_asks_gives_statement]: at the states of
      record, where the reading of a continuation held follows the
      states and [use_good] gives [good], THE CLAUSE HERE GIVES
      [let_cont_kept_asks_clause]. So a choice whose arm of [asks] at
      such a [Let_cont] gives this clause (or the clause of the
      inlined form) has the case of the way down by
      [let_cont_both_down] (SimplifyLetContBothDownSpec.v).
   2. [let_cont_kept_join_asks_monotone_statement].

   WHAT IS THEN SHOWN, AND WHAT STAYS ASKED. SHOWN, by 1: the
   [exits_admit] that the kept clause asks, for every list of outer
   places, from the exits that the body's [down_post] has. ASKED IN
   ITS PLACE, of the run, and shown by nothing here:
   - what [uses_of] says is recorded for the continuation made is
     the applications (in the reverse order of the list given to
     the join, where a join is made);
   - the environment of the outer call knows no parameter;
   - WITH A JOIN: the source is the environment of the outer call
     with the parameters defined, and is well formed; the
     environment for each application is made of it ([use_made]);
     the inputs of the model's join have that source and those uses
     with their identifiers; THE GUARANTEE OF THE JOIN
     ([join_guarantees_on], one named premise in the model's form);
     and [target_good] at [good];
   - WITH NO JOIN: [handler_made]; and that a valuation that is
     [good] at the environment of an application has [use_good] at
     the environment of the outer call.
   [params_defined], [use_made] and [handler_made] are what the
   statement of [compute_handler_env] concludes
   (SimplifyJoinHandlerJoinSpec.v), of the environment that the
   answer of the join reads as. NOTHING HERE APPLIES THAT STATEMENT.
   And between the answer of the join and the call on the handler
   the text calls three more functions on the environment
   ([DE.with_code_age_relation], [DE.bump_current_level_scope],
   [Unbox_continuation_params.make_decisions]) and puts it in the
   accumulator. THAT THE ACCUMULATOR OF THE HANDLER'S CALL READS AS
   THAT SAME [target] STAYS ASKED, as in the kept clause.
   STILL ASKED AS IN THE KEPT CLAUSE: the eight conditions that
   select the branch; that [target] keeps the environment of the
   outer call; every reading; the data at the end.

   WHICH JOIN: the head of SimplifyLetContKeptJoinSpec.v. The
   guarantee of the join is proved for the n-way join, under its
   premises; the binary join, which is the default, is not
   modelled. The side with no join does not depend on it.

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
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Apply_cont_rewrite_id Continuation
  Downwards_acc Flambda Num_occurrences Or_unknown Simplified_expr
  Simplify_common.
From SimplifyPortAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyJoinDefineSpec
  SimplifyJoinUseEnvSpec SimplifyJoinHandlerNoJoinSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToEndTraceSpec SimplifyLetContClausesSpec
  SimplifyLetContRecursiveClausesSpec SimplifyLetContKeptClausesSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation FlE := SimplifyPort.decl.Flambda.Expr.t.
Local Abbreviation RIt := SimplifyPort.decl.Apply_cont_rewrite_id.t.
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
(* 1. The nest of the clause of [asks], with the join                       *)
(* ======================================================================== *)

(* THE ENVIRONMENT OF THE HANDLER IS THE TARGET OF A JOIN OF THE
   ENVIRONMENTS MADE OF THE USES, after the body handed [s0], [dacc0].
   For the applications of the continuation (an environment and
   arguments each, in the order of the compiler's list of uses), an
   identifier and an environment for each, and inputs and an analysis
   of the model's join:
   - WHATEVER [uses_of] SAYS IS RECORDED FOR THE CONTINUATION MADE, in
     the accumulator handed, IS THOSE APPLICATIONS IN THE REVERSE
     ORDER;
   - the environment of the outer call knows no parameter;
   - the source of the inputs is that environment with the parameters
     defined ([params_defined]) and is well formed;
   - the environment for each application is made of it
     ([use_made]);
   - the uses of the inputs are those environments with their
     identifiers, in the reverse order;
   - [target] and the analysis have the contract of a join on the
     runs with values ([join_guarantees_on]);
   - what that contract gives of the valuation of the target gives
     [good] of it ([target_good]). *)
Definition handler_env_joined (good : good_type) (uses_of : uses_of_type)
    (tenv : Typing_env.t) (tr : body_trace) (o : lc_opening)
    (s0 : ocaml_state) (dacc0 : DAt) (target : Typing_env.t) : Prop :=
  exists (applications : list (Typing_env.t * list simple)) (ids : list RIt)
    (use_ms : list Typing_env.t) (avoid : list variable)
    (inputs : join_inputs RIt) (analysis : Analysis.t RIt),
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
    /\ join_guarantees_on
         (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
         typing_env_invariant avoid inputs target analysis
    /\ target_good good use_good good (lo_params o) (rev applications) inputs
         target analysis.

(* THE ENVIRONMENT OF THE HANDLER IS MADE WITH NO JOIN, after the body
   handed [s0], [dacc0]. For the applications of the continuation:
   - whatever [uses_of] says is recorded for the continuation made,
     in the accumulator handed, is those applications;
   - the environment of the outer call knows no parameter;
   - [target] is that environment with the parameters at the unknown
     types of their subkinds ([handler_made],
     SimplifyJoinHandlerNoJoinSpec.v);
   - a valuation that is [good] at the environment of an application
     has [use_good] at the environment of the outer call. *)
Definition handler_env_unjoined (good : good_type) (uses_of : uses_of_type)
    (tenv : Typing_env.t) (tr : body_trace) (o : lc_opening)
    (s0 : ocaml_state) (dacc0 : DAt) (target : Typing_env.t) : Prop :=
  exists applications : list (Typing_env.t * list simple),
    (forall us : uses_type,
       uses_of s0 dacc0 (th_cont (bt_head tr)) us -> us = applications)
    /\ Forall (fun x => Typing_env.mem None tenv (Name_var x) = false)
         (lo_params o)
    /\ handler_made tenv (lo_params o) (lo_kinds o) target
    /\ forall (application : Typing_env.t * list simple)
         (statics : static_env) (valuation : env),
         In application applications ->
         good (fst application) statics valuation ->
         use_good tenv statics valuation.

(* AT THE CALL ON THE HANDLER, of a second trace [ht] on the arm of a
   handler that is kept: [kept_handler_asks] of
   SimplifyLetContKeptClausesSpec.v with, in the place of its first
   part (every exit of the body by the continuation admits
   [target]): [target] is the target of a join of the environments
   of the uses ([handler_env_joined]) OR is made with no join
   ([handler_env_unjoined]). Nothing is asked of the variant of the
   body. *)
Definition kept_handler_join_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) (s0 : ocaml_state) (dacc0 : DAt)
    (body'' : FlambdaModel.expr) (ht : handler_trace) : Prop :=
  exists (target : Typing_env.t) (metadata_h : Kc -> handler_metadata),
    (handler_env_joined good uses_of tenv tr o s0 dacc0 target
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

(* AT WHATEVER THE BODY'S [down_post] HANDS ITS CALLBACK:
   [kept_after_body_asks] with [kept_handler_join_asks]. *)
Definition kept_after_body_join_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) : Prop :=
  let n := th_n (bt_head tr) in
  forall (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt)
    (body'' : FlambdaModel.expr),
    ok St s0 ->
    stays St (bt_t26 tr) s0 ->
    down_post_at St Rs Xs Ss Wks good uses_of kept (body_world tenv o)
      (bt_t26 tr) (bt_dacc_body tr) s0 dacc0 se0 body'' ->
    not_lifting_at n dacc0 s0
    /\ uses_recorded_at tr n dacc0 se0 s0
    /\ sort_normal_at tr n dacc0 se0 s0
    /\ not_single_inlinable_at tr n dacc0 se0 s0
    /\ forall ht : handler_trace,
         head_from (hm_head (hp_mid (ht_prep ht))) n dacc0 se0 s0 ->
         kept_handler_trace_holds St tr ht ->
         handler_end_held St tr ht ->
         kept_handler_join_asks St Rs Xs Ss Wks good uses_of kept reads A s
           dacc tenv metadata_of tr o s0 dacc0 body'' ht.

(* OF A FIRST TRACE, WHOLE: [kept_trace_asks] with
   [kept_after_body_join_asks]. *)
Definition kept_trace_join_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (e_m : FlambdaModel.expr)
    (tr : body_trace) : Prop :=
  create_answers_record tr
  /\ create_non_recursive_answers_constructor tr
  /\ th_is_exn (bt_head tr) = false
  /\ exists o : lc_opening,
       body_asks St Rs Xs covered uses_of reads A s tenv metadata_of e_m tr o
       /\ kept_after_body_join_asks St Rs Xs Ss Wks good uses_of kept reads A
            s dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 2. The clause of [asks], with the join                                   *)
(* ======================================================================== *)

(* THE CLAUSE OF [asks] AT A [Let_cont] THAT IS NOT RECURSIVE, WHOSE
   HANDLER IS KEPT AND SIMPLIFIED UNDER THE TARGET OF A JOIN OF THE
   ENVIRONMENTS OF ITS USES OR UNDER AN ENVIRONMENT MADE WITH NO JOIN:
   [let_cont_kept_asks_clause] of SimplifyLetContKeptClausesSpec.v
   with [kept_trace_join_asks] in the place of [kept_trace_asks]. *)
Definition let_cont_kept_join_asks_clause (St : states)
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
                 kept_trace_join_asks St Rs Xs Ss Wks good covered uses_of
                   kept reads A s dacc tenv metadata_of
                   (Let_cont_non_recursive k_m h_m body_m) tr).

(* ======================================================================== *)
(* 3. The statements                                                        *)
(* ======================================================================== *)

(* THE CLAUSE WITH THE JOIN GIVES THE CLAUSE OF THE KEPT FORM, at the
   states of record, where the reading of a continuation held follows
   the states and [use_good] gives [good]: what the kept clause asks
   of the exits of the body ([exits_admit], for every list of outer
   places) follows from the exits that the body's [down_post] has
   and from [handler_env_joined], by [join_of_uses_reversed_admits],
   or from [handler_env_unjoined], by [handler_made_admits]
   (SimplifyLetContKeptJoinSpec.v). *)
Definition let_cont_kept_join_asks_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type),
    let St := record_states starts in
    reading_follows St (fun s => cont_of (Xs s)) ->
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       use_good tenv statics valuation -> good tenv statics valuation) ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaModel.expr),
      let_cont_kept_join_asks_clause St Rs Xs Ss Wks good covered uses_of
        kept reads A s dacc tenv metadata_of expr k_m h_m body_m ->
      let_cont_kept_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A s dacc tenv metadata_of expr k_m h_m body_m.

(* THE CLAUSE WITH THE JOIN GIVES MORE OF A LARGER [A]. *)
Definition let_cont_kept_join_asks_monotone_statement : Prop :=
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
      let_cont_kept_join_asks_clause St Rs Xs Ss Wks good covered uses_of
        kept reads A s dacc tenv metadata_of expr k_m h_m body_m ->
      let_cont_kept_join_asks_clause St Rs Xs Ss Wks good covered uses_of
        kept reads A' s dacc tenv metadata_of expr k_m h_m body_m.
