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

(* CR mshinwell: the clause [let_cont_kept_extra_asks_clause], with
   [kept_extra_trace_asks] and the two definitions before it, is a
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
   WHOSE HANDLER IS KEPT, WITH EXTRA PARAMETERS, FOR THE INDUCTION OVER
   A TERM (SimplifyExprInductionSpec.v). Definitions and two
   statements; the proofs are in
   SimplifyLetContKeptExtraClausesProofs.v. The case of the induction
   at this clause is stated in SimplifyLetContKeptExtraDownSpec.v.

   WHY. The clause of the kept form ([let_cont_kept_asks_clause],
   SimplifyLetContKeptClausesSpec.v) asks, of the environment under
   which the handler is simplified, the model's [exits_admit]: an
   exit of the body by the continuation starts a run under that
   environment with the parameters of the handler bound and no
   other. The text makes that environment with
   [Unbox_continuation_params.make_decisions] after the join. By a
   reading of the OCaml text (simplify/unboxing/
   unbox_continuation_params.ml and build_unboxing_denv.ml), the
   environment that it answers defines an extra variable for each
   part of a parameter that it decides to unbox
   ([DE.define_extra_variable]). The head of
   FlambdaModelLetContExtraDownSpec.v says, of an environment that
   defines an extra parameter, that it is
   satisfied with the extra parameter bound to a value that may be
   passed and need not be without it, so that the rules with
   [exits_admit] do not serve a handler that is judged with extra
   parameters. The rules of that file take [exits_admit_masked]
   (FlambdaModelLetContExtraMaskedSpec.v) in its place.

   THE ONE CHANGE AGAINST THE CLAUSE OF THE KEPT FORM, at the call on
   the handler ([kept_extra_handler_asks]): for an environment
   [target], EXTRA PARAMETERS [extra] AND WHAT MAY BE PASSED FOR THEM
   [passes], every exit of the variant of the body by the
   continuation of the [Let_cont] admits [target] WITH THE PARAMETERS
   AND ALL THE EXTRA PARAMETERS BOUND ([exits_admit_masked]): at such
   an exit some values may be passed for the extra parameters, at
   the variables of the start; and whatever values may be, they are
   in range, a run starts under [target] with the parameters bound
   to the values of the exit and the extra parameters to those, and
   the handler of the term reads there the values that it reads
   with its parameters bound and no extra one. It is asked at the
   property with every list of outer places kept, on both sides, as
   [exits_admit] is in the kept form; AND OF EVERY VARIANT OF THE
   HANDLER OF THE OPENING, because [exits_admit_masked] names the
   term of the handler and the variant that the handler's
   [down_post] is of is known only after the call on the handler.
   Everything else is the kept clause, by its own definitions
   ([kept_after_handler_asks], [kept_end_asks], [body_asks]).

   WHAT IS STATED.
   1. [let_cont_kept_asks_gives_extra_statement]: THE CLAUSE OF THE
      KEPT FORM GIVES THIS ONE, with no extra parameter and no value
      to pass (the model's [exits_admit_masked_plain]). So a choice
      may take this clause where it has the kept one.
   2. [let_cont_kept_extra_asks_monotone_statement].

   WHAT THE CLAUSE TAKES AND DOES NOT SHOW: what the head of
   SimplifyLetContKeptClausesSpec.v lists, with [exits_admit_masked]
   in the place of [exits_admit].
   [exits_admit_masked] IS ASKED HERE; IT IS SHOWN NOWHERE. It is
   asked a second time on the way up, at another environment
   (SimplifyLetContKeptExtraUpClausesSpec.v says why). WHO DISCHARGES
   IT OWES THE EXTRA PARAMETERS AND WHAT MAY BE PASSED. NOTHING HERE
   SAYS which the extra parameters of a run are (those of the
   decisions of unboxing; those that a join adds), what may be
   passed for them, nor that [exits_admit_masked] holds of the
   environment that the text makes.
   BY WHAT IT IS MEANT TO BE DISCHARGED. Where the environment of
   the handler defines no extra parameter: by [exits_admit], with
   the model's [exits_admit_masked_plain];
   SimplifyLetContKeptJoinSpec.v has [exits_admit] at the answer of
   the join, from the contract of a join or from the statement of
   the function where no join is made, under their premises. Where
   it defines extra variables: by a statement of what
   [make_decisions] makes of the answer of the join, which says
   which values may be passed for them. THERE IS NO SUCH STATEMENT
   YET.

   NOT COVERED, as in the kept clause: an exception handler that is
   kept; a run of another branch.

   This file names functions of the Rocq text of Simplify and writes
   out none of them. ITS NEST NAMES THE TRACES IN THE ORDER OF THE
   PATH OF THAT TEXT: the CR above is for that.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec FlambdaAlphaSpec
  FlambdaNominalSpec FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Num_occurrences Or_unknown Simplified_expr Simplify_common.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraMaskedSpec.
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
Local Abbreviation passes_type :=
  (env -> exit_world -> list value -> Prop).

(* ======================================================================== *)
(* 1. The nest of the clause of [asks]                                      *)
(* ======================================================================== *)

(* AT THE CALL ON THE HANDLER, of a second trace [ht] on the arm of a
   handler that is kept, after the body handed [s0], [dacc0], its
   [down_post] being of the variant [body'']. It is [kept_handler_asks]
   of SimplifyLetContKeptClausesSpec.v but for its first part. For an
   environment [target], a metadata, EXTRA PARAMETERS [extra] AND WHAT
   MAY BE PASSED FOR THEM [passes]: EVERY EXIT OF [body''] BY THE
   CONTINUATION OF THE OPENING ADMITS [target] WITH THE PARAMETERS AND
   THE EXTRA PARAMETERS BOUND, for a handler with the parameters and
   the metadata of the opening and the term [handler''], OF EVERY
   VARIANT [handler''] OF THE HANDLER OF THE OPENING, at the property
   with every list of outer places kept, on both sides (the model's
   [exits_admit_masked], FlambdaModelLetContExtraMaskedSpec.v); and
   the other parts of [kept_handler_asks], as they are. *)
Definition kept_extra_handler_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) (s0 : ocaml_state) (dacc0 : DAt)
    (body'' : FlambdaModel.expr) (ht : handler_trace) : Prop :=
  exists (target : Typing_env.t) (metadata_h : Kc -> handler_metadata)
    (extra : list variable) (passes : passes_type),
    (forall (outers : list (Typing_env.t * env))
       (handler'' : FlambdaModel.expr),
       outers_known tenv outers ->
       variant (lo_handler o) handler'' ->
       exits_admit_masked (within_all good outers) (within_all good outers)
         tenv body'' (lo_k o) (lo_params o) (lo_metadata o) handler'' extra
         passes target)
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
   [kept_after_body_asks] with [kept_extra_handler_asks]. *)
Definition kept_extra_after_body_asks (St : states)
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
         kept_extra_handler_asks St Rs Xs Ss Wks good uses_of kept reads A s
           dacc tenv metadata_of tr o s0 dacc0 body'' ht.

(* OF A FIRST TRACE, WHOLE: [kept_trace_asks] with
   [kept_extra_after_body_asks]. *)
Definition kept_extra_trace_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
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
       /\ kept_extra_after_body_asks St Rs Xs Ss Wks good uses_of kept reads
            A s dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 2. The clause of [asks]                                                  *)
(* ======================================================================== *)

(* THE CLAUSE OF [asks] AT A [Let_cont] THAT IS NOT RECURSIVE AND WHOSE
   HANDLER IS KEPT, WITH EXTRA PARAMETERS; [A] is what the terms
   inside ask. It is [let_cont_kept_asks_clause] of
   SimplifyLetContKeptClausesSpec.v with [kept_extra_trace_asks] in
   the place of [kept_trace_asks]. *)
Definition let_cont_kept_extra_asks_clause (St : states)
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
                 kept_extra_trace_asks St Rs Xs Ss Wks good covered uses_of
                   kept reads A s dacc tenv metadata_of
                   (Let_cont_non_recursive k_m h_m body_m) tr).

(* ======================================================================== *)
(* 3. The statements of the clause                                          *)
(* ======================================================================== *)

(* THE CLAUSE OF THE KEPT FORM GIVES THIS ONE, with no extra parameter:
   what may be passed is no value, and [exits_admit] gives
   [exits_admit_masked] there (the model's
   [exits_admit_masked_plain], FlambdaModelLetContExtraDownSpec.v). *)
Definition let_cont_kept_asks_gives_extra_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (expr : FlE)
    (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaModel.expr),
    let_cont_kept_asks_clause St Rs Xs Ss Wks good covered uses_of kept reads
      A s dacc tenv metadata_of expr k_m h_m body_m ->
    let_cont_kept_extra_asks_clause St Rs Xs Ss Wks good covered uses_of kept
      reads A s dacc tenv metadata_of expr k_m h_m body_m.

(* THE CLAUSE GIVES MORE OF A LARGER [A]: [A] occurs in it at the body and at
   the handler only, and only positively, not in an implication antecedent. *)
Definition let_cont_kept_extra_asks_monotone_statement : Prop :=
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
      let_cont_kept_extra_asks_clause St Rs Xs Ss Wks good covered uses_of
        kept reads A s dacc tenv metadata_of expr k_m h_m body_m ->
      let_cont_kept_extra_asks_clause St Rs Xs Ss Wks good covered uses_of
        kept reads A' s dacc tenv metadata_of expr k_m h_m body_m.
