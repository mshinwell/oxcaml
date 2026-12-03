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

(* CR mshinwell: the definitions [rec_turn_asks], [rec_loop_asks],
   [rec_after_body_asks] and [let_cont_rec_asks_clause] name the
   stations of SimplifyLetContRecursiveCallsSpec.v IN THE ORDER OF THE
   PATH of [simplify_let_cont] of Simplify_let_cont_expr.v on a
   recursive [Let_cont] ([simplify_let_cont], which begins at line 2722
   of that text, [simplify_let_cont0], 2542,
   [after_downwards_traversal_of_body], 2461, [simplify_handlers], 2257,
   [simplify_recursive_handlers] with its loop, 2167,
   [simplify_single_recursive_handler], 2089, and
   [after_downwards_traversal_of_body_and_handlers], 1809), with a
   recursion on the fuel of that loop, and say what is asked at each
   station. They write out no call of that text: the calls are in the
   stations, and the file of the stations has its own CR.
   Simplify_let_cont_expr.v follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2; there the seven functions
   begin at lines 1989, 1840, 1779, 1590, 1522, 1464 and 1249), a file
   under the compiler's licence (LGPL-2.1 with the special exception on
   linking, the file LICENSE at the root of this repository). The head
   above is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* THE CLAUSES OF A RECURSIVE [Let_cont] IN THE ONE CHOICE OF THE
   INDUCTION OVER A TERM (SimplifyExprInductionSpec.v): how such a term
   reads ([let_cont_rec_reads_clause]) and what it asks of its run on
   the way down ([let_cont_rec_asks_clause]). Definitions, and one
   statement: the clause of [asks] gives more of a larger predicate
   for the terms inside ([let_cont_rec_asks_monotone_statement],
   proved in SimplifyLetContRecursiveClausesProofs.v). The case of the
   induction at these clauses is stated in
   SimplifyLetContRecursiveDownSpec.v.

   THE CLAUSE OF [reads]: [Expr.descr] answers a recursive [Let_cont].
   The parts are read where they are simplified, in the clause of
   [asks].

   THE CLAUSE OF [asks] IS A NEST OVER THE CALLS OF THE PATH OF THE
   TEXT (the stations of SimplifyLetContRecursiveCallsSpec.v), asked
   from the state of the outer call. It is no record of one run: it
   says, of EVERY values that the computations of a station returned,
   what holds there; it does not say that they returned.
   - AT THE CALL ON THE BODY ([rec_body_asks]): the opening reads as
     a variant of the term ([rec_opening]: the group and the body);
     the continuations of the group are distinct; the state has [ok], is
     one that the state of the outer call stays to, and holds what the
     simplifier is given; the environment is well formed and is still
     what the accumulator reads as; NO USE IS RECORDED; and the
     pre-condition of the body.
   - AT WHATEVER THE BODY'S [down_post] HANDS ITS CALLBACK, WITH THE
     VARIANT OF THE BODY THAT IT IS OF NAMED ([rec_after_body_asks],
     by [down_post_at]): the accumulator is not lifting a
     continuation out (a condition that selects a branch); and at the
     state where the loop is first called, [rec_loop_asks] for that
     variant.
   - AT A CALL OF THE LOOP ([rec_loop_asks]), BY RECURSION ON THE
     LOOP'S FUEL, with the turns made so far ([rec_turn]: for each,
     the continuation taken, the environment of its handler, what the
     simplifier was given and what it handed, and the variant of the
     handler's term that its [down_post] is of):
     . two conditions that select a branch where no continuation is
       left (no lifted continuation, no specialization), AT EVERY
       FUEL OF THE LOOP: with them the statement of the calls says
       that a call of the loop out of its fuel does not return;
     . WHERE THE LOOP TAKES A CONTINUATION ([rec_turn_asks]): it reads
       as a continuation of the group; the state of the call on the
       handler has [ok], is one that the state of that call of the loop
       stays to, and holds what is given; THE
       ACCUMULATOR OF THE HANDLER READS AS AN ENVIRONMENT [target],
       which keeps the environment of the [Let_cont]
       ([typing_env_kept]) and under which every simple that may
       occur in terms under that one may occur in terms; no use is
       recorded; the pre-condition of the handler under [target];
       and at whatever the handler's [down_post] hands, at the state of
       the next call of the loop: [ok], a state that the state where it
       handed stays to, and [rec_loop_asks] one unit of fuel lower, with
       this turn added;
     . WHERE NONE IS LEFT ([rec_end_asks]): the state of the call of the
       [down_to_up] has [ok], is one that the state of the last call of
       the loop stays to, and holds what is handed; THE USES of a
       continuation held at the outer call are those after the body and
       then those after each handler, in the order of the turns; [kept]
       holds from the outer call; and, for the group in which the term
       of each handler simplified is the variant of its turn
       ([handlers_after]) around THE VARIANT OF
       THE BODY THAT ITS [down_post] IS OF: THE DATA of that
       [Let_cont]; its code is closed; and
       EVERY ENTRY INTO A HANDLER THAT WAS SIMPLIFIED STARTS IT UNDER
       ITS ENVIRONMENT (the model's [entries_admit], with every list
       of outer places kept), where a handler has the environment of
       its turn and a handler that was not simplified has none
       ([target_after]).

   WHAT THE CLAUSE TAKES AND DOES NOT SHOW. Each is asked of the calls
   of the run from the outer state; none is shown of a run of the
   compiler here:
   - the four conditions that select the branch
     (SimplifyLetContRecursiveCallsSpec.v);
   - NO USE IS RECORDED AT THE OUTER CALL for a continuation held
     there: a condition on the caller;
   - EVERY FACT OF THE STATES along the path ([ok], after, held): the
     calls are stated with no fact of the states, because the path
     makes calls with functions of the text that the list of record
     has not;
   - THE ENVIRONMENT OF EACH HANDLER ([target]) and THE ENTRIES
     ([entries_admit]): CONDITIONS TO BE DISCHARGED. The text makes
     the handler's environment of the environment common to the
     handlers with the handler's parameters at unknown types; that
     the accumulator reads as an environment under which every entry
     starts the handler is not shown here. The statements of
     FlambdaModelEntriesSpec.v are for that;
   - every reading of the model in the nest, and THE DATA OF THE
     [Let_cont] at the end, which is of every [in_work].
   NOT COVERED: a run of another branch; a group of which a handler
   is an exception handler (the text asserts that there is none).

   CHANGED AGAINST THE FIRST CUT OF THIS FILE: the end was asked of
   EVERY variant of the body that has the data of the simplified body;
   it is now asked of the one variant that the body's [down_post] is
   of, because who discharges the clause has the exits of that variant
   only (a reading made for the example, 1 December 2026).

   This file names functions of the Rocq text of Simplify and writes
   out none of them. ITS NEST NAMES THE STATIONS IN THE ORDER OF THE
   PATH OF THAT TEXT: the CR above is for that. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec
  FlambdaNominalSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Simplify_common.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRecursiveCallsSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation DEt := SimplifyPort.decl.Downwards_env.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation FlE := SimplifyPort.decl.Flambda.Expr.t.
Local Abbreviation BPs := SimplifyPort.decl.Bound_parameters.t.
Local Abbreviation LCSt := SimplifyPort.decl.Lifted_constant_state.t.
Local Abbreviation CUEt := SimplifyPort.decl.Continuation_uses_env.t.
Local Abbreviation EPAt :=
  SimplifyPort.decl.Continuation_extra_params_and_args.t.
Local Abbreviation ORHs := (SimplifyPort.decl.Continuation.Lmap.t ORHx.t).
Local Abbreviation HADT := LCx.handler_after_downwards_traversal.
Local Abbreviation RLCHt :=
  SimplifyPort.decl.Flambda.Recursive_let_cont_handlers.t.
Local Abbreviation group_type :=
  (list (continuation * continuation_handler)).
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

(* THE CLAUSE OF [reads] AT A RECURSIVE [Let_cont]: from the states
   with [ok] after [s] that hold the expression, what [Expr.descr]
   answers is a recursive [Let_cont]. *)
Definition let_cont_rec_reads_clause (St : states) (s : ocaml_state)
    (expr : FlE) : Prop :=
  later_ok St s expr (SimplifyPort.decl.Flambda.Expr.descr expr)
    (fun _ d _ =>
       exists handlers : RLCHt,
         d
         = SimplifyPort.decl.Flambda.Let_cont
             (SimplifyPort.decl.Flambda.Recursive handlers)).

(* ======================================================================== *)
(* 2. The opening, the turns, and the group after the turns                 *)
(* ======================================================================== *)

(* WHAT THE OPENING OF THE [Let_cont] READS AS: the group, the body,
   and the metadata under which the body is simplified. *)
Record rec_opening : Type := {
  ro_handlers : group_type;
  ro_body : FlambdaModel.expr;
  ro_metadata_of : Kc -> handler_metadata
}.

(* WHAT THE BODY IS SIMPLIFIED AT. *)
Definition rec_body_world (tenv : Typing_env.t) (o : rec_opening)
    : down_world :=
  {| dw_term := ro_body o; dw_tenv := tenv; dw_old := fun _ => [];
     dw_metadata_of := ro_metadata_of o |}.

(* ONE TURN OF THE LOOP: the continuation taken ([rt_cont]) and how it
   reads ([rt_k]); the term of its handler ([rt_expr]) and how it
   reads ([rt_term]); the environment and the metadata under which it
   is simplified; the state and the accumulator of the call on it;
   the state, the accumulator and the simplified expression that it
   handed; and the variant of its term that its [down_post] is of. *)
Record rec_turn : Type := {
  rt_cont : Kc;
  rt_k : continuation;
  rt_expr : FlE;
  rt_term : FlambdaModel.expr;
  rt_target : Typing_env.t;
  rt_metadata_of : Kc -> handler_metadata;
  rt_x2 : ocaml_state;
  rt_dacc_h : DAt;
  rt_y0 : ocaml_state;
  rt_dacc_ah : DAt;
  rt_se_h : SEt;
  rt_variant : FlambdaModel.expr
}.

(* WHAT THE HANDLER OF A TURN IS SIMPLIFIED AT. *)
Definition rec_turn_world (t : rec_turn) : down_world :=
  {| dw_term := rt_term t; dw_tenv := rt_target t; dw_old := fun _ => [];
     dw_metadata_of := rt_metadata_of t |}.

(* [down_post] (SimplifyExprInductionSpec.v) WITH THE VARIANT NAMED:
   [down_post] is what is held and, for some variant, the rest. *)
Definition down_post_at (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (w : down_world) (s : ocaml_state) (dacc : DAt) (s1 : ocaml_state)
    (dacc1 : DAt) (se : SEt) (e_m' : FlambdaModel.expr) : Prop :=
  held St s1 (dacc1, se)
  /\ variant (dw_term w) e_m'
  /\ (forall k : Kc,
        held St s k ->
        exists new : uses_type,
          uses_of s1 dacc1 k (new ++ dw_old w k)
          /\ exits_shown_all good (dw_tenv w) e_m' (cont_of (Xs s1) k)
               (dw_metadata_of w k) new
          /\ uses_know (dw_tenv w) new)
  /\ kept s dacc s1 dacc1
  /\ term_data (Rs s1) (Xs s1) (Ss s1) (Wks s1) good e_m' (dw_tenv w) se.

(* What the handler of a turn handed, with the variant of the turn. *)
Definition rec_turn_post (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (t : rec_turn) : Prop :=
  down_post_at St Rs Xs Ss Wks good uses_of kept (rec_turn_world t)
    (rt_x2 t) (rt_dacc_h t) (rt_y0 t) (rt_dacc_ah t) (rt_se_h t)
    (rt_variant t).

(* The first turn of a continuation of the model, if there is one. *)
Fixpoint turn_of (k : continuation) (hist : list rec_turn)
    : option rec_turn :=
  match hist with
  | [] => None
  | t :: l => if Pos.eqb (rt_k t) k then Some t else turn_of k l
  end.

(* THE GROUP AFTER THE TURNS: the term of a handler that has a turn is
   the variant of that turn; the others are as they were. *)
Definition handler_after (hist : list rec_turn)
    (kh : continuation * continuation_handler)
    : continuation * continuation_handler :=
  match kh with
  | (k, Handler params metadata h) =>
    (k,
     Handler params metadata
       match turn_of k hist with
       | Some t => rt_variant t
       | None => h
       end)
  end.

Definition handlers_after (hist : list rec_turn) (hs : group_type)
    : group_type :=
  map (handler_after hist) hs.

(* THE ENVIRONMENTS AFTER THE TURNS: a continuation that has a turn
   has the environment of that turn; another has none. *)
Definition target_after (hist : list rec_turn) (k : continuation)
    : option Typing_env.t :=
  match turn_of k hist with
  | Some t => Some (rt_target t)
  | None => None
  end.

(* ======================================================================== *)
(* 3. The nest of the clause of [asks]                                      *)
(* ======================================================================== *)

(* WHAT THE PATH HAS AFTER THE BODY AND KEEPS THROUGH THE LOOP: the
   values of [rec_handlers_station] that the stations of the loop
   read, with the parts of the opening of the text and the simplified
   body. *)
Record rec_context : Type := {
  rc_ip : BPs;
  rc_chs : ORHs;
  rc_dj : DEt;
  rc_plc : LCSt;
  rc_cue_b : CUEt;
  rc_dacc_c : DAt;
  rc_se_b : SEt;
  rc_consts_b : LCSt;
  rc_alc_prev : ALCx.t;
  rc_all_conts : KSx.t;
  rc_iepa : EPAt;
  rc_common : DEt
}.

(* AT THE CALL OF THE [down_to_up], at the state [x], from a call of
   the loop at the state [xl] with the turns [hist], after the body
   handed [s0], [dacc0], [se0], its [down_post] being of the variant
   [body'']. *)
Definition rec_end_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t) (o : rec_opening)
    (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt)
    (body'' : FlambdaModel.expr) (hist : list rec_turn)
    (xl x : ocaml_state) (dacc_e : DAt) (se_e : SEt) : Prop :=
  ok St x
  /\ stays St xl x
  /\ held St x (dacc_e, se_e)
  /\ (forall (k : Kc) (us_b : uses_type) (uss : list uses_type),
        held St s k ->
        uses_of s0 dacc0 k us_b ->
        Forall2 (fun t us => uses_of (rt_y0 t) (rt_dacc_ah t) k us) hist
          uss ->
        uses_of x dacc_e k (us_b ++ concat uss))
  /\ kept s dacc x dacc_e
  /\ (Forall (rec_turn_post St Rs Xs Ss Wks good uses_of kept) hist ->
      term_data (Rs x) (Xs x) (Ss x) (Wks x) good
        (Let_cont_recursive (handlers_after hist (ro_handlers o)) body'')
        tenv se_e
      /\ code_closed
           (Let_cont_recursive (handlers_after hist (ro_handlers o)) body'')
         = true
      /\ forall outers : list (Typing_env.t * env),
           outers_known tenv outers ->
           entries_admit (within_all good outers) tenv (target_after hist)
             (handlers_after hist (ro_handlers o)) body'').

(* WHERE THE LOOP TAKES A CONTINUATION, at a call of the loop at the
   state [xl] with the turns [hist]; [next] is what the next call of
   the loop asks. *)
Definition rec_turn_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (n : nat) (o : rec_opening)
    (cx : rec_context) (hist : list rec_turn) (c : LCSt) (cue : CUEt)
    (reach done : KSx.t) (hs : KMx.t HADT) (dacc_l : DAt) (xl : ocaml_state)
    (next :
      list rec_turn -> LCSt -> CUEt -> KSx.t -> KSx.t -> KMx.t HADT -> DAt ->
      ocaml_state -> Prop)
    : Prop :=
  forall (cont : Kc) (reach1 : KSx.t) (hp : BPs) (hh : FlE) (hc : bool)
    (x1 : ocaml_state) (cold : bool)
    (decisions : SimplifyPort.decl.Unbox_continuation_params.Decisions.t)
    (dacc_h : DAt) (x2 : ocaml_state),
    rec_pick_station (rc_chs cx) reach n xl cont reach1 hp hh hc x1 ->
    rec_enter_station (rc_common cx) c dacc_l (rc_ip cx) cont hp hc n x1 cold
      decisions dacc_h x2 ->
    exists (params : list variable) (metadata : handler_metadata)
      (h_m : FlambdaModel.expr) (target : Typing_env.t)
      (metadata_h : Kc -> handler_metadata),
      FlambdaMapSpec.lookup (cont_of (Xs x2) cont) (ro_handlers o)
      = Some (Handler params metadata h_m)
      /\ ok St x2
      /\ stays St xl x2
      /\ held St x2 (dacc_h, hh)
      /\ covered h_m
      /\ reads x2 hh h_m
      /\ accumulator_reads (Rs x2) dacc_h target
      /\ typing_env_kept tenv target
      /\ (forall k : Kc, uses_of x2 dacc_h k [])
      /\ A x2 dacc_h target metadata_h hh h_m
      /\ (forall k : Kc, held St s k -> metadata_h k = metadata_of k)
      /\ (forall sm : simple,
            Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
              tenv sm
            = true ->
            Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
              target sm
            = true)
      /\ forall (y0 : ocaml_state) (dacc_ah : DAt) (se_h : SEt)
           (h'' : FlambdaModel.expr),
           let t :=
             {| rt_cont := cont; rt_k := cont_of (Xs x2) cont;
                rt_expr := hh; rt_term := h_m; rt_target := target;
                rt_metadata_of := metadata_h; rt_x2 := x2;
                rt_dacc_h := dacc_h; rt_y0 := y0; rt_dacc_ah := dacc_ah;
                rt_se_h := se_h; rt_variant := h'' |}
           in
           ok St y0 ->
           stays St x2 y0 ->
           rec_turn_post St Rs Xs Ss Wks good uses_of kept t ->
           forall (dacc_x : DAt) (cue1 : CUEt) (used1 : KSx.t)
             (y1 : ocaml_state) (c1 : LCSt) (reach2 done1 : KSx.t)
             (hs1 : KMx.t HADT) (dacc_l1 : DAt) (y : ocaml_state),
             rec_exit_station cont cue (rc_all_conts cx) dacc_ah n y0 dacc_x
               cue1 used1 y1 ->
             rec_next_station c done hs cont reach1 hp hh hc cold decisions
               se_h used1 dacc_x n y1 c1 reach2 done1 hs1 dacc_l1 y ->
             ok St y
             /\ stays St y0 y
             /\ next (hist ++ [t]) c1 cue1 reach2 done1 hs1 dacc_l1 y.

(* AT A CALL OF THE LOOP, at the state [xl], with the turns [hist] and
   the loop's fuel [fl]. Of a call out of that fuel, the two
   conditions only: with them the statement of the calls says that
   such a call does not return. *)
Fixpoint rec_loop_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (n : nat) (o : rec_opening)
    (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt)
    (body'' : FlambdaModel.expr) (cx : rec_context)
    (fl : fuel) (hist : list rec_turn) (c : LCSt) (cue : CUEt)
    (reach done : KSx.t) (hs : KMx.t HADT) (dacc_l : DAt) (xl : ocaml_state)
    {struct fl} : Prop :=
  match fl with
  | Out =>
    no_lifted_continuation_at (rc_alc_prev cx) reach dacc_l n xl
    /\ no_specialization_at (rc_alc_prev cx) reach hs dacc_l n xl
  | More g' =>
    no_lifted_continuation_at (rc_alc_prev cx) reach dacc_l n xl
    /\ no_specialization_at (rc_alc_prev cx) reach hs dacc_l n xl
    /\ rec_turn_asks St Rs Xs Ss Wks good covered uses_of kept reads A s tenv
         metadata_of n o cx hist c cue reach done hs dacc_l xl
         (rec_loop_asks St Rs Xs Ss Wks good covered uses_of kept reads A s
            dacc tenv metadata_of n o s0 dacc0 se0 body'' cx g')
    /\ forall (dacc_e0 : DAt) (x1 x2 : ocaml_state) (dacc_e : DAt)
         (se_e : SEt) (x : ocaml_state),
         rec_end_prefix_station (rc_alc_prev cx) reach dacc_l n xl dacc_e0
           x1 ->
         not_specialized hs dacc_e0 n x1 x2 ->
         rec_end_station (rc_dj cx) (rc_plc cx) (rc_ip cx) (rc_chs cx)
           (rc_cue_b cx) (rc_dacc_c cx) (rc_se_b cx) (rc_consts_b cx)
           (rc_iepa cx) c cue hs dacc_e0 n x2 dacc_e se_e x ->
         rec_end_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv o s0
           dacc0 se0 body'' hist xl x dacc_e se_e
  end.

(* AT WHATEVER THE BODY'S [down_post] HANDS ITS CALLBACK, after the
   call on the body at the state [vb], FOR THE VARIANT [body''] OF THE
   BODY THAT IT IS OF ([down_post_at]): the accumulator is not lifting
   a continuation out; and at the state [w] where the loop is first
   called, which has [ok] and is one that the state where the body
   handed stays to: [rec_loop_asks] at the loop's fuel, with no turn,
   for that variant. *)
Definition rec_after_body_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (n : nat) (o : rec_opening)
    (ip : BPs) (chs : ORHs) (dj : DEt) (plc : LCSt) (dacc_b : DAt)
    (body : FlE) (vb : ocaml_state) : Prop :=
  forall (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt)
    (body'' : FlambdaModel.expr),
    ok St s0 ->
    stays St vb s0 ->
    down_post_at St Rs Xs Ss Wks good uses_of kept (rec_body_world tenv o) vb
      dacc_b s0 dacc0 se0 body'' ->
    not_lifting_out_at dacc0 n s0
    /\ forall (g : fuel) (dacc_c : DAt) (consts_b : LCSt) (cue_b : CUEt)
         (alc_prev : ALCx.t) (all_conts used : KSx.t) (iepa : EPAt)
         (common : DEt) (dacc_h0 : DAt) (w : ocaml_state),
         rec_handlers_station ip chs dj g dacc0 n s0 dacc_c consts_b cue_b
           alc_prev all_conts used iepa common dacc_h0 w ->
         ok St w
         /\ stays St s0 w
         /\ rec_loop_asks St Rs Xs Ss Wks good covered uses_of kept reads A s
              dacc tenv metadata_of n o s0 dacc0 se0 body''
              {| rc_ip := ip; rc_chs := chs; rc_dj := dj; rc_plc := plc;
                 rc_cue_b := cue_b; rc_dacc_c := dacc_c; rc_se_b := se0;
                 rc_consts_b := consts_b; rc_alc_prev := alc_prev;
                 rc_all_conts := all_conts; rc_iepa := iepa;
                 rc_common := common |}
              g [] consts_b cue_b used KSx.empty KMx.empty dacc_h0 w.

(* AT THE CALL ON THE BODY, at the state [vb], on the accumulator
   [dacc_b] and the term [body] of the text. *)
Definition rec_body_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (covered : FlambdaModel.expr -> Prop) (uses_of : uses_of_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (e_m : FlambdaModel.expr) (o : rec_opening) (dacc_b : DAt) (body : FlE)
    (vb : ocaml_state) : Prop :=
  variant e_m (Let_cont_recursive (ro_handlers o) (ro_body o))
  /\ NoDup (map fst (ro_handlers o))
  /\ ok St vb
  /\ stays St s vb
  /\ held St vb (dacc_b, body)
  /\ covered (ro_body o)
  /\ reads vb body (ro_body o)
  /\ typing_env_well_formed tenv = true
  /\ accumulator_reads (Rs vb) dacc_b tenv
  /\ (forall k : Kc, uses_of vb dacc_b k [])
  /\ A vb dacc_b tenv (ro_metadata_of o) body (ro_body o)
  /\ forall k : Kc, held St s k -> ro_metadata_of o k = metadata_of k.

(* ======================================================================== *)
(* 4. The clause of [asks]                                                  *)
(* ======================================================================== *)

(* THE CLAUSE OF [asks] AT A RECURSIVE [Let_cont]; [A] is what the
   terms inside ask. NO USE IS RECORDED AT THE OUTER CALL: whatever
   [uses_of] says is recorded there, for a continuation held there, is
   no use. And from the states with [ok] after [s] that hold the
   expression, where [Expr.descr] answers a recursive [Let_cont], at
   the state [s1] after it, for every fuel: the replay answers
   [Still_recording] ([still_recording_at]); and whatever the
   computations to the body returned, there is an opening with
   [rec_body_asks] and [rec_after_body_asks]. *)
Definition let_cont_rec_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (expr : FlE)
    (handlers_m : group_type) (body_m : FlambdaModel.expr) : Prop :=
  (forall (k : Kc) (us : uses_type),
     held St s k -> uses_of s dacc k us -> us = [])
  /\ later_ok St s expr (SimplifyPort.decl.Flambda.Expr.descr expr)
       (fun _ d s1 =>
          forall (handlers : RLCHt) (n : nat),
            d
            = SimplifyPort.decl.Flambda.Let_cont
                (SimplifyPort.decl.Flambda.Recursive handlers) ->
            still_recording_at dacc handlers n s1
            /\ forall (ip : BPs) (body : FlE) (chs : ORHs) (dacc1 : DAt)
                 (plc : LCSt) (cbl : bool) (dj denv_b : DEt) (rh : RHx.t)
                 (v : ocaml_state) (dacc_b : DAt) (vb : ocaml_state),
                 rec_prefix_station dacc handlers n s1 ip body chs dacc1 plc
                   cbl dj denv_b rh v ->
                 rec_body_station ip chs dacc1 cbl denv_b rh n v dacc_b vb ->
                 exists o : rec_opening,
                   rec_body_asks St Rs Xs covered uses_of reads A s tenv
                     metadata_of (Let_cont_recursive handlers_m body_m) o
                     dacc_b body vb
                   /\ rec_after_body_asks St Rs Xs Ss Wks good covered
                        uses_of kept reads A s dacc tenv metadata_of n o ip
                        chs dj plc dacc_b body vb).

(* THE CLAUSE GIVES MORE OF A LARGER [A]: [A] occurs in it at the body and at
   the handlers only, and only positively, not in an implication antecedent. *)
Definition let_cont_rec_asks_monotone_statement : Prop :=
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
      (handlers_m : group_type) (body_m : FlambdaModel.expr),
      let_cont_rec_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A s dacc tenv metadata_of expr handlers_m body_m ->
      let_cont_rec_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A' s dacc tenv metadata_of expr handlers_m body_m.
