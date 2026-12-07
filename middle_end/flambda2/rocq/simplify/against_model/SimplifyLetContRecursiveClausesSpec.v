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

(* This file gives the clauses of a recursive [Let_cont] in the choice of the
   induction over a term (SimplifyExprInductionSpec.v): the clause of [reads]
   ([let_cont_rec_reads_clause]) and the clause of [asks]
   ([let_cont_rec_asks_clause]), which says what the way down asks of its run
   on such a term. SimplifyLetContRecursiveDownSpec.v states the case of the
   induction at these clauses. README.md explains the terms model, Rocq text
   of Simplify, reading, the choice, the way down, nest of premises on calls,
   held, [ok] and [stays].

   The clause of [asks] is a nest over the stations of
   SimplifyLetContRecursiveCallsSpec.v, in the order of the path of
   [simplify_let_cont] (Simplify_let_cont_expr.v) on a recursive [Let_cont],
   asked from the state of the outer call. A station there says that the
   computations of one stretch of the text return, each from the state where
   the one before ends. The nest says what holds of whatever values they
   return, not that they return. It recurs on the fuel of the loop of
   [simplify_recursive_handlers]; a turn ([rec_turn]) is one pass of that
   loop, which simplifies one handler. A variant of a term is an
   alpha-equivalent term ([variant]).

   The one statement, [let_cont_rec_asks_monotone_statement], is proved in
   SimplifyLetContRecursiveClausesProofs.v: if [A] implies [A'] at every
   input, the clause of [asks] at [A] implies the clause at [A']. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec
  FlambdaNominalSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Simplify_common.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRecursiveCallsSpec.
(* The modules that name the states are imported last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation DEt := Simplify.decl.Downwards_env.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.
Local Abbreviation BPs := Simplify.decl.Bound_parameters.t.
Local Abbreviation LCSt := Simplify.decl.Lifted_constant_state.t.
Local Abbreviation CUEt := Simplify.decl.Continuation_uses_env.t.
Local Abbreviation EPAt :=
  Simplify.decl.Continuation_extra_params_and_args.t.
Local Abbreviation ORHs := (Simplify.decl.Continuation.Lmap.t ORHx.t).
Local Abbreviation HADT := LCx.handler_after_downwards_traversal.
Local Abbreviation RLCHt :=
  Simplify.decl.Flambda.Recursive_let_cont_handlers.t.
Local Abbreviation group_type :=
  (list (continuation * continuation_handler)).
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

(* The clause of [reads] at a recursive [Let_cont]: where [Expr.descr]
   returns, from a state with [ok] after [s] that holds the expression, it
   answers a recursive [Let_cont]. *)
Definition let_cont_rec_reads_clause (St : states) (s : ocaml_state)
    (expr : FlE) : Prop :=
  later_ok St s expr (Simplify.decl.Flambda.Expr.descr expr)
    (fun _ d _ =>
       exists handlers : RLCHt,
         d
         = Simplify.decl.Flambda.Let_cont
             (Simplify.decl.Flambda.Recursive handlers)).

(* ======================================================================== *)
(* 2. The opening, the turns, and the group after the turns                 *)
(* ======================================================================== *)

(* The model's terms for the opening of the [Let_cont]: the group of
   handlers, the body, and the metadata under which the body is simplified. *)
Record rec_opening : Type := {
  ro_handlers : group_type;
  ro_body : FlambdaTermLanguage.expr;
  ro_metadata_of : Kc -> handler_metadata
}.

(* What the way down of the body is given: its term, [tenv], no earlier
   use, and the metadata of the opening. *)
Definition rec_body_world (tenv : Typing_env.t) (o : rec_opening)
    : down_world :=
  {| dw_term := ro_body o; dw_tenv := tenv; dw_old := fun _ => [];
     dw_metadata_of := ro_metadata_of o |}.

(* One turn of the loop: the continuation taken and its handler's term, each
   with its reading; the handler's environment and metadata; the state and
   accumulator at the call on it; what its way down passes to its callback;
   and the variant of the handler's term of which its [down_post] holds. *)
Record rec_turn : Type := {
  rt_cont : Kc;
  rt_k : continuation;
  rt_expr : FlE;
  rt_term : FlambdaTermLanguage.expr;
  rt_target : Typing_env.t;
  rt_metadata_of : Kc -> handler_metadata;
  rt_x2 : ocaml_state;
  rt_dacc_h : DAt;
  rt_y0 : ocaml_state;
  rt_dacc_ah : DAt;
  rt_se_h : SEt;
  rt_variant : FlambdaTermLanguage.expr
}.

(* What the way down of the handler of a turn is given. *)
Definition rec_turn_world (t : rec_turn) : down_world :=
  {| dw_term := rt_term t; dw_tenv := rt_target t; dw_old := fun _ => [];
     dw_metadata_of := rt_metadata_of t |}.

(* [down_post] (SimplifyExprInductionSpec.v) with its variant [e_m'] given:
   [down_post] says what [down_post_at] says, for some variant. *)
Definition down_post_at (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (w : down_world) (s : ocaml_state) (dacc : DAt) (s1 : ocaml_state)
    (dacc1 : DAt) (se : SEt) (e_m' : FlambdaTermLanguage.expr) : Prop :=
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

(* [down_post_at] of a turn: what the way down of its handler gives its
   callback, at the variant of the turn. *)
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

(* The group after the turns: the term of a handler that has a turn is the
   variant of that turn; the other handlers are unchanged. *)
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

(* The environments after the turns: a continuation that has a turn has
   the environment of that turn; any other has none. *)
Definition target_after (hist : list rec_turn) (k : continuation)
    : option Typing_env.t :=
  match turn_of k hist with
  | Some t => Some (rt_target t)
  | None => None
  end.

(* ======================================================================== *)
(* 3. The nest of the clause of [asks]                                      *)
(* ======================================================================== *)

(* What the path has after the body and keeps through the loop: the values
   given by [rec_handlers_station] that the stations of the loop use, the
   parts of the opening, and the simplified body. *)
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

(* What is asked at the call of the [down_to_up], at the state [x], after a
   call of the loop at [xl] with the turns [hist]. [body''] is the variant of
   the body of which the body's [down_post] holds. *)
Definition rec_end_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t) (o : rec_opening)
    (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt)
    (body'' : FlambdaTermLanguage.expr) (hist : list rec_turn)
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
           (* CR-someday mshinwell: [entries_admit] leaves out a run in which an
              entry into a handler of the group does not start it under the
              environment of its turn, or enters a handler that has no turn.
              FlambdaModelEntriesSpec.v holds the statements for the entries. *)
           entries_admit (within_all good outers) tenv (target_after hist)
             (handlers_after hist (ro_handlers o)) body'').

(* What is asked where the loop takes a continuation, at a call of the loop
   at the state [xl] with the turns [hist]; [next] is what the next call of
   the loop asks. *)
Definition rec_turn_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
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
    (decisions : Simplify.decl.Unbox_continuation_params.Decisions.t)
    (dacc_h : DAt) (x2 : ocaml_state),
    rec_pick_station (rc_chs cx) reach n xl cont reach1 hp hh hc x1 ->
    rec_enter_station (rc_common cx) c dacc_l (rc_ip cx) cont hp hc n x1 cold
      decisions dacc_h x2 ->
    exists (params : list variable) (metadata : handler_metadata)
      (h_m : FlambdaTermLanguage.expr) (target : Typing_env.t)
      (metadata_h : Kc -> handler_metadata),
      FlambdaContainerTypesSpec.lookup (cont_of (Xs x2) cont) (ro_handlers o)
      = Some (Handler params metadata h_m)
      /\ ok St x2
      /\ stays St xl x2
      /\ held St x2 (dacc_h, hh)
      /\ covered h_m
      /\ reads x2 hh h_m
      (* CR-someday mshinwell: The clause leaves out a turn for which the
         handler's accumulator has no reading [target] that keeps [tenv]. *)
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
           (h'' : FlambdaTermLanguage.expr),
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

(* What is asked at a call of the loop at the state [xl], with the turns
   [hist] and the loop's fuel [fl]. Out of that fuel only the two conditions
   are asked; with them SimplifyLetContRecursiveCallsSpec.v says that the call
   does not return. *)
Fixpoint rec_loop_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (n : nat) (o : rec_opening)
    (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt)
    (body'' : FlambdaTermLanguage.expr) (cx : rec_context)
    (fl : fuel) (hist : list rec_turn) (c : LCSt) (cue : CUEt)
    (reach done : KSx.t) (hs : KMx.t HADT) (dacc_l : DAt) (xl : ocaml_state)
    {struct fl} : Prop :=
  (* CR-someday mshinwell: At either fuel, where no continuation is left, the
     clause leaves out a run in which a continuation was lifted, or in which
     the one simplified handler of the group is to be specialized. *)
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

(* What is asked after the call on the body at [vb], for whatever its
   [down_post] gives the callback and the variant [body''] of which it holds:
   [not_lifting_out_at], and [rec_loop_asks] with no turn at the first call
   of the loop. *)
Definition rec_after_body_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (n : nat) (o : rec_opening)
    (ip : BPs) (chs : ORHs) (dj : DEt) (plc : LCSt) (dacc_b : DAt)
    (body : FlE) (vb : ocaml_state) : Prop :=
  forall (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt)
    (body'' : FlambdaTermLanguage.expr),
    ok St s0 ->
    stays St vb s0 ->
    down_post_at St Rs Xs Ss Wks good uses_of kept (rec_body_world tenv o) vb
      dacc_b s0 dacc0 se0 body'' ->
    (* CR-someday mshinwell: [not_lifting_out_at] leaves out a run in which
       the accumulator given to the body's callback is lifting a continuation
       out. *)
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

(* What is asked at the call on the body, at the state [vb], with the
   accumulator [dacc_b] and the term [body] of the text. *)
Definition rec_body_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (covered : FlambdaTermLanguage.expr -> Prop) (uses_of : uses_of_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (e_m : FlambdaTermLanguage.expr) (o : rec_opening) (dacc_b : DAt) (body : FlE)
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

(* The clause of [asks] at a recursive [Let_cont]; [A] is the premise that it
   asks of the terms inside. Where [Expr.descr] answers a recursive
   [Let_cont], the clause asks [still_recording_at] at every fuel. For each
   result of the stations up to the body, some opening must satisfy
   [rec_body_asks] and [rec_after_body_asks]. No statement of this folder
   gives this clause of a run of the compiler. The list of record has no entry
   for the call of [Continuation.Lmap.map] in [rec_prefix_station]
   (SimplifyLetContRecursiveCallsSpec.v), so the facts of the states that the
   clause asks do not follow from it. *)
Definition let_cont_rec_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (expr : FlE)
    (handlers_m : group_type) (body_m : FlambdaTermLanguage.expr) : Prop :=
  (* CR-someday mshinwell: The clause leaves out an outer call at which
     [uses_of] gives a nonempty list of uses for a continuation held at
     [s]. *)
  (forall (k : Kc) (us : uses_type),
     held St s k -> uses_of s dacc k us -> us = [])
  /\ later_ok St s expr (Simplify.decl.Flambda.Expr.descr expr)
       (fun _ d s1 =>
          forall (handlers : RLCHt) (n : nat),
            d
            = Simplify.decl.Flambda.Let_cont
                (Simplify.decl.Flambda.Recursive handlers) ->
            (* CR-someday mshinwell: [still_recording_at] leaves out a run in
               which the replay returns an answer other than
               [Still_recording]. *)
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

(* If [A] implies [A'] everywhere, the clause of [asks] at [A] implies the
   clause at [A']: [A] occurs in the clause only positively, at the body and
   at the handlers. *)
Definition let_cont_rec_asks_monotone_statement : Prop :=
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
      (handlers_m : group_type) (body_m : FlambdaTermLanguage.expr),
      let_cont_rec_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A s dacc tenv metadata_of expr handlers_m body_m ->
      let_cont_rec_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A' s dacc tenv metadata_of expr handlers_m body_m.
