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


(* THE INDUCTION OVER A TERM: THE STATEMENT OF [simplify_expr] AND
   [rebuild_expr] (Simplify_expr.v) FOR EVERY TERM, BY INDUCTION ON
   THE FUEL OF THE ROCQ TEXT, from one premise for each constructor
   and each way. Statements only; the proofs are in
   SimplifyExprInductionProofs.v.

   THE FORM: A CALL OF THE CONTINUATION. The name stands for what
   follows; it does not say that the continuation is called. A function
   [f] of the shape of [simplify_expr] (an accumulator, a term, a
   continuation [down_to_up]) or of [rebuild_expr] (a simplified
   expression, an upwards accumulator, a continuation [after_rebuild])
   does rightly ([gcalled], over a machine; [down_at] and [up_at], over
   [M]) if: from every state [s] with [ok] at which [pre] holds, where
   the run of [f] RETURNS [out] at [s'], [out] and [s'] are what a run
   of the continuation returns, at the same fuel of the run, from a
   state [s1] with [ok] that [s] stays to (at the states of record, [s]
   or one after it), on values at which [post] holds. The statement does
   not say that [f] called the continuation, nor how often. NOTHING IS
   ASKED OF THE CONTINUATION: the form is of every continuation, so a
   case may give the statement of a term inside a continuation of its
   own. Nothing is said where the run raises or is out of fuel. The run
   of the continuation is at the fuel of the run of [f] (the bind of the
   monad runs each part at the fuel of the whole).

   [pre] AND [post] OF THE WAY DOWN ([down_pre], [down_post]) are those
   of the landed form [down] (SimplifyExprFormsSpec.v), with every
   reading at the state where it is read: the accumulator and the term
   are held, the term reads as [e_m] that [covered] admits, the
   accumulator reads as [tenv], which fits, the uses of each
   continuation read as [old] (of every continuation: a term inside is
   simplified at a later state, where more are held), under
   what the constructor asks ([asks]); of what [down_to_up] is given:
   it is held, and for some variant [e_m'] of [e_m], the new uses of
   each continuation held at the state of the call show the exits of
   [e_m'] at every list of outer places and keep [tenv], [kept]
   relates the two accumulators, and the simplified expression has
   the data of [e_m'] by the landed [term_data] (its argument
   [in_work], the data of a [Let], a [Let_cont] and an [Apply], given
   at each state, as the readings). [pre] AND [post] OF THE WAY UP
   ([up_pre], [up_post]) are those of the landed form [up], the
   answers related to the accumulator by the argument [answers_of], as
   in that form (the one choice sets it to the landed [uacc_relates],
   SimplifyExprUpRelationSpec.v, at some map [handler_of] of the
   handlers, [relates_at], and what more the cases need).

   THE INDUCTION ([simplify_expr_induction_statement]): the two ways
   at one fuel ([both_at]: [simplify_expr] and [rebuild_expr] at it)
   hold at every fuel, where [covered] admits only terms of the eight
   constructors and, for each constructor and each way, a hypothesis
   gives the way at the fuel at the terms of the constructor
   ([down_case], [up_case]: 16 premises). TWO INDUCTIONS, ONE AFTER THE
   OTHER: THE WAY UP FIRST, its hypothesis the way up at every smaller
   fuel ([up_below]); THEN THE WAY DOWN, its hypothesis the way down at
   every smaller fuel AND THE WAY UP AT EVERY FUEL ([down_below]). So
   because the way up of the text never calls the way down:
   [rebuild_expr] is defined before [simplify_expr] in
   Simplify_expr.v and is given no function of the way down, nor are
   the declared functions of the way up ([rebuild_let],
   [rebuild_let_cont], [rebuild_apply], [rebuild_switch],
   [rebuild_apply_cont], [EB.rebuild_invalid]); the way down calls the
   way up (the text of an [Apply] gives [rebuild_expr] at the smaller
   fuel to [simplify_apply]; [simplify_toplevel_common] rebuilds the
   body of a function AT THE FUEL OF THE RUN, [let_fuel!], which a
   hypothesis at the smaller fuels would not give). The way up is of
   [rebuild_expr] on a whole simplified expression: the local function
   of its text on the rest of the lets and let-conts, at a fuel, runs
   as [rebuild_expr] one fuel above on an expression with those parts
   (the landed [simplified_eliminator]), which is below the fuel of
   the call. The same over a machine
   ([gexpr_induction_statement], with the cases indexed by a type, the
   two ways together at the smaller fuels; and
   [gexpr_up_then_down_statement], the two inductions one after the
   other), for an example at a small machine; that [down_at] and [up_at] are
   [gcalled] at the machine of the text ([down_at_gcalled_statement],
   [up_at_gcalled_statement]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv FlambdaMeetSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Rebuilt_expr Simplified_expr Simplify_common Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyReachedSpec SimplifyTextCallsSpec SimplifyExprFormsSpec
  SimplifyExprUpRelationSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Over a machine                                                        *)
(* ======================================================================== *)

(* THE FORM: where the run of [f] RETURNS [out] at [s'], [out] and [s']
   are what a run of the continuation [k] returns, at the same fuel of
   the run, from a state with [ok_s] that the state given stays to by
   [stays_s], on values at which [post] holds. It does not say that [f]
   called [k], nor how often. *)
Definition gcalled (MC : machine) (ok_s : m_state MC -> Prop)
    (stays_s : m_state MC -> m_state MC -> Prop) {W X Y A B O : Type}
    (pre : W -> m_state MC -> X -> Y -> Prop)
    (post : W -> m_state MC -> X -> Y -> m_state MC -> A -> B -> Prop)
    (f : X -> Y -> (A -> B -> m_comp MC O) -> m_comp MC O) : Prop :=
  forall (w : W) (x : X) (y : Y) (k : A -> B -> m_comp MC O) (n : nat)
    (s : m_state MC) (out : O) (s' : m_state MC),
    ok_s s -> pre w s x y ->
    m_run MC O (f x y k) n s = GReturned out s' ->
    exists (s1 : m_state MC) (a : A) (b : B),
      ok_s s1 /\ stays_s s s1 /\ post w s x y s1 a b
      /\ m_run MC O (k a b) n s1 = GReturned out s'.

(* [pre] at the worlds of one case only. *)
Definition gpre_at {S W X Y : Type} (is_c : W -> Prop)
    (pre : W -> S -> X -> Y -> Prop) : W -> S -> X -> Y -> Prop :=
  fun w s x y => is_c w /\ pre w s x y.

(* The two ways at one fuel. *)
Definition gboth (MC : machine) (ok_s : m_state MC -> Prop)
    (stays_s : m_state MC -> m_state MC -> Prop)
    {W1 X1 Y1 A1 B1 O1 W2 X2 Y2 A2 B2 O2 : Type}
    (simp :
       fuel -> X1 -> Y1 -> (A1 -> B1 -> m_comp MC O1) -> m_comp MC O1)
    (reb : fuel -> X2 -> Y2 -> (A2 -> B2 -> m_comp MC O2) -> m_comp MC O2)
    (pre1 : W1 -> m_state MC -> X1 -> Y1 -> Prop)
    (post1 :
       W1 -> m_state MC -> X1 -> Y1 -> m_state MC -> A1 -> B1 -> Prop)
    (pre2 : W2 -> m_state MC -> X2 -> Y2 -> Prop)
    (post2 :
       W2 -> m_state MC -> X2 -> Y2 -> m_state MC -> A2 -> B2 -> Prop)
    (f : fuel) : Prop :=
  gcalled MC ok_s stays_s pre1 post1 (simp f)
  /\ gcalled MC ok_s stays_s pre2 post2 (reb f).

(* THE INDUCTION OVER A MACHINE: the cases indexed by [C]; every world
   at which [pre] holds is of a case; at each case and each way, the
   two ways at every smaller fuel give the way at the fuel. *)
Definition gexpr_induction_statement : Prop :=
  forall (MC : machine) (ok_s : m_state MC -> Prop)
    (stays_s : m_state MC -> m_state MC -> Prop)
    (C W1 X1 Y1 A1 B1 O1 W2 X2 Y2 A2 B2 O2 : Type)
    (simp :
       fuel -> X1 -> Y1 -> (A1 -> B1 -> m_comp MC O1) -> m_comp MC O1)
    (reb : fuel -> X2 -> Y2 -> (A2 -> B2 -> m_comp MC O2) -> m_comp MC O2)
    (pre1 : W1 -> m_state MC -> X1 -> Y1 -> Prop)
    (post1 :
       W1 -> m_state MC -> X1 -> Y1 -> m_state MC -> A1 -> B1 -> Prop)
    (pre2 : W2 -> m_state MC -> X2 -> Y2 -> Prop)
    (post2 :
       W2 -> m_state MC -> X2 -> Y2 -> m_state MC -> A2 -> B2 -> Prop)
    (case1 : C -> W1 -> Prop) (case2 : C -> W2 -> Prop),
    (forall w s x y, pre1 w s x y -> exists c : C, case1 c w) ->
    (forall w s x y, pre2 w s x y -> exists c : C, case2 c w) ->
    (forall (c : C) (f : fuel),
       (forall f' : fuel, below f' f ->
          gboth MC ok_s stays_s simp reb pre1 post1 pre2 post2 f') ->
       gcalled MC ok_s stays_s (gpre_at (case1 c) pre1) post1 (simp f)) ->
    (forall (c : C) (f : fuel),
       (forall f' : fuel, below f' f ->
          gboth MC ok_s stays_s simp reb pre1 post1 pre2 post2 f') ->
       gcalled MC ok_s stays_s (gpre_at (case2 c) pre2) post2 (reb f)) ->
    forall f : fuel, gboth MC ok_s stays_s simp reb pre1 post1 pre2 post2 f.

(* THE TWO INDUCTIONS OVER A MACHINE, ONE AFTER THE OTHER: at each case
   of the way up, the way up at every smaller fuel gives it at the
   fuel; at each case of the way down, the way down at every smaller
   fuel and the way up at every fuel give it at the fuel. *)
Definition gexpr_up_then_down_statement : Prop :=
  forall (MC : machine) (ok_s : m_state MC -> Prop)
    (stays_s : m_state MC -> m_state MC -> Prop)
    (C W1 X1 Y1 A1 B1 O1 W2 X2 Y2 A2 B2 O2 : Type)
    (simp :
       fuel -> X1 -> Y1 -> (A1 -> B1 -> m_comp MC O1) -> m_comp MC O1)
    (reb : fuel -> X2 -> Y2 -> (A2 -> B2 -> m_comp MC O2) -> m_comp MC O2)
    (pre1 : W1 -> m_state MC -> X1 -> Y1 -> Prop)
    (post1 :
       W1 -> m_state MC -> X1 -> Y1 -> m_state MC -> A1 -> B1 -> Prop)
    (pre2 : W2 -> m_state MC -> X2 -> Y2 -> Prop)
    (post2 :
       W2 -> m_state MC -> X2 -> Y2 -> m_state MC -> A2 -> B2 -> Prop)
    (case1 : C -> W1 -> Prop) (case2 : C -> W2 -> Prop),
    (forall w s x y, pre1 w s x y -> exists c : C, case1 c w) ->
    (forall w s x y, pre2 w s x y -> exists c : C, case2 c w) ->
    (forall (c : C) (f : fuel),
       (forall f' : fuel, below f' f ->
          gcalled MC ok_s stays_s pre2 post2 (reb f')) ->
       gcalled MC ok_s stays_s (gpre_at (case2 c) pre2) post2 (reb f)) ->
    (forall (c : C) (f : fuel),
       (forall f' : fuel, below f' f ->
          gcalled MC ok_s stays_s pre1 post1 (simp f'))
       /\ (forall f' : fuel, gcalled MC ok_s stays_s pre2 post2 (reb f')) ->
       gcalled MC ok_s stays_s (gpre_at (case1 c) pre1) post1 (simp f)) ->
    forall f : fuel, gboth MC ok_s stays_s simp reb pre1 post1 pre2 post2 f.

(* ======================================================================== *)
(* 2. The way down and the way up, over [M]                                 *)
(* ======================================================================== *)

(* The uses of continuations: for each, a list of an environment and
   the arguments. *)
Definition uses_type : Type :=
  list (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple).

(* WHAT THE WAY DOWN IS GIVEN BESIDE THE ARGUMENTS: the term of the
   model, the environment, the uses before, the metadata of the
   handlers. *)
Record down_world : Type := {
  dw_term : FlambdaModel.expr;
  dw_tenv : FlambdaTypingEnv.Typing_env.t;
  dw_old : SimplifyPort.decl.Continuation.t -> uses_type;
  dw_metadata_of :
    SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata
}.

(* WHAT THE WAY UP IS GIVEN BESIDE THE ARGUMENTS: the environment, the
   answers, the free names so far, the term of the model. *)
Record up_world : Type := {
  uw_tenv : FlambdaTypingEnv.Typing_env.t;
  uw_after : FlambdaModelExitsSpec.answers;
  uw_names : list FlambdaModel.variable;
  uw_term : FlambdaModel.expr
}.

(* The property [good] of the model's exits. *)
Definition good_type : Type :=
  FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
  FlambdaSemanticsSpec.env -> Prop.

(* [pre] OF THE WAY DOWN, at the state [s] of the call. *)
Definition down_pre (St : states) (Rs : ocaml_state -> readings)
    (covered : FlambdaModel.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> SimplifyPort.decl.Continuation.t ->
       uses_type -> Prop)
    (reads :
       ocaml_state -> SimplifyPort.decl.Flambda.Expr.t ->
       FlambdaModel.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata) ->
       SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (w : down_world) (s : ocaml_state) (dacc : DA.t)
    (expr : SimplifyPort.decl.Flambda.Expr.t) : Prop :=
  held St s (dacc, expr)
  /\ covered (dw_term w)
  /\ reads s expr (dw_term w)
  /\ accumulator_reads (Rs s) dacc (dw_tenv w)
  /\ FlambdaMeetSpec.typing_env_fits (dw_tenv w)
  /\ (forall k : SimplifyPort.decl.Continuation.t,
        uses_of s dacc k (dw_old w k))
  /\ asks s dacc (dw_tenv w) (dw_metadata_of w) expr (dw_term w).

(* [post] OF THE WAY DOWN: of what [down_to_up] is given at [s1]. *)
Definition down_post (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type)
    (uses_of :
       ocaml_state -> DA.t -> SimplifyPort.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (w : down_world) (s : ocaml_state) (dacc : DA.t)
    (expr : SimplifyPort.decl.Flambda.Expr.t) (s1 : ocaml_state)
    (dacc1 : DA.t) (se : SimplifyPort.decl.Simplified_expr.t) : Prop :=
  held St s1 (dacc1, se)
  /\ exists e_m' : FlambdaModel.expr,
       variant (dw_term w) e_m'
       /\ (forall k : SimplifyPort.decl.Continuation.t,
             held St s k ->
             exists new : uses_type,
               uses_of s1 dacc1 k (new ++ dw_old w k)
               /\ FlambdaModelExitsSpec.exits_shown_all good (dw_tenv w)
                    e_m' (cont_of (Xs s1) k) (dw_metadata_of w k) new
               /\ uses_know (dw_tenv w) new)
       /\ kept s dacc s1 dacc1
       /\ term_data (Rs s1) (Xs s1) (Ss s1) (Wks s1) good e_m' (dw_tenv w) se.

(* THE WAY DOWN of a function of the shape of [simplify_expr]. *)
Definition down_at (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> SimplifyPort.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> SimplifyPort.decl.Flambda.Expr.t ->
       FlambdaModel.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata) ->
       SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (simplify : down_function) : Prop :=
  forall (w : down_world) (dacc : DA.t)
    (expr : SimplifyPort.decl.Flambda.Expr.t)
    (down_to_up :
       SimplifyPort.decl.Simplify_common.down_to_up
         SimplifyPort.decl.Simplified_expr.t)
    (n : nat) (s : ocaml_state)
    (out : SimplifyPort.decl.Simplified_expr.t * DA.t) (s' : ocaml_state),
    ok St s ->
    down_pre St Rs covered uses_of reads asks w s dacc expr ->
    run (simplify dacc expr down_to_up) n s = Returned out s' ->
    exists (s1 : ocaml_state) (dacc1 : DA.t)
      (se : SimplifyPort.decl.Simplified_expr.t),
      ok St s1 /\ SimplifyStatesSpec.stays St s s1
      /\ down_post St Rs Xs Ss Wks good uses_of kept w s dacc expr s1 dacc1
           se
      /\ run (down_to_up dacc1 se) n s1 = Returned out s'.

(* The answers are related to the accumulator by the landed
   [uacc_relates], at some map of the handlers. *)
Definition relates_at (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (s : ocaml_state)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  exists handler_of :
      SimplifyPort.decl.Continuation.t -> FlambdaModel.continuation_handler,
    uacc_relates (Rs s) (Xs s) (Us s) (Ws s) (Is s) handler_of uacc after.

(* THE RELATION OF AN UPWARDS ACCUMULATOR AND THE ANSWERS, AN ARGUMENT
   (as in the landed form [up]): at the state, of the accumulator, the
   environment and the answers. The one choice sets it (to
   [relates_at] and what more the way up of a case needs). *)
Definition answers_of_type : Type :=
  ocaml_state -> SimplifyPort.decl.Upwards_acc.t ->
  FlambdaTypingEnv.Typing_env.t -> FlambdaModelExitsSpec.answers -> Prop.

(* [pre] OF THE WAY UP, at the state [s] of the call. *)
Definition up_pre (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (covered : FlambdaModel.expr -> Prop)
    (asks_up :
       ocaml_state -> SimplifyPort.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       SimplifyPort.decl.Simplified_expr.t -> FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Prop)
    (w : up_world) (s : ocaml_state)
    (se : SimplifyPort.decl.Simplified_expr.t)
    (uacc : SimplifyPort.decl.Upwards_acc.t) : Prop :=
  held St s (se, uacc)
  /\ covered (uw_term w)
  /\ term_data (Rs s) (Xs s) (Ss s) (Wks s) good (uw_term w) (uw_tenv w) se
  /\ asks_up s uacc (uw_tenv w) se (uw_term w)
  /\ acc_ok s uacc
  /\ answers_of s uacc (uw_tenv w) (uw_after w)
  /\ answers_ok (uw_term w) (uw_after w)
  /\ uacc_names (Xs s) (Us s) uacc (uw_names w).

(* [post] OF THE WAY UP: of what [after_rebuild] is given at [s1]. The
   accumulator handed on keeps the upwards environment, the creation
   accumulator and the result of the flow of the one given (no function
   of the way up of an expression writes that field). *)
Definition up_post (St : states) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (acc_ok : ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Prop)
    (w : up_world) (s : ocaml_state)
    (se : SimplifyPort.decl.Simplified_expr.t)
    (uacc : SimplifyPort.decl.Upwards_acc.t) (s1 : ocaml_state)
    (re : SimplifyPort.decl.Rebuilt_expr.t)
    (uacc1 : SimplifyPort.decl.Upwards_acc.t) : Prop :=
  held St s1 (re, uacc1)
  /\ ue_of (Xs s1) uacc1 = ue_of (Xs s) uacc
  /\ SimplifyPort.env.Upwards_acc.creation_dacc (ua_text (Xs s1) uacc1)
     = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text (Xs s) uacc)
  /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text (Xs s1) uacc1)
     = SimplifyPort.env.Upwards_acc.flow_result (ua_text (Xs s) uacc)
  /\ exists e' : FlambdaModel.expr,
       rebuilt_reads (Xs s1) re e'
       /\ FlambdaModelExitsSpec.rebuilt_under good (uw_tenv w) (uw_after w)
            (uw_term w) e'
       /\ acc_ok s1 uacc1
       /\ uacc_names (Xs s1) (Us s1) uacc1
            (uw_names w ++ FlambdaBindersSpec.free_variables_of_expr e').

(* THE WAY UP of a function of the shape of [rebuild_expr]. *)
Definition up_at (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (covered : FlambdaModel.expr -> Prop)
    (asks_up :
       ocaml_state -> SimplifyPort.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       SimplifyPort.decl.Simplified_expr.t -> FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Prop)
    (rebuild : up_function) : Prop :=
  forall (w : up_world) (se : SimplifyPort.decl.Simplified_expr.t)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
    (n : nat) (s : ocaml_state)
    (out : SimplifyPort.decl.Rebuilt_expr.t
           * SimplifyPort.decl.Upwards_acc.t)
    (s' : ocaml_state),
    ok St s ->
    up_pre St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok covered asks_up
      acc_ok
      w s se uacc ->
    run (rebuild se uacc after_rebuild) n s = Returned out s' ->
    exists (s1 : ocaml_state) (re : SimplifyPort.decl.Rebuilt_expr.t)
      (uacc1 : SimplifyPort.decl.Upwards_acc.t),
      ok St s1 /\ SimplifyStatesSpec.stays St s s1
      /\ up_post St Xs Us good acc_ok w s se uacc s1 re uacc1
      /\ run (after_rebuild re uacc1) n s1 = Returned out s'.

(* ======================================================================== *)
(* 3. The induction                                                         *)
(* ======================================================================== *)

(* THE TWO WAYS AT ONE FUEL: [simplify_expr] and [rebuild_expr]. *)
Definition both_at (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> SimplifyPort.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> SimplifyPort.decl.Flambda.Expr.t ->
       FlambdaModel.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata) ->
       SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> SimplifyPort.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       SimplifyPort.decl.Simplified_expr.t -> FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Prop)
    (f : fuel) : Prop :=
  down_at St Rs Xs Ss Wks good covered uses_of kept reads asks
    (SimplifyPort.Simplify_expr.simplify_expr f)
  /\ up_at St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok covered asks_up
    acc_ok
       (SimplifyPort.Simplify_expr.rebuild_expr f).

(* THE HYPOTHESIS OF THE WAY UP AT [f]: the way up at every smaller
   fuel. *)
Definition up_below (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok :
       FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> SimplifyPort.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       SimplifyPort.decl.Simplified_expr.t -> FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Prop)
    (f : fuel) : Prop :=
  forall f' : fuel, below f' f ->
    up_at St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok covered asks_up
      acc_ok (SimplifyPort.Simplify_expr.rebuild_expr f').

(* THE HYPOTHESIS OF THE WAY DOWN AT [f]: the way down at every smaller
   fuel, AND THE WAY UP AT EVERY FUEL. *)
Definition down_below (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> SimplifyPort.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> SimplifyPort.decl.Flambda.Expr.t ->
       FlambdaModel.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata) ->
       SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> SimplifyPort.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       SimplifyPort.decl.Simplified_expr.t -> FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Prop)
    (f : fuel) : Prop :=
  (forall f' : fuel, below f' f ->
     down_at St Rs Xs Ss Wks good covered uses_of kept reads asks
       (SimplifyPort.Simplify_expr.simplify_expr f'))
  /\ (forall f' : fuel,
        up_at St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok covered
          asks_up acc_ok (SimplifyPort.Simplify_expr.rebuild_expr f')).

(* THE PREMISE OF THE WAY DOWN AT ONE CONSTRUCTOR ([is_c]): the way
   down at every smaller fuel and the way up at every fuel
   ([down_below]) give the way down at the fuel at the terms of the
   constructor. *)
Definition down_case (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> SimplifyPort.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> SimplifyPort.decl.Flambda.Expr.t ->
       FlambdaModel.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata) ->
       SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> SimplifyPort.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       SimplifyPort.decl.Simplified_expr.t -> FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Prop)
    (is_c : FlambdaModel.expr -> Prop) : Prop :=
  forall f : fuel,
    down_below St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok f ->
    down_at St Rs Xs Ss Wks good (fun e_m => covered e_m /\ is_c e_m)
      uses_of kept reads asks (SimplifyPort.Simplify_expr.simplify_expr f).

(* THE PREMISE OF THE WAY UP AT ONE CONSTRUCTOR: the way up at every
   smaller fuel ([up_below]) gives the way up at the fuel at the terms
   of the constructor. *)
Definition up_case (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> SimplifyPort.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> SimplifyPort.decl.Flambda.Expr.t ->
       FlambdaModel.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata) ->
       SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> SimplifyPort.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       SimplifyPort.decl.Simplified_expr.t -> FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Prop)
    (is_c : FlambdaModel.expr -> Prop) : Prop :=
  forall f : fuel,
    up_below St Rs Xs Ss Wks Us Ws Is good covered answers_of answers_ok
      asks_up acc_ok f ->
    up_at St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok
      (fun e_m => covered e_m /\ is_c e_m) asks_up acc_ok
      (SimplifyPort.Simplify_expr.rebuild_expr f).

(* A [Let_static]. *)
Definition is_let_static (e_m : FlambdaModel.expr) : Prop :=
  exists bindings body, e_m = FlambdaModel.Let_static bindings body.

(* The terms that [covered] admits are of the eight constructors. *)
Definition in_eight (covered : FlambdaModel.expr -> Prop) : Prop :=
  forall e_m : FlambdaModel.expr,
    covered e_m ->
    is_let e_m \/ is_let_cont e_m \/ is_let_cont_recursive e_m
    \/ is_apply e_m \/ is_apply_cont e_m \/ is_switch e_m
    \/ is_invalid e_m \/ is_let_static e_m.

(* THE INDUCTION, at the states that the list of record reaches from
   the starts: the two ways hold at every fuel, from the 16 premises
   of the cases. The premise of the way up of an [Apply_cont] is
   [up_case .. is_apply_cont]. *)
Definition simplify_expr_induction_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> SimplifyPort.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> SimplifyPort.decl.Flambda.Expr.t ->
       FlambdaModel.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata) ->
       SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> SimplifyPort.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       SimplifyPort.decl.Simplified_expr.t -> FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Prop),
    in_eight covered ->
    down_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok is_let ->
    down_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok
      is_let_cont ->
    down_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok
      is_let_cont_recursive ->
    down_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok is_apply ->
    down_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok
        is_apply_cont ->
    down_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok is_switch ->
    down_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok is_invalid ->
    down_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok
      is_let_static ->
    up_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok is_let ->
    up_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok
      is_let_cont ->
    up_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok
      is_let_cont_recursive ->
    up_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok is_apply ->
    up_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok
        is_apply_cont ->
    up_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok is_switch ->
    up_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok is_invalid ->
    up_case (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
      uses_of kept reads asks answers_of answers_ok asks_up acc_ok
      is_let_static ->
    forall f : fuel,
      both_at (record_states starts) Rs Xs Ss Wks Us Ws Is good covered
        uses_of kept reads asks answers_of answers_ok asks_up acc_ok f.

(* ======================================================================== *)
(* 4. The form over [M] is the form over a machine                          *)
(* ======================================================================== *)

(* [down_at] is [gcalled] at the machine of the text. *)
Definition down_at_gcalled_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> SimplifyPort.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> SimplifyPort.decl.Flambda.Expr.t ->
       FlambdaModel.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata) ->
       SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (simplify : down_function),
    down_at St Rs Xs Ss Wks good covered uses_of kept reads asks simplify
    <-> gcalled port_machine (ok St) (SimplifyStatesSpec.stays St)
          (down_pre St Rs covered uses_of reads asks)
          (down_post St Rs Xs Ss Wks good uses_of kept) simplify.

(* [up_at] is [gcalled] at the machine of the text. *)
Definition up_at_gcalled_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (covered : FlambdaModel.expr -> Prop)
    (asks_up :
       ocaml_state -> SimplifyPort.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       SimplifyPort.decl.Simplified_expr.t -> FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Prop)
    (rebuild : up_function),
    up_at St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok covered asks_up
      acc_ok
      rebuild
    <-> gcalled port_machine (ok St) (SimplifyStatesSpec.stays St)
          (up_pre St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok covered
            asks_up
             acc_ok)
          (up_post St Xs Us good acc_ok) rebuild.
