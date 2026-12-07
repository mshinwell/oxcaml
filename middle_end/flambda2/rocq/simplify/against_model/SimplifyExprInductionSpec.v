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


(* Statements of the theorems of SimplifyExprInductionProofs.v: the
   induction over a term, which gives properties of [simplify_expr] and
   [rebuild_expr] (Simplify_expr.v) at every fuel, for the terms that
   [covered] admits, from a case premise for each of eight constructors and
   each way. README.md explains the terms reading, model, Rocq text of
   Simplify, fuel, the way down and the way up, [ok], [stays], states of
   record, the machine of the text and the choice.

   [gcalled], [down_at] and [up_at] give the form of the statements: where
   a function of the shape of [simplify_expr] or [rebuild_expr] returns,
   from a state with [ok] at which [pre] holds, its continuation returns the
   same value and state at the same fuel, from a later state with [ok], on
   values at which [post] holds. The form asks nothing of the continuation.

   [simplify_expr_induction_statement] concludes both ways at every fuel,
   at the states of record, assuming [in_eight covered] and the sixteen
   case premises [down_case] and [up_case]. It is two inductions, the way
   up first, since the way up never calls the way down. Over any machine,
   [gexpr_induction_statement] states the induction with both ways
   together and [gexpr_up_then_down_statement] as two inductions.
   [down_at_gcalled_statement] and [up_at_gcalled_statement] say that
   [down_at] and [up_at] are [gcalled] at the machine of the text. This
   file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv FlambdaMeetSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.env.Upwards_acc.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Rebuilt_expr Simplified_expr Simplify_common Upwards_acc.
From SimplifyAgainstModel Require FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyReachedSpec SimplifyTextCallsSpec SimplifyExprFormsSpec
  SimplifyExprUpRelationSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Over a machine                                                        *)
(* ======================================================================== *)

(* If [f] returns [out] at [s'] from [s] with [ok_s] and [pre], some [s1]
   satisfies [ok_s s1] and [stays_s s s1], and from [s1], [k] on arguments
   satisfying [post] returns [out] at [s'] at the same fuel. *)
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

(* [pre] restricted to the worlds of one case; a world [w] is what a way is
   given besides its arguments. *)
Definition gpre_at {S W X Y : Type} (is_c : W -> Prop)
    (pre : W -> S -> X -> Y -> Prop) : W -> S -> X -> Y -> Prop :=
  fun w s x y => is_c w /\ pre w s x y.

(* Both ways at the fuel [f]. *)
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

(* The induction over a machine, with the cases indexed by [C]: every
   world at which [pre1] or [pre2] holds is of a case, and at each case both
   ways at every smaller fuel give each way at the fuel. *)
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

(* The same as two inductions, the way up first: at each case, the way up
   at every smaller fuel gives the way up at the fuel, and the way down at
   every smaller fuel with the way up at every fuel gives the way down. *)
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

(* The uses of a continuation: for each use, a typing environment and the
   arguments. *)
Definition uses_type : Type :=
  list (FlambdaTypingEnv.Typing_env.t * list FlambdaIdentifiers.simple).

(* What the way down is given besides its arguments: the model's term, the
   typing environment, the uses of each continuation before the call, and
   the metadata of the handlers. *)
Record down_world : Type := {
  dw_term : FlambdaTermLanguage.expr;
  dw_tenv : FlambdaTypingEnv.Typing_env.t;
  dw_old : Simplify.decl.Continuation.t -> uses_type;
  dw_metadata_of :
    Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata
}.

(* What the way up is given besides its arguments: the typing environment,
   the answers, the free variables so far and the model's term. *)
Record up_world : Type := {
  uw_tenv : FlambdaTypingEnv.Typing_env.t;
  uw_after : FlambdaModelExitsSpec.answers;
  uw_names : list FlambdaIdentifiers.variable;
  uw_term : FlambdaTermLanguage.expr
}.

(* The type of the parameter [good] of the model's statements on exits. *)
Definition good_type : Type :=
  FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
  FlambdaSemanticsStateSpec.env -> Prop.

(* [pre] of the way down: the premises of [down] (SimplifyExprFormsSpec.v),
   with every reading taken at the state [s] of the call, and [s] holds the
   accumulator and the term. *)
Definition down_pre (St : states) (Rs : ocaml_state -> readings)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> Simplify.decl.Continuation.t ->
       uses_type -> Prop)
    (reads :
       ocaml_state -> Simplify.decl.Flambda.Expr.t ->
       FlambdaTermLanguage.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata) ->
       Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
    (w : down_world) (s : ocaml_state) (dacc : DA.t)
    (expr : Simplify.decl.Flambda.Expr.t) : Prop :=
  held St s (dacc, expr)
  /\ covered (dw_term w)
  /\ reads s expr (dw_term w)
  /\ accumulator_reads (Rs s) dacc (dw_tenv w)
  /\ FlambdaMeetSpec.typing_env_fits (dw_tenv w)
  /\ (forall k : Simplify.decl.Continuation.t,
        uses_of s dacc k (dw_old w k))
  /\ asks s dacc (dw_tenv w) (dw_metadata_of w) expr (dw_term w).

(* [post] of the way down holds of what [down_to_up] is given at [s1]: what
   [down] gives its continuation, with the readings at [s1] and the uses of
   each continuation held at [s]; and [s1] holds the results. *)
Definition down_post (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type)
    (uses_of :
       ocaml_state -> DA.t -> Simplify.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (w : down_world) (s : ocaml_state) (dacc : DA.t)
    (expr : Simplify.decl.Flambda.Expr.t) (s1 : ocaml_state)
    (dacc1 : DA.t) (se : Simplify.decl.Simplified_expr.t) : Prop :=
  held St s1 (dacc1, se)
  /\ exists e_m' : FlambdaTermLanguage.expr,
       variant (dw_term w) e_m'
       /\ (forall k : Simplify.decl.Continuation.t,
             held St s k ->
             exists new : uses_type,
               uses_of s1 dacc1 k (new ++ dw_old w k)
               /\ FlambdaModelExitsSpec.exits_shown_all good (dw_tenv w)
                    e_m' (cont_of (Xs s1) k) (dw_metadata_of w k) new
               /\ uses_know (dw_tenv w) new)
       /\ kept s dacc s1 dacc1
       /\ term_data (Rs s1) (Xs s1) (Ss s1) (Wks s1) good e_m' (dw_tenv w) se.

(* The way down for a function of the shape of [simplify_expr]: [down_pre]
   and [down_post] in the form of [gcalled]. *)
Definition down_at (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> Simplify.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> Simplify.decl.Flambda.Expr.t ->
       FlambdaTermLanguage.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata) ->
       Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
    (simplify : down_function) : Prop :=
  forall (w : down_world) (dacc : DA.t)
    (expr : Simplify.decl.Flambda.Expr.t)
    (down_to_up :
       Simplify.decl.Simplify_common.down_to_up
         Simplify.decl.Simplified_expr.t)
    (n : nat) (s : ocaml_state)
    (out : Simplify.decl.Simplified_expr.t * DA.t) (s' : ocaml_state),
    ok St s ->
    down_pre St Rs covered uses_of reads asks w s dacc expr ->
    run (simplify dacc expr down_to_up) n s = Returned out s' ->
    exists (s1 : ocaml_state) (dacc1 : DA.t)
      (se : Simplify.decl.Simplified_expr.t),
      ok St s1 /\ SimplifyStatesSpec.stays St s s1
      /\ down_post St Rs Xs Ss Wks good uses_of kept w s dacc expr s1 dacc1
           se
      /\ run (down_to_up dacc1 se) n s1 = Returned out s'.

(* The answers are related to the upwards accumulator by [uacc_relates]
   at some map [handler_of] of the handlers. *)
Definition relates_at (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (s : ocaml_state)
    (uacc : Simplify.decl.Upwards_acc.t)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  exists handler_of :
      Simplify.decl.Continuation.t -> FlambdaTermLanguage.continuation_handler,
    uacc_relates (Rs s) (Xs s) (Us s) (Ws s) (Is s) handler_of uacc after.

(* The type of [answers_of], a parameter as in the form [up]: a relation of
   the state, the upwards accumulator, the typing environment and the
   answers. The choice sets it to [the_answers_of]
   (SimplifyExprCorrectSpec.v). *)
Definition answers_of_type : Type :=
  ocaml_state -> Simplify.decl.Upwards_acc.t ->
  FlambdaTypingEnv.Typing_env.t -> FlambdaModelExitsSpec.answers -> Prop.

(* [pre] of the way up: the premises of [up] (SimplifyExprFormsSpec.v),
   with every reading taken at the state [s] of the call, and [s] holds the
   simplified expression and the accumulator. *)
Definition up_pre (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (asks_up :
       ocaml_state -> Simplify.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       Simplify.decl.Simplified_expr.t -> FlambdaTermLanguage.expr -> Prop)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop)
    (w : up_world) (s : ocaml_state)
    (se : Simplify.decl.Simplified_expr.t)
    (uacc : Simplify.decl.Upwards_acc.t) : Prop :=
  held St s (se, uacc)
  /\ covered (uw_term w)
  /\ term_data (Rs s) (Xs s) (Ss s) (Wks s) good (uw_term w) (uw_tenv w) se
  /\ asks_up s uacc (uw_tenv w) se (uw_term w)
  /\ acc_ok s uacc
  /\ answers_of s uacc (uw_tenv w) (uw_after w)
  /\ answers_ok (uw_term w) (uw_after w)
  /\ uacc_names (Xs s) (Us s) uacc (uw_names w).

(* [post] of the way up holds of what [after_rebuild] is given at [s1]. The
   accumulator handed on has the same upwards environment, creation
   accumulator and result of the flow as the one given. *)
Definition up_post (St : states) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop)
    (w : up_world) (s : ocaml_state)
    (se : Simplify.decl.Simplified_expr.t)
    (uacc : Simplify.decl.Upwards_acc.t) (s1 : ocaml_state)
    (re : Simplify.decl.Rebuilt_expr.t)
    (uacc1 : Simplify.decl.Upwards_acc.t) : Prop :=
  held St s1 (re, uacc1)
  /\ ue_of (Xs s1) uacc1 = ue_of (Xs s) uacc
  /\ Simplify.env.Upwards_acc.creation_dacc (ua_text (Xs s1) uacc1)
     = Simplify.env.Upwards_acc.creation_dacc (ua_text (Xs s) uacc)
  /\ Simplify.env.Upwards_acc.flow_result (ua_text (Xs s1) uacc1)
     = Simplify.env.Upwards_acc.flow_result (ua_text (Xs s) uacc)
  /\ exists e' : FlambdaTermLanguage.expr,
       rebuilt_reads (Xs s1) re e'
       /\ FlambdaModelExitsSpec.rebuilt_under good (uw_tenv w) (uw_after w)
            (uw_term w) e'
       /\ acc_ok s1 uacc1
       /\ uacc_names (Xs s1) (Us s1) uacc1
            (uw_names w ++ FlambdaBindersSpec.free_variables_of_expr e').

(* The way up for a function of the shape of [rebuild_expr]: [up_pre] and
   [up_post] in the form of [gcalled]. *)
Definition up_at (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (asks_up :
       ocaml_state -> Simplify.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       Simplify.decl.Simplified_expr.t -> FlambdaTermLanguage.expr -> Prop)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop)
    (rebuild : up_function) : Prop :=
  forall (w : up_world) (se : Simplify.decl.Simplified_expr.t)
    (uacc : Simplify.decl.Upwards_acc.t)
    (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
    (n : nat) (s : ocaml_state)
    (out : Simplify.decl.Rebuilt_expr.t
           * Simplify.decl.Upwards_acc.t)
    (s' : ocaml_state),
    ok St s ->
    up_pre St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok covered asks_up
      acc_ok
      w s se uacc ->
    run (rebuild se uacc after_rebuild) n s = Returned out s' ->
    exists (s1 : ocaml_state) (re : Simplify.decl.Rebuilt_expr.t)
      (uacc1 : Simplify.decl.Upwards_acc.t),
      ok St s1 /\ SimplifyStatesSpec.stays St s s1
      /\ up_post St Xs Us good acc_ok w s se uacc s1 re uacc1
      /\ run (after_rebuild re uacc1) n s1 = Returned out s'.

(* ======================================================================== *)
(* 3. The induction                                                         *)
(* ======================================================================== *)

(* Both ways at the fuel [f]: [simplify_expr] and [rebuild_expr]. *)
Definition both_at (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> Simplify.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> Simplify.decl.Flambda.Expr.t ->
       FlambdaTermLanguage.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata) ->
       Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> Simplify.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       Simplify.decl.Simplified_expr.t -> FlambdaTermLanguage.expr -> Prop)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop)
    (f : fuel) : Prop :=
  down_at St Rs Xs Ss Wks good covered uses_of kept reads asks
    (Simplify.Simplify_expr.simplify_expr f)
  /\ up_at St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok covered asks_up
    acc_ok
       (Simplify.Simplify_expr.rebuild_expr f).

(* The hypothesis of the way up at [f]: the way up at every smaller
   fuel. *)
Definition up_below (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok :
       FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> Simplify.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       Simplify.decl.Simplified_expr.t -> FlambdaTermLanguage.expr -> Prop)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop)
    (f : fuel) : Prop :=
  forall f' : fuel, below f' f ->
    up_at St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok covered asks_up
      acc_ok (Simplify.Simplify_expr.rebuild_expr f').

(* The hypothesis of the way down at [f]: the way down at every smaller
   fuel and the way up at every fuel. *)
Definition down_below (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> Simplify.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> Simplify.decl.Flambda.Expr.t ->
       FlambdaTermLanguage.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata) ->
       Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> Simplify.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       Simplify.decl.Simplified_expr.t -> FlambdaTermLanguage.expr -> Prop)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop)
    (f : fuel) : Prop :=
  (forall f' : fuel, below f' f ->
     down_at St Rs Xs Ss Wks good covered uses_of kept reads asks
       (Simplify.Simplify_expr.simplify_expr f'))
  /\ (forall f' : fuel,
        up_at St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok covered
          asks_up acc_ok (Simplify.Simplify_expr.rebuild_expr f')).

(* The premise of the way down at one constructor [is_c]: [down_below]
   gives the way down at the fuel for covered terms of the constructor. *)
Definition down_case (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> Simplify.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> Simplify.decl.Flambda.Expr.t ->
       FlambdaTermLanguage.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata) ->
       Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> Simplify.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       Simplify.decl.Simplified_expr.t -> FlambdaTermLanguage.expr -> Prop)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop)
    (is_c : FlambdaTermLanguage.expr -> Prop) : Prop :=
  forall f : fuel,
    down_below St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok f ->
    down_at St Rs Xs Ss Wks good (fun e_m => covered e_m /\ is_c e_m)
      uses_of kept reads asks (Simplify.Simplify_expr.simplify_expr f).

(* The premise of the way up at one constructor [is_c]: [up_below] gives
   the way up at the fuel for covered terms of the constructor. *)
Definition up_case (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> Simplify.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> Simplify.decl.Flambda.Expr.t ->
       FlambdaTermLanguage.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata) ->
       Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> Simplify.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       Simplify.decl.Simplified_expr.t -> FlambdaTermLanguage.expr -> Prop)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop)
    (is_c : FlambdaTermLanguage.expr -> Prop) : Prop :=
  forall f : fuel,
    up_below St Rs Xs Ss Wks Us Ws Is good covered answers_of answers_ok
      asks_up acc_ok f ->
    up_at St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok
      (fun e_m => covered e_m /\ is_c e_m) asks_up acc_ok
      (Simplify.Simplify_expr.rebuild_expr f).

(* The term is a [Let_static]. *)
Definition is_let_static (e_m : FlambdaTermLanguage.expr) : Prop :=
  exists bindings body, e_m = FlambdaTermLanguage.Let_static bindings body.

(* The terms that [covered] admits are of the eight constructors below. *)
Definition in_eight (covered : FlambdaTermLanguage.expr -> Prop) : Prop :=
  forall e_m : FlambdaTermLanguage.expr,
    covered e_m ->
    is_let e_m \/ is_let_cont e_m \/ is_let_cont_recursive e_m
    \/ is_apply e_m \/ is_apply_cont e_m \/ is_switch e_m
    \/ is_invalid e_m \/ is_let_static e_m.

(* The induction at the states of record: assuming [in_eight covered] and
   the sixteen case premises, both ways hold at every fuel. *)
Definition simplify_expr_induction_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> Simplify.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> Simplify.decl.Flambda.Expr.t ->
       FlambdaTermLanguage.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata) ->
       Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> Simplify.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       Simplify.decl.Simplified_expr.t -> FlambdaTermLanguage.expr -> Prop)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop),
    (* CR-someday mshinwell: This premise leaves out the terms of the
       constructor [Let_set_of_closures]: [covered] admits none of them,
       and their data in [term_data] is [False]. *)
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
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of :
       ocaml_state -> DA.t -> Simplify.decl.Continuation.t ->
       uses_type -> Prop)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (reads :
       ocaml_state -> Simplify.decl.Flambda.Expr.t ->
       FlambdaTermLanguage.expr -> Prop)
    (asks :
       ocaml_state -> DA.t -> FlambdaTypingEnv.Typing_env.t ->
       (Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata) ->
       Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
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
       FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (asks_up :
       ocaml_state -> Simplify.decl.Upwards_acc.t ->
       FlambdaTypingEnv.Typing_env.t ->
       Simplify.decl.Simplified_expr.t -> FlambdaTermLanguage.expr -> Prop)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop)
    (rebuild : up_function),
    up_at St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok covered asks_up
      acc_ok
      rebuild
    <-> gcalled port_machine (ok St) (SimplifyStatesSpec.stays St)
          (up_pre St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok covered
            asks_up
             acc_ok)
          (up_post St Xs Us good acc_ok) rebuild.
