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

(* CR mshinwell: the clause [let_cont_asks_up_clause], with
   [up_handler_asks] and the definitions after it, is a nest over the
   calls of the way up of a [Let_cont] that is not recursive
   (Simplify_let_cont_expr.v): the three stations of
   SimplifyLetContRebuildCallsSpec.v, taken by name, in the order of the
   compiler's text. It writes out no call of that way itself. ONE
   DEFINITION ([up_end_asks]) names two functions of the text of the
   accumulator ([Upwards_acc.creation_dacc], [Upwards_acc.flow_result]),
   each in an equation. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)

(* The clauses of the way up of a [Let_cont] that is not recursive, for the
   induction over a term (SimplifyExprInductionSpec.v). README.md explains
   the terms reading, Rocq text of Simplify, way up, induction over a term,
   nest of premises on calls, [ok], held and [stays]. The data of a term
   ([term_data], SimplifyExprFormsSpec.v) is what a simplified expression
   says of a term of the model; answers ([answers], FlambdaModelExitsSpec.v)
   say how the rebuilt term may end where the term exits.

   [let_cont_data_of] is the data of such a [Let_cont] of one handler, not
   an exception handler, marked "a single inlinable use".
   [let_cont_asks_up_clause] is the clause of [asks_up] there: a nest of
   premises on the calls of the three groups [handler_station],
   [body_station] and [end_station] (SimplifyLetContRebuildCallsSpec.v).
   The text rebuilds the handler, enters it in the upwards environment with
   lets and phantom bindings around it, and rebuilds the body. The clause
   takes [answers_inside] as the answers of both. It asks [answers_of] of
   the accumulator given to the rebuilding of the body, and that if the
   calls that count the continuation in the body's name occurrences return,
   the count is zero. [let_cont_asks_up_monotone_statement] (proved in
   SimplifyLetContUpClausesProofs.v) says that the clause is monotone in
   [A], the predicate for the terms inside. [answers_related] relates an
   accumulator to answers. SimplifyLetContUpSpec.v states the case of the
   induction at these clauses. The file follows no file of the compiler: it
   names functions of the Rocq text of Simplify and writes out none. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.env.Upwards_acc.
From Simplify.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation Continuation_extra_params_and_args Cost_metrics
  Name_occurrences Rebuilt_expr Simplified_expr Upwards_acc Upwards_env.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec.
(* The names of the states are imported last. *)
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
Local Abbreviation asks_up_type :=
  (ocaml_state -> UAt -> Typing_env.t -> SEt -> FlambdaTermLanguage.expr -> Prop).

(* ======================================================================== *)
(* 1. The data of a [Let_cont] that is not recursive                        *)
(* ======================================================================== *)

(* The data under the readings [X], given the data [D_h] of the handler's
   term and [D_b] of the body: [se] has the parts of [one_inlinable_handler]
   for [k] and the rest; some [se_b] with the parts of the rest has [D_b];
   the simplified handler has [D_h] under some environment. *)
Definition let_cont_data_of (X : expr_readings) (D_h D_b : inner_data)
    (tenv : Typing_env.t) (k : continuation) (h : continuation_handler)
    (body : FlambdaTermLanguage.expr) (se : SEt) : Prop :=
  exists (rest : SEu.simplified_lets_and_let_conts_)
    (t : SEu.simplified_terminator_)
    (r : Simplify.decl.Removed_operations.t) (c at_unit_toplevel : bool)
    (cont : Kc) (params0 : BPs) (sh : SEt) (is_cold0 : bool)
    (epa0 iepa0 : EPAt) (rewrite_ids : RIDs)
    (original_invariant_params invariant_extra_params : BPs) (se_b : SEt)
    (target : Typing_env.t),
    se_parts X se
    = (SEu.Simplified_let_cont
         (one_inlinable_handler at_unit_toplevel cont params0 sh is_cold0
            epa0 iepa0 rewrite_ids original_invariant_params
            invariant_extra_params)
         rest,
       t, r, c)
    /\ se_parts X se_b = (rest, t, r, c)
    /\ cont_of X cont = k
    /\ D_b tenv se_b
    /\ D_h target sh.

(* ======================================================================== *)
(* 2. The nest of the clause of [asks_up]                                   *)
(* ======================================================================== *)

(* The answers under which the handler and the body are rebuilt: those of
   the [Let_cont], with the exits by [k] answered through the handler. *)
Definition answers_inside (k : continuation) (h : continuation_handler)
    (after : answers) : answers :=
  answers_through k (handler_params h) (handler_metadata_of h)
    (handler_term h) after.

(* The world at which the handler and the body are rebuilt: the term, an
   environment and the answers inside, with no names so far. *)
Definition inside_world (tenv : Typing_env.t) (after_in : answers)
    (e_m : FlambdaTermLanguage.expr) : up_world :=
  {| uw_tenv := tenv; uw_after := after_in; uw_names := [];
     uw_term := e_m |}.

(* At the end, after the body's rebuilding hands [re_b] and [uacc_e0] at
   [x0], at the state [x] where the calls of [end_station] return [uacc_e]:
   [x] has [ok], comes after [x0] and holds [re_b] and [uacc_e]; [uacc_e] has
   the upwards environment, creation accumulator and result of the flow
   analysis of [uacc] at [s], and [acc_ok]. A reading of [re_b] at [x0] whose
   free variables are the names of [uacc_e0] is still a reading at [x], and
   [uacc_e] has [names] with those variables. *)
Definition up_end_asks (St : states) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings)
    (acc_ok : ocaml_state -> UAt -> Prop) (s : ocaml_state) (uacc : UAt)
    (names : list variable) (x0 : ocaml_state) (re_b : REt) (uacc_e0 : UAt)
    (x : ocaml_state) (uacc_e : UAt) : Prop :=
  ok St x
  /\ stays St x0 x
  /\ held St x (re_b, uacc_e)
  /\ ue_of (Xs x) uacc_e = ue_of (Xs s) uacc
  /\ Simplify.env.Upwards_acc.creation_dacc (ua_text (Xs x) uacc_e)
     = Simplify.env.Upwards_acc.creation_dacc (ua_text (Xs s) uacc)
  /\ Simplify.env.Upwards_acc.flow_result (ua_text (Xs x) uacc_e)
     = Simplify.env.Upwards_acc.flow_result (ua_text (Xs s) uacc)
  /\ acc_ok x uacc_e
  /\ forall e' : FlambdaTermLanguage.expr,
       rebuilt_reads (Xs x0) re_b e' ->
       uacc_names (Xs x0) (Us x0) uacc_e0
         ([] ++ free_variables_of_expr e') ->
       rebuilt_reads (Xs x) re_b e'
       /\ uacc_names (Xs x) (Us x) uacc_e
            (names ++ free_variables_of_expr e').

(* At the rebuilding of the body, at the state [w] where the calls of
   [body_station] return [uacc_b2]: [w] has [ok], comes after the state [v']
   where the handler's rebuilding hands back, and holds [se_b] and
   [uacc_b2]; the body is [covered], has its data at [w] and asks [A];
   [uacc_b2] has [acc_ok], is related by [answers_of] to the answers inside,
   and has no names; [answers_ok] holds of the body. At each later state
   with [ok] where the body's [up_post] holds, at every fuel, a count of
   [cont] that the calls return is zero ([count_zero_at]), and [up_end_asks]
   holds wherever the calls of [end_station] return. No statement of this
   folder shows, of a run of the compiler, that [answers_of] relates
   [uacc_b2], in which the text has entered the rebuilt handler, to the
   answers inside. *)
Definition up_body_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (body_m : FlambdaTermLanguage.expr)
    (after_in : answers) (cont : Kc) (no1 : NOt) (cm1 : CMt) (ue1 : UEt)
    (se_b : SEt) (v' w : ocaml_state) (uacc_b2 : UAt) : Prop :=
  ok St w
  /\ stays St v' w
  /\ held St w (se_b, uacc_b2)
  /\ covered body_m
  /\ term_data (Rs w) (Xs w) (Ss w) (Wks w) good body_m tenv se_b
  /\ A w uacc_b2 tenv se_b body_m
  /\ acc_ok w uacc_b2
  /\ answers_of w uacc_b2 tenv after_in
  /\ answers_ok body_m after_in
  /\ uacc_names (Xs w) (Us w) uacc_b2 []
  /\ forall (x0 : ocaml_state) (re_b : REt) (uacc_e0 : UAt) (p : nat),
       ok St x0 ->
       stays St w x0 ->
       up_post St Xs Us good acc_ok (inside_world tenv after_in body_m) w
         se_b uacc_b2 x0 re_b uacc_e0 ->
       (* CR-someday mshinwell: This conjunct leaves out the runs in which
          the count of the continuation in the rebuilt body is not zero;
          the text then keeps the handler alone or makes a [Let_cont]
          (SimplifyLetContRebuildCallsSpec.v). *)
       count_zero_at cont uacc_e0 p x0
       /\ forall (x : ocaml_state) (uacc_e : UAt),
            end_station cont no1 cm1 ue1 uacc_e0 p x0 x uacc_e ->
            up_end_asks St Xs Us acc_ok s uacc names x0 re_b uacc_e0 x
              uacc_e.

(* At the rebuilding of the handler: what [up_body_asks] asks of the body
   before its last conjunct, here of the handler's term, [sh] and [target],
   at the state [v], after [s], where the calls of [handler_station] return
   the cleared accumulator [uacc2].
   At each later state with [ok] where the handler's [up_post] holds, at
   every fuel, [up_body_asks] holds after the calls of [body_station]. *)
Definition up_handler_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (h_m : continuation_handler)
    (body_m : FlambdaTermLanguage.expr) (after_in : answers) (cont : Kc)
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
  /\ answers_of v uacc2 target after_in
  /\ answers_ok (handler_term h_m) after_in
  /\ uacc_names (Xs v) (Us v) uacc2 []
  /\ forall (v' : ocaml_state) (re_h : REt) (uacc_h : UAt) (m : nat)
       (w : ocaml_state) (uacc_b2 : UAt),
       ok St v' ->
       stays St v v' ->
       up_post St Xs Us good acc_ok
         (inside_world target after_in (handler_term h_m)) v sh uacc2 v'
         re_h uacc_h ->
       body_station cont at_unit_toplevel rewrite_ids is_cold0 params epa
         re_h uacc_h m v' w uacc_b2 ->
       up_body_asks St Rs Xs Ss Wks Us good covered answers_of answers_ok
         acc_ok A s uacc tenv names body_m after_in cont no1 cm1 ue1 se_b v'
         w uacc_b2.

(* ======================================================================== *)
(* 3. The clause of [asks_up]                                               *)
(* ======================================================================== *)

(* The clause of [asks_up] at a [Let_cont] that is not recursive, where [A]
   is what the terms inside ask. Code is closed in the body. For all parts
   of [se] as in [let_cont_data_of], with the data of the body and handler,
   for answers [after] related to [uacc] by [answers_of], with [answers_ok]
   of the [Let_cont], [acc_ok] and the names of [uacc], and at every fuel,
   [up_handler_asks] holds after the calls of [handler_station]. No statement
   of this folder gives this clause of a run of the compiler. *)
Definition let_cont_asks_up_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
    (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaTermLanguage.expr) : Prop :=
  (* CR-someday mshinwell: This conjunct leaves out bodies that contain code
     that is not closed ([code_closed]). *)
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
            (one_inlinable_handler at_unit_toplevel cont params0 sh is_cold0
               epa0 iepa0 rewrite_ids original_invariant_params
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
       up_handler_asks St Rs Xs Ss Wks Us good covered answers_of answers_ok
         acc_ok A s uacc tenv names h_m body_m (answers_inside k_m h_m after)
         cont at_unit_toplevel rewrite_ids is_cold0 no1 cm1 ue1 params epa
         sh se_b target v uacc2.

(* The clause is monotone in [A]: [A] occurs in it only at the handler and
   at the body, and only positively. *)
Definition let_cont_asks_up_monotone_statement : Prop :=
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
      let_cont_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
        answers_ok acc_ok A s uacc tenv se k_m h_m body_m ->
      let_cont_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
        answers_ok acc_ok A' s uacc tenv se k_m h_m body_m.

(* ======================================================================== *)
(* 4. A relation of an accumulator and answers                              *)
(* ======================================================================== *)

(* Some map [handler_of] satisfies [uacc_relates]. For each [inlined_to]
   reading of an entry, some environment of a use, arguments and [target]
   satisfy [application_starts], with [good] on both sides; [after] is
   stable in the parameters of the mapped handler; and the handler in the
   entry satisfies [rebuilt_under] for the mapped handler's body under
   [target] and [after]. [tenv] is not used. *)
Definition answers_related (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (after : answers)
    : Prop :=
  exists handler_of : Kc -> continuation_handler,
    uacc_relates (Rs s) (Xs s) (Us s) (Ws s) (Is s) handler_of uacc after
    /\ forall (k : Kc) (kept_params : list variable)
         (kept_kinds : list flambda_kind) (handler' : FlambdaTermLanguage.expr),
         inlined_to (Xs s) (Us s) (Is s) uacc k kept_params kept_kinds
           handler' ->
         exists (target tenv_use : Typing_env.t) (args : list simple),
           application_starts good good (handler_params (handler_of k))
             (handler_metadata_of (handler_of k)) tenv_use args target
           /\ answers_stable (handler_params (handler_of k)) after
           /\ rebuilt_under good target after (handler_body (handler_of k))
                handler'.
