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

(* CR mshinwell: [let_asks_arm] and [let_after_result] ask calls of the
   text of a [Let] (Simplify_let_expr.v), one after another, in the
   order of the compiler's text; [let_asks_up_arm] asks what two
   functions of the upwards accumulator answer, in no order of a text.
   Each is a predicate of these proofs, and not a transcription of that
   text as a function (PROVENANCE.md has the row). This file has the MIT
   header of an original file: are more credits owed? *)


(* This file defines the clauses of a [Let] at the choice of
   SimplifyExprCorrectSpec.v, which requires it: the arms of a [Let] of
   [reads_clause], [asks_clause] and [asks_up_clause], and the field
   [let_data] of [the_work]. It has definitions only. README.md explains the
   terms reading, choice, way down, way up and the form of the states.

   - [let_reads_arm]: when a term has the reading of a [Let] of the model.
   - [let_asks_arm], with [let_after_result]: what the way down of a [Let]
     asks of the calls of its text in Simplify_let_expr.v.
   - [let_data_at]: what a simplified [Let] says of the term, as in
     [let_described] (SimplifyLetDownSpec.v).
   - [let_asks_up_arm]: what the way up of a simplified [Let] asks.

   The opening of a [Let] is a call of [open_let], from any state with [ok]
   that comes after the return of [Expr.descr] and holds the [Let]. The
   readings of its bound variable and its body are taken at every state with
   [ok] that comes after the state where the opening returns ([from_on]): the
   body is simplified at a later state, and its simplified [Let] is described
   at a later one still.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr.
From Simplify.decl Require Bound_pattern Bound_var Downwards_acc Flambda
  Lifted_constant_state Name_mode Or_invalid Removed_operations Simple
  Simplified_expr Simplified_named Simplify_named Simplify_named_result.
Require Simplify.env.Upwards_acc.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaAlphaSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import SimplifyExprCorrectBaseSpec
  SimplifyLetDownSpec SimplifyResultBindsSpec.
Import ListNotations.

(* The opening of a [Let]: [Let.pattern_match] with the function that returns
   the pattern and the body, with fresh names, that it is given. *)
Definition open_let (le : Simplify.decl.Flambda.Let.t)
    : M (Simplify.decl.Bound_pattern.t
         * Simplify.decl.Flambda.Expr.t) :=
  Simplify.decl.Flambda.Let.pattern_match le (fun p b => ret (p, b)).

(* [P] holds at every state with [ok] that comes after [s]. *)
Definition from_on (St : states) (s : ocaml_state)
    (P : ocaml_state -> Prop) : Prop :=
  forall s' : ocaml_state,
    SimplifyStatesSpec.ok St s' -> SimplifyStatesSpec.stays St s s' -> P s'.

(* The bound variable [xb] has the reading [x] under [R]: if the calls return,
   its variable, as a simple, has the reading [Var x], and its name mode is
   normal. *)
Definition var_reads_at (R : readings)
    (xb : Simplify.decl.Bound_var.t) (x : FlambdaIdentifiers.variable)
    : Prop :=
  if_returns (Simplify.decl.Bound_var.var xb)
    (fun v =>
       if_returns (Simplify.decl.Simple.var v)
         (fun sv => simple_reads R sv (FlambdaIdentifiers.Var x)))
  (* CR-someday mshinwell: This conjunct leaves out a [Let] whose bound
     variable has a name mode other than normal. *)
  /\ if_returns (Simplify.decl.Bound_var.name_mode xb)
       (fun m => m = Simplify.decl.Name_mode.normal).

(* The arm of a [Let] of [reads_clause]. Where they return, [Expr.descr]
   answers a [Let] and its opening gives one bound variable [xb] and a body;
   for some [x'] and [b'] such that [Let x' kind d b'] is alpha-equivalent to
   the term, at every state with [ok] after the opening, [xb] has the reading
   [x'] and the body has the reading [b'] by [A]. *)
Definition let_reads_arm (St : states) (Rs : ocaml_state -> readings)
    (A : reads_type) (s : ocaml_state)
    (expr : Simplify.decl.Flambda.Expr.t) (x : FlambdaIdentifiers.variable)
    (kind : FlambdaKind.flambda_kind) (d : FlambdaTermLanguage.named)
    (b : FlambdaTermLanguage.expr) : Prop :=
  descr_then St s expr (fun dsc s1 =>
    exists le : Simplify.decl.Flambda.Let.t,
      dsc = Simplify.decl.Flambda.Let le
      /\ later_ok St s1 le (open_let le) (fun _ opened s2 =>
           exists (xb : Simplify.decl.Bound_var.t)
             (x' : FlambdaIdentifiers.variable) (b' : FlambdaTermLanguage.expr),
             fst opened = Simplify.decl.Bound_pattern.Singleton xb
             /\ FlambdaAlphaSpec.alpha_equivalent
                  (FlambdaTermLanguage.Let x kind d b)
                  (FlambdaTermLanguage.Let x' kind d b')
             /\ from_on St s2 (fun s3 =>
                  var_reads_at (Rs s3) xb x' /\ A s3 (snd opened) b'))).

(* What the way down asks after [simplify_named] returns a result [r] at
   [s5]. Each call that follows, up to [DA.map_flow_acc] at every function
   given to it, is taken from every later state with [ok] that holds its
   inputs. Where that last call returns the accumulator [dacc3] of the body,
   some [tenv'] keeps [tenv] ([typing_env_kept] and [terms_kept]) and
   satisfies [let_starts_all]. At every state with [ok] after it, [dacc3] has
   [tenv'] as a reading and has the uses of each continuation that [dacc] has
   at [s], and the body asks [A]. *)
Definition let_after_result (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (good : good_type)
    (A : asks_type) (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
    (x' : FlambdaIdentifiers.variable) (kind : FlambdaKind.flambda_kind)
    (d : FlambdaTermLanguage.named) (body : Simplify.decl.Flambda.Expr.t)
    (b' : FlambdaTermLanguage.expr)
    (prior : Simplify.decl.Lifted_constant_state.t)
    (r : Simplify.decl.Simplify_named_result.t) (s5 : ocaml_state)
    : Prop :=
  later_ok St s5 r (Simplify.decl.Simplify_named_result.dacc r)
    (fun _ dacc1 s6 =>
       later_ok St s6 (dacc1, prior)
         (Simplify.decl.Downwards_acc.add_to_lifted_constant_accumulator
            None dacc1 prior)
         (fun _ dacc2 s7 =>
            forall
              g : Simplify.decl.Flow.Acc.t ->
                  M Simplify.decl.Flow.Acc.t,
              later_ok St s7 dacc2
                (Simplify.decl.Downwards_acc.map_flow_acc dacc2 g)
                (fun _ dacc3 s8 =>
                   exists tenv' : FlambdaTypingEnv.Typing_env.t,
                     FlambdaMeetKeepsSpec.typing_env_kept tenv tenv'
                     /\ terms_kept tenv tenv'
                     /\ let_starts_all good good tenv
                          x' kind d tenv'
                     /\ from_on St s8 (fun s9 =>
                          accumulator_reads (Rs s9) dacc3 tenv'
                          /\ (forall (k : Simplify.decl.Continuation.t)
                                (u : uses_type),
                                the_uses_of Rs Xs s dacc k u ->
                                the_uses_of Rs Xs s9 dacc3 k u)
                          /\ A s9 dacc3 tenv' metadata_of body b')))).

(* The arm of a [Let] of [asks_clause]. For every opening of one bound
   variable, and every [x'] and [b'] such that [Let x' kind d b'] is
   alpha-equivalent to the term, it asks of the calls that follow, up to
   [simplify_named] with [simplify_function_body] at every fuel, that the
   answer satisfies [named_binds_as] at the reading [result_term_reads] of
   every state with [ok] after it. After a result, it asks [let_after_result];
   after an Invalid answer, it asks that [dacc] has at every such state the
   uses of each continuation that it has at [s]. *)
Definition let_asks_arm (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (good : good_type)
    (A : asks_type) (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
    (expr : Simplify.decl.Flambda.Expr.t) (x : FlambdaIdentifiers.variable)
    (kind : FlambdaKind.flambda_kind) (d : FlambdaTermLanguage.named)
    (b : FlambdaTermLanguage.expr) : Prop :=
  descr_then St s expr (fun dsc s1 =>
    forall le : Simplify.decl.Flambda.Let.t,
      dsc = Simplify.decl.Flambda.Let le ->
      later_ok St s1 le (open_let le) (fun _ opened s2 =>
        forall (xb : Simplify.decl.Bound_var.t)
          (x' : FlambdaIdentifiers.variable) (b' : FlambdaTermLanguage.expr),
          fst opened = Simplify.decl.Bound_pattern.Singleton xb ->
          FlambdaAlphaSpec.alpha_equivalent (FlambdaTermLanguage.Let x kind d b)
            (FlambdaTermLanguage.Let x' kind d b') ->
          later_ok St s2 dacc
            (Simplify.decl.Downwards_acc.get_and_clear_lifted_constants
               dacc)
            (fun _ cleared s3 =>
               later_ok St s3 le
                 (Simplify.decl.Flambda.Let.defining_expr le)
                 (fun _ named s4 =>
                    forall f : fuel,
                      later_ok St s4 (fst cleared, fst opened, named)
                        (Simplify.decl.Simplify_named.simplify_named
                           (fst cleared) (fst opened) named
                           (Simplify.Simplify_expr.simplify_function_body
                              f))
                        (fun _ answer s5 =>
                           from_on St s5 (fun s6 =>
                             named_binds_as (result_term_reads (Rs s6)) good
                               tenv kind d (fst opened) named answer)
                           /\ match answer with
                              | Simplify.decl.Simplified_named.Simplified
                                  (Simplify.decl.Or_invalid.Ok r, _) =>
                                let_after_result St Rs Xs good A s dacc tenv
                                  metadata_of x' kind d (snd opened) b'
                                  (snd cleared) r s5
                              | Simplify.decl.Simplified_named.Simplified
                                  (Simplify.decl.Or_invalid.Invalid, _) =>
                                from_on St s5 (fun s6 =>
                                  forall
                                    (k : Simplify.decl.Continuation.t)
                                    (u : uses_type),
                                    the_uses_of Rs Xs s dacc k u ->
                                    the_uses_of Rs Xs s6 dacc k u)
                              | _ => True
                              end))))).

(* The field [let_data] of [the_work] at a state [s]: [let_described]
   (SimplifyLetDownSpec.v) at the readings [R] and [X], with [var_reads_at] for
   the variable and [result_term_reads] for the kept term, and, where [se] is
   not Invalid, with the simplified body held at [s]. *)
Definition let_data_at (St : states) (s : ocaml_state) (R : readings)
    (X : expr_readings) (good : good_type) (inner : inner_data)
    (tenv : FlambdaTypingEnv.Typing_env.t) (x : FlambdaIdentifiers.variable)
    (kind : FlambdaKind.flambda_kind) (d : FlambdaTermLanguage.named)
    (b : FlambdaTermLanguage.expr) (se : Simplify.decl.Simplified_expr.t)
    : Prop :=
  (is_simplified_invalid X se
   /\ named_no_value good tenv kind d)
  \/ exists (sde : SE.simplified_defining_expr)
       (rest : SE.simplified_lets_and_let_conts_)
       (terminator : SE.simplified_terminator_)
       (removed : Simplify.decl.Removed_operations.t) (is_cold : bool)
       (se_body : SE.t) (xb : Simplify.decl.Bound_var.t)
       (sn : Simplify.decl.Simplified_named.t)
       (original : option Simplify.decl.Flambda.Named.t)
       (d' : FlambdaTermLanguage.named) (tenv' : FlambdaTypingEnv.Typing_env.t),
       se_parts X se
       = (SE.Simplified_let sde rest, terminator, removed, is_cold)
       /\ se_parts X se_body = (rest, terminator, removed, is_cold)
       /\ held St s se_body
       (* CR-someday mshinwell: This conjunct leaves out a simplified [Let]
          whose bindings to place are not one kept binding of one variable. *)
       /\ SE.bindings_to_place sde
          = [Simplify.decl.Simplified_named.Keep_binding
               (Simplify.decl.Bound_pattern.Singleton xb) sn original]
       /\ var_reads_at R xb x
       /\ result_term_reads R (Simplify.decl.Simplified_named.named sn)
            d'
       /\ FlambdaModelExitsSpec.named_as good tenv kind d d'
       /\ FlambdaModelExitsSpec.let_starts good good tenv x kind d tenv'
       /\ inner tenv' se_body.

(* The arm of a [Let] of [asks_up_clause], at the state [s] and accumulator
   [uacc] at which the rebuilding of [se] starts. If [se] begins with a
   simplified [Let], [x] is not among the names of [uacc], no constant is
   lifted from the defining expression, [generate_phantom_lets] answers false
   and the answer of [are_rebuilding_terms] satisfies [art_rebuilds] of [I],
   where they return, and the simplified body asks [A] at every [tenv'] that
   follows the [Let] ([let_starts]). If the bindings to place are one kept
   binding of one variable, that variable has the reading [x] at the normal
   name mode and the kind [kind], and [names_read] holds of the free names of
   its term and the free variables of each reading of the term. *)
Definition let_asks_up_arm (R : readings) (X : expr_readings)
    (U : up_readings) (I : inline_readings) (good : good_type)
    (A : asks_up_type) (s : ocaml_state)
    (uacc : Simplify.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (se : Simplify.decl.Simplified_expr.t) (x : FlambdaIdentifiers.variable)
    (kind : FlambdaKind.flambda_kind) (d : FlambdaTermLanguage.named)
    (b : FlambdaTermLanguage.expr) : Prop :=
  forall (sde : SE.simplified_defining_expr)
    (rest : SE.simplified_lets_and_let_conts_)
    (terminator : SE.simplified_terminator_)
    (removed : Simplify.decl.Removed_operations.t) (is_cold : bool),
    se_parts X se = (SE.Simplified_let sde rest, terminator, removed, is_cold)
    ->
    (* CR-someday mshinwell: These conjuncts leave out a simplified [Let]
       whose rebuilding starts with [x] among the names of [uacc], with
       constants lifted from its defining expression, with [true] answered by
       [generate_phantom_lets], or with an answer of [are_rebuilding_terms]
       that [art_rebuilds] does not hold of. *)
    ~ In x (names_of U
              (Simplify.env.Upwards_acc.name_occurrences (ua_text X uacc)))
    /\ SE.lifted_constants_from_defining_expr sde
       = Simplify.decl.Lifted_constant_state.empty
    /\ if_returns
         (Simplify.env.Upwards_acc.generate_phantom_lets (ua_text X uacc))
         (fun g => g = false)
    /\ if_returns
         (Simplify.env.Upwards_acc.are_rebuilding_terms (ua_text X uacc))
         (art_rebuilds I)
    /\ (forall (xb : Simplify.decl.Bound_var.t)
          (sn : Simplify.decl.Simplified_named.t)
          (original : option Simplify.decl.Flambda.Named.t),
          SE.bindings_to_place sde
          = [Simplify.decl.Simplified_named.Keep_binding
               (Simplify.decl.Bound_pattern.Singleton xb) sn original] ->
          var_of I (bv_var I xb) = Some x
          /\ bv_mode I xb = Simplify.decl.Name_mode.normal
          /\ var_kind I (bv_var I xb) = kind
          /\ forall d' : FlambdaTermLanguage.named,
               result_term_reads R
                 (Simplify.decl.Simplified_named.named sn) d' ->
               names_read U (Simplify.decl.Simplified_named.free_names sn)
                 (FlambdaBindersSpec.free_variables_of_named d'))
    /\ (forall (se_body : Simplify.decl.Simplified_expr.t)
          (tenv' : FlambdaTypingEnv.Typing_env.t),
          se_parts X se_body = (rest, terminator, removed, is_cold) ->
          FlambdaModelExitsSpec.let_starts good good tenv x kind d tenv' ->
          A s uacc tenv' se_body b).
