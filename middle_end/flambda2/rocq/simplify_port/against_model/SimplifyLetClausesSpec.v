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


(* THE CLAUSES OF A [Let] AT THE FIXED PARAMETERS OF THE INDUCTION
   (SimplifyExprCorrectSpec.v): the arm of a [Let] of [reads_clause], of
   [asks_clause] and of [asks_up_clause], and the field [let_data] of
   [the_work]. Definitions only; SimplifyExprCorrectSpec.v Requires
   this file.

   THE OPENING. [Let.pattern_match] gives its function a pattern and a
   body that it makes (fresh names); its first-order instance
   [open_let] (the function that returns what it is given) is the
   call of which the clauses speak, from the state after
   [Expr.descr].

   THE READINGS AT A STATE. What is read of the opening (the bound
   variable, through the reading of simples; the body, by the
   predicate for the terms inside) is read at each state with [ok] that
   the state after the opening stays to ([from_on]): the body is
   simplified at a later state, and its simplified [Let] is described at
   a later one.

   THE WAY UP ([let_asks_up_arm]). Of a simplified [Let] of one binding
   kept, at the state and the accumulator at which its rebuilding
   starts (the body is rebuilt first, from the same state and
   accumulator): the variable reads as [x] at the normal mode and the
   kind of the [Let]; [x] is
   not among the names of the accumulator (what is rebuilt after the
   [Let] does not use it); no lifted constant comes from the defining
   expression; no phantom [Let] is made (the flag is off); terms are
   rebuilt; the free names of the kept term read as those of what it
   reads as; and the body asks [A] at every environment that follows
   the [Let]. A simplified Invalid asks nothing here.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr.
From SimplifyPort.decl Require Bound_pattern Bound_var Downwards_acc Flambda
  Lifted_constant_state Name_mode Or_invalid Removed_operations Simple
  Simplified_expr Simplified_named Simplify_named Simplify_named_result.
Require SimplifyPort.env.Upwards_acc.
From OxCamlFlambda2 Require FlambdaModel FlambdaAlphaSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprCorrectBaseSpec
  SimplifyLetDownSpec SimplifyResultBindsSpec.
Import ListNotations.

(* The first-order instance of the opening of a [Let]. *)
Definition open_let (le : SimplifyPort.decl.Flambda.Let.t)
    : M (SimplifyPort.decl.Bound_pattern.t
         * SimplifyPort.decl.Flambda.Expr.t) :=
  SimplifyPort.decl.Flambda.Let.pattern_match le (fun p b => ret (p, b)).

(* [P] at each state with [ok] that [s] stays to. *)
Definition from_on (St : states) (s : ocaml_state)
    (P : ocaml_state -> Prop) : Prop :=
  forall s' : ocaml_state,
    SimplifyStatesSpec.ok St s' -> SimplifyStatesSpec.stays St s s' -> P s'.

(* A bound variable reads as [x] under [R]: its variable, as a simple,
   reads as the model's variable [x]; its mode is normal. *)
Definition var_reads_at (R : readings)
    (xb : SimplifyPort.decl.Bound_var.t) (x : FlambdaModel.variable)
    : Prop :=
  if_returns (SimplifyPort.decl.Bound_var.var xb)
    (fun v =>
       if_returns (SimplifyPort.decl.Simple.var v)
         (fun sv => simple_reads R sv (FlambdaModel.Var x)))
  /\ if_returns (SimplifyPort.decl.Bound_var.name_mode xb)
       (fun m => m = SimplifyPort.decl.Name_mode.normal).

(* THE ARM OF A [Let] OF [reads_clause]: [Expr.descr] answers a [Let];
   its opening gives one bound variable [xb] and a body; for some [x']
   and [b'], the [Let] of [x'] and [b'] is a variant of the term, and at
   each state with [ok] that the state after the opening stays to, [xb]
   reads as [x'] and the body reads as [b'] ([A]). *)
Definition let_reads_arm (St : states) (Rs : ocaml_state -> readings)
    (A : reads_type) (s : ocaml_state)
    (expr : SimplifyPort.decl.Flambda.Expr.t) (x : FlambdaModel.variable)
    (kind : FlambdaKindModel.flambda_kind) (d : FlambdaModel.named)
    (b : FlambdaModel.expr) : Prop :=
  descr_then St s expr (fun dsc s1 =>
    exists le : SimplifyPort.decl.Flambda.Let.t,
      dsc = SimplifyPort.decl.Flambda.Let le
      /\ later_ok St s1 le (open_let le) (fun _ opened s2 =>
           exists (xb : SimplifyPort.decl.Bound_var.t)
             (x' : FlambdaModel.variable) (b' : FlambdaModel.expr),
             fst opened = SimplifyPort.decl.Bound_pattern.Singleton xb
             /\ FlambdaAlphaSpec.alpha_equivalent
                  (FlambdaModel.Let x kind d b)
                  (FlambdaModel.Let x' kind d b')
             /\ from_on St s2 (fun s3 =>
                  var_reads_at (Rs s3) xb x' /\ A s3 (snd opened) b'))).

(* AFTER A RESULT [r] OF [simplify_named], on the calls of the text
   from the state [s5] at which it returned: [SNR.dacc] answers
   [dacc1]; the lifted constants set aside are put back; the record of
   the data flow is mapped, WITH EVERY FUNCTION. The accumulator
   [dacc3] that goes to the body: for ONE environment [tenv'] that
   keeps [tenv], with what may occur in terms, and that follows the
   [Let] with every list of outer places kept, at each state with [ok]
   that the state after the calls that make it stays to, it reads as
   [tenv'], its uses of each continuation are those of [dacc]
   at [s], and the body asks of its run what [A] says. *)
Definition let_after_result (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (good : good_type)
    (A : asks_type) (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (x' : FlambdaModel.variable) (kind : FlambdaKindModel.flambda_kind)
    (d : FlambdaModel.named) (body : SimplifyPort.decl.Flambda.Expr.t)
    (b' : FlambdaModel.expr)
    (prior : SimplifyPort.decl.Lifted_constant_state.t)
    (r : SimplifyPort.decl.Simplify_named_result.t) (s5 : ocaml_state)
    : Prop :=
  later_ok St s5 r (SimplifyPort.decl.Simplify_named_result.dacc r)
    (fun _ dacc1 s6 =>
       later_ok St s6 (dacc1, prior)
         (SimplifyPort.decl.Downwards_acc.add_to_lifted_constant_accumulator
            None dacc1 prior)
         (fun _ dacc2 s7 =>
            forall
              g : SimplifyPort.decl.Flow.Acc.t ->
                  M SimplifyPort.decl.Flow.Acc.t,
              later_ok St s7 dacc2
                (SimplifyPort.decl.Downwards_acc.map_flow_acc dacc2 g)
                (fun _ dacc3 s8 =>
                   exists tenv' : FlambdaTypingEnv.Typing_env.t,
                     FlambdaMeetKeepsSpec.typing_env_kept tenv tenv'
                     /\ terms_kept tenv tenv'
                     /\ let_starts_all good good tenv
                          x' kind d tenv'
                     /\ from_on St s8 (fun s9 =>
                          accumulator_reads (Rs s9) dacc3 tenv'
                          /\ (forall (k : SimplifyPort.decl.Continuation.t)
                                (u : uses_type),
                                the_uses_of Rs Xs s dacc k u ->
                                the_uses_of Rs Xs s9 dacc3 k u)
                          /\ A s9 dacc3 tenv' metadata_of body b')))).

(* THE ARM OF A [Let] OF [asks_clause]: for what [Expr.descr] answers,
   every opening of one bound variable, every [x'] and [b'] of which
   the [Let] is a variant of the term: from the state after
   [DA.get_and_clear_lifted_constants] and [Let.defining_expr], what
   the declared [simplify_named] answers, with the function for the
   bodies of functions of the text at every fuel, is, at each state with
   [ok] that the state after that answer stays to, [named_binds_as] at
   the reading of the kept term of that state; and after a result,
   [let_after_result]; after an Invalid answer, the uses of [dacc] read
   the same at each state with [ok] that the state after that answer
   stays to. *)
Definition let_asks_arm (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (good : good_type)
    (A : asks_type) (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (expr : SimplifyPort.decl.Flambda.Expr.t) (x : FlambdaModel.variable)
    (kind : FlambdaKindModel.flambda_kind) (d : FlambdaModel.named)
    (b : FlambdaModel.expr) : Prop :=
  descr_then St s expr (fun dsc s1 =>
    forall le : SimplifyPort.decl.Flambda.Let.t,
      dsc = SimplifyPort.decl.Flambda.Let le ->
      later_ok St s1 le (open_let le) (fun _ opened s2 =>
        forall (xb : SimplifyPort.decl.Bound_var.t)
          (x' : FlambdaModel.variable) (b' : FlambdaModel.expr),
          fst opened = SimplifyPort.decl.Bound_pattern.Singleton xb ->
          FlambdaAlphaSpec.alpha_equivalent (FlambdaModel.Let x kind d b)
            (FlambdaModel.Let x' kind d b') ->
          later_ok St s2 dacc
            (SimplifyPort.decl.Downwards_acc.get_and_clear_lifted_constants
               dacc)
            (fun _ cleared s3 =>
               later_ok St s3 le
                 (SimplifyPort.decl.Flambda.Let.defining_expr le)
                 (fun _ named s4 =>
                    forall f : fuel,
                      later_ok St s4 (fst cleared, fst opened, named)
                        (SimplifyPort.decl.Simplify_named.simplify_named
                           (fst cleared) (fst opened) named
                           (SimplifyPort.Simplify_expr.simplify_function_body
                              f))
                        (fun _ answer s5 =>
                           from_on St s5 (fun s6 =>
                             named_binds_as (result_term_reads (Rs s6)) good
                               tenv kind d (fst opened) named answer)
                           /\ match answer with
                              | SimplifyPort.decl.Simplified_named.Simplified
                                  (SimplifyPort.decl.Or_invalid.Ok r, _) =>
                                let_after_result St Rs Xs good A s dacc tenv
                                  metadata_of x' kind d (snd opened) b'
                                  (snd cleared) r s5
                              | SimplifyPort.decl.Simplified_named.Simplified
                                  (SimplifyPort.decl.Or_invalid.Invalid, _) =>
                                from_on St s5 (fun s6 =>
                                  forall
                                    (k : SimplifyPort.decl.Continuation.t)
                                    (u : uses_type),
                                    the_uses_of Rs Xs s dacc k u ->
                                    the_uses_of Rs Xs s6 dacc k u)
                              | _ => True
                              end))))).

(* THE FIELD [let_data] OF [the_work] AT A STATE [s]: the landed
   [let_described] (SimplifyLetDownSpec.v) at the readings of the
   state, with the variable read through the simples
   ([var_reads_at]) and the kept term read by [result_term_reads];
   and the simplified body is held at [s] (the way up rebuilds it from
   there). *)
Definition let_data_at (St : states) (s : ocaml_state) (R : readings)
    (X : expr_readings) (good : good_type) (inner : inner_data)
    (tenv : FlambdaTypingEnv.Typing_env.t) (x : FlambdaModel.variable)
    (kind : FlambdaKindModel.flambda_kind) (d : FlambdaModel.named)
    (b : FlambdaModel.expr) (se : SimplifyPort.decl.Simplified_expr.t)
    : Prop :=
  (is_simplified_invalid X se
   /\ named_no_value good tenv kind d)
  \/ exists (sde : SE.simplified_defining_expr)
       (rest : SE.simplified_lets_and_let_conts_)
       (terminator : SE.simplified_terminator_)
       (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool)
       (se_body : SE.t) (xb : SimplifyPort.decl.Bound_var.t)
       (sn : SimplifyPort.decl.Simplified_named.t)
       (original : option SimplifyPort.decl.Flambda.Named.t)
       (d' : FlambdaModel.named) (tenv' : FlambdaTypingEnv.Typing_env.t),
       se_parts X se
       = (SE.Simplified_let sde rest, terminator, removed, is_cold)
       /\ se_parts X se_body = (rest, terminator, removed, is_cold)
       /\ held St s se_body
       /\ SE.bindings_to_place sde
          = [SimplifyPort.decl.Simplified_named.Keep_binding
               (SimplifyPort.decl.Bound_pattern.Singleton xb) sn original]
       /\ var_reads_at R xb x
       /\ result_term_reads R (SimplifyPort.decl.Simplified_named.named sn)
            d'
       /\ FlambdaModelExitsSpec.named_as good tenv kind d d'
       /\ FlambdaModelExitsSpec.let_starts good good tenv x kind d tenv'
       /\ inner tenv' se_body.

(* THE ARM OF A [Let] OF [asks_up_clause], of the simplified expression
   [se] of [Let x kind d b], at the state [s] and the accumulator [uacc]
   at which its rebuilding starts. [A] is what the body asks. *)
Definition let_asks_up_arm (R : readings) (X : expr_readings)
    (U : up_readings) (I : inline_readings) (good : good_type)
    (A : asks_up_type) (s : ocaml_state)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (se : SimplifyPort.decl.Simplified_expr.t) (x : FlambdaModel.variable)
    (kind : FlambdaKindModel.flambda_kind) (d : FlambdaModel.named)
    (b : FlambdaModel.expr) : Prop :=
  forall (sde : SE.simplified_defining_expr)
    (rest : SE.simplified_lets_and_let_conts_)
    (terminator : SE.simplified_terminator_)
    (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool),
    se_parts X se = (SE.Simplified_let sde rest, terminator, removed, is_cold)
    ->
    ~ In x (names_of U
              (SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc)))
    /\ SE.lifted_constants_from_defining_expr sde
       = SimplifyPort.decl.Lifted_constant_state.empty
    /\ if_returns
         (SimplifyPort.env.Upwards_acc.generate_phantom_lets (ua_text X uacc))
         (fun g => g = false)
    /\ if_returns
         (SimplifyPort.env.Upwards_acc.are_rebuilding_terms (ua_text X uacc))
         (art_rebuilds I)
    /\ (forall (xb : SimplifyPort.decl.Bound_var.t)
          (sn : SimplifyPort.decl.Simplified_named.t)
          (original : option SimplifyPort.decl.Flambda.Named.t),
          SE.bindings_to_place sde
          = [SimplifyPort.decl.Simplified_named.Keep_binding
               (SimplifyPort.decl.Bound_pattern.Singleton xb) sn original] ->
          var_of I (bv_var I xb) = Some x
          /\ bv_mode I xb = SimplifyPort.decl.Name_mode.normal
          /\ var_kind I (bv_var I xb) = kind
          /\ forall d' : FlambdaModel.named,
               result_term_reads R
                 (SimplifyPort.decl.Simplified_named.named sn) d' ->
               names_read U (SimplifyPort.decl.Simplified_named.free_names sn)
                 (FlambdaBindersSpec.free_variables_of_named d'))
    /\ (forall (se_body : SimplifyPort.decl.Simplified_expr.t)
          (tenv' : FlambdaTypingEnv.Typing_env.t),
          se_parts X se_body = (rest, terminator, removed, is_cold) ->
          FlambdaModelExitsSpec.let_starts good good tenv x kind d tenv' ->
          A s uacc tenv' se_body b).
