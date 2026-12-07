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


(* This file states the induction over a term (SimplifyExprInductionSpec.v)
   at the choice: one value of its parameters for all sixteen premises. The
   choice gives the terms covered ([the_covered]), when a term of the model
   is a reading of a term of the Rocq text ([the_reads]), what a term asks of
   its run on the way down ([the_asks]) and on the way up ([the_asks_up]),
   the data of the cases ([the_work]) and the relation of an upwards
   accumulator to the answers ([the_answers_of]). The readings and [good]
   remain parameters. README.md explains the terms reading, model, Rocq text
   of Simplify, the way down, the way up, the induction over a term and the
   choice, and which join and meet of types the statements are about.

   [the_reads], [the_asks] and [the_asks_up] are greatest fixed points
   ([gfp]) of their clauses, since a term inside another is reached through
   an opening, not as a sub-term. SimplifyExprCorrectProofs.v proves:
   - [gfp_unfold_statement], [gfp_fold_statement]: where the clauses are
     monotone, [gfp] is a fixed point of them;
   - [the_covered_in_eight_statement]: the terms covered are of the eight
     constructors of the induction;
   - [simplify_expr_correct_statement]: from the sixteen premises, both ways
     hold at every fuel;
   - [reads_step_monotone_statement], [asks_step_monotone_statement] and
     [asks_up_step_monotone_statement]: the clauses are monotone.
   The theorems of the sixteen cases prove the premises, each under its own
   premises, seven of them only where some of the readings are the same at
   every state. This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require FlambdaTypingEnv FlambdaBindingTime
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvRefinementSpec.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Apply_cont_rewrite Continuation Downwards_acc
  Flambda Flambda_primitive Simplified_expr Upwards_acc.
From OxCamlFlambda2 Require FlambdaContainerTypesSpec FlambdaNominalSpec
  FlambdaUnusedParamsSpec.
From SimplifyAgainstModel Require SimplifyExprInlineReadingsSpec
  SimplifyExprRewriteReadingsSpec SimplifyLetContKeptUpClausesSpec
  SimplifyLetContKeptClausesSpec.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  SimplifyApplyClausesSpec SimplifyLetClausesSpec
  SimplifyLetContClausesSpec SimplifyLetContUpClausesSpec SimplifySwitchSpec
  SimplifyLetContAnswersUnchangedSpec SimplifyLetContAnswersAtUseSpec
  SimplifyLetStaticCaseSpec SimplifyExprInlineUseReadingsSpec
  SimplifyLetContRecursiveClausesSpec SimplifyLetContRecursiveUpClausesSpec
  SimplifyTypingEnvContractsSpec SimplifySwitchUpSpec SimplifySwitchKeptSpec
  SimplifyApplyContExtraSpec SimplifyApplyContExtraLetSpec
  SimplifyExprExtraUseReadingsSpec SimplifyLetContAnswersExtraSpec
  SimplifyLetContKeptExtraClausesSpec SimplifyLetContKeptExtraUpClausesSpec
  SimplifyLetContKeptOrExtraUpClausesSpec.
From SimplifyAgainstModel Require Export SimplifyExprCorrectBaseSpec.
Import ListNotations.

(* The types of the readings of the static bindings of a [Let_static]
   (SimplifyLetStaticCaseSpec.v) and of the use of an entry to inline. *)
Local Abbreviation GRt := SimplifyLetStaticCaseSpec.static_readings.
Local Abbreviation IUt := SimplifyExprInlineUseReadingsSpec.inline_use_readings.
(* The types of the readings of the uses of a continuation whose rewrite
   adds extra arguments (SimplifyExprExtraUseReadingsSpec.v), and of a
   primitive and of a term (SimplifyApplyContExtraLetSpec.v); then the type
   of a binding of a [Let] of the model: a variable, a kind and a defining
   term. *)
Local Abbreviation PUt := SimplifyExprExtraUseReadingsSpec.extra_use_readings.
Local Abbreviation PRPt :=
  (Simplify.decl.Flambda_primitive.t -> FlambdaTermLanguage.named -> Prop).
Local Abbreviation PRTt :=
  (Simplify.decl.Flambda.Named.t -> FlambdaTermLanguage.named -> Prop).
Local Abbreviation Lt :=
  (FlambdaIdentifiers.variable * FlambdaKind.flambda_kind
   * FlambdaTermLanguage.named)%type.

(* ======================================================================== *)
(* 1. The greatest predicate that satisfies its clauses                     *)
(* ======================================================================== *)

(* The union of the predicates [P] such that [F P] holds wherever [P]
   holds. *)
Definition gfp {T : Type} (F : (T -> Prop) -> T -> Prop) (t : T) : Prop :=
  exists P : T -> Prop, (forall u : T, P u -> F P u) /\ P t.

(* [F] is monotone: if [P] implies [P'], then [F P] implies [F P']. *)
Definition clauses_monotone {T : Type} (F : (T -> Prop) -> T -> Prop) : Prop :=
  forall P P' : T -> Prop,
    (forall u : T, P u -> P' u) -> forall u : T, F P u -> F P' u.

(* Where [F] is monotone, [gfp F] satisfies its clauses... *)
Definition gfp_unfold_statement : Prop :=
  forall (T : Type) (F : (T -> Prop) -> T -> Prop),
    clauses_monotone F -> forall t : T, gfp F t -> F (gfp F) t.

(* ... and holds wherever its clauses hold of it. *)
Definition gfp_fold_statement : Prop :=
  forall (T : Type) (F : (T -> Prop) -> T -> Prop),
    clauses_monotone F -> forall t : T, F (gfp F) t -> gfp F t.

(* ======================================================================== *)
(* 2. The terms covered                                                     *)
(* ======================================================================== *)

(* The terms that the choice covers. *)
Definition the_covered (e_m : FlambdaTermLanguage.expr) : Prop :=
  match e_m with
  (* CR-someday mshinwell: The choice leaves out [Let_set_of_closures] and
     the [Let_static]s outside [let_static_class]. Since [reads_clause],
     [asks_clause] and [asks_up_clause] are [False] at
     [Let_set_of_closures], a term that holds one inside is left out too,
     where a clause asks [A] of the term inside. *)
  | FlambdaTermLanguage.Let_set_of_closures _ _ _ _ => False
  (* The [Let_static]s that its case covers (SimplifyLetStaticCaseSpec.v):
     one symbol bound to a block, a boxed number, an immutable string or an
     immutable array of values. *)
  | FlambdaTermLanguage.Let_static bs _ =>
    SimplifyLetStaticCaseSpec.let_static_class bs
  | _ => True
  end.

(* The terms covered are of the eight constructors of the induction
   ([in_eight]). *)
Definition the_covered_in_eight_statement : Prop := in_eight the_covered.

(* ======================================================================== *)
(* 3. The reading of an expression                                          *)
(* ======================================================================== *)

(* The clauses of [the_reads], by the constructor of the model's term;
   [A] is the predicate for the terms inside. For [Apply_cont], [Switch]
   and [Invalid], every return of [Expr.descr] covered by [descr_then] must
   have the matching constructor. The first two cases require
   [apply_cont_reads] and [switch_reads], respectively; [Invalid] accepts
   any message. *)
Definition reads_clause (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (A : reads_type)
    (s : ocaml_state) (expr : Simplify.decl.Flambda.Expr.t)
    (e_m : FlambdaTermLanguage.expr) : Prop :=
  match e_m with
  | FlambdaTermLanguage.Apply_cont ac_m =>
    descr_then St s expr (fun d s1 =>
      exists ac : Simplify.decl.Apply_cont_expr.t,
        d = Simplify.decl.Flambda.Apply_cont ac
        /\ apply_cont_reads (Rs s1) (Xs s1) ac ac_m)
  | FlambdaTermLanguage.Switch s_m arms_m =>
    descr_then St s expr (fun d s1 =>
      exists sw : Simplify.decl.Flambda.Switch.t,
        d = Simplify.decl.Flambda.Switch sw
        /\ switch_reads (Rs s1) (Xs s1) (Ss s1) sw s_m arms_m)
  | FlambdaTermLanguage.Invalid =>
    descr_then St s expr (fun d _ =>
      exists message : string, d = Simplify.decl.Flambda.Invalid message)
  (* The clause of the [Let] (SimplifyLetClausesSpec.v). *)
  | FlambdaTermLanguage.Let x kind d b =>
    SimplifyLetClausesSpec.let_reads_arm St Rs A s expr x kind d b
  (* The clause of a [Let_cont] that is not recursive
     (SimplifyLetContClausesSpec.v). *)
  | FlambdaTermLanguage.Let_cont_non_recursive _ _ _ =>
    SimplifyLetContClausesSpec.let_cont_reads_clause St s expr
  (* The clause of a recursive [Let_cont]
     (SimplifyLetContRecursiveClausesSpec.v). *)
  | FlambdaTermLanguage.Let_cont_recursive _ _ =>
    SimplifyLetContRecursiveClausesSpec.let_cont_rec_reads_clause St s expr
  (* The clause of the [Apply]
     (SimplifyApplyClausesSpec.v). *)
  | FlambdaTermLanguage.Apply ap_m =>
    SimplifyApplyClausesSpec.reads_apply St Rs Xs s expr ap_m
  | FlambdaTermLanguage.Let_set_of_closures _ _ _ _ => False
  (* The clause of the [Let_static]
     (SimplifyLetStaticCaseSpec.v). *)
  | FlambdaTermLanguage.Let_static bs b =>
    SimplifyLetStaticCaseSpec.let_static_reads_arm St Gs A s expr bs b
  end.

Definition reads_step (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt)
    (P : ocaml_state * Simplify.decl.Flambda.Expr.t * FlambdaTermLanguage.expr ->
         Prop)
    (a : ocaml_state * Simplify.decl.Flambda.Expr.t * FlambdaTermLanguage.expr)
    : Prop :=
  let '(s, expr, e_m) := a in
  reads_clause St Rs Xs Ss Gs (fun s' expr' e_m' => P (s', expr', e_m')) s
    expr e_m.

Definition the_reads (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (s : ocaml_state)
    (expr : Simplify.decl.Flambda.Expr.t) (e_m : FlambdaTermLanguage.expr)
    : Prop :=
  gfp (reads_step St Rs Xs Ss Gs) (s, expr, e_m).

(* ======================================================================== *)
(* 4. What a term asks of its run, on the way down                          *)
(* ======================================================================== *)

(* The data of the cases, at the readings of the state: of a [Let],
   [let_data_at] (SimplifyLetClausesSpec.v); of an [Apply],
   [apply_kept_data] (SimplifyApplyClausesSpec.v); of a [Let_static],
   [let_static_data_at] (SimplifyLetStaticCaseSpec.v); of a recursive
   [Let_cont], [let_cont_rec_data_of]
   (SimplifyLetContRecursiveUpClausesSpec.v). A [Let_cont] that is not
   recursive has three forms: the inlined form, whose handler is put at its
   one use ([let_cont_data_of], SimplifyLetContUpClausesSpec.v); the kept
   form ([let_cont_kept_data_of], SimplifyLetContKeptUpClausesSpec.v); and
   the kept form whose handler has extra parameters
   ([let_cont_kept_extra_data_of],
   SimplifyLetContKeptExtraUpClausesSpec.v). *)
Definition the_work (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Gs : ocaml_state -> GRt) (good : good_type)
    (s : ocaml_state) : in_work :=
  {| let_data := SimplifyLetClausesSpec.let_data_at St s (Rs s) (Xs s) good;
     let_cont_data :=
       fun D_h D_b tenv k h body se =>
         SimplifyLetContUpClausesSpec.let_cont_data_of (Xs s) D_h D_b tenv k
           h body se
         \/ SimplifyLetContKeptUpClausesSpec.let_cont_kept_data_of (Xs s) good
              D_h D_b tenv k h body se
         \/ SimplifyLetContKeptExtraUpClausesSpec.let_cont_kept_extra_data_of
              (Xs s) D_h D_b tenv k se;
     let_cont_recursive_data :=
       SimplifyLetContRecursiveUpClausesSpec.let_cont_rec_data_of (Xs s);
     apply_data := SimplifyApplyClausesSpec.apply_kept_data St Rs Xs good s;
     let_static_data :=
       SimplifyLetStaticCaseSpec.let_static_data_at St s (Xs s) (Gs s) good
  |}.

Definition asks_args : Type :=
  ocaml_state * DA.t * FlambdaTypingEnv.Typing_env.t
  * (Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
  * Simplify.decl.Flambda.Expr.t * FlambdaTermLanguage.expr.

(* The clause of an [Apply_cont]: what [simplify_apply_cont_within] needs
   of its start, at the state after [Expr.descr]. Wherever the getter of
   the machine width returns, it answers 64 bits ([use_width_is_64]); the
   arguments of the model's term are in the
   environment at the normal name mode, and [arity_recorded_as],
   [args_of_kinds] and [fold_meets_keep] hold. *)
Definition asks_apply_cont (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
    (expr : Simplify.decl.Flambda.Expr.t)
    (ac_m : FlambdaApplyContExpr.apply_cont) : Prop :=
  descr_then St s expr (fun d s1 =>
    forall ac : Simplify.decl.Apply_cont_expr.t,
      d = Simplify.decl.Flambda.Apply_cont ac ->
      (* CR-someday mshinwell: This conjunct leaves out runs in which the
         getter of the machine width answers a width other than 64 bits. *)
      use_width_is_64 (Xs s1) dacc
      /\ Forall
           (fun arg_m =>
              FlambdaTypingEnv.Typing_env.mem_simple
                (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
              = true)
           (FlambdaApplyContExpr.ac_args ac_m)
      /\ arity_recorded_as (Xs s1) dacc (fst (fst (ac_parts (Xs s1) ac)))
           (metadata_of (fst (fst (ac_parts (Xs s1) ac))))
      /\ args_of_kinds tenv (FlambdaApplyContExpr.ac_args ac_m)
           (FlambdaTermLanguage.hm_params_kinds
              (metadata_of (fst (fst (ac_parts (Xs s1) ac)))))
      /\ fold_meets_keep (Rs s1) (Xs s1) dacc ac).

(* The clause of a [Switch]: what [simplify_switch_down_within]
   (SimplifySwitchWithinSpec.v) needs of its start beyond what every start
   gives, at the state after [Expr.descr]. The environment has no
   extensions ([no_extensions]); the scrutinee, a naked immediate, and the
   arguments of every arm of the model's term are in it at the normal name
   mode; [arity_recorded_as] holds of the continuation of each arm; and
   [arms_run_ok] (SimplifySwitchSpec.v) holds. *)
Definition asks_switch (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
    (expr : Simplify.decl.Flambda.Expr.t) (s_m : FlambdaIdentifiers.simple)
    (arms_m : list (Z * FlambdaApplyContExpr.apply_cont)) : Prop :=
  descr_then St s expr (fun d s1 =>
    forall sw : Simplify.decl.Flambda.Switch.t,
      d = Simplify.decl.Flambda.Switch sw ->
      (* CR-someday mshinwell: This conjunct leaves out typing environments
         with extensions, which a meet or a join of variants of several
         cases, or an unboxing, can make (see [no_extensions]). *)
      SimplifyTypingEnvContractsSpec.no_extensions tenv
      /\ FlambdaTypingEnv.Typing_env.mem_simple
           (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
         = true
      /\ FlambdaTypingEnvKindedSpec.simple_of_kind tenv s_m
           (FlambdaKind.Naked_number
              FlambdaKind.Kind_naked_immediate)
      /\ (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
            In (d, ac_m) arms_m ->
            Forall
              (fun arg_m =>
                 FlambdaTypingEnv.Typing_env.mem_simple
                   (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                 = true)
              (FlambdaApplyContExpr.ac_args ac_m))
      /\ (forall arm,
            In arm (ti_bindings (Ss s1) _ (snd (switch_parts (Ss s1) sw))) ->
            arity_recorded_as (Xs s1) dacc
              (SimplifySwitchSpec.arm_continuation (Xs s1) (Ss s1) (snd arm))
              (metadata_of
                 (SimplifySwitchSpec.arm_continuation (Xs s1) (Ss s1)
                    (snd arm))))
      /\ SimplifySwitchSpec.arms_run_ok (Rs s1) (Xs s1) (Ss s1) dacc sw
           metadata_of).

(* The clauses of [the_asks], by the constructor of the model's term; [A]
   is what the terms inside ask. *)
Definition asks_clause (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type)
    (A : asks_type) (s : ocaml_state)
    (dacc : DA.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
    (expr : Simplify.decl.Flambda.Expr.t) (e_m : FlambdaTermLanguage.expr)
    : Prop :=
  match e_m with
  | FlambdaTermLanguage.Apply_cont ac_m =>
    asks_apply_cont St Rs Xs s dacc tenv metadata_of expr ac_m
  | FlambdaTermLanguage.Invalid => True
  | FlambdaTermLanguage.Switch s_m arms_m =>
    asks_switch St Rs Xs Ss s dacc tenv metadata_of expr s_m arms_m
  (* The clause of the [Let] (SimplifyLetClausesSpec.v). *)
  | FlambdaTermLanguage.Let x kind d b =>
    SimplifyLetClausesSpec.let_asks_arm St Rs Xs good A s dacc tenv
      metadata_of expr x kind d b
  (* The clause of the inlined form of a [Let_cont] that is not recursive
     (SimplifyLetContClausesSpec.v). No statement of this folder gives one
     of the three clauses below of a run of the compiler. *)
  (* CR-someday mshinwell: This arm leaves out a kept exception handler. It
     does not offer [let_cont_kept_exn_asks_clause]
     (SimplifyLetContKeptExnClausesSpec.v), and the two kept clauses below
     exclude such a handler. *)
  | FlambdaTermLanguage.Let_cont_non_recursive k h b =>
    SimplifyLetContClausesSpec.let_cont_asks_clause St Rs Xs Ss
      (the_work St Rs Xs Gs good) good the_covered (the_uses_of Rs Xs)
      the_kept (the_reads St Rs Xs Ss Gs) A s dacc tenv metadata_of expr k h b
    (* Or the clause of the kept form
       (SimplifyLetContKeptClausesSpec.v). *)
    \/ SimplifyLetContKeptClausesSpec.let_cont_kept_asks_clause St Rs Xs Ss
         (the_work St Rs Xs Gs good) good the_covered (the_uses_of Rs Xs)
         the_kept (the_reads St Rs Xs Ss Gs) A s dacc tenv metadata_of expr k
         h b
    (* Or the clause of the kept form with extra parameters
       (SimplifyLetContKeptExtraClausesSpec.v). *)
    \/ SimplifyLetContKeptExtraClausesSpec.let_cont_kept_extra_asks_clause St
         Rs Xs Ss (the_work St Rs Xs Gs good) good the_covered
         (the_uses_of Rs Xs) the_kept (the_reads St Rs Xs Ss Gs) A s dacc tenv
         metadata_of expr k h b
  (* The clause of a recursive [Let_cont]
     (SimplifyLetContRecursiveClausesSpec.v). *)
  | FlambdaTermLanguage.Let_cont_recursive hs b =>
    SimplifyLetContRecursiveClausesSpec.let_cont_rec_asks_clause St Rs Xs Ss
      (the_work St Rs Xs Gs good) good the_covered (the_uses_of Rs Xs)
      the_kept (the_reads St Rs Xs Ss Gs) A s dacc tenv metadata_of expr hs b
  (* The clause of the [Apply]
     (SimplifyApplyClausesSpec.v). *)
  | FlambdaTermLanguage.Apply ap_m =>
    SimplifyApplyClausesSpec.asks_apply St Xs s dacc tenv metadata_of expr
      ap_m
  | FlambdaTermLanguage.Let_set_of_closures _ _ _ _ => False
  (* The clause of the [Let_static]
     (SimplifyLetStaticCaseSpec.v). *)
  | FlambdaTermLanguage.Let_static bs b =>
    SimplifyLetStaticCaseSpec.let_static_asks_arm St Rs Xs Gs good A s dacc
      tenv metadata_of expr bs b
  end.

Definition asks_step (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type)
    (P : asks_args -> Prop)
    (a : asks_args) : Prop :=
  let '(s, dacc, tenv, metadata_of, expr, e_m) := a in
  asks_clause St Rs Xs Ss Gs good
    (fun s' dacc' tenv' metadata_of' expr' e_m' =>
       P (s', dacc', tenv', metadata_of', expr', e_m'))
    s dacc tenv metadata_of expr e_m.

Definition the_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type)
    (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
    (expr : Simplify.decl.Flambda.Expr.t) (e_m : FlambdaTermLanguage.expr)
    : Prop :=
  gfp (asks_step St Rs Xs Ss Gs good)
    (s, dacc, tenv, metadata_of, expr, e_m).

(* ======================================================================== *)
(* 5. What a term asks of its run, on the way up                            *)
(* ======================================================================== *)

Definition asks_up_args : Type :=
  ocaml_state * Simplify.decl.Upwards_acc.t
  * FlambdaTypingEnv.Typing_env.t * Simplify.decl.Simplified_expr.t
  * FlambdaTermLanguage.expr.

(* The relation of an upwards accumulator to the answers, at the readings
   of the state: [answers_related_extra] (SimplifyLetContAnswersExtraSpec.v),
   which is [answers_related_at_use] and [extra_answers_related].
   [answers_related_at_use] (SimplifyLetContAnswersAtUseSpec.v) relates the
   accumulator to handlers of the model and gives, for each inlinable
   entry, an environment [target] of its handler at which an application
   starts the handler and under which the entry's term is a rebuilding of
   the handler's body. [extra_answers_related]
   (SimplifyExprExtraUseReadingsSpec.v) gives, at each continuation whose
   rewrite has two masks as a reading, of the original and of the extra
   parameters ([rewrite_reads_extra]), where it stays, answers of the model's
   leaf ([answers_masked_at]) weaker than those given and what may be
   passed for the extra parameters at each use that [Ps] names; where it
   is unreachable, answers that permit every ending at its exits.
   [inlined_here] and [extra_here] link those uses to the [Apply_cont]. *)
Definition the_answers_of (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt) (good : good_type)
    (s : ocaml_state) (uacc : Simplify.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  SimplifyLetContAnswersExtraSpec.answers_related_extra Rs Xs Us Ws Is Iu Ps
    good s uacc tenv after.

(* The clause of a [Switch] on the way up: the simplified expression is a
   [Switch] with nothing around it, whose data is [data], and what
   [rebuild_switch_kept] (SimplifySwitchKeptSpec.v) needs of the run beyond
   the readings, the data and the accumulator: no arm of the model's term
   has a trap action, [arm_up_kept_ok] holds of each arm of the data and
   [merge_fails_kept] of the data (both in SimplifySwitchKeptSpec.v), and
   [rebuilds_terms] (SimplifySwitchUpSpec.v) holds of the accumulator. *)
Definition asks_up_switch (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings) (s : ocaml_state)
    (uacc : Simplify.decl.Upwards_acc.t)
    (se : Simplify.decl.Simplified_expr.t)
    (arms_m : list (Z * FlambdaApplyContExpr.apply_cont)) : Prop :=
  exists (data : Simplify.decl.Simplified_expr.simplified_switch_)
    (removed : Simplify.decl.Removed_operations.t) (is_cold : bool),
    (* CR-someday mshinwell: On entry to rebuilding, this clause leaves out
       a [Switch] already simplified to the [Apply_cont] of its one arm. It
       also leaves out a [Switch] of the model with a trap action on an
       arm. *)
    se_parts (Xs s) se
    = (Simplify.decl.Simplified_expr.Simplified_terminator,
       Simplify.decl.Simplified_expr.Simplified_switch data, removed,
       is_cold)
    /\ (forall (d : Z) (ac_m : FlambdaApplyContExpr.apply_cont),
          In (d, ac_m) arms_m -> FlambdaApplyContExpr.ac_trap_action ac_m = None)
    /\ (forall arm,
          In arm
            (ti_bindings (Ss s) _
               (Simplify.decl.Simplified_expr.arms data)) ->
          SimplifySwitchKeptSpec.arm_up_kept_ok (Xs s) (Us s) (Ws s) uacc
            (snd arm))
    /\ SimplifySwitchKeptSpec.merge_fails_kept (Xs s) (Ws s) (Ss s) uacc data
    /\ SimplifySwitchUpSpec.rebuilds_terms (Xs s) uacc.

(* The handler of [k] is inlined at this use, under a rewrite that has a
   mask as a reading: what [rebuild_ac_dropped_inlined]
   (SimplifyApplyContDropInlineSpec.v) needs of the run beyond the
   readings, the data, the accumulator and the relation. There is no
   shortcut; the use of the entry that [Iu] names is this [Apply_cont]
   ([inlined_use]); the accumulator rebuilds terms ([uacc_rebuilds]); and,
   for some mask, parameters, kinds and handler, [rewrite_mask] and
   [inlined_to] hold, the mask has one entry for each argument, the
   parameters are distinct, and, for any readings of the arguments that
   the mask keeps, no parameter that [own_mask] selects is free in the
   arguments that it selects. *)
Definition inlined_here (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (Iu : ocaml_state -> IUt)
    (s : ocaml_state) (uacc : Simplify.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (k : Simplify.decl.Continuation.t)
    (args : list Simplify.decl.Simple.t)
    (id : Simplify.decl.Apply_cont_rewrite_id.t)
    (ac_m : FlambdaApplyContExpr.apply_cont) : Prop :=
  shortcut_of (Xs s) uacc k = None
  /\ SimplifyExprInlineUseReadingsSpec.inlined_use (Iu s) uacc k
     = Some (id, tenv, FlambdaApplyContExpr.ac_args ac_m)
  /\ SimplifyExprInlineReadingsSpec.uacc_rebuilds (Xs s) (Is s) uacc
  /\ exists (mask : list bool) (params : list FlambdaIdentifiers.variable)
       (kinds : list FlambdaKind.flambda_kind)
       (handler' : FlambdaTermLanguage.expr),
       SimplifyExprRewriteReadingsSpec.rewrite_mask (Xs s) (Ws s) uacc k mask
       /\ SimplifyExprInlineReadingsSpec.inlined_to (Xs s) (Us s) (Is s) uacc
            k params kinds handler'
       /\ length (FlambdaApplyContExpr.ac_args ac_m) = length mask
       /\ FlambdaContainerTypesSpec.distinct params = true
       /\ (forall args_m : list FlambdaIdentifiers.simple,
             Forall2 (simple_reads (Rs s))
               (FlambdaUnusedParamsSpec.keep mask args) args_m ->
             forall x : FlambdaIdentifiers.variable,
               In x
                 (FlambdaUnusedParamsSpec.keep
                    (SimplifyExprInlineReadingsSpec.own_mask params args_m)
                    params) ->
               ~ FlambdaFreeNamesRelationsSpec.var_free_in_simples x
                   (FlambdaUnusedParamsSpec.keep
                      (SimplifyExprInlineReadingsSpec.own_mask params args_m)
                      args_m)).

(* An [Apply_cont] whose continuation has no shortcut and a rewrite that
   has two masks as a reading ([rewrite_reads_extra]: one of the original
   parameters and one of the extra parameters, none an invariant); the
   arguments of the model's term and the extra arguments [extra_m] match
   the two masks in length. Either the continuation stays ([stays_kept]),
   the extra arguments of this use and their new [Let]s have readings
   ([use_extra_lets]), the accumulator rebuilds terms, the use that [Ps]
   names is this one ([extra_use]), the [Let]s start [tenv_in] from [tenv]
   ([lets_start]) and no variable of a [Let] is free in the application,
   as [rebuild_apply_cont_extra_lets] (SimplifyApplyContExtraLetSpec.v)
   needs; or the continuation is unreachable ([unreachable_kept]) and the
   extra arguments are in scope ([use_extras]), as
   [rebuild_apply_cont_extra_unreachable] (SimplifyApplyContExtraSpec.v)
   needs. *)
Definition extra_here (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (good : good_type) (s : ocaml_state)
    (uacc : Simplify.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (k : Simplify.decl.Continuation.t)
    (id : Simplify.decl.Apply_cont_rewrite_id.t)
    (ac_m : FlambdaApplyContExpr.apply_cont) : Prop :=
  shortcut_of (Xs s) uacc k = None
  /\ exists (rw : Simplify.decl.Apply_cont_rewrite.t)
       (mask extra_mask : list bool) (extra_m : list FlambdaIdentifiers.simple),
       rewrite_of (Xs s) uacc k = Some rw
       /\ SimplifyApplyContExtraSpec.rewrite_reads_extra (Ws s) rw mask
            extra_mask
       /\ length (FlambdaApplyContExpr.ac_args ac_m) = length mask
       /\ length extra_m = length extra_mask
       /\ ((exists (lets : list Lt) (tenv_in : FlambdaTypingEnv.Typing_env.t),
              SimplifyApplyContExtraSpec.stays_kept (Xs s) uacc k
              /\ SimplifyApplyContExtraLetSpec.use_extra_lets (Rs s) (Is s)
                   (PRp s) (Ws s) rw id extra_mask extra_m lets
              /\ SimplifyExprInlineReadingsSpec.uacc_rebuilds (Xs s) (Is s)
                   uacc
              /\ SimplifyExprExtraUseReadingsSpec.extra_use (Ps s) uacc k id
                 = Some (tenv_in, FlambdaApplyContExpr.ac_args ac_m, extra_m, lets)
              /\ SimplifyApplyContExtraLetSpec.lets_start good tenv (rev lets)
                   tenv_in
              (* CR-someday mshinwell: This conjunct asks that each simple
                 and its canonical element in [tenv] have the same value at
                 every [good] start under [tenv_in] ([simple_as]): a
                 condition on the run that nothing shows. *)
              /\ (forall s1 s2 : FlambdaIdentifiers.simple,
                    FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv s1
                      s2 ->
                    FlambdaModelExitsSpec.simple_as good tenv_in s1 s2)
              /\ (forall (x : FlambdaIdentifiers.variable)
                    (kind : FlambdaKind.flambda_kind)
                    (d : FlambdaTermLanguage.named),
                    In (x, kind, d) lets ->
                    ~ FlambdaFreeNamesRelationsSpec.var_free_in_expr x
                        (FlambdaTermLanguage.Apply_cont ac_m)))
           \/ (SimplifyApplyContExtraSpec.unreachable_kept (Xs s) uacc k
               /\ SimplifyApplyContExtraSpec.use_extras (Rs s) (Ws s) rw id
                    extra_m)).

(* The clause of an [Apply_cont] on the way up: what
   [rebuild_apply_cont_up] (SimplifyApplyContUpSpec.v),
   [rebuild_apply_cont_dropping] (SimplifyApplyContDropSpec.v),
   [rebuild_ac_dropped_inlined], [rebuild_apply_cont_extra_lets] or
   [rebuild_apply_cont_extra_unreachable] needs of the run beyond the
   readings, the data and the accumulator. There is no trap action. For
   each [Apply_cont] that the simplified expression is, with its arguments
   and rewrite identifier ([is_simplified_apply_cont]), the use at that
   identifier is not specialised ([specialised_to]), and either the
   continuation stays or is unreachable with no shortcut, with no rewrite
   ([stays], [unreachable]) or a rewrite that has a mask as a reading
   ([stays_dropping], [unreachable_dropping]), or [inlined_here] or
   [extra_here] holds. *)
Definition asks_up_apply_cont (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (Iu : ocaml_state -> IUt)
    (Ps : ocaml_state -> PUt) (PRp : ocaml_state -> PRPt)
    (good : good_type) (s : ocaml_state)
    (uacc : Simplify.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (se : Simplify.decl.Simplified_expr.t)
    (ac_m : FlambdaApplyContExpr.apply_cont) : Prop :=
  (* CR-someday mshinwell: This clause leaves out an [Apply_cont] of the
     model with a trap action. For an [Apply_cont] that the simplified
     expression is, it leaves out a specialised use, a shortcut, a rewrite
     with neither of the readings below, a handler inlined under no rewrite
     that has a mask as a reading, and an unreachable continuation with an
     extra argument that is a [New_let_binding]. *)
  FlambdaApplyContExpr.ac_trap_action ac_m = None
  /\ forall (ac : Simplify.decl.Apply_cont_expr.t)
       (args : list Simplify.decl.Simple.t)
       (id : Simplify.decl.Apply_cont_rewrite_id.t),
       is_simplified_apply_cont (Xs s) se ac args id ->
       specialised_to (Xs s) (Us s) uacc (fst (fst (ac_parts (Xs s) ac))) id
       = None
       /\ (stays (Xs s) uacc (fst (fst (ac_parts (Xs s) ac)))
           \/ unreachable (Xs s) uacc (fst (fst (ac_parts (Xs s) ac)))
           \/ (exists mask : list bool,
                 SimplifyExprRewriteReadingsSpec.stays_dropping (Xs s) (Ws s)
                   uacc (fst (fst (ac_parts (Xs s) ac))) mask
                 \/ SimplifyExprRewriteReadingsSpec.unreachable_dropping (Xs s)
                      (Ws s) uacc (fst (fst (ac_parts (Xs s) ac))) mask)
           \/ inlined_here Rs Xs Us Ws Is Iu s uacc tenv
                 (fst (fst (ac_parts (Xs s) ac))) args id ac_m
           \/ extra_here Rs Xs Ws Is Ps PRp good s uacc tenv
                 (fst (fst (ac_parts (Xs s) ac))) id ac_m).

(* The clauses of [the_asks_up], by the constructor of the model's term;
   [A] is what the terms inside ask. *)
Definition asks_up_clause (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type)
    (A : asks_up_type) (s : ocaml_state)
    (uacc : Simplify.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (se : Simplify.decl.Simplified_expr.t) (e_m : FlambdaTermLanguage.expr)
    : Prop :=
  match e_m with
  (* The clause of the inlined form of a [Let_cont] that is not recursive
     (SimplifyLetContUpClausesSpec.v). No statement of this folder gives the
     two clauses below of a run of the compiler. *)
  | FlambdaTermLanguage.Let_cont_non_recursive k h b =>
    SimplifyLetContUpClausesSpec.let_cont_asks_up_clause St Rs Xs Ss
      (the_work St Rs Xs Gs good) Us good the_covered
      (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok (the_acc_ok Xs)
      A s uacc tenv se k h b
    (* And the clause of the kept form, with or without extra parameters
       (SimplifyLetContKeptOrExtraUpClausesSpec.v). *)
    /\ SimplifyLetContKeptOrExtraUpClausesSpec
         .let_cont_kept_or_extra_asks_up_clause St Rs Xs
         Ss (the_work St Rs Xs Gs good) Us good the_covered
         (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
         (the_acc_ok Xs)
         A s uacc tenv se k h b
  (* The clause of a recursive [Let_cont]
     (SimplifyLetContRecursiveUpClausesSpec.v). *)
  | FlambdaTermLanguage.Let_cont_recursive hs b =>
    SimplifyLetContRecursiveUpClausesSpec.let_cont_rec_asks_up_clause St Rs
      Xs Ss (the_work St Rs Xs Gs good) Us good the_covered
      (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok (the_acc_ok Xs)
      A
      s uacc tenv se hs b
  | FlambdaTermLanguage.Switch _ arms_m => asks_up_switch Xs Ss Us Ws s uacc se arms_m
  | FlambdaTermLanguage.Apply_cont ac_m =>
    asks_up_apply_cont Rs Xs Us Ws Is Iu Ps PRp good s uacc tenv se ac_m
  (* The clause of the [Apply] (SimplifyApplyClausesSpec.v). *)
  | FlambdaTermLanguage.Apply ap_m =>
    SimplifyApplyClausesSpec.asks_up_apply Xs Us Ws s uacc se ap_m
  (* The clause of the [Let] (SimplifyLetClausesSpec.v). *)
  | FlambdaTermLanguage.Let x kind d b =>
    SimplifyLetClausesSpec.let_asks_up_arm (Rs s) (Xs s) (Us s) (Is s) good A
      s uacc tenv se x kind d b
  (* The clause of the [Let_static]
     (SimplifyLetStaticCaseSpec.v). *)
  | FlambdaTermLanguage.Let_static bs b =>
    SimplifyLetStaticCaseSpec.let_static_asks_up_arm (Xs s) (Gs s) (Is s) good
      A s uacc tenv se bs b
  | FlambdaTermLanguage.Let_set_of_closures _ _ _ _ => False
  | _ => True
  end.

Definition asks_up_step (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type)
    (P : asks_up_args -> Prop) (a : asks_up_args) : Prop :=
  let '(s, uacc, tenv, se, e_m) := a in
  asks_up_clause St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
    (fun s' uacc' tenv' se' e_m' => P (s', uacc', tenv', se', e_m'))
    s uacc tenv se e_m.

Definition the_asks_up (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type)
    (s : ocaml_state)
    (uacc : Simplify.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (se : Simplify.decl.Simplified_expr.t) (e_m : FlambdaTermLanguage.expr)
    : Prop :=
  gfp (asks_up_step St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good)
    (s, uacc, tenv, se, e_m).

(* ======================================================================== *)
(* 6. The rest of the choice                                                *)
(* ======================================================================== *)



(* ======================================================================== *)
(* 7. The induction at the one choice                                       *)
(* ======================================================================== *)

(* The premise of the way down at the constructor that [is_c] selects, at
   the choice ([down_case]). *)
Definition correct_down_case (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type)
    (is_c : FlambdaTermLanguage.expr -> Prop) : Prop :=
  down_case (record_states starts) Rs Xs Ss
    (the_work (record_states starts) Rs Xs Gs good) Us Ws Is good
    the_covered (the_uses_of Rs Xs) the_kept
    (the_reads (record_states starts) Rs Xs Ss Gs)
    (the_asks (record_states starts) Rs Xs Ss Gs good)
    (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
    (the_asks_up (record_states starts) Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good)
    (the_acc_ok Xs) is_c.

(* The premise of the way up at the constructor that [is_c] selects, at
   the choice ([up_case]). *)
Definition correct_up_case (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type)
    (is_c : FlambdaTermLanguage.expr -> Prop) : Prop :=
  up_case (record_states starts) Rs Xs Ss
    (the_work (record_states starts) Rs Xs Gs good) Us Ws Is good
    the_covered (the_uses_of Rs Xs) the_kept
    (the_reads (record_states starts) Rs Xs Ss Gs)
    (the_asks (record_states starts) Rs Xs Ss Gs good)
    (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
    (the_asks_up (record_states starts) Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good)
    (the_acc_ok Xs) is_c.

(* Both ways at the fuel [f], at the choice ([both_at]). *)
Definition correct_both_at (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type) (f : fuel)
    : Prop :=
  both_at (record_states starts) Rs Xs Ss
    (the_work (record_states starts) Rs Xs Gs good) Us Ws Is good
    the_covered (the_uses_of Rs Xs) the_kept
    (the_reads (record_states starts) Rs Xs Ss Gs)
    (the_asks (record_states starts) Rs Xs Ss Gs good)
    (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
    (the_asks_up (record_states starts) Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good)
    (the_acc_ok Xs) f.

(* The induction at the choice: from the sixteen premises,
   [correct_down_case] and [correct_up_case] at each of the eight
   constructors, both ways hold at every fuel. *)
Definition simplify_expr_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type),
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont_recursive ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_apply ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_apply_cont ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_switch ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_invalid ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_static ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont_recursive ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_apply ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_apply_cont ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_switch ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_invalid ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_static ->
    forall f : fuel,
      correct_both_at starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good f.

(* ======================================================================== *)
(* 8. The clauses are monotone                                              *)
(* ======================================================================== *)

Definition reads_step_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt),
    clauses_monotone (reads_step St Rs Xs Ss Gs).

Definition asks_step_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type),
    clauses_monotone (asks_step St Rs Xs Ss Gs good).

Definition asks_up_step_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (Ps : ocaml_state -> PUt)
    (PRp : ocaml_state -> PRPt) (PRt : ocaml_state -> PRTt)
    (good : good_type),
    clauses_monotone (asks_up_step St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good).
