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


(* SIMPLIFY_EXPR IS CORRECT, AT THE ONE CHOICE OF THE INDUCTION OVER A
   TERM. The statement of the induction (SimplifyExprInductionSpec.v)
   is for every [covered], [reads], [asks], [uses_of], [kept],
   [answers_of], [answers_ok], [asks_up],
   [acc_ok] and data of a [Let], a [Let_cont], an [Apply] and a
   [Let_static] ([in_work]); its 16 premises meet only where they are
   proved at ONE choice of them. THIS FILE NAMES THAT CHOICE, the same
   for the 16, and states the induction at it
   ([simplify_expr_correct_statement]). Every case is proved at this
   choice. The readings ([Rs], [Xs], [Ss], [Gs] of the statics of the
   writer of the [Let_static], [Us], [Ws], [Is], [Iu] of the use of an
   entry to inline) and the property [good] of the exits stay
   arguments: a case takes the groups of claims on them that its
   landed theorem takes.

   WHERE THE CASES FIT TOGETHER. A [Let_cont] that is not recursive
   has two forms, on the way down and on the way up: the branch of a
   single inlinable use (the handler put at its one use, no [Let_cont]
   left), and the [Let_cont] kept ([the_asks], [the_work] and
   [the_asks_up] hold the two). The [Apply_cont] at the one use of the
   first is in the way up of an [Apply_cont] where its rewrite reads
   as a mask and its use is the one that the relation names
   ([inlined_here]); the relation ([the_answers_of]) owes, for the
   handler, a start at the parameters that the mask keeps
   (SimplifyLetContAnswersAtUseSpec.v). An [Apply_cont] to the
   continuation of the second is in it where the rewrite of that
   continuation (by a reading of the text one is recorded) reads as a
   mask. They fit together also on the terms made of a [Let] of a simple
   or a primitive, a [Let_static] of the class of its case (one symbol,
   one constant that is no code, kept), a recursive [Let_cont] of one
   group, a kept [Apply], an [Apply_cont] to a continuation that stays,
   a [Switch] and [Invalid]. Where the body of a [Let_cont] lifts a
   constant, the handler's environment may know the symbol of the
   constant where the environment of the use does not (by a count on the
   standard library and the tests, only where the [Let_cont] is not at
   the top level of the unit; at 45 of 10212 calls of the form of a
   single inlinable use in the standard library): there the condition
   that this form asks of the handler's environment ([use_made]: it
   knows the names of the use and the parameters and no other) cannot be
   had, since a premise of the statement that gives it fails (that
   adding the constants lifted after the fork keeps every earlier
   reading), and such a term is outside that form. For the kept form,
   at the calls that make a join, the handler's environment may also
   know the symbol of a constant lifted after the fork, which the
   environment at the fork does not know, and at some of them no
   environment of a use knows it (by a count on the same runs). The
   condition that this form asks of the handler's environment
   ([exits_admit], FlambdaModelExitsSpec.v, asked by
   SimplifyLetContKeptClausesSpec.v) is that at every exit of the
   body by the continuation a valuation satisfies it at the static
   environment of that exit. Nothing here shows that the static
   environment of such an exit binds the symbol as the handler's
   environment says; where it does not, the condition is not had,
   and the term is outside the kept form. The condition is not
   tested on such a run.

   WHAT THE CHOICE SHUTS OUT TODAY, the terms that the theorem does
   not cover yet:
   - [the_covered]: every term of the model but [Let_set_of_closures]
     (the landed [term_data] is False there) and a [Let_static] out of
     the class of its writer ([let_static_class],
     SimplifyLetStaticCaseSpec.v: one symbol bound to a block, a boxed
     number, an immutable string or an immutable array of values), AT
     THE ROOT. HEREDITARILY THROUGH THE ASKS: [asks_clause] is False at
     [Let_set_of_closures], so a case that asks [A] of a term inside
     (the body of a [Let], say) shuts out such a term inside;
   - [the_reads]: an expression reads as an [Apply_cont], a [Switch]
     or [Invalid] of the model where [Expr.descr] answers that
     constructor and its parts read by the landed readings; as an
     [Apply] by the clause of its writer ([reads_apply],
     SimplifyApplyClausesSpec.v: no direct call, no call of known
     arity with code ids, no method call, no C call, no effect yet);
     as a [Let] by the clause of its writer ([let_reads_arm],
     SimplifyLetClausesSpec.v: one bound variable, read at the normal
     mode, and the body, through the opening); as a [Let_cont] that is
     not recursive by the clause of its writer
     ([let_cont_reads_clause], SimplifyLetContClausesSpec.v:
     [Expr.descr] answers a non-recursive [Let_cont]; its parts are
     read in its asks); as a recursive [Let_cont] by the clause of its
     writer ([let_cont_rec_reads_clause],
     SimplifyLetContRecursiveClausesSpec.v);
   - [the_asks] of a recursive [Let_cont] ([let_cont_rec_asks_clause],
     the same file of its writer, in the form of
     [let_cont_asks_clause]);
   - [the_asks] of a [Let_cont] that is not recursive
     ([let_cont_asks_clause], the same file): a nest over the calls of
     the text from the state of the call to the body, the handler and
     the end, with the body and the handler asking [A]; it shuts out a
     use recorded at the call, a Replayed or lifted [Let_cont], no use,
     two uses or more, or one use not inlinable, a sort other than
     Normal_or_exn, an exception handler, continuations lifted after
     the handler, specialisation (the head of that file); THE
     ENVIRONMENT OF THE HANDLER IS A CONDITION TO BE DISCHARGED (the
     landed [use_made] of the one use, to be derived from a theorem of
     [compute_handler_env]); OR the clause of the [Let_cont] kept
     ([let_cont_kept_asks_clause], SimplifyLetContKeptClausesSpec.v):
     in the place of the one use, an environment of the handler at
     which the exits of the body by the continuation are accepted, and
     the data at the end around that body, ASKED (the head of that
     file); it shuts out an exception handler kept;
   - [the_asks] of a [Let] ([let_asks_arm], the same file): what
     [simplify_named] answers binds as the model's binding, and after
     a result the accumulator that goes to the body reads as one
     environment that follows the [Let], and the body asks [A];
   - [the_asks] of an [Apply] ([asks_apply], the same file): only an
     indirect call that Simplify keeps as it is where the callee's
     type gives nothing, whose handlers state nothing beyond the
     kinds;
   - TO BE SHUT OUT BY THE CLAUSE OF THE WAY UP OF A [Let], to come:
     lifted constants placed at the toplevel of the unit; an unboxing
     rewrite of a [Let] (its let_rewrites); phantom lets; a defining
     expression that is dropped and changes the heap (a block with
     identity allocated, say).
   - [the_asks] of a [Switch] ([asks_switch]): what the landed
     [simplify_switch_down_within] takes of its start (the scrutinee
     and the arguments of the arms in the environment, the scrutinee a
     naked immediate, the arity of each arm recorded as its handler's,
     the arms of the run, no extension in the environment);
   RESTRICTIONS OF THE PROVED CASES: the ways down of an [Apply_cont]
   and of a [Switch] are proved at READINGS OF NO STATE ([Rs], [Xs],
   [Ss] the same at every state; SimplifyApplyContCorrectSpec.v,
   SimplifySwitchCorrectSpec.v), so the theorem as proved is of such
   readings (COUNT.txt lists the restrictions).
   PROVISIONAL CLAUSES, each to be replaced by the writer of its case
   in this file (and each proved case proved again where it changes):
   - [the_asks]: the [Apply_cont] asks what the landed
     [simplify_apply_cont_within] takes of its start; [Invalid] asks
     nothing;
   - [the_asks_up] of an [Apply] ([asks_up_apply] of its writer,
     SimplifyApplyClausesSpec.v): a simplified [Apply] with a use id,
     its return continuation staying or with a rewrite that does
     nothing, its exception continuation staying, its use not
     specialised, terms rebuilt;
   - [the_asks_up] of an [Apply_cont] ([asks_up_apply_cont]): what the
     landed [rebuild_apply_cont_up] takes of the run, or the landed
     [rebuild_ac_dropped_inlined] ([inlined_here]: the handler inlined
     at this use, under a rewrite that reads as a mask, the use linked
     to the entry by its rewrite identifier), or the landed
     [rebuild_apply_cont_dropping] (a continuation that stays or is
     unreachable, with a rewrite that reads as a mask): A TRAP ACTION,
     A SHORTCUT, A REWRITE THAT DOES NOT READ AS A MASK AND A HANDLER
     INLINED WITH NO REWRITE ARE SHUT OUT;
   - [the_asks_up] of a [Switch] ([asks_up_switch]): what the landed
     [rebuild_switch_kept] takes of the run; THE [Switch] SIMPLIFIED TO
     THE [Apply_cont] OF ITS ONE ARM IS SHUT OUT (PROVISIONAL, to come
     with the way up of an [Apply_cont]);
   - [the_asks_up] of a [Let] ([let_asks_up_arm] of its writer,
     SimplifyLetClausesSpec.v): one binding of one variable kept, read
     at the normal mode, not among the names after it, no lifted
     constant, no phantom [Let], terms rebuilt, the kept term read; A
     [Let] DROPPED WHERE ITS DEFINING EXPRESSION CHANGES THE HEAP IS
     SHUT OUT; the body asks [A] at every environment that follows the
     [Let];
   - [the_asks_up]: nothing yet, of every constructor but the
     [Apply], the [Apply_cont], the [Switch], the [Let], the recursive
     [Let_cont] ([let_cont_rec_asks_up_clause] of its writer,
     SimplifyLetContRecursiveUpClausesSpec.v) and the
     [Let_cont] that is not recursive (the two clauses of its writer:
     [let_cont_asks_up_clause], SimplifyLetContUpClausesSpec.v: one
     handler with the mark "a single inlinable use", a count of zero
     of the continuation in the rebuilt body; the reading of the
     accumulator in which the text has entered the rebuilt handler is
     A CONDITION TO BE DISCHARGED; and [let_cont_kept_asks_up_clause],
     SimplifyLetContKeptUpClausesSpec.v, of the [Let_cont] kept: its
     head says what it asks of a run);
   - [the_kept]: every two accumulators, True in the post (the landed
     theorems take any [kept] that their calls keep);
   - [the_answers_of]: [answers_related_unchanged] of the writer of
     the [Let_cont]s (SimplifyLetContAnswersUnchangedSpec.v): the
     landed [uacc_relates] with the case of a rewrite that keeps every
     parameter and adds none ([uacc_relates_unchanged] of the writer of
     the [Switch]), and of each inlinable entry, for SOME environment
     of a use and arguments, the application starts the handler and
     the handler in the entry is rebuilt under it. The link of that use
     to the [Apply_cont] rebuilt at its own way up is [inlined_here]
     (the way up of an [Apply_cont]);
   NOT PROVISIONAL: [the_answers_ok] (the answers permit every ending
   where the run fails, are stable at every list of variables that the
   term binds and avoid every continuation that it binds);
   [the_uses_of], the landed [uses_read] widened by
   the use of a call ([uses_read_wide] of the writer of the [Apply]),
   at the readings of the state; [the_acc_ok]: the text of the
   accumulator has no lifted constant and the unboxing rewrites no
   [Let] ([acc_text_ok] of the writer of the [Let]); [the_work] of a
   [Let_cont] that is not recursive ([let_cont_data_of] or
   [let_cont_kept_data_of] of its writer) and of a recursive one
   ([let_cont_rec_data_of] of its writer: the simplified expression
   reads as one recursive group and the rest, with the data of the
   body).

   THE RECURSION. The clauses of the [Let] use the predicate for the
   terms inside (its body); the others do not yet. What a term asks and
   how it reads speak of the terms inside it (the body of a [Let] asks
   what it asks at the state where it is simplified), and a term inside
   is read through an opening:
   not a sub-term of the term, so not a [Fixpoint]. [the_reads],
   [the_asks] and [the_asks_up] are each the GREATEST predicate that
   satisfies its clauses ([gfp]: the union of the predicates that
   their clauses keep); a clause takes the predicate for the terms
   inside as its argument. Where the clauses are monotone (proved for
   each, SimplifyExprCorrectProofs.v), the predicate is a fixed point of
   them ([gfp_unfold_statement], [gfp_fold_statement]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypingEnv FlambdaBindingTime
  FlambdaTypingEnvKindedSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Upwards_acc.
From OxCamlFlambda2 Require FlambdaMapSpec FlambdaNominalSpec
  FlambdaUnusedParamsSpec.
From SimplifyPortAgainstModel Require SimplifyExprInlineReadingsSpec
  SimplifyExprRewriteReadingsSpec SimplifyLetContKeptUpClausesSpec
  SimplifyLetContKeptClausesSpec.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  SimplifyApplyClausesSpec SimplifyLetClausesSpec
  SimplifyLetContClausesSpec SimplifyLetContUpClausesSpec SimplifySwitchSpec
  SimplifyLetContAnswersUnchangedSpec SimplifyLetContAnswersAtUseSpec
  SimplifyLetStaticCaseSpec SimplifyExprInlineUseReadingsSpec
  SimplifyLetContRecursiveClausesSpec SimplifyLetContRecursiveUpClausesSpec
  SimplifyTypingEnvContractsSpec SimplifySwitchUpSpec SimplifySwitchKeptSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectBaseSpec.
Import ListNotations.

(* The readings of the statics of the writer of the [Let_static], and of
   the use of an entry to inline. *)
Local Abbreviation GRt := SimplifyLetStaticCaseSpec.static_readings.
Local Abbreviation IUt := SimplifyExprInlineUseReadingsSpec.inline_use_readings.

(* ======================================================================== *)
(* 1. The greatest predicate that satisfies its clauses                     *)
(* ======================================================================== *)

(* The union of the predicates that [F] keeps. *)
Definition gfp {T : Type} (F : (T -> Prop) -> T -> Prop) (t : T) : Prop :=
  exists P : T -> Prop, (forall u : T, P u -> F P u) /\ P t.

(* [F] gives more of a larger predicate. *)
Definition clauses_monotone {T : Type} (F : (T -> Prop) -> T -> Prop) : Prop :=
  forall P P' : T -> Prop,
    (forall u : T, P u -> P' u) -> forall u : T, F P u -> F P' u.

(* Where [F] is monotone, [gfp F] satisfies its clauses... *)
Definition gfp_unfold_statement : Prop :=
  forall (T : Type) (F : (T -> Prop) -> T -> Prop),
    clauses_monotone F -> forall t : T, gfp F t -> F (gfp F) t.

(* ... and holds where its clauses hold of it. *)
Definition gfp_fold_statement : Prop :=
  forall (T : Type) (F : (T -> Prop) -> T -> Prop),
    clauses_monotone F -> forall t : T, F (gfp F) t -> gfp F t.

(* ======================================================================== *)
(* 2. The terms covered                                                     *)
(* ======================================================================== *)

Definition the_covered (e_m : FlambdaModel.expr) : Prop :=
  match e_m with
  | FlambdaModel.Let_set_of_closures _ _ _ _ => False
  (* The class of the writer of the [Let_static]
     (SimplifyLetStaticCaseSpec.v). *)
  | FlambdaModel.Let_static bs _ =>
    SimplifyLetStaticCaseSpec.let_static_class bs
  | _ => True
  end.

(* They are of the eight constructors. *)
Definition the_covered_in_eight_statement : Prop := in_eight the_covered.

(* ======================================================================== *)
(* 3. The reading of an expression                                          *)
(* ======================================================================== *)

(* THE CLAUSES, by the constructor of the term; [A] reads the terms
   inside. *)
Definition reads_clause (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (A : reads_type)
    (s : ocaml_state) (expr : SimplifyPort.decl.Flambda.Expr.t)
    (e_m : FlambdaModel.expr) : Prop :=
  match e_m with
  | FlambdaModel.Apply_cont ac_m =>
    descr_then St s expr (fun d s1 =>
      exists ac : SimplifyPort.decl.Apply_cont_expr.t,
        d = SimplifyPort.decl.Flambda.Apply_cont ac
        /\ apply_cont_reads (Rs s1) (Xs s1) ac ac_m)
  | FlambdaModel.Switch s_m arms_m =>
    descr_then St s expr (fun d s1 =>
      exists sw : SimplifyPort.decl.Flambda.Switch.t,
        d = SimplifyPort.decl.Flambda.Switch sw
        /\ switch_reads (Rs s1) (Xs s1) (Ss s1) sw s_m arms_m)
  | FlambdaModel.Invalid =>
    descr_then St s expr (fun d _ =>
      exists message : string, d = SimplifyPort.decl.Flambda.Invalid message)
  (* The clause of the writer of the [Let] (SimplifyLetClausesSpec.v). *)
  | FlambdaModel.Let x kind d b =>
    SimplifyLetClausesSpec.let_reads_arm St Rs A s expr x kind d b
  (* The clause of the writer of the [Let_cont]s
     (SimplifyLetContClausesSpec.v). *)
  | FlambdaModel.Let_cont_non_recursive _ _ _ =>
    SimplifyLetContClausesSpec.let_cont_reads_clause St s expr
  (* The clause of the writer of the [Let_cont]s
     (SimplifyLetContRecursiveClausesSpec.v). *)
  | FlambdaModel.Let_cont_recursive _ _ =>
    SimplifyLetContRecursiveClausesSpec.let_cont_rec_reads_clause St s expr
  (* The clause of the writer of the [Apply]
     (SimplifyApplyClausesSpec.v). *)
  | FlambdaModel.Apply ap_m =>
    SimplifyApplyClausesSpec.reads_apply St Rs Xs s expr ap_m
  | FlambdaModel.Let_set_of_closures _ _ _ _ => False
  (* The clause of the writer of the [Let_static]
     (SimplifyLetStaticCaseSpec.v). *)
  | FlambdaModel.Let_static bs b =>
    SimplifyLetStaticCaseSpec.let_static_reads_arm St Gs A s expr bs b
  end.

Definition reads_step (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt)
    (P : ocaml_state * SimplifyPort.decl.Flambda.Expr.t * FlambdaModel.expr ->
         Prop)
    (a : ocaml_state * SimplifyPort.decl.Flambda.Expr.t * FlambdaModel.expr)
    : Prop :=
  let '(s, expr, e_m) := a in
  reads_clause St Rs Xs Ss Gs (fun s' expr' e_m' => P (s', expr', e_m')) s
    expr e_m.

Definition the_reads (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (s : ocaml_state)
    (expr : SimplifyPort.decl.Flambda.Expr.t) (e_m : FlambdaModel.expr)
    : Prop :=
  gfp (reads_step St Rs Xs Ss Gs) (s, expr, e_m).

(* ======================================================================== *)
(* 4. What a term asks of its run, on the way down                          *)
(* ======================================================================== *)

(* The data of a [Let], a [Let_cont] and an [Apply], the clause of the
   writer of each case: of the [Let], [let_data_at]
   (SimplifyLetClausesSpec.v); of the [Apply], [apply_kept_data]
   (SimplifyApplyClausesSpec.v); of a [Let_cont] that is not
   recursive, [let_cont_data_of] (SimplifyLetContUpClausesSpec.v); of
   a recursive [Let_cont], [let_cont_rec_data_of]
   (SimplifyLetContRecursiveUpClausesSpec.v); of a [Let_static],
   [let_static_data_at] (SimplifyLetStaticCaseSpec.v). *)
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
              D_h D_b tenv k h body se;
     let_cont_recursive_data :=
       SimplifyLetContRecursiveUpClausesSpec.let_cont_rec_data_of (Xs s);
     apply_data := SimplifyApplyClausesSpec.apply_kept_data St Rs Xs good s;
     let_static_data :=
       SimplifyLetStaticCaseSpec.let_static_data_at St s (Xs s) (Gs s) good
  |}.

Definition asks_args : Type :=
  ocaml_state * DA.t * FlambdaTypingEnv.Typing_env.t
  * (SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
  * SimplifyPort.decl.Flambda.Expr.t * FlambdaModel.expr.

(* THE CLAUSE OF AN [Apply_cont]: what the landed
   [simplify_apply_cont_within] takes of its start, read at the state
   after [Expr.descr], of the [Apply_cont] that it answers. *)
Definition asks_apply_cont (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (expr : SimplifyPort.decl.Flambda.Expr.t)
    (ac_m : FlambdaModel.apply_cont) : Prop :=
  descr_then St s expr (fun d s1 =>
    forall ac : SimplifyPort.decl.Apply_cont_expr.t,
      d = SimplifyPort.decl.Flambda.Apply_cont ac ->
      use_width_is_64 (Xs s1) dacc
      /\ Forall
           (fun arg_m =>
              FlambdaTypingEnv.Typing_env.mem_simple
                (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
              = true)
           (FlambdaModel.ac_args ac_m)
      /\ arity_recorded_as (Xs s1) dacc (fst (fst (ac_parts (Xs s1) ac)))
           (metadata_of (fst (fst (ac_parts (Xs s1) ac))))
      /\ args_of_kinds tenv (FlambdaModel.ac_args ac_m)
           (FlambdaModel.hm_params_kinds
              (metadata_of (fst (fst (ac_parts (Xs s1) ac)))))
      /\ fold_meets_keep (Rs s1) (Xs s1) dacc ac).

(* THE CLAUSE OF A [Switch]: what the landed
   [simplify_switch_down_within] (SimplifySwitchWithinSpec.v) takes of
   its start beyond what the start of every term gives and the premises
   on its relation [kept] (which [fun _ _ => True] has), read at the
   state after [Expr.descr], of the [Switch] that it answers. *)
Definition asks_switch (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (expr : SimplifyPort.decl.Flambda.Expr.t) (s_m : FlambdaModel.simple)
    (arms_m : list (Z * FlambdaModel.apply_cont)) : Prop :=
  descr_then St s expr (fun d s1 =>
    forall sw : SimplifyPort.decl.Flambda.Switch.t,
      d = SimplifyPort.decl.Flambda.Switch sw ->
      SimplifyTypingEnvContractsSpec.no_extensions tenv
      /\ FlambdaTypingEnv.Typing_env.mem_simple
           (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
         = true
      /\ FlambdaTypingEnvKindedSpec.simple_of_kind tenv s_m
           (FlambdaKindModel.Naked_number
              FlambdaKindModel.Kind_naked_immediate)
      /\ (forall (d : Z) (ac_m : FlambdaModel.apply_cont),
            In (d, ac_m) arms_m ->
            Forall
              (fun arg_m =>
                 FlambdaTypingEnv.Typing_env.mem_simple
                   (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                 = true)
              (FlambdaModel.ac_args ac_m))
      /\ (forall arm,
            In arm (ti_bindings (Ss s1) _ (snd (switch_parts (Ss s1) sw))) ->
            arity_recorded_as (Xs s1) dacc
              (SimplifySwitchSpec.arm_continuation (Xs s1) (Ss s1) (snd arm))
              (metadata_of
                 (SimplifySwitchSpec.arm_continuation (Xs s1) (Ss s1)
                    (snd arm))))
      /\ SimplifySwitchSpec.arms_run_ok (Rs s1) (Xs s1) (Ss s1) dacc sw
           metadata_of).

(* THE CLAUSES; [A] is what the terms inside ask. *)
Definition asks_clause (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type)
    (A : asks_type) (s : ocaml_state)
    (dacc : DA.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (expr : SimplifyPort.decl.Flambda.Expr.t) (e_m : FlambdaModel.expr)
    : Prop :=
  match e_m with
  | FlambdaModel.Apply_cont ac_m =>
    asks_apply_cont St Rs Xs s dacc tenv metadata_of expr ac_m
  | FlambdaModel.Invalid => True
  | FlambdaModel.Switch s_m arms_m =>
    asks_switch St Rs Xs Ss s dacc tenv metadata_of expr s_m arms_m
  (* The clause of the writer of the [Let] (SimplifyLetClausesSpec.v). *)
  | FlambdaModel.Let x kind d b =>
    SimplifyLetClausesSpec.let_asks_arm St Rs Xs good A s dacc tenv
      metadata_of expr x kind d b
  (* The clause of the writer of the [Let_cont]s
     (SimplifyLetContClausesSpec.v). *)
  | FlambdaModel.Let_cont_non_recursive k h b =>
    SimplifyLetContClausesSpec.let_cont_asks_clause St Rs Xs Ss
      (the_work St Rs Xs Gs good) good the_covered (the_uses_of Rs Xs)
      the_kept (the_reads St Rs Xs Ss Gs) A s dacc tenv metadata_of expr k h b
    (* The clause of the kept form, of the same writer
       (SimplifyLetContKeptClausesSpec.v). *)
    \/ SimplifyLetContKeptClausesSpec.let_cont_kept_asks_clause St Rs Xs Ss
         (the_work St Rs Xs Gs good) good the_covered (the_uses_of Rs Xs)
         the_kept (the_reads St Rs Xs Ss Gs) A s dacc tenv metadata_of expr k
         h b
  (* The clause of the writer of the [Let_cont]s
     (SimplifyLetContRecursiveClausesSpec.v). *)
  | FlambdaModel.Let_cont_recursive hs b =>
    SimplifyLetContRecursiveClausesSpec.let_cont_rec_asks_clause St Rs Xs Ss
      (the_work St Rs Xs Gs good) good the_covered (the_uses_of Rs Xs)
      the_kept (the_reads St Rs Xs Ss Gs) A s dacc tenv metadata_of expr hs b
  (* The clause of the writer of the [Apply]
     (SimplifyApplyClausesSpec.v). *)
  | FlambdaModel.Apply ap_m =>
    SimplifyApplyClausesSpec.asks_apply St Xs s dacc tenv metadata_of expr
      ap_m
  | FlambdaModel.Let_set_of_closures _ _ _ _ => False
  (* The clause of the writer of the [Let_static]
     (SimplifyLetStaticCaseSpec.v). *)
  | FlambdaModel.Let_static bs b =>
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
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (expr : SimplifyPort.decl.Flambda.Expr.t) (e_m : FlambdaModel.expr)
    : Prop :=
  gfp (asks_step St Rs Xs Ss Gs good)
    (s, dacc, tenv, metadata_of, expr, e_m).

(* ======================================================================== *)
(* 5. What a term asks of its run, on the way up                            *)
(* ======================================================================== *)

Definition asks_up_args : Type :=
  ocaml_state * SimplifyPort.decl.Upwards_acc.t
  * FlambdaTypingEnv.Typing_env.t * SimplifyPort.decl.Simplified_expr.t
  * FlambdaModel.expr.

(* THE RELATION OF AN UPWARDS ACCUMULATOR AND THE ANSWERS:
   [answers_related_at_use] of the writer of the [Let_cont]s
   (SimplifyLetContAnswersAtUseSpec.v): their
   [answers_related_unchanged] (SimplifyLetContAnswersUnchangedSpec.v:
   [answers_related] with, at a continuation whose rewrite keeps every
   parameter and adds none, the relation of the writer of the [Switch],
   [uacc_relates_unchanged], SimplifyExprRewriteUnchangedSpec.v), and,
   of each inlinable entry, what the way up of the application at its
   one use takes (linked to that [Apply_cont] by [inlined_here]). *)
Definition the_answers_of (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (good : good_type)
    (s : ocaml_state) (uacc : SimplifyPort.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  SimplifyLetContAnswersAtUseSpec.answers_related_at_use Rs Xs Us Ws Is Iu
    good s uacc tenv after.

(* THE CLAUSE OF A [Switch] ON THE WAY UP: the simplified expression is
   a [Switch] and nothing around it, with data [data] (PROVISIONAL: THIS
   SHUTS OUT THE [Switch] SIMPLIFIED TO THE [Apply_cont] OF ITS ONE ARM,
   to come with the way up of an [Apply_cont]); and what the landed
   [rebuild_switch_kept] (SimplifySwitchKeptSpec.v) takes of the run
   beyond the readings, the data and the accumulator: no arm of the
   model has a trap action, each arm of the data stays or is
   unreachable with no rewrite or one that reads as a mask
   ([arm_up_kept_ok]), the merge of the arguments kept fails
   ([merge_fails_kept]), the accumulator rebuilds terms
   ([rebuilds_terms]). *)
Definition asks_up_switch (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings) (s : ocaml_state)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (se : SimplifyPort.decl.Simplified_expr.t)
    (arms_m : list (Z * FlambdaModel.apply_cont)) : Prop :=
  exists (data : SimplifyPort.decl.Simplified_expr.simplified_switch_)
    (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool),
    se_parts (Xs s) se
    = (SimplifyPort.decl.Simplified_expr.Simplified_terminator,
       SimplifyPort.decl.Simplified_expr.Simplified_switch data, removed,
       is_cold)
    /\ (forall (d : Z) (ac_m : FlambdaModel.apply_cont),
          In (d, ac_m) arms_m -> FlambdaModel.ac_trap_action ac_m = None)
    /\ (forall arm,
          In arm
            (ti_bindings (Ss s) _
               (SimplifyPort.decl.Simplified_expr.arms data)) ->
          SimplifySwitchKeptSpec.arm_up_kept_ok (Xs s) (Us s) (Ws s) uacc
            (snd arm))
    /\ SimplifySwitchKeptSpec.merge_fails_kept (Xs s) (Ws s) (Ss s) uacc data
    /\ SimplifySwitchUpSpec.rebuilds_terms (Xs s) uacc.

(* THE HANDLER OF [k] IS INLINED AT THIS USE, with a rewrite that reads
   as a mask: what the landed [rebuild_ac_dropped_inlined]
   (SimplifyApplyContDropInlineSpec.v) takes of the run beyond the
   readings, the data, the accumulator and what the relation gives:
   no shortcut; the use of the entry that the reading of uses names is
   this [Apply_cont] (its rewrite identifier, the environment [tenv]
   and the arguments of the model's term); the rewrite reads as a mask
   with an entry for each argument; the parameters of the entry are
   distinct and none that has its [Let] is free in a kept argument
   that has one; the accumulator rebuilds terms. *)
Definition inlined_here (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (Iu : ocaml_state -> IUt)
    (s : ocaml_state) (uacc : SimplifyPort.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (k : SimplifyPort.decl.Continuation.t)
    (args : list SimplifyPort.decl.Simple.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (ac_m : FlambdaModel.apply_cont) : Prop :=
  shortcut_of (Xs s) uacc k = None
  /\ SimplifyExprInlineUseReadingsSpec.inlined_use (Iu s) uacc k
     = Some (id, tenv, FlambdaModel.ac_args ac_m)
  /\ SimplifyExprInlineReadingsSpec.uacc_rebuilds (Xs s) (Is s) uacc
  /\ exists (mask : list bool) (params : list FlambdaModel.variable)
       (kinds : list FlambdaKindModel.flambda_kind)
       (handler' : FlambdaModel.expr),
       SimplifyExprRewriteReadingsSpec.rewrite_mask (Xs s) (Ws s) uacc k mask
       /\ SimplifyExprInlineReadingsSpec.inlined_to (Xs s) (Us s) (Is s) uacc
            k params kinds handler'
       /\ length (FlambdaModel.ac_args ac_m) = length mask
       /\ FlambdaMapSpec.distinct params = true
       /\ (forall args_m : list FlambdaModel.simple,
             Forall2 (simple_reads (Rs s))
               (FlambdaUnusedParamsSpec.keep mask args) args_m ->
             forall x : FlambdaModel.variable,
               In x
                 (FlambdaUnusedParamsSpec.keep
                    (SimplifyExprInlineReadingsSpec.own_mask params args_m)
                    params) ->
               ~ FlambdaNominalSpec.var_free_in_simples x
                   (FlambdaUnusedParamsSpec.keep
                      (SimplifyExprInlineReadingsSpec.own_mask params args_m)
                      args_m)).

(* THE CLAUSE OF AN [Apply_cont] ON THE WAY UP: what the landed
   [rebuild_apply_cont_up] (SimplifyApplyContUpSpec.v), the landed
   [rebuild_apply_cont_dropping] (SimplifyApplyContDropSpec.v) or the
   landed [rebuild_ac_dropped_inlined] takes of the run beyond the
   readings, the data and the accumulator: no trap action; of the
   [Apply_cont] that the simplified expression holds, no use of it is
   specialised, and its continuation stays or is unreachable with no
   rewrite, or does so with a rewrite that reads as a mask, or has its
   handler inlined at this use ([inlined_here]) (THIS SHUTS OUT A TRAP
   ACTION, A SHORTCUT, A REWRITE THAT DOES NOT READ AS A MASK, AND A
   HANDLER INLINED WITH NO REWRITE: their landed theorems are not taken
   yet). *)
Definition asks_up_apply_cont (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (Iu : ocaml_state -> IUt)
    (s : ocaml_state) (uacc : SimplifyPort.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (se : SimplifyPort.decl.Simplified_expr.t)
    (ac_m : FlambdaModel.apply_cont) : Prop :=
  FlambdaModel.ac_trap_action ac_m = None
  /\ forall (ac : SimplifyPort.decl.Apply_cont_expr.t)
       (args : list SimplifyPort.decl.Simple.t)
       (id : SimplifyPort.decl.Apply_cont_rewrite_id.t),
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
                 (fst (fst (ac_parts (Xs s) ac))) args id ac_m).

(* THE CLAUSES; [A] is what the terms inside ask. PROVISIONAL, each but
   those of the [Let], the two [Let_cont]s, the
   [Apply], the [Apply_cont] and the [Switch]: the clause of the writer
   of its case. *)
Definition asks_up_clause (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (good : good_type)
    (A : asks_up_type) (s : ocaml_state)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (se : SimplifyPort.decl.Simplified_expr.t) (e_m : FlambdaModel.expr)
    : Prop :=
  match e_m with
  (* The clause of the writer of the [Let_cont]s
     (SimplifyLetContUpClausesSpec.v). *)
  | FlambdaModel.Let_cont_non_recursive k h b =>
    SimplifyLetContUpClausesSpec.let_cont_asks_up_clause St Rs Xs Ss
      (the_work St Rs Xs Gs good) Us good the_covered
      (the_answers_of Rs Xs Us Ws Is Iu good) the_answers_ok (the_acc_ok Xs) A
      s uacc tenv se k h b
    (* The clause of the kept form, of the same writer
       (SimplifyLetContKeptUpClausesSpec.v). *)
    /\ SimplifyLetContKeptUpClausesSpec.let_cont_kept_asks_up_clause St Rs Xs
         Ss (the_work St Rs Xs Gs good) Us good the_covered
         (the_answers_of Rs Xs Us Ws Is Iu good) the_answers_ok (the_acc_ok Xs)
         A s uacc tenv se k h b
  (* The clause of the writer of the [Let_cont]s
     (SimplifyLetContRecursiveUpClausesSpec.v). *)
  | FlambdaModel.Let_cont_recursive hs b =>
    SimplifyLetContRecursiveUpClausesSpec.let_cont_rec_asks_up_clause St Rs
      Xs Ss (the_work St Rs Xs Gs good) Us good the_covered
      (the_answers_of Rs Xs Us Ws Is Iu good) the_answers_ok (the_acc_ok Xs) A
      s uacc tenv se hs b
  | FlambdaModel.Switch _ arms_m => asks_up_switch Xs Ss Us Ws s uacc se arms_m
  | FlambdaModel.Apply_cont ac_m =>
    asks_up_apply_cont Rs Xs Us Ws Is Iu s uacc tenv se ac_m
  (* The clause of the writer of the [Apply] (SimplifyApplyClausesSpec.v). *)
  | FlambdaModel.Apply ap_m =>
    SimplifyApplyClausesSpec.asks_up_apply Xs Us Ws s uacc se ap_m
  (* The clause of the writer of the [Let] (SimplifyLetClausesSpec.v). *)
  | FlambdaModel.Let x kind d b =>
    SimplifyLetClausesSpec.let_asks_up_arm (Rs s) (Xs s) (Us s) (Is s) good A
      s uacc tenv se x kind d b
  (* The clause of the writer of the [Let_static]
     (SimplifyLetStaticCaseSpec.v). *)
  | FlambdaModel.Let_static bs b =>
    SimplifyLetStaticCaseSpec.let_static_asks_up_arm (Xs s) (Gs s) (Is s) good
      A s uacc tenv se bs b
  | FlambdaModel.Let_set_of_closures _ _ _ _ => False
  | _ => True
  end.

Definition asks_up_step (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (good : good_type)
    (P : asks_up_args -> Prop) (a : asks_up_args) : Prop :=
  let '(s, uacc, tenv, se, e_m) := a in
  asks_up_clause St Rs Xs Ss Gs Us Ws Is Iu good
    (fun s' uacc' tenv' se' e_m' => P (s', uacc', tenv', se', e_m'))
    s uacc tenv se e_m.

Definition the_asks_up (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (good : good_type)
    (s : ocaml_state)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (se : SimplifyPort.decl.Simplified_expr.t) (e_m : FlambdaModel.expr)
    : Prop :=
  gfp (asks_up_step St Rs Xs Ss Gs Us Ws Is Iu good) (s, uacc, tenv, se, e_m).

(* ======================================================================== *)
(* 6. The rest of the choice                                                *)
(* ======================================================================== *)



(* ======================================================================== *)
(* 7. The induction at the one choice                                       *)
(* ======================================================================== *)

(* The premise of the way down at one constructor, at the choice. *)
Definition correct_down_case (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (good : good_type)
    (is_c : FlambdaModel.expr -> Prop) : Prop :=
  down_case (record_states starts) Rs Xs Ss
    (the_work (record_states starts) Rs Xs Gs good) Us Ws Is good
    the_covered (the_uses_of Rs Xs) the_kept
    (the_reads (record_states starts) Rs Xs Ss Gs)
    (the_asks (record_states starts) Rs Xs Ss Gs good)
    (the_answers_of Rs Xs Us Ws Is Iu good) the_answers_ok
    (the_asks_up (record_states starts) Rs Xs Ss Gs Us Ws Is Iu good)
    (the_acc_ok Xs) is_c.

(* The premise of the way up at one constructor, at the choice. *)
Definition correct_up_case (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (good : good_type)
    (is_c : FlambdaModel.expr -> Prop) : Prop :=
  up_case (record_states starts) Rs Xs Ss
    (the_work (record_states starts) Rs Xs Gs good) Us Ws Is good
    the_covered (the_uses_of Rs Xs) the_kept
    (the_reads (record_states starts) Rs Xs Ss Gs)
    (the_asks (record_states starts) Rs Xs Ss Gs good)
    (the_answers_of Rs Xs Us Ws Is Iu good) the_answers_ok
    (the_asks_up (record_states starts) Rs Xs Ss Gs Us Ws Is Iu good)
    (the_acc_ok Xs) is_c.

(* The two ways at one fuel, at the choice. *)
Definition correct_both_at (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (good : good_type) (f : fuel)
    : Prop :=
  both_at (record_states starts) Rs Xs Ss
    (the_work (record_states starts) Rs Xs Gs good) Us Ws Is good
    the_covered (the_uses_of Rs Xs) the_kept
    (the_reads (record_states starts) Rs Xs Ss Gs)
    (the_asks (record_states starts) Rs Xs Ss Gs good)
    (the_answers_of Rs Xs Us Ws Is Iu good) the_answers_ok
    (the_asks_up (record_states starts) Rs Xs Ss Gs Us Ws Is Iu good)
    (the_acc_ok Xs) f.

(* THE INDUCTION AT THE ONE CHOICE: from the 16 premises at it, the two
   ways at every fuel. *)
Definition simplify_expr_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> IUt) (good : good_type),
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu good is_let ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu good is_let_cont ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu good
      is_let_cont_recursive ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu good is_apply ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu good is_apply_cont ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu good is_switch ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu good is_invalid ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu good is_let_static ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu good is_let ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu good is_let_cont ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu good
      is_let_cont_recursive ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu good is_apply ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu good is_apply_cont ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu good is_switch ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu good is_invalid ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu good is_let_static ->
    forall f : fuel,
      correct_both_at starts Rs Xs Ss Gs Us Ws Is Iu good f.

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
    (Iu : ocaml_state -> IUt) (good : good_type),
    clauses_monotone (asks_up_step St Rs Xs Ss Gs Us Ws Is Iu good).
