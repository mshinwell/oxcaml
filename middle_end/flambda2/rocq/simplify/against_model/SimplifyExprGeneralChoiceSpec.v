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

(* This file states the choice of the induction over a term at a record [D]
   of clauses at a direct call ([direct_clauses]). The choice of
   SimplifyExprCorrectSpec.v ([the_reads], [the_asks], [the_asks_up], and
   [the_work], which gives the data of terms) gives every [Apply] the clauses
   of SimplifyApplyClausesSpec.v, which are those of calls that are not
   direct. The four families here differ in two places: at an [Apply] whose
   call [d_is D] picks, they take the clauses of [D], and at a [Let] on the
   way down, the arms of the reading and of the premises are fields of [D].
   The other arms use the same clauses with the families at [D]. [d_is] may
   pick any call of the model, direct or not. At a chosen [D], no statement
   of this folder gives [the_reads_gen], [the_asks_gen] or [the_asks_up_gen]
   of a run of the compiler.

   At [D_none], which picks no call, the four families are equal by
   conversion to those of SimplifyExprCorrectSpec.v, so a case proved for
   every [D] gives the corresponding case at [D_none]. The data at a picked
   call is a greatest fixed point ([the_work_gen]), because the body that
   Simplify inlines at the call is not a part of the [Apply], and no
   recursion on the term reaches it.

   The statements, proved in SimplifyExprGeneralChoiceProofs.v, are the
   agreement at [D_none] ([the_reads_gen_none_statement] and the three after
   it), the monotonicity of the steps at every [D], fold and unfold of the
   data at a picked call, and the monotonicity of the other fields of the
   work at [D]. README.md explains the terms choice, induction over a term,
   way down and way up. This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Upwards_acc.
From SimplifyAgainstModel Require Import SimplifyExprCorrectSpec.
From OxCamlFlambda2 Require FlambdaKind.
From SimplifyAgainstModel Require SimplifyLetArmsMonoProofs
  SimplifyDataMonoSpec.
From SimplifyAgainstModel Require SimplifyApplyClausesSpec
  SimplifyLetClausesSpec SimplifyLetContClausesSpec
  SimplifyLetContKeptClausesSpec SimplifyLetContKeptExtraClausesSpec
  SimplifyLetContRecursiveClausesSpec SimplifyLetContUpClausesSpec
  SimplifyLetContKeptUpClausesSpec SimplifyLetContKeptExtraUpClausesSpec
  SimplifyLetContRecursiveUpClausesSpec
  SimplifyLetContKeptOrExtraUpClausesSpec SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec SimplifyExprExtraUseReadingsSpec.

Local Abbreviation GRt := SimplifyLetStaticCaseSpec.static_readings.
Local Abbreviation IUt := SimplifyExprInlineUseReadingsSpec.inline_use_readings.
Local Abbreviation PUt := SimplifyExprExtraUseReadingsSpec.extra_use_readings.
Local Abbreviation PRPt :=
  (Simplify.decl.Flambda_primitive.t -> FlambdaTermLanguage.named -> Prop).
Local Abbreviation PRTt :=
  (Simplify.decl.Flambda.Named.t -> FlambdaTermLanguage.named -> Prop).

(* ======================================================================== *)
(* 1. The clauses at the calls that a record picks                          *)
(* ======================================================================== *)

(* The arguments that the clauses have in scope at their arms. *)
Local Abbreviation RsT := (ocaml_state -> readings).
Local Abbreviation XsT := (ocaml_state -> expr_readings).
Local Abbreviation SsT := (ocaml_state -> switch_readings).
Local Abbreviation GsT := (ocaml_state -> GRt).
Local Abbreviation UsT := (ocaml_state -> up_readings).
Local Abbreviation WsT := (ocaml_state -> rewrite_readings).
Local Abbreviation IsT := (ocaml_state -> inline_readings).
Local Abbreviation IuT := (ocaml_state -> IUt).
Local Abbreviation PsT := (ocaml_state -> PUt).
Local Abbreviation PRpT := (ocaml_state -> PRPt).
Local Abbreviation PRtT := (ocaml_state -> PRTt).
Local Abbreviation WkT := (ocaml_state -> in_work).
Local Abbreviation Ex := Simplify.decl.Flambda.Expr.t.
Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation UAt := Simplify.decl.Upwards_acc.t.
Local Abbreviation TEm := FlambdaTypingEnv.Typing_env.t.
Local Abbreviation MDt :=
  (Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata).
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation APm := FlambdaApplyExpr.apply_expr.
Local Abbreviation LETm :=
  (FlambdaIdentifiers.variable -> FlambdaKind.flambda_kind ->
   FlambdaTermLanguage.named -> FlambdaTermLanguage.expr -> Prop).

(* [d_is] picks the calls that take the clauses of [D]. The fields ending in
   mono state that the clauses are monotone; [d_data_mono] varies only
   [apply_data], in a work that satisfies [work_mono]. *)
Record direct_clauses : Type := {
  d_is : APm -> bool;
  d_reads :
    states -> RsT -> XsT -> SsT -> GsT -> reads_type ->
    ocaml_state -> Ex -> APm -> Prop;
  d_asks :
    states -> RsT -> XsT -> SsT -> GsT -> good_type -> reads_type -> WkT ->
    asks_type -> ocaml_state -> DAt -> TEm -> MDt -> Ex -> APm -> Prop;
  d_data :
    states -> RsT -> XsT -> SsT -> GsT -> good_type -> WkT ->
    ocaml_state -> TEm -> APm -> SEt -> Prop;
  d_asks_up :
    states -> RsT -> XsT -> SsT -> GsT -> UsT -> WsT -> IsT -> IuT -> PsT ->
    PRpT -> PRtT -> good_type -> WkT ->
    asks_up_type -> ocaml_state -> UAt -> TEm -> SEt -> APm -> Prop;
  d_reads_mono :
    forall St Rs Xs Ss Gs (A A' : reads_type),
      (forall s e e_m, A s e e_m -> A' s e e_m) ->
      forall s e ap_m,
        d_reads St Rs Xs Ss Gs A s e ap_m ->
        d_reads St Rs Xs Ss Gs A' s e ap_m;
  d_asks_mono :
    forall St Rs Xs Ss Gs good Bd Wk (A A' : asks_type),
      (forall s d t m e e_m, A s d t m e e_m -> A' s d t m e e_m) ->
      forall s d t m e ap_m,
        d_asks St Rs Xs Ss Gs good Bd Wk A s d t m e ap_m ->
        d_asks St Rs Xs Ss Gs good Bd Wk A' s d t m e ap_m;
  d_asks_up_mono :
    forall St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good Wk
      (A A' : asks_up_type),
      (forall s u t se e_m, A s u t se e_m -> A' s u t se e_m) ->
      forall s u t se ap_m,
        d_asks_up St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good Wk A s u t se
          ap_m ->
        d_asks_up St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good Wk A' s u t se
          ap_m;
  d_data_mono :
    forall St Rs Xs Ss Gs good (W0 : WkT)
      (A A' : ocaml_state -> TEm -> APm -> SEt -> Prop),
      (forall s, SimplifyDataMonoSpec.work_mono (W0 s)) ->
      (forall s t ap se, A s t ap se -> A' s t ap se) ->
      forall s t ap_m se,
        d_data St Rs Xs Ss Gs good
          (fun s' => SimplifyDataMonoSpec.with_apply (W0 s') (A s')) s t ap_m
          se ->
        d_data St Rs Xs Ss Gs good
          (fun s' => SimplifyDataMonoSpec.with_apply (W0 s') (A' s')) s t ap_m
          se;
  d_let_reads :
    states -> RsT -> XsT -> SsT -> GsT -> reads_type ->
    ocaml_state -> Ex -> LETm;
  d_let_asks :
    states -> RsT -> XsT -> SsT -> GsT -> good_type -> reads_type -> WkT ->
    asks_type -> ocaml_state -> DAt -> TEm -> MDt -> Ex -> LETm;
  d_let_reads_mono :
    forall St Rs Xs Ss Gs (A A' : reads_type),
      (forall s e m, A s e m -> A' s e m) ->
      forall s expr x kind d b,
        d_let_reads St Rs Xs Ss Gs A s expr x kind d b ->
        d_let_reads St Rs Xs Ss Gs A' s expr x kind d b;
  d_let_asks_mono :
    forall St Rs Xs Ss Gs good Bd Wk (A A' : asks_type),
      (forall s dacc tenv md e m,
         A s dacc tenv md e m -> A' s dacc tenv md e m) ->
      forall s dacc tenv md expr x kind d b,
        d_let_asks St Rs Xs Ss Gs good Bd Wk A s dacc tenv md expr x kind d b
        ->
        d_let_asks St Rs Xs Ss Gs good Bd Wk A' s dacc tenv md expr x kind d b
}.

(* The record that picks no call, so that its four clauses at a call are
   never used. Its arms of a [Let] are those of SimplifyLetClausesSpec.v,
   with their lemmas of monotonicity. *)
Definition D_none : direct_clauses :=
  {| d_is := fun _ => false;
     d_reads := fun _ _ _ _ _ _ _ _ _ => False;
     d_asks := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False;
     d_data := fun _ _ _ _ _ _ _ _ _ _ _ => False;
     d_asks_up := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False;
     d_reads_mono := fun _ _ _ _ _ _ _ _ _ _ _ H => H;
     d_asks_mono := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H => H;
     d_asks_up_mono :=
       fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H => H;
     d_data_mono := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H => H;
     d_let_reads := fun St Rs _ _ _ =>
       SimplifyLetClausesSpec.let_reads_arm St Rs;
     d_let_asks := fun St Rs Xs _ _ good _ _ =>
       SimplifyLetClausesSpec.let_asks_arm St Rs Xs good;
     d_let_reads_mono := fun St Rs _ _ _ =>
       SimplifyLetArmsMonoProofs.let_reads_arm_mono St Rs;
     d_let_asks_mono := fun St Rs Xs _ _ good _ _ =>
       SimplifyLetArmsMonoProofs.let_asks_arm_mono St Rs Xs good |}.

(* [D] with the arms of a [Let] of [D_none]. A case that opens the arms of a
   [Let] is stated at this record. *)
Definition with_landed_let (D : direct_clauses) : direct_clauses :=
  {| d_is := d_is D; d_reads := d_reads D; d_asks := d_asks D;
     d_data := d_data D; d_asks_up := d_asks_up D;
     d_reads_mono := d_reads_mono D; d_asks_mono := d_asks_mono D;
     d_asks_up_mono := d_asks_up_mono D; d_data_mono := d_data_mono D;
     d_let_reads := d_let_reads D_none; d_let_asks := d_let_asks D_none;
     d_let_reads_mono := d_let_reads_mono D_none;
     d_let_asks_mono := d_let_asks_mono D_none |}.

(* ======================================================================== *)
(* 2. The four families at [D]                                              *)
(* ======================================================================== *)

Definition reads_clause_gen (D : direct_clauses)
    (St : states) (Rs : ocaml_state -> readings)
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
  (* At a [Let]: the arm of [D]; at [D_none], the clause of
     SimplifyLetClausesSpec.v. *)
  | FlambdaTermLanguage.Let x kind d b =>
    d_let_reads D St Rs Xs Ss Gs A s expr x kind d b
  (* The clause of SimplifyLetContClausesSpec.v. *)
  | FlambdaTermLanguage.Let_cont_non_recursive _ _ _ =>
    SimplifyLetContClausesSpec.let_cont_reads_clause St s expr
  (* The clause of SimplifyLetContRecursiveClausesSpec.v. *)
  | FlambdaTermLanguage.Let_cont_recursive _ _ =>
    SimplifyLetContRecursiveClausesSpec.let_cont_rec_reads_clause St s expr
  (* At an [Apply]: at a call that [d_is D] picks, the clause of [D];
     at the others, the clause of SimplifyApplyClausesSpec.v. *)
  | FlambdaTermLanguage.Apply ap_m =>
    if d_is D ap_m then d_reads D St Rs Xs Ss Gs A s expr ap_m
    else SimplifyApplyClausesSpec.reads_apply St Rs Xs s expr ap_m
  | FlambdaTermLanguage.Let_set_of_closures _ _ _ _ => False
  (* The clause of SimplifyLetStaticCaseSpec.v. *)
  | FlambdaTermLanguage.Let_static bs b =>
    SimplifyLetStaticCaseSpec.let_static_reads_arm St Gs A s expr bs b
  end.

Definition reads_step_gen (D : direct_clauses)
    (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt)
    (P : ocaml_state * Simplify.decl.Flambda.Expr.t * FlambdaTermLanguage.expr ->
         Prop)
    (a : ocaml_state * Simplify.decl.Flambda.Expr.t * FlambdaTermLanguage.expr)
    : Prop :=
  let '(s, expr, e_m) := a in
  reads_clause_gen D St Rs Xs Ss Gs (fun s' expr' e_m' => P (s', expr', e_m')) s
    expr e_m.

Definition the_reads_gen (D : direct_clauses)
    (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (s : ocaml_state)
    (expr : Simplify.decl.Flambda.Expr.t) (e_m : FlambdaTermLanguage.expr)
    : Prop :=
  gfp (reads_step_gen D St Rs Xs Ss Gs) (s, expr, e_m).

(* At picked calls, [work_with_gen] gives [apply_data] from a given family;
   [the_work_gen] gives the greatest family whose members all satisfy
   [data_step_gen] at that family itself. *)
Definition data_args : Type :=
  ocaml_state * FlambdaTypingEnv.Typing_env.t * FlambdaApplyExpr.apply_expr
  * Simplify.decl.Simplified_expr.t.

Definition work_with_gen (D : direct_clauses)
    (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Gs : ocaml_state -> GRt) (good : good_type)
    (P : data_args -> Prop) (s : ocaml_state) : in_work :=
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
     apply_data :=
       fun tenv ap_m se =>
         if d_is D ap_m then P (s, tenv, ap_m, se)
         else SimplifyApplyClausesSpec.apply_kept_data St Rs Xs good s tenv
                ap_m se;
     let_static_data :=
       SimplifyLetStaticCaseSpec.let_static_data_at St s (Xs s) (Gs s) good
  |}.

Definition data_step_gen (D : direct_clauses)
    (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type)
    (P : data_args -> Prop) (a : data_args) : Prop :=
  let '(s, tenv, ap_m, se) := a in
  d_data D St Rs Xs Ss Gs good (work_with_gen D St Rs Xs Gs good P) s tenv
    ap_m se.

Definition the_work_gen (D : direct_clauses)
    (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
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
     apply_data :=
       fun tenv ap_m se =>
         if d_is D ap_m
         then gfp (data_step_gen D St Rs Xs Ss Gs good) (s, tenv, ap_m, se)
         else SimplifyApplyClausesSpec.apply_kept_data St Rs Xs good s tenv
                ap_m se;
     let_static_data :=
       SimplifyLetStaticCaseSpec.let_static_data_at St s (Xs s) (Gs s) good
  |}.

Definition asks_clause_gen (D : direct_clauses)
    (St : states) (Rs : ocaml_state -> readings)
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
  (* At a [Let]: the arm of [D]; at [D_none], the clause of
     SimplifyLetClausesSpec.v. *)
  | FlambdaTermLanguage.Let x kind d b =>
    d_let_asks D St Rs Xs Ss Gs good (the_reads_gen D St Rs Xs Ss Gs)
      (the_work_gen D St Rs Xs Ss Gs good) A s dacc tenv metadata_of expr x kind
      d b
  (* The clause of SimplifyLetContClausesSpec.v. *)
  | FlambdaTermLanguage.Let_cont_non_recursive k h b =>
    SimplifyLetContClausesSpec.let_cont_asks_clause St Rs Xs Ss
      (the_work_gen D St Rs Xs Ss Gs good) good the_covered (the_uses_of Rs Xs)
      the_kept (the_reads_gen D St Rs Xs Ss Gs) A s dacc tenv metadata_of expr
      k h b
    (* The clause of the kept form, of
       SimplifyLetContKeptClausesSpec.v. *)
    \/ SimplifyLetContKeptClausesSpec.let_cont_kept_asks_clause St Rs Xs Ss
         (the_work_gen D St Rs Xs Ss Gs good) good the_covered
         (the_uses_of Rs Xs) the_kept (the_reads_gen D St Rs Xs Ss Gs) A s dacc
         tenv metadata_of expr k h b
    (* The clause of the kept form with extra parameters, of
       SimplifyLetContKeptExtraClausesSpec.v. *)
    \/ SimplifyLetContKeptExtraClausesSpec.let_cont_kept_extra_asks_clause St
         Rs Xs Ss (the_work_gen D St Rs Xs Ss Gs good) good the_covered
         (the_uses_of Rs Xs) the_kept (the_reads_gen D St Rs Xs Ss Gs) A s dacc
         tenv metadata_of expr k h b
  (* The clause of SimplifyLetContRecursiveClausesSpec.v. *)
  | FlambdaTermLanguage.Let_cont_recursive hs b =>
    SimplifyLetContRecursiveClausesSpec.let_cont_rec_asks_clause St Rs Xs Ss
      (the_work_gen D St Rs Xs Ss Gs good) good the_covered (the_uses_of Rs Xs)
      the_kept (the_reads_gen D St Rs Xs Ss Gs) A s dacc tenv metadata_of expr
      hs b
  (* At an [Apply]: at a call that [d_is D] picks, the clause of [D];
     at the others, the clause of SimplifyApplyClausesSpec.v. *)
  | FlambdaTermLanguage.Apply ap_m =>
    if d_is D ap_m
    then
      d_asks D St Rs Xs Ss Gs good (the_reads_gen D St Rs Xs Ss Gs)
        (the_work_gen D St Rs Xs Ss Gs good) A s dacc tenv metadata_of expr ap_m
    else SimplifyApplyClausesSpec.asks_apply St Xs s dacc tenv metadata_of
           expr ap_m
  | FlambdaTermLanguage.Let_set_of_closures _ _ _ _ => False
  (* The clause of SimplifyLetStaticCaseSpec.v. *)
  | FlambdaTermLanguage.Let_static bs b =>
    SimplifyLetStaticCaseSpec.let_static_asks_arm St Rs Xs Gs good A s dacc
      tenv metadata_of expr bs b
  end.

Definition asks_step_gen (D : direct_clauses)
    (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type)
    (P : asks_args -> Prop)
    (a : asks_args) : Prop :=
  let '(s, dacc, tenv, metadata_of, expr, e_m) := a in
  asks_clause_gen D St Rs Xs Ss Gs good
    (fun s' dacc' tenv' metadata_of' expr' e_m' =>
       P (s', dacc', tenv', metadata_of', expr', e_m'))
    s dacc tenv metadata_of expr e_m.

Definition the_asks_gen (D : direct_clauses)
    (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type)
    (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
    (expr : Simplify.decl.Flambda.Expr.t) (e_m : FlambdaTermLanguage.expr)
    : Prop :=
  gfp (asks_step_gen D St Rs Xs Ss Gs good)
    (s, dacc, tenv, metadata_of, expr, e_m).

Definition asks_up_clause_gen (D : direct_clauses)
    (St : states) (Rs : ocaml_state -> readings)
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
  (* The clause of SimplifyLetContUpClausesSpec.v. *)
  | FlambdaTermLanguage.Let_cont_non_recursive k h b =>
    SimplifyLetContUpClausesSpec.let_cont_asks_up_clause St Rs Xs Ss
      (the_work_gen D St Rs Xs Ss Gs good) Us good the_covered
      (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok (the_acc_ok Xs)
      A s uacc tenv se k h b
    (* The clause of the kept form, with or without extra parameters, of
       SimplifyLetContKeptOrExtraUpClausesSpec.v. *)
    /\ SimplifyLetContKeptOrExtraUpClausesSpec
         .let_cont_kept_or_extra_asks_up_clause St Rs Xs
         Ss (the_work_gen D St Rs Xs Ss Gs good) Us good the_covered
         (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
         (the_acc_ok Xs)
         A s uacc tenv se k h b
  (* The clause of SimplifyLetContRecursiveUpClausesSpec.v. *)
  | FlambdaTermLanguage.Let_cont_recursive hs b =>
    SimplifyLetContRecursiveUpClausesSpec.let_cont_rec_asks_up_clause St Rs
      Xs Ss (the_work_gen D St Rs Xs Ss Gs good) Us good the_covered
      (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok (the_acc_ok Xs)
      A
      s uacc tenv se hs b
  | FlambdaTermLanguage.Switch _ arms_m => asks_up_switch Xs Ss Us Ws s uacc se arms_m
  | FlambdaTermLanguage.Apply_cont ac_m =>
    asks_up_apply_cont Rs Xs Us Ws Is Iu Ps PRp good s uacc tenv se ac_m
  (* At an [Apply]: at a call that [d_is D] picks, the clause of [D];
     at the others, the clause of SimplifyApplyClausesSpec.v. *)
  | FlambdaTermLanguage.Apply ap_m =>
    if d_is D ap_m
    then
      d_asks_up D St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
        (the_work_gen D St Rs Xs Ss Gs good) A s uacc tenv se ap_m
    else SimplifyApplyClausesSpec.asks_up_apply Xs Us Ws s uacc se ap_m
  (* The clause of SimplifyLetClausesSpec.v. *)
  | FlambdaTermLanguage.Let x kind d b =>
    SimplifyLetClausesSpec.let_asks_up_arm (Rs s) (Xs s) (Us s) (Is s) good A
      s uacc tenv se x kind d b
  (* The clause of SimplifyLetStaticCaseSpec.v. *)
  | FlambdaTermLanguage.Let_static bs b =>
    SimplifyLetStaticCaseSpec.let_static_asks_up_arm (Xs s) (Gs s) (Is s) good
      A s uacc tenv se bs b
  | FlambdaTermLanguage.Let_set_of_closures _ _ _ _ => False
  | _ => True
  end.

Definition asks_up_step_gen (D : direct_clauses)
    (St : states) (Rs : ocaml_state -> readings)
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
  asks_up_clause_gen D St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
    (fun s' uacc' tenv' se' e_m' => P (s', uacc', tenv', se', e_m'))
    s uacc tenv se e_m.

Definition the_asks_up_gen (D : direct_clauses)
    (St : states) (Rs : ocaml_state -> readings)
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
  gfp (asks_up_step_gen D St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good)
    (s, uacc, tenv, se, e_m).

(* The premise of the way down at one constructor, at the choice at [D]:
   [correct_down_case] with the families at [D]. *)
Definition correct_down_case_gen (D : direct_clauses)
    (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (Iu : ocaml_state -> IUt)
    (Ps : ocaml_state -> PUt) (PRp : ocaml_state -> PRPt)
    (PRt : ocaml_state -> PRTt) (good : good_type)
    (is_c : FlambdaTermLanguage.expr -> Prop) : Prop :=
  down_case (record_states starts) Rs Xs Ss
    (the_work_gen D (record_states starts) Rs Xs Ss Gs good) Us Ws Is good
    the_covered (the_uses_of Rs Xs) the_kept
    (the_reads_gen D (record_states starts) Rs Xs Ss Gs)
    (the_asks_gen D (record_states starts) Rs Xs Ss Gs good)
    (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
    (the_asks_up_gen D (record_states starts) Rs Xs Ss Gs Us Ws Is Iu Ps PRp
       PRt good)
    (the_acc_ok Xs) is_c.

(* The premise of the way up at one constructor, at the choice at [D]. *)
Definition correct_up_case_gen (D : direct_clauses)
    (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (Iu : ocaml_state -> IUt)
    (Ps : ocaml_state -> PUt) (PRp : ocaml_state -> PRPt)
    (PRt : ocaml_state -> PRTt) (good : good_type)
    (is_c : FlambdaTermLanguage.expr -> Prop) : Prop :=
  up_case (record_states starts) Rs Xs Ss
    (the_work_gen D (record_states starts) Rs Xs Ss Gs good) Us Ws Is good
    the_covered (the_uses_of Rs Xs) the_kept
    (the_reads_gen D (record_states starts) Rs Xs Ss Gs)
    (the_asks_gen D (record_states starts) Rs Xs Ss Gs good)
    (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
    (the_asks_up_gen D (record_states starts) Rs Xs Ss Gs Us Ws Is Iu Ps PRp
       PRt good)
    (the_acc_ok Xs) is_c.

(* ======================================================================== *)
(* 3. At [D_none], the families in the tree                                 *)
(* ======================================================================== *)

Definition the_reads_gen_none_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt),
    the_reads_gen D_none St Rs Xs Ss Gs = the_reads St Rs Xs Ss Gs.

Definition the_work_gen_none_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type),
    the_work_gen D_none St Rs Xs Ss Gs good = the_work St Rs Xs Gs good.

Definition the_asks_gen_none_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type),
    the_asks_gen D_none St Rs Xs Ss Gs good = the_asks St Rs Xs Ss Gs good.

Definition the_asks_up_gen_none_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (Iu : ocaml_state -> IUt)
    (Ps : ocaml_state -> PUt) (PRp : ocaml_state -> PRPt)
    (PRt : ocaml_state -> PRTt) (good : good_type),
    the_asks_up_gen D_none St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
    = the_asks_up St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good.

(* ======================================================================== *)
(* 4. The three steps are monotone at every [D]                             *)
(* ======================================================================== *)

Definition reads_step_gen_monotone_statement : Prop :=
  forall (D : direct_clauses) (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt),
    clauses_monotone (reads_step_gen D St Rs Xs Ss Gs).

Definition asks_step_gen_monotone_statement : Prop :=
  forall (D : direct_clauses) (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type),
    clauses_monotone (asks_step_gen D St Rs Xs Ss Gs good).

Definition asks_up_step_gen_monotone_statement : Prop :=
  forall (D : direct_clauses) (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (Iu : ocaml_state -> IUt)
    (Ps : ocaml_state -> PUt) (PRp : ocaml_state -> PRPt)
    (PRt : ocaml_state -> PRTt) (good : good_type),
    clauses_monotone
      (asks_up_step_gen D St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good).

(* ======================================================================== *)
(* 5. The data at a picked call: the fixed point                            *)
(* ======================================================================== *)

(* The step of the data is monotone at every [D], by [d_data_mono] and the
   monotonicity of the fields of [the_work] (SimplifyDataMonoProofs.v). *)
Definition data_step_gen_monotone_statement : Prop :=
  forall (D : direct_clauses) (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type),
    clauses_monotone (data_step_gen D St Rs Xs Ss Gs good).

(* At a picked call, [d_data D] at the work at [D] gives the data of the
   call at that work. The way down uses this (fold). *)
Definition apply_data_fold_statement : Prop :=
  forall (D : direct_clauses) (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type) (s : ocaml_state)
    (tenv : FlambdaTypingEnv.Typing_env.t) (ap_m : FlambdaApplyExpr.apply_expr)
    (se : Simplify.decl.Simplified_expr.t),
    d_is D ap_m = true ->
    d_data D St Rs Xs Ss Gs good (the_work_gen D St Rs Xs Ss Gs good) s tenv
      ap_m se ->
    apply_data (the_work_gen D St Rs Xs Ss Gs good s) tenv ap_m se.

(* The converse of [apply_data_fold_statement]. The way up uses it
   (unfold). *)
Definition apply_data_unfold_statement : Prop :=
  forall (D : direct_clauses) (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type) (s : ocaml_state)
    (tenv : FlambdaTypingEnv.Typing_env.t) (ap_m : FlambdaApplyExpr.apply_expr)
    (se : Simplify.decl.Simplified_expr.t),
    d_is D ap_m = true ->
    apply_data (the_work_gen D St Rs Xs Ss Gs good s) tenv ap_m se ->
    d_data D St Rs Xs Ss Gs good (the_work_gen D St Rs Xs Ss Gs good) s tenv
      ap_m se.

(* The four other fields of the work at [D], those of [the_work], are
   monotone. *)
Definition the_work_gen_fields_mono_statement : Prop :=
  forall (D : direct_clauses) (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type) (s : ocaml_state),
    SimplifyDataMonoSpec.work_mono (the_work_gen D St Rs Xs Ss Gs good s).
