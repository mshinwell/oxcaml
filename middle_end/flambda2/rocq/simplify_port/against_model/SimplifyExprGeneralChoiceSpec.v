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

(* THE CHOICE AT EVERY CHOICE OF THE CLAUSES AT A DIRECT CALL. The choice
   of SimplifyExprCorrectSpec.v ([the_reads], [the_work], [the_asks],
   [the_asks_up]) gives every [Apply] the clauses of
   SimplifyApplyClausesSpec.v, which are those of the calls that are not
   direct. This file gives the same four families at a record [D] of
   clauses ([direct_clauses]): at an [Apply] whose call [d_is D] picks,
   the clauses of [D]; the reading and asking arms of a [Let] on the way
   down are also fields of [D]; the other arms keep the landed clauses.
   A case proved here for
   every [D] is, at [D_none] (which picks no call), the landed case at
   the landed choice; at the [D] of a direct call (where [d_is] reads the
   model's call kind as [Direct]), the same case at the choice that reads
   a direct call by its own clauses.

   THE FIELDS OF [D], in the compiler's terms. At a call that [d_is D]
   picks: [d_reads] is what the term that [simplify_expr] is given must
   be read as, there ([reads_clause]'s arm); [d_asks] what the way down
   asks of the downwards accumulator, the typing environment and the
   metadata of the continuations, there ([asks_clause]'s arm); [d_data]
   what the data of the call is that [simplify_apply] hands to the way up
   ([the_work]'s [apply_data]); [d_asks_up] what the way up asks of the
   upwards accumulator and the simplified expression, there
   ([asks_up_clause]'s arm).
   THE FIELDS ARE UNIFORM: each takes what its clause has in scope at its
   arm: the states, the readings of the state that the clause takes,
   [good] where it takes it, the families of the choice that the arm can
   pass (the reading family and the data, [the_reads_gen] and
   [the_work_gen] at [D], to an asking clause; the data to an asking-up
   clause), and the predicate of the recursion (the reading, the asking
   or the asking up of the terms inside). A field that does not use an
   argument ignores it. So a clause at a picked call can read, ask and
   ask up of a term that is not a part of the call (the body that
   Simplify inlines there), and a later case needs no change of the
   record. [d_data] takes the switch readings and the work, as the
   asking-up clause does (below, THE DATA AT A PICKED CALL). [d_is] is a
   test of the model's call alone: the
   four families split on it alike, and a choice by the state is made
   within the fields (below).
   EACH FIELD'S MONOTONICITY IN ITS PREDICATE OF THE RECURSION IS A FIELD
   ([d_reads_mono], [d_asks_mono], [d_asks_up_mono], [d_data_mono], and
   of the [Let] below), and it is the one law of [D] that a proof uses:
   by it the four steps are monotone at every [D]
   ([reads_step_gen_monotone_statement] and the three after it). Being a
   field, it is proved where [D] is made and is no premise of a statement
   at every [D]. No law is asked of the families passed: they are fixed
   in a step, and a clause may read them where a law in them would be
   false (the asking arm of a [Let] at its opening reads the reading
   family in a premise). Otherwise a field may say anything of its
   arguments. [D] is one record for a whole statement; it may be built
   from the readings and the states of the statement ([D] is quantified
   first, and an instance takes it at them).
   THE ARMS OF A [Let] ON THE WAY DOWN ARE FIELDS TOO ([d_let_reads],
   [d_let_asks]), with their monotonicity ([d_let_reads_mono],
   [d_let_asks_mono]): at [D_none] the arms of SimplifyLetClausesSpec.v
   and their lemmas (SimplifyLetArmsMonoProofs.v), so that a reading of
   a [Let] at its opening may stand in their place. A case that opens the
   arms of a [Let] is stated at [with_landed_let D] (the arms of today
   and the other fields of [D]); every other case is at every [D].
   THE CALLS PICKED are any calls of the model ([d_is] is any test of the
   model's call, direct or not), and a picked call has the clauses of [D]
   alone. Where one call of the model may take two clauses (a call read
   as an indirect call of the model, which Simplify keeps indirect where
   the type of its callee is not known and makes direct where it is), an
   instance gives its fields as disjunctions: the landed clause of
   SimplifyApplyClausesSpec.v (whose arguments an instance has) or its
   own. The [Apply] arm here is not "the landed clause or [D]'s": that
   would not be the landed clause by conversion at [D_none], which the
   agreement below asks.

   THE DATA AT A PICKED CALL. The data of a term ([term_data]) is
   defined by recursion on the term: the data of a [Let] is made of the
   data of its body, and so on. At an inlined call that is not enough.
   The simplified expression that the way down hands on is that of the
   inlined body, and the data must speak of that body; but the body is
   not a part of the [Apply]: it comes from the code that the call
   calls. So no recursion on the term reaches it. The data at the calls
   that [d_is D] picks is therefore a fixed point: of all the families
   of data at those calls that are closed under one step (each data of
   the family is a data that [d_data D] gives at the work whose arm at
   the picked calls is the family itself), the largest one
   ([data_step_gen], [the_work_gen]). The step is monotone by
   [d_data_mono] and by the monotonicity of the landed fields of the
   work (SimplifyDataMonoProofs.v). A proof uses it in two ways only: the
   way down shows the data of a picked call by one step of [d_data D] at
   the work at [D] ("fold", [apply_data_fold_statement]); the way up
   reads [d_data D] at the work at [D] from the data of a picked call
   ("unfold", [apply_data_unfold_statement]). No principle of
   coinduction is used. At [D_none] no call is picked, the fixed point
   is never reached, and the work is the landed one by conversion.

   WHAT [D] DOES NOT GIVE. If [d_reads D] is [False] at a picked call,
   the reading step at that [Apply] is [False]. This is not a statement
   excluding every term that contains such a call. The cases are
   conditional on the reading and asking premises and do not supply them
   for a run at a chosen [D]. The theorem in
   SimplifyExprCorrectAtOneReadingSpec.v specializes the landed choice
   to constant readings under its premises; it does not supply an
   instance for arbitrary [D].

   THE LANDED ARMS ARE REPEATED HERE, word for word, with the general
   families in the place of the landed ones: a family is a [gfp] of a
   [match] on the constructor, and the general family is today's BY
   CONVERSION at [D_none] only where its [match] has the same arms. The
   agreement is stated and proved for each of the four families
   ([the_reads_gen_none_statement] and the three after it, by
   reflexivity), so that a change of a landed arm that is not made here
   stops the build. No landed definition is changed.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Upwards_acc.
From SimplifyPortAgainstModel Require Import SimplifyExprCorrectSpec.
From OxCamlFlambda2 Require FlambdaKindModel.
From SimplifyPortAgainstModel Require SimplifyLetArmsMonoProofs
  SimplifyDataMonoSpec.
From SimplifyPortAgainstModel Require SimplifyApplyClausesSpec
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
  (SimplifyPort.decl.Flambda_primitive.t -> FlambdaModel.named -> Prop).
Local Abbreviation PRTt :=
  (SimplifyPort.decl.Flambda.Named.t -> FlambdaModel.named -> Prop).

(* ======================================================================== *)
(* 1. The clauses at the calls that a record picks                          *)
(* ======================================================================== *)

(* [d_is]: the calls that get the clauses of the record; the next four:
   the clauses there, each at the predicate of the recursion (the data at
   the work); the next four: their monotonicity in it; the last four: the
   arms of a [Let] on the way down and their monotonicity (the head). *)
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
Local Abbreviation Ex := SimplifyPort.decl.Flambda.Expr.t.
Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation UAt := SimplifyPort.decl.Upwards_acc.t.
Local Abbreviation TEm := FlambdaTypingEnv.Typing_env.t.
Local Abbreviation MDt :=
  (SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata).
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation APm := FlambdaModel.apply_expr.
Local Abbreviation LETm :=
  (FlambdaModel.variable -> FlambdaKindModel.flambda_kind ->
   FlambdaModel.named -> FlambdaModel.expr -> Prop).

(* [d_is]: the calls that get the clauses of the record. Each clause
   after it takes what its arm has in scope (the states, the readings,
   [good], the families that the arm passes, the predicate of the
   recursion); each law, its monotonicity in that predicate (the
   head). *)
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

(* THE CLAUSES THAT ASK NOTHING OF A DIRECT CALL: no call is picked (the
   four clauses at a call are then never read); the arms of a [Let] are
   those of SimplifyLetClausesSpec.v, with their lemmas. *)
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

(* [D] with the arms of a [Let] of today (those of [D_none]). *)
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
  (* At a [Let]: the arm of [D]; at [D_none], the clause of
     SimplifyLetClausesSpec.v. *)
  | FlambdaModel.Let x kind d b =>
    d_let_reads D St Rs Xs Ss Gs A s expr x kind d b
  (* The clause of SimplifyLetContClausesSpec.v. *)
  | FlambdaModel.Let_cont_non_recursive _ _ _ =>
    SimplifyLetContClausesSpec.let_cont_reads_clause St s expr
  (* The clause of SimplifyLetContRecursiveClausesSpec.v. *)
  | FlambdaModel.Let_cont_recursive _ _ =>
    SimplifyLetContRecursiveClausesSpec.let_cont_rec_reads_clause St s expr
  (* At an [Apply]: at a call that [d_is D] picks, the clause of [D];
     at the others, the clause of SimplifyApplyClausesSpec.v. *)
  | FlambdaModel.Apply ap_m =>
    if d_is D ap_m then d_reads D St Rs Xs Ss Gs A s expr ap_m
    else SimplifyApplyClausesSpec.reads_apply St Rs Xs s expr ap_m
  | FlambdaModel.Let_set_of_closures _ _ _ _ => False
  (* The clause of SimplifyLetStaticCaseSpec.v. *)
  | FlambdaModel.Let_static bs b =>
    SimplifyLetStaticCaseSpec.let_static_reads_arm St Gs A s expr bs b
  end.

Definition reads_step_gen (D : direct_clauses)
    (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt)
    (P : ocaml_state * SimplifyPort.decl.Flambda.Expr.t * FlambdaModel.expr ->
         Prop)
    (a : ocaml_state * SimplifyPort.decl.Flambda.Expr.t * FlambdaModel.expr)
    : Prop :=
  let '(s, expr, e_m) := a in
  reads_clause_gen D St Rs Xs Ss Gs (fun s' expr' e_m' => P (s', expr', e_m')) s
    expr e_m.

Definition the_reads_gen (D : direct_clauses)
    (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (s : ocaml_state)
    (expr : SimplifyPort.decl.Flambda.Expr.t) (e_m : FlambdaModel.expr)
    : Prop :=
  gfp (reads_step_gen D St Rs Xs Ss Gs) (s, expr, e_m).

(* THE DATA AT [D]. At a call that [d_is D] picks, the data is the
   greatest family of data closed under one step ([data_step_gen]): the
   step asks [d_data D] at the work whose arm at the picked calls is the
   family itself ([work_with_gen]); the other arms are the landed ones.
   So the data of an inlined call may ask the data of the inlined body,
   which is not a part of the call, at the same work. [the_work_gen] is
   [work_with_gen] at that family, written out so that its fields reduce
   as the landed ones do. *)
Definition data_args : Type :=
  ocaml_state * FlambdaTypingEnv.Typing_env.t * FlambdaModel.apply_expr
  * SimplifyPort.decl.Simplified_expr.t.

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
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (expr : SimplifyPort.decl.Flambda.Expr.t) (e_m : FlambdaModel.expr)
    : Prop :=
  match e_m with
  | FlambdaModel.Apply_cont ac_m =>
    asks_apply_cont St Rs Xs s dacc tenv metadata_of expr ac_m
  | FlambdaModel.Invalid => True
  | FlambdaModel.Switch s_m arms_m =>
    asks_switch St Rs Xs Ss s dacc tenv metadata_of expr s_m arms_m
  (* At a [Let]: the arm of [D]; at [D_none], the clause of
     SimplifyLetClausesSpec.v. *)
  | FlambdaModel.Let x kind d b =>
    d_let_asks D St Rs Xs Ss Gs good (the_reads_gen D St Rs Xs Ss Gs)
      (the_work_gen D St Rs Xs Ss Gs good) A s dacc tenv metadata_of expr x kind
      d b
  (* The clause of SimplifyLetContClausesSpec.v. *)
  | FlambdaModel.Let_cont_non_recursive k h b =>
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
  | FlambdaModel.Let_cont_recursive hs b =>
    SimplifyLetContRecursiveClausesSpec.let_cont_rec_asks_clause St Rs Xs Ss
      (the_work_gen D St Rs Xs Ss Gs good) good the_covered (the_uses_of Rs Xs)
      the_kept (the_reads_gen D St Rs Xs Ss Gs) A s dacc tenv metadata_of expr
      hs b
  (* At an [Apply]: at a call that [d_is D] picks, the clause of [D];
     at the others, the clause of SimplifyApplyClausesSpec.v. *)
  | FlambdaModel.Apply ap_m =>
    if d_is D ap_m
    then
      d_asks D St Rs Xs Ss Gs good (the_reads_gen D St Rs Xs Ss Gs)
        (the_work_gen D St Rs Xs Ss Gs good) A s dacc tenv metadata_of expr ap_m
    else SimplifyApplyClausesSpec.asks_apply St Xs s dacc tenv metadata_of
           expr ap_m
  | FlambdaModel.Let_set_of_closures _ _ _ _ => False
  (* The clause of SimplifyLetStaticCaseSpec.v. *)
  | FlambdaModel.Let_static bs b =>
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
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (expr : SimplifyPort.decl.Flambda.Expr.t) (e_m : FlambdaModel.expr)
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
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (se : SimplifyPort.decl.Simplified_expr.t) (e_m : FlambdaModel.expr)
    : Prop :=
  match e_m with
  (* The clause of SimplifyLetContUpClausesSpec.v. *)
  | FlambdaModel.Let_cont_non_recursive k h b =>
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
  | FlambdaModel.Let_cont_recursive hs b =>
    SimplifyLetContRecursiveUpClausesSpec.let_cont_rec_asks_up_clause St Rs
      Xs Ss (the_work_gen D St Rs Xs Ss Gs good) Us good the_covered
      (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok (the_acc_ok Xs)
      A
      s uacc tenv se hs b
  | FlambdaModel.Switch _ arms_m => asks_up_switch Xs Ss Us Ws s uacc se arms_m
  | FlambdaModel.Apply_cont ac_m =>
    asks_up_apply_cont Rs Xs Us Ws Is Iu Ps PRp good s uacc tenv se ac_m
  (* At an [Apply]: at a call that [d_is D] picks, the clause of [D];
     at the others, the clause of SimplifyApplyClausesSpec.v. *)
  | FlambdaModel.Apply ap_m =>
    if d_is D ap_m
    then
      d_asks_up D St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
        (the_work_gen D St Rs Xs Ss Gs good) A s uacc tenv se ap_m
    else SimplifyApplyClausesSpec.asks_up_apply Xs Us Ws s uacc se ap_m
  (* The clause of SimplifyLetClausesSpec.v. *)
  | FlambdaModel.Let x kind d b =>
    SimplifyLetClausesSpec.let_asks_up_arm (Rs s) (Xs s) (Us s) (Is s) good A
      s uacc tenv se x kind d b
  (* The clause of SimplifyLetStaticCaseSpec.v. *)
  | FlambdaModel.Let_static bs b =>
    SimplifyLetStaticCaseSpec.let_static_asks_up_arm (Xs s) (Gs s) (Is s) good
      A s uacc tenv se bs b
  | FlambdaModel.Let_set_of_closures _ _ _ _ => False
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
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (se : SimplifyPort.decl.Simplified_expr.t) (e_m : FlambdaModel.expr)
    : Prop :=
  gfp (asks_up_step_gen D St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good)
    (s, uacc, tenv, se, e_m).

(* The premise of the way down at one constructor, at the choice at [D]
   (the landed [correct_down_case] at [D]). *)
Definition correct_down_case_gen (D : direct_clauses)
    (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (Iu : ocaml_state -> IUt)
    (Ps : ocaml_state -> PUt) (PRp : ocaml_state -> PRPt)
    (PRt : ocaml_state -> PRTt) (good : good_type)
    (is_c : FlambdaModel.expr -> Prop) : Prop :=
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
    (is_c : FlambdaModel.expr -> Prop) : Prop :=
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
(* 3. At [D_none], the landed families                                      *)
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

(* The step of the data is monotone at every [D] (by [d_data_mono] and
   the monotonicity of the landed fields, SimplifyDataMonoProofs.v). *)
Definition data_step_gen_monotone_statement : Prop :=
  forall (D : direct_clauses) (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type),
    clauses_monotone (data_step_gen D St Rs Xs Ss Gs good).

(* THE WAY DOWN USES THIS ("fold"): at a picked call, [d_data D] at the
   work at [D] is the data of the call at the work at [D]. *)
Definition apply_data_fold_statement : Prop :=
  forall (D : direct_clauses) (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type) (s : ocaml_state)
    (tenv : FlambdaTypingEnv.Typing_env.t) (ap_m : FlambdaModel.apply_expr)
    (se : SimplifyPort.decl.Simplified_expr.t),
    d_is D ap_m = true ->
    d_data D St Rs Xs Ss Gs good (the_work_gen D St Rs Xs Ss Gs good) s tenv
      ap_m se ->
    apply_data (the_work_gen D St Rs Xs Ss Gs good s) tenv ap_m se.

(* THE WAY UP USES THIS ("unfold"): the other way. *)
Definition apply_data_unfold_statement : Prop :=
  forall (D : direct_clauses) (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type) (s : ocaml_state)
    (tenv : FlambdaTypingEnv.Typing_env.t) (ap_m : FlambdaModel.apply_expr)
    (se : SimplifyPort.decl.Simplified_expr.t),
    d_is D ap_m = true ->
    apply_data (the_work_gen D St Rs Xs Ss Gs good s) tenv ap_m se ->
    d_data D St Rs Xs Ss Gs good (the_work_gen D St Rs Xs Ss Gs good) s tenv
      ap_m se.

(* The four other fields of the work at [D] are monotone (those of the
   landed work). *)
Definition the_work_gen_fields_mono_statement : Prop :=
  forall (D : direct_clauses) (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> GRt) (good : good_type) (s : ocaml_state),
    SimplifyDataMonoSpec.work_mono (the_work_gen D St Rs Xs Ss Gs good s).
