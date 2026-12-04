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

(* The proofs of the statements of SimplifyExprGeneralChoiceSpec.v. The
   three steps: the proofs of SimplifyExprCorrectProofs.v, the names
   changed. At a picked [Apply], the three clauses take the predicate of
   their recursion, and [D] includes their monotonicity laws; at an
   unpicked [Apply], the clauses in the tree remain.
   The data at a picked call: the step is monotone by [d_data_mono] at
   the work in the tree, whose fields are monotone
   (SimplifyDataMonoProofs.the_work_fields_mono); "fold" and "unfold" are
   [gfp_fold] and [gfp_unfold] of SimplifyExprCorrectProofs.v.

   This file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyExprInductionProofs SimplifyExprCorrectSpec
  SimplifyExprGeneralChoiceSpec.
From SimplifyAgainstModel Require SimplifyLetClausesSpec
  SimplifyLetStaticCaseSpec SimplifyExprCorrectProofs
  SimplifyLetContClausesProofs SimplifyLetContUpClausesProofs
  SimplifyLetContKeptUpClausesProofs SimplifyLetContKeptClausesProofs
  SimplifyLetContRecursiveClausesProofs
  SimplifyLetContRecursiveUpClausesProofs
  SimplifyLetContKeptExtraClausesProofs
  SimplifyLetContKeptOrExtraUpClausesProofs SimplifyApplyClausesSpec
  SimplifyDataMonoProofs.

(* ======================================================================== *)
(* 1. At [D_none], the families in the tree, by conversion                       *)
(* ======================================================================== *)

Theorem the_reads_gen_none : the_reads_gen_none_statement.
Proof. intros St Rs Xs Ss Gs. reflexivity. Qed.

Theorem the_work_gen_none : the_work_gen_none_statement.
Proof. intros St Rs Xs Ss Gs good. reflexivity. Qed.

Theorem the_asks_gen_none : the_asks_gen_none_statement.
Proof. intros St Rs Xs Ss Gs good. reflexivity. Qed.

Theorem the_asks_up_gen_none : the_asks_up_gen_none_statement.
Proof. intros St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good. reflexivity. Qed.

(* ======================================================================== *)
(* 2. The three steps are monotone at every [D]                             *)
(* ======================================================================== *)

Theorem reads_step_gen_monotone : reads_step_gen_monotone_statement.
Proof.
  unfold reads_step_gen_monotone_statement, clauses_monotone.
  intros D St Rs Xs Ss Gs P P' HP [[s expr] e_m] Hc.
  destruct e_m; try exact Hc;
    (* At an [Apply] that [D] picks: the monotonicity of its clause. *)
    try (cbv beta iota delta [reads_step_gen reads_clause_gen] in Hc |- *;
         match goal with
         | |- context [d_is D ?ap] =>
           destruct (d_is D ap); [ | exact Hc ]
         end;
         exact (d_reads_mono D _ _ _ _ _ _ _
                  (fun s' e' m' H => HP (s', e', m') H)
                  _ _ _ Hc)).
  - exact (d_let_reads_mono D St Rs Xs Ss Gs _ _
             (fun s' e' m' H => HP (s', e', m') H) s expr _ _ _ _ Hc).
  - exact (SimplifyExprCorrectProofs.let_static_reads_arm_mono St Gs _ _
             (fun s' e' m' H => HP (s', e', m') H) s expr _ _ Hc).
Qed.

Theorem asks_step_gen_monotone : asks_step_gen_monotone_statement.
Proof.
  unfold asks_step_gen_monotone_statement, clauses_monotone.
  intros D St Rs Xs Ss Gs good P P' HP
    [[[[[s dacc] tenv] metadata_of] expr] e_m] Hc.
  destruct e_m; try exact Hc;
    (* At an [Apply] that [D] picks: the monotonicity of its clause. *)
    try (cbv beta iota delta [asks_step_gen asks_clause_gen] in Hc |- *;
         match goal with
         | |- context [d_is D ?ap] =>
           destruct (d_is D ap); [ | exact Hc ]
         end;
         exact (d_asks_mono D _ _ _ _ _ _ _ _ _ _
                  (fun s' d' t' md' e' m' H =>
                    HP (s', d', t', md', e', m') H) _ _ _ _ _ _ Hc)).
  - exact (d_let_asks_mono D St Rs Xs Ss Gs good _ _ _ _
             (fun s' d' t' md' e' m' H => HP (s', d', t', md', e', m') H)
             s dacc tenv metadata_of expr _ _ _ _ Hc).
  - exact (SimplifyExprCorrectProofs.let_static_asks_arm_mono St Rs Xs Gs
             good _ _
             (fun s' d' t' md' e' m' H => HP (s', d', t', md', e', m') H)
             s dacc tenv metadata_of expr _ _ Hc).
  - (* The [Let_cont] that is not recursive: one of its two clauses. *)
    destruct Hc as [Hc | [Hk | Hx]]; [left | right; left | right; right].
    + exact (SimplifyLetContClausesProofs.let_cont_asks_monotone St Rs Xs Ss
               _ good _ _ _ _ _ _
               (fun s' d' t' md' e' m' H => HP (s', d', t', md', e', m') H)
               s dacc tenv metadata_of expr _ _ _ Hc).
    + exact (SimplifyLetContKeptClausesProofs.let_cont_kept_asks_monotone St
               Rs Xs Ss _ good _ _ _ _ _ _
               (fun s' d' t' md' e' m' H => HP (s', d', t', md', e', m') H)
               s dacc tenv metadata_of expr _ _ _ Hk).
    + exact (SimplifyLetContKeptExtraClausesProofs
               .let_cont_kept_extra_asks_monotone St Rs Xs Ss _ good _ _ _ _
               _ _
               (fun s' d' t' md' e' m' H => HP (s', d', t', md', e', m') H)
               s dacc tenv metadata_of expr _ _ _ Hx).
  - exact (SimplifyLetContRecursiveClausesProofs.let_cont_rec_asks_monotone
             St Rs Xs Ss _ good _ _ _ _ _ _
             (fun s' d' t' md' e' m' H => HP (s', d', t', md', e', m') H)
             s dacc tenv metadata_of expr _ _ Hc).
Qed.

Theorem asks_up_step_gen_monotone : asks_up_step_gen_monotone_statement.
Proof.
  unfold asks_up_step_gen_monotone_statement, clauses_monotone.
  intros D St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good P P' HP
    [[[[s uacc] tenv] se] e_m] Hc.
  destruct e_m; try exact Hc;
    (* At an [Apply] that [D] picks: the monotonicity of its clause. *)
    try (cbv beta iota delta [asks_up_step_gen asks_up_clause_gen] in Hc |- *;
         match goal with
         | |- context [d_is D ?ap] =>
           destruct (d_is D ap); [ | exact Hc ]
         end;
         exact (d_asks_up_mono D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (fun s' u' t' se' m' H =>
                    HP (s', u', t', se', m') H) _ _ _ _ _ Hc)).
  - (* The [Let]: [A] only at the body, at the end. *)
    intros sde rest t r c Hp.
    destruct (Hc sde rest t r c Hp) as (H1 & H2 & H3 & H4 & H5 & H6).
    split; [exact H1 |]. split; [exact H2 |]. split; [exact H3 |].
    split; [exact H4 |]. split; [exact H5 |].
    intros se_body tenv' Hb Hs.
    exact (HP (s, uacc, tenv', se_body, _) (H6 se_body tenv' Hb Hs)).
  - (* The [Let_static]: [A] only at the body, at the end. *)
    intros sde rest t r c Hp.
    destruct (Hc sde rest t r c Hp) as (H1 & H2 & H3).
    split; [exact H1 |]. split; [exact H2 |].
    intros se_body tenv' Hb He.
    exact (HP (s, uacc, tenv', se_body, _) (H3 se_body tenv' Hb He)).
  - (* The [Let_cont] that is not recursive: its two clauses. *)
    destruct Hc as [Hc Hk]. split.
    + exact (SimplifyLetContUpClausesProofs.let_cont_asks_up_monotone St Rs
               Xs Ss _ Us good _ _ _ _ _ _
               (fun s' u' t' se' m' H => HP (s', u', t', se', m') H)
               s uacc tenv se _ _ _ Hc).
    + exact (SimplifyLetContKeptOrExtraUpClausesProofs
               .let_cont_kept_or_extra_asks_up_monotone
               St Rs Xs Ss _ Us good _ _ _ _ _ _
               (fun s' u' t' se' m' H => HP (s', u', t', se', m') H)
               s uacc tenv se _ _ _ Hk).
  - exact (SimplifyLetContRecursiveUpClausesProofs.let_cont_rec_asks_up_monotone
             St Rs Xs Ss _ Us good _ _ _ _ _ _
             (fun s' u' t' se' m' H => HP (s', u', t', se', m') H)
             s uacc tenv se _ _ Hc).
Qed.

(* ======================================================================== *)
(* 3. The data at a picked call: the fixed point                            *)
(* ======================================================================== *)

Theorem data_step_gen_monotone : data_step_gen_monotone_statement.
Proof.
  unfold data_step_gen_monotone_statement, clauses_monotone.
  intros D St Rs Xs Ss Gs good P P' HP [[[s tenv] ap_m] se] H.
  cbn [data_step_gen] in H |- *.
  refine (d_data_mono D St Rs Xs Ss Gs good (the_work St Rs Xs Gs good)
            (fun s0 t0 a0 se0 =>
               if d_is D a0 then P (s0, t0, a0, se0)
               else SimplifyApplyClausesSpec.apply_kept_data St Rs Xs good s0
                      t0 a0 se0)
            (fun s0 t0 a0 se0 =>
               if d_is D a0 then P' (s0, t0, a0, se0)
               else SimplifyApplyClausesSpec.apply_kept_data St Rs Xs good s0
                      t0 a0 se0)
            (SimplifyDataMonoProofs.the_work_fields_mono St Rs Xs Gs good)
            _ s tenv ap_m se H).
  intros s0 t0 a0 se0.
  destruct (d_is D a0); [ apply HP | exact (fun h => h) ].
Qed.

Theorem apply_data_fold : apply_data_fold_statement.
Proof.
  intros D St Rs Xs Ss Gs good s tenv ap_m se Hd H.
  cbn [the_work_gen apply_data]. rewrite Hd.
  apply (SimplifyExprCorrectProofs.gfp_fold _ _
           (data_step_gen_monotone D St Rs Xs Ss Gs good)).
  exact H.
Qed.

Theorem apply_data_unfold : apply_data_unfold_statement.
Proof.
  intros D St Rs Xs Ss Gs good s tenv ap_m se Hd H.
  cbn [the_work_gen apply_data] in H. rewrite Hd in H.
  exact (SimplifyExprCorrectProofs.gfp_unfold _ _
           (data_step_gen_monotone D St Rs Xs Ss Gs good) _ H).
Qed.

Theorem the_work_gen_fields_mono : the_work_gen_fields_mono_statement.
Proof.
  intros D St Rs Xs Ss Gs good s.
  exact (SimplifyDataMonoProofs.the_work_fields_mono St Rs Xs Gs good s).
Qed.
