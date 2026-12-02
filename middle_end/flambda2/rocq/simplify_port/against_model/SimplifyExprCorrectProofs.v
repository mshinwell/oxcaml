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


(* The proofs of the statements of SimplifyExprCorrectSpec.v. This file
   follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyExprInductionProofs SimplifyExprCorrectSpec.
From SimplifyPortAgainstModel Require SimplifyLetClausesSpec
  SimplifyLetStaticCaseSpec
  SimplifyLetContClausesProofs SimplifyLetContUpClausesProofs
  SimplifyLetContKeptUpClausesProofs SimplifyLetContKeptClausesProofs
  SimplifyLetContRecursiveClausesProofs
  SimplifyLetContRecursiveUpClausesProofs
  SimplifyLetContKeptExtraClausesProofs
  SimplifyLetContKeptOrExtraUpClausesProofs.

Theorem gfp_unfold : gfp_unfold_statement.
Proof.
  unfold gfp_unfold_statement.
  intros T F Hm t [P [HP Pt]].
  apply (Hm P (gfp F)).
  - intros u Pu. exists P. split; assumption.
  - apply HP. exact Pt.
Qed.

Theorem gfp_fold : gfp_fold_statement.
Proof.
  unfold gfp_fold_statement.
  intros T F Hm t H.
  exists (F (gfp F)). split; [| exact H].
  intros u Hu. apply (Hm (gfp F) (F (gfp F))); [| exact Hu].
  intros v Hv. exact (gfp_unfold T F Hm v Hv).
Qed.

Theorem the_covered_in_eight : the_covered_in_eight_statement.
Proof.
  unfold the_covered_in_eight_statement, in_eight.
  intros e_m H. unfold is_let, is_let_cont, is_let_cont_recursive,
    is_apply, is_apply_cont, is_switch, is_invalid, is_let_static.
  destruct e_m; simpl in H; try contradiction.
  - left. eauto.
  - right; right; right; right; right; right; right. eauto.
  - right; left. eauto.
  - right; right; left. eauto.
  - right; right; right; left. eauto.
  - right; right; right; right; left. eauto.
  - right; right; right; right; right; left. eauto.
  - right; right; right; right; right; right; left. reflexivity.
Qed.

Theorem simplify_expr_correct : simplify_expr_correct_statement.
Proof.
  unfold simplify_expr_correct_statement.
  intros starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good H1 H2 H3 H4 H5 H6
    H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 f.
  exact (simplify_expr_induction starts Rs Xs Ss
           (the_work (record_states starts) Rs Xs Gs good) Us Ws Is good
           the_covered (the_uses_of Rs Xs) the_kept
           (the_reads (record_states starts) Rs Xs Ss Gs)
           (the_asks (record_states starts) Rs Xs Ss Gs good)
           (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
           (the_asks_up (record_states starts) Rs Xs Ss Gs Us Ws Is Iu Ps PRp
              PRt good)
           (the_acc_ok Xs)
           the_covered_in_eight H1 H2 H3 H4 H5 H6 H7 H8
           H9 H10 H11 H12 H13 H14 H15 H16 f).
Qed.

(* A call asked after a state gives more of a larger property. *)
Lemma later_ok_mono :
  forall (St : states) (s0 : ocaml_state) (cx : dcode) (A : Type)
    (x : dEl cx) (m : M A) (Q Q' : ocaml_state -> A -> ocaml_state -> Prop),
    (forall s a s', Q s a s' -> Q' s a s') ->
    later_ok St s0 x m Q -> later_ok St s0 x m Q'.
Proof.
  intros St s0 cx A x m Q Q' H Hl n s Hok Hst Hh.
  apply (wp_weaken m (Q s) (Q' s) any_exn any_exn n s
           (Hl n s Hok Hst Hh)); auto.
Qed.

Lemma let_reads_arm_mono :
  forall St Rs (A A' : reads_type),
    (forall s e m, A s e m -> A' s e m) ->
    forall s expr x kind d b,
      SimplifyLetClausesSpec.let_reads_arm St Rs A s expr x kind d b ->
      SimplifyLetClausesSpec.let_reads_arm St Rs A' s expr x kind d b.
Proof.
  intros St Rs A A' H s expr x kind d b.
  unfold SimplifyLetClausesSpec.let_reads_arm, descr_then.
  apply later_ok_mono. intros s0 dsc s1 [le [Hle Hopen]].
  exists le. split; [exact Hle |]. revert Hopen.
  apply later_ok_mono. intros s2 opened s3 (xb & x' & b' & H1 & H2 & H3).
  exists xb, x', b'. split; [exact H1 |]. split; [exact H2 |].
  intros s4 Hok4 Hst4. destruct (H3 s4 Hok4 Hst4) as [H4 H5].
  split; [exact H4 | exact (H _ _ _ H5)].
Qed.

Lemma let_asks_arm_mono :
  forall St Rs Xs good (A A' : asks_type),
    (forall s dacc tenv md e m,
       A s dacc tenv md e m -> A' s dacc tenv md e m) ->
    forall s dacc tenv md expr x kind d b,
      SimplifyLetClausesSpec.let_asks_arm St Rs Xs good A s dacc tenv md
        expr x kind d b ->
      SimplifyLetClausesSpec.let_asks_arm St Rs Xs good A' s dacc tenv md
        expr x kind d b.
Proof.
  intros St Rs Xs good A A' H s dacc tenv md expr x kind d b.
  unfold SimplifyLetClausesSpec.let_asks_arm, descr_then.
  apply later_ok_mono. intros s0 dsc s1 Hc le Hle.
  specialize (Hc le Hle). revert Hc.
  apply later_ok_mono. intros s2 opened s3 Hc xb x' b' H1 H2.
  specialize (Hc xb x' b' H1 H2). revert Hc.
  apply later_ok_mono. intros s4 cleared s5.
  apply later_ok_mono. intros s6 named s7 Hc f.
  specialize (Hc f). revert Hc.
  apply later_ok_mono. intros s8 answer s9 [Hf Hm].
  split; [exact Hf |].
  destruct answer as [p | g]; [| exact Hm].
  destruct p as [oi z]. destruct oi as [r |]; [| exact Hm].
  revert Hm. unfold SimplifyLetClausesSpec.let_after_result.
  apply later_ok_mono. intros s10 dacc1 s11.
  apply later_ok_mono. intros s12 dacc2 s13 Hc g.
  specialize (Hc g). revert Hc.
  apply later_ok_mono. intros s14 dacc3 s15 (tenv' & K1 & K2 & K3 & K4).
  exists tenv'. split; [exact K1 |]. split; [exact K2 |].
  split; [exact K3 |].
  intros s16 Hok16 Hst16. destruct (K4 s16 Hok16 Hst16) as (A1 & A2 & A3).
  split; [exact A1 |]. split; [exact A2 | exact (H _ _ _ _ _ _ A3)].
Qed.

Lemma let_static_reads_arm_mono :
  forall St Gs (A A' : reads_type),
    (forall s e m, A s e m -> A' s e m) ->
    forall s expr bs b,
      SimplifyLetStaticCaseSpec.let_static_reads_arm St Gs A s expr bs b ->
      SimplifyLetStaticCaseSpec.let_static_reads_arm St Gs A' s expr bs b.
Proof.
  intros St Gs A A' H s expr bs b.
  unfold SimplifyLetStaticCaseSpec.let_static_reads_arm, descr_then.
  intros [Hcl Hd]. split; [exact Hcl |]. revert Hd.
  apply later_ok_mono. intros s0 dsc s1 [le [Hle Hopen]].
  exists le. split; [exact Hle |]. revert Hopen.
  apply later_ok_mono. intros s2 opened s3 [bst [Hb Hn]].
  exists bst. split; [exact Hb |]. revert Hn.
  apply later_ok_mono. intros s4 named s5 [g [Hg Hf]].
  exists g. split; [exact Hg |].
  intros s6 Hok6 Hst6. destruct (Hf s6 Hok6 Hst6) as [H1 H2].
  split; [exact H1 | exact (H _ _ _ H2)].
Qed.

Lemma let_static_asks_arm_mono :
  forall St Rs Xs Gs good (A A' : asks_type),
    (forall s dacc tenv md e m,
       A s dacc tenv md e m -> A' s dacc tenv md e m) ->
    forall s dacc tenv md expr bs b,
      SimplifyLetStaticCaseSpec.let_static_asks_arm St Rs Xs Gs good A s dacc
        tenv md expr bs b ->
      SimplifyLetStaticCaseSpec.let_static_asks_arm St Rs Xs Gs good A' s
        dacc tenv md expr bs b.
Proof.
  intros St Rs Xs Gs good A A' H s dacc tenv md expr bs b.
  unfold SimplifyLetStaticCaseSpec.let_static_asks_arm, descr_then.
  apply later_ok_mono. intros s0 dsc s1 Hc le Hle.
  specialize (Hc le Hle). revert Hc.
  apply later_ok_mono. intros s2 opened s3 Hc bst Hb.
  specialize (Hc bst Hb). revert Hc.
  apply later_ok_mono. intros s4 cleared s5.
  apply later_ok_mono. intros s6 named s7 Hc f.
  specialize (Hc f). revert Hc.
  apply later_ok_mono. intros s8 answer s9 Hm.
  destruct answer as [p | g]; [| exact Hm].
  destruct p as [oi z]. destruct oi as [r |]; [| exact Hm].
  revert Hm. unfold SimplifyLetStaticCaseSpec.let_static_after_result.
  intros [Hg Hl]. split; [exact Hg |]. revert Hl.
  apply later_ok_mono. intros s10 dacc1 s11.
  apply later_ok_mono. intros s12 dacc2 s13 Hc g.
  specialize (Hc g). revert Hc.
  apply later_ok_mono.
  intros s14 dacc3 s15 (K0 & tenv' & K1 & K2 & K3 & K4).
  split; [exact K0 |]. exists tenv'. split; [exact K1 |].
  split; [exact K2 |]. split; [exact K3 |].
  intros s16 Hok16 Hst16. destruct (K4 s16 Hok16 Hst16) as (A1 & A2 & A3).
  split; [exact A1 |]. split; [exact A2 | exact (H _ _ _ _ _ _ A3)].
Qed.

Theorem reads_step_monotone : reads_step_monotone_statement.
Proof.
  unfold reads_step_monotone_statement, clauses_monotone.
  intros St Rs Xs Ss Gs P P' HP [[s expr] e_m] Hc.
  destruct e_m; try exact Hc.
  - exact (let_reads_arm_mono St Rs _ _
             (fun s' e' m' H => HP (s', e', m') H) s expr _ _ _ _ Hc).
  - exact (let_static_reads_arm_mono St Gs _ _
             (fun s' e' m' H => HP (s', e', m') H) s expr _ _ Hc).
Qed.

Theorem asks_step_monotone : asks_step_monotone_statement.
Proof.
  unfold asks_step_monotone_statement, clauses_monotone.
  intros St Rs Xs Ss Gs good P P' HP
    [[[[[s dacc] tenv] metadata_of] expr] e_m] Hc.
  destruct e_m; try exact Hc.
  - exact (let_asks_arm_mono St Rs Xs good _ _
             (fun s' d' t' md' e' m' H => HP (s', d', t', md', e', m') H)
             s dacc tenv metadata_of expr _ _ _ _ Hc).
  - exact (let_static_asks_arm_mono St Rs Xs Gs good _ _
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

Theorem asks_up_step_monotone : asks_up_step_monotone_statement.
Proof.
  unfold asks_up_step_monotone_statement, clauses_monotone.
  intros St Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good P P' HP
    [[[[s uacc] tenv] se] e_m] Hc.
  destruct e_m; try exact Hc.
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
