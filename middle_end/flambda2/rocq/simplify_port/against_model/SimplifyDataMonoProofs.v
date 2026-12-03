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

(* The proofs of SimplifyDataMonoSpec.v. Each landed field asks its
   inner data as one conjunct under its existentials: the conjunct is
   carried by [inner_le], the others are kept. The data of a term: by
   induction on the term, with an inner induction on the list of the
   handlers of a recursive [Let_cont]. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyExprFormsSpec
  SimplifyExprCorrectSpec SimplifyDataMonoSpec.
From SimplifyPortAgainstModel Require SimplifyLetClausesSpec
  SimplifyLetContUpClausesSpec SimplifyLetContKeptUpClausesSpec
  SimplifyLetContKeptExtraUpClausesSpec SimplifyLetContRecursiveUpClausesSpec
  SimplifyLetStaticCaseSpec.

(* Opens the existentials and the conjunctions of [H], and builds the
   goal from them, the inner data by [Hle]. *)
Ltac carry H Hle :=
  repeat match type of H with
         | exists _, _ => let x := fresh "x" in destruct H as [x H]
         end;
  repeat match goal with
         | H0 : _ /\ _ |- _ => destruct H0
         end;
  repeat match goal with
         | |- ex _ => eexists
         end;
  repeat match goal with
         | |- _ /\ _ => split
         end.

Theorem let_data_at_mono : let_data_at_mono_statement.
Proof.
  intros St s R X good D D' tenv x kind d b se Hle [H | H];
    [ left; exact H | right ].
  unfold inner_le in Hle.
  carry H Hle.
  all: first [ eassumption | apply Hle; eassumption ].
Qed.

Theorem let_cont_data_of_mono : let_cont_data_of_mono_statement.
Proof.
  intros X Dh Dh' Db Db' tenv k h b se Hh Hb H.
  unfold inner_le in Hh, Hb.
  unfold SimplifyLetContUpClausesSpec.let_cont_data_of in *.
  carry H Hb.
  all: first [ eassumption | apply Hb; eassumption | apply Hh; eassumption ].
Qed.

Theorem let_cont_kept_data_of_mono : let_cont_kept_data_of_mono_statement.
Proof.
  intros X good Dh Dh' Db Db' tenv k h b se Hh Hb H.
  unfold inner_le in Hh, Hb.
  unfold SimplifyLetContKeptUpClausesSpec.let_cont_kept_data_of in *.
  carry H Hb.
  all: first [ eassumption | apply Hb; eassumption | apply Hh; eassumption ].
Qed.

Theorem let_cont_kept_extra_data_of_mono : let_cont_kept_extra_data_of_mono_statement.
Proof.
  intros X Dh Dh' Db Db' tenv k se Hh Hb H.
  unfold inner_le in Hh, Hb.
  unfold SimplifyLetContKeptExtraUpClausesSpec.let_cont_kept_extra_data_of
    in *.
  carry H Hb.
  all: first [ eassumption | apply Hb; eassumption | apply Hh; eassumption ].
Qed.

Theorem let_cont_rec_data_of_mono : let_cont_rec_data_of_mono_statement.
Proof.
  intros X Dk Dk' Db Db' tenv hs b se Hb H.
  unfold inner_le in Hb.
  unfold SimplifyLetContRecursiveUpClausesSpec.let_cont_rec_data_of in *.
  carry H Hb.
  all: first [ eassumption | apply Hb; eassumption ].
Qed.

Theorem let_static_data_at_mono : let_static_data_at_mono_statement.
Proof.
  intros St s X G good D D' tenv bs se Hle [Hc H].
  split; [exact Hc |].
  unfold inner_le in Hle.
  carry H Hle.
  all: first [ eassumption | apply Hle; eassumption ].
Qed.

Theorem the_work_fields_mono : the_work_fields_mono_statement.
Proof.
  intros St Rs Xs Gs good s.
  split; [ | split; [ | split ] ]; cbn [the_work let_data let_cont_data
    let_cont_recursive_data let_static_data].
  - intros D D' tenv x kind d b se Hle.
    exact (let_data_at_mono St s (Rs s) (Xs s) good D D' tenv x kind d b se
             Hle).
  - intros Dh Dh' Db Db' tenv k h b se Hh Hb [H | [H | H]].
    + left. exact (let_cont_data_of_mono _ _ _ _ _ _ _ _ _ _ Hh Hb H).
    + right; left.
      exact (let_cont_kept_data_of_mono _ _ _ _ _ _ _ _ _ _ _ Hh Hb H).
    + right; right.
      exact (let_cont_kept_extra_data_of_mono _ _ _ _ _ _ _ _ Hh Hb H).
  - intros Dk Dk' Db Db' tenv hs b se _ Hb H.
    exact (let_cont_rec_data_of_mono _ _ _ _ _ _ _ _ _ Hb H).
  - intros D D' tenv bs se Hle H.
    exact (let_static_data_at_mono St s (Xs s) (Gs s) good D D' tenv bs se
             Hle H).
Qed.

Theorem term_data_apply_mono : term_data_apply_mono_statement.
Proof.
  intros R X S W A A' good (Hl & Hc & Hr & Hs) HA.
  fix IH 1.
  intros e tenv se.
  destruct e as [x kind named body | bv fds vs body | bs body | k h body
                 | handlers body | ap | ac | s_m arms_m | ];
    cbn [term_data]; intros H.
  - exact (Hl _ _ _ _ _ _ _ _ (IH body) H).
  - exact H.
  - exact (Hs _ _ _ _ _ (IH body) H).
  - destruct h as [ps md eh].
    exact (Hc _ _ _ _ _ _ _ _ _ (IH eh) (IH body) H).
  - refine (Hr _ _ _ _ _ _ _ _ _ (IH body) H).
    clear H. revert handlers.
    fix IHl 1.
    intros [| [k' [ps md eh]] l] k tenv' se'; cbn.
    + intros [].
    + intros [[Ek Hd] | [Nk Hd]].
      * left. split; [exact Ek | exact (IH eh tenv' se' Hd)].
      * right. split; [exact Nk | exact (IHl l k tenv' se' Hd)].
  - exact (HA _ _ _ H).
  - exact H.
  - exact H.
  - exact H.
Qed.
