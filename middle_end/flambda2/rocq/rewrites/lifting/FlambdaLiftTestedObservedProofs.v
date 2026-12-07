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

(* Proofs of the statements of FlambdaLiftTestedObservedSpec.v. Nothing
   here needs review.

   Each lifting with its tests is the one without them, with two more
   conjuncts in its test and the same result, so where it gives a term
   the other gives the same term, and the statements of
   FlambdaLiftObservedProofs.v apply. [with_lifting] is proved as
   FlambdaLiftObservedProofs.with_lifting_observed_refines is: the four
   liftings in turn, then the tables, then the copies, composed by
   [refines_under_observers_trans]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaHeapFreeSpec
  FlambdaWellFormedSpec
  FlambdaImportsSpec FlambdaObserversSpec FlambdaObserversProofs
  FlambdaUnusedStaticsSpec FlambdaUnusedHeadStaticsSpec FlambdaLiftSpec
  FlambdaLiftFromCodeSpec FlambdaLiftFromArmsSpec FlambdaLiftAroundSpec
  FlambdaLiftObservedSpec FlambdaValidateSpec FlambdaValidateImportsSpec
  FlambdaLiftTestedObservedSpec.
From OxCamlFlambda2 Require FlambdaLiftObservedProofs FlambdaCopyCodeProofs.
Import ListNotations.

(* ======================================================================== *)
(* A lifting with its tests gives what its counterpart gives                *)
(* ======================================================================== *)

Theorem lift_to_head_unit_gives_observed :
  lift_to_head_unit_gives_observed_statement.
Proof.
  intros u lets e e'. unfold lift_to_head_unit, lift_to_head_unit_observed.
  cbv zeta.
  destruct (exits_plain_fine e && free_of_heap_fine e); cbn [andb];
    [ intros Hlift; exact Hlift | discriminate ].
Qed.

Theorem lift_from_code_unit_gives_observed :
  lift_from_code_unit_gives_observed_statement.
Proof.
  intros u K e e'.
  unfold lift_from_code_unit, lift_from_code_unit_observed. cbv zeta.
  destruct (exits_plain_fine e && free_of_heap_fine e); cbn [andb];
    [ intros Hlift; exact Hlift | discriminate ].
Qed.

Theorem lift_unit_gives_observed : lift_unit_gives_observed_statement.
Proof.
  intros L e e'. unfold lift_unit, lift_unit_observed. cbv zeta.
  destruct (exits_plain_fine e && free_of_heap_fine e); cbn [andb];
    [ intros Hlift; exact Hlift | discriminate ].
Qed.

Theorem lift_around_unit_gives_observed :
  lift_around_unit_gives_observed_statement.
Proof.
  intros u lets places e e'.
  unfold lift_around_unit, lift_around_unit_observed. cbv zeta.
  destruct (exits_plain_fine e && free_of_heap_fine e); cbn [andb];
    [ intros Hlift; exact Hlift | discriminate ].
Qed.

(* ======================================================================== *)
(* Each lifting with its tests, under observers                             *)
(* ======================================================================== *)

Theorem lift_to_head_unit_refines_under_observers :
  lift_to_head_unit_refines_under_observers_statement.
Proof.
  intros imports u lets e e' Hlift Hfree.
  exact (FlambdaLiftObservedProofs.lift_to_head_unit_observed_refines imports
           u lets e e' (lift_to_head_unit_gives_observed u lets e e' Hlift)
           Hfree).
Qed.

Theorem lift_from_code_unit_refines_under_observers :
  lift_from_code_unit_refines_under_observers_statement.
Proof.
  intros imports u K e e' Hlift Hfree.
  exact (FlambdaLiftObservedProofs.lift_from_code_unit_observed_refines
           imports u K e e' (lift_from_code_unit_gives_observed u K e e' Hlift)
           Hfree).
Qed.

Theorem lift_unit_refines_under_observers :
  lift_unit_refines_under_observers_statement.
Proof.
  intros imports L e e' Hlift Hfree.
  exact (FlambdaLiftObservedProofs.lift_unit_observed_refines imports L e e'
           (lift_unit_gives_observed L e e' Hlift) Hfree).
Qed.

Theorem lift_around_unit_refines_under_observers :
  lift_around_unit_refines_under_observers_statement.
Proof.
  intros imports u lets places e e' Hlift Hfree.
  exact (FlambdaLiftObservedProofs.lift_around_unit_observed_refines imports
           u lets places e e'
           (lift_around_unit_gives_observed u lets places e e' Hlift) Hfree).
Qed.

(* ======================================================================== *)
(* The four in turn, with the tables and the copies                         *)
(* ======================================================================== *)

Theorem with_lifting_refines_under_observers :
  with_lifting_refines_under_observers_statement.
Proof.
  intros imports L e. unfold lifting_free_in, with_lifting. cbv zeta.
  set (statics := imports_statics imports).
  set (at_head :=
    match lift_to_head_unit (lifting_unit L) (lifted_to_head L) e with
    | Some e' => e'
    | None => e
    end).
  set (out_of_code :=
    match
      lift_from_code_unit (lifting_unit L) (lifted_out_of_code L) at_head
    with
    | Some e' => e'
    | None => at_head
    end).
  set (lifted :=
    match lift_unit L out_of_code with
    | Some e' => e'
    | None => out_of_code
    end).
  set (around :=
    match
      lift_around_unit (lifting_unit L) (lifted_around L) (groups_put L)
        lifted
    with
    | Some e' => e'
    | None => lifted
    end).
  intros Hfree.
  apply andb_true_iff in Hfree as [Hfree Htables].
  apply andb_true_iff in Hfree as [Hfree Haround_free].
  apply andb_true_iff in Hfree as [Hfree Hlift_free].
  apply andb_true_iff in Hfree as [Hhead_free Hout_free].
  apply (refines_under_observers_trans [] statics empty_heap no_reads e
           (add_head_tables (tables_put L) around));
    [ | exact (FlambdaCopyCodeProofs.with_copies_refines_under imports []
                 (code_copied L) _) ].
  apply (refines_under_observers_trans [] statics empty_heap no_reads e
           around).
  2: {
    (* The tables: where there is none, the term is as it is. *)
    revert Htables. unfold tables_free_in.
    destruct (tables_put L) as [ | table tables].
    - intros _ conts _. exact (observed_refines_refl _).
    - exact (FlambdaLiftObservedProofs.add_head_tables_observed imports
               (table :: tables) around).
  }
  apply (refines_under_observers_trans [] statics empty_heap no_reads e
           at_head).
  - subst at_head. apply FlambdaLiftObservedProofs.made_or_same.
    intros e' Hhead. rewrite Hhead in Hhead_free.
    exact (lift_to_head_unit_refines_under_observers imports _ _ e e' Hhead
             Hhead_free).
  - apply (refines_under_observers_trans [] statics empty_heap no_reads
             at_head out_of_code).
    + subst out_of_code. apply FlambdaLiftObservedProofs.made_or_same.
      intros e' Hout. rewrite Hout in Hout_free.
      exact (lift_from_code_unit_refines_under_observers imports _ _ at_head
               e' Hout Hout_free).
    + apply (refines_under_observers_trans [] statics empty_heap no_reads
               out_of_code lifted).
      * subst lifted. apply FlambdaLiftObservedProofs.made_or_same.
        intros e' Hlift. rewrite Hlift in Hlift_free.
        exact (lift_unit_refines_under_observers imports L out_of_code e'
                 Hlift Hlift_free).
      * subst around. apply FlambdaLiftObservedProofs.made_or_same.
        intros e' Haround. rewrite Haround in Haround_free.
        exact (lift_around_unit_refines_under_observers imports _ _ _ lifted
                 e' Haround Haround_free).
Qed.
