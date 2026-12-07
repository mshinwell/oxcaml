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


(* Proofs of the statements of FlambdaObserversLawsSpec.v. Nothing here
   needs review.

   The relation between worlds is reflexive and transitive because
   [observed_refines] is (FlambdaObserversProofs.v), at each member of
   the class; the composition of two refinements of states then follows
   from FlambdaRefinesModuloProofs.refines_world_transitive. For a list
   of value slots that has every slot of a second list, an induction on
   terms shows that a term which projects none of the first list
   projects none of the second, so every observer of the first list is
   an observer of the second. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaTermInductionProofs FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaUnusedSlotsSpec
  FlambdaExitWorldSpec FlambdaRefinesModuloSpec FlambdaRefinesModuloProofs
  FlambdaObserversSpec FlambdaObserversProofs FlambdaObserversLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* Reflexive and transitive                                                 *)
(* ======================================================================== *)

Theorem worlds_observed_by_reflexive : worlds_observed_by_reflexive_statement.
Proof.
  intros O w. split; [ reflexivity | ].
  intros c _. apply observed_refines_refl.
Qed.

Theorem worlds_observed_by_transitive : worlds_observed_by_transitive_statement.
Proof.
  intros O w1 w2 w3 [Hcont12 Hobserved12] [Hcont23 Hobserved23].
  split; [ rewrite Hcont12; exact Hcont23 | ].
  intros c Hclass.
  exact (observed_refines_trans _ _ _ (Hobserved12 c Hclass)
           (Hobserved23 c Hclass)).
Qed.

Theorem worlds_observed_reflexive : worlds_observed_reflexive_statement.
Proof.
  intros slots. rewrite worlds_observed_by_observer.
  apply worlds_observed_by_reflexive.
Qed.

Theorem worlds_observed_transitive : worlds_observed_transitive_statement.
Proof.
  intros slots. rewrite worlds_observed_by_observer.
  apply worlds_observed_by_transitive.
Qed.

(* ======================================================================== *)
(* Two refinements compose                                                  *)
(* ======================================================================== *)

Theorem refines_world_observed_by_trans :
  refines_world_observed_by_trans_statement.
Proof.
  intros O s1 s2 s3.
  exact (refines_world_transitive _ s1 s2 s3
           (worlds_observed_by_transitive O)).
Qed.

Theorem refines_world_observed_trans : refines_world_observed_trans_statement.
Proof.
  intros slots s1 s2 s3.
  exact (refines_world_transitive _ s1 s2 s3
           (worlds_observed_transitive slots)).
Qed.

(* ======================================================================== *)
(* A list with value slots more                                             *)
(* ======================================================================== *)

Section Fewer.

Variables slots slots' : list value_slot.
Hypothesis Hsub : ∀ v : value_slot, v ∈ slots -> v ∈ slots'.

Lemma among_fewer (v : value_slot) :
  among v slots = true -> among v slots' = true.
Proof. rewrite !among_In. apply Hsub. Qed.

(* A defining expression that projects none of [slots'] projects none
   of [slots]. *)
Lemma named_projects_none_fewer (d : named) :
  named_projects_none slots' d = true -> named_projects_none slots d = true.
Proof.
  destruct d; simpl; try (intros _; reflexivity).
  all: destruct (among _ slots) eqn:Hamong; [ | intros _; reflexivity ].
  all: rewrite (among_fewer _ Hamong); simpl; intros Hfalse;
    discriminate Hfalse.
Qed.

(* A term that projects none of [slots'], in its handlers and its code
   too, projects none of [slots]. *)
Lemma slots_unused_fewer (e : expr) :
  slots_unused slots' e = true -> slots_unused slots e = true.
Proof.
  revert e.
  apply (expr_deep_ind
           (fun e => slots_unused slots' e = true ->
                     slots_unused slots e = true)).
  - intros x kind d body IH Hunused. simpl in Hunused |- *.
    apply andb_true_iff in Hunused as [Hnamed Hbody].
    rewrite (named_projects_none_fewer d Hnamed), (IH Hbody).
    reflexivity.
  - intros xs decls value_slots body IH. exact IH.
  - intros bindings body Hbindings IH Hunused. simpl in Hunused |- *.
    apply andb_true_iff in Hunused as [Hbound Hbody].
    rewrite (IH Hbody), andb_true_r.
    rewrite forallb_forall in Hbound |- *. rewrite Forall_forall in Hbindings.
    intros binding Hin.
    pose proof (Hbound binding Hin) as Hbinding.
    pose proof (Hbindings binding Hin) as Hcode.
    destruct binding as [id [params my_closure ret exn metadata body'] | id
                        | sym const];
      simpl in Hbinding, Hcode |- *; [ exact (Hcode Hbinding) | | ];
      reflexivity.
  - intros k params metadata handler body IHhandler IHbody Hunused.
    simpl in Hunused |- *.
    apply andb_true_iff in Hunused as [Hhandler Hbody].
    rewrite (IHhandler Hhandler), (IHbody Hbody). reflexivity.
  - intros handlers body Hhandlers IH Hunused. simpl in Hunused |- *.
    apply andb_true_iff in Hunused as [Hbound Hbody].
    rewrite (IH Hbody), andb_true_r.
    rewrite forallb_forall in Hbound |- *. rewrite Forall_forall in Hhandlers.
    intros [k [params metadata handler]] Hin.
    exact (Hhandlers _ Hin (Hbound _ Hin)).
  - intros ap _. reflexivity.
  - intros ac _. reflexivity.
  - intros scrutinee arms _. reflexivity.
  - intros _. reflexivity.
Qed.

(* Every observer of [slots'] is an observer of [slots]. *)
Lemma observer_fewer (c : cont_value) :
  observer slots' c -> observer slots c.
Proof.
  destruct c
    as [h vars cs recursive | k | c extra | remaining ra rr rt et
       | kinds rt];
    try (intros Hobserver; exact Hobserver).
  destruct h as [params metadata body].
  destruct vars; try (intros Hobserver; exact Hobserver).
  destruct cs; try (intros Hobserver; exact Hobserver).
  destruct recursive; try (intros Hobserver; exact Hobserver).
  intros (Hbinds & Hscope & Hunused).
  split; [ exact Hbinds | ]. split; [ exact Hscope | ].
  exact (slots_unused_fewer body Hunused).
Qed.

End Fewer.

Theorem worlds_observed_more_slots : worlds_observed_more_slots_statement.
Proof.
  intros slots slots' w w' Hsub [Hcont Hobserved].
  split; [ exact Hcont | ].
  intros c Hobserver.
  exact (Hobserved c (observer_fewer slots slots' Hsub c Hobserver)).
Qed.

Theorem refines_under_observers_more_slots :
  refines_under_observers_more_slots_statement.
Proof.
  intros slots slots' statics hp rd source target Hsub Hrefines conts
    Hobservers.
  apply Hrefines. unfold observers in Hobservers |- *.
  apply (Forall_impl _ (fun kc => observer_fewer slots slots' Hsub (snd kc))).
  exact Hobservers.
Qed.
