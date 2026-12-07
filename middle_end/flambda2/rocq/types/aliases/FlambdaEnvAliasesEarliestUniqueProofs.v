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


(* Proofs of the statements of FlambdaEnvAliasesEarliestUniqueSpec.v.
   Nothing here needs review.

   Where no two aliases that may be used at a name mode are equally
   early, the alias that FlambdaEnvAliasesSpec.earliest_alias_statement
   describes is the answer of [Aliases.get_canonical_element_exn]: the
   answer is such an alias, its name mode and that of the given alias
   are each at least the other, and neither alias is earlier than the
   other, so the two are one. At most one symbol among the aliases, and
   different binding times for different variables among them, give
   that no two are equally early: a symbol is earlier than every
   variable, and of two variables the one with the lesser binding time
   is earlier. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaEnvAliasesEarliestUniqueSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* Two name modes each at least the other are the same. *)
Lemma name_mode_at_least_antisymmetric (name_mode name_mode' : Name_mode.t) :
  name_mode_at_least name_mode name_mode' ->
  name_mode_at_least name_mode' name_mode ->
  name_mode = name_mode'.
Proof.
  unfold name_mode_at_least.
  intros [c [Hcompare Hpositive]] [c' [Hcompare' Hpositive']].
  destruct name_mode, name_mode'; try reflexivity; simpl in Hcompare, Hcompare';
    injection Hcompare as <-; injection Hcompare' as <-; lia.
Qed.

Theorem earliest_alias_determined : earliest_alias_determined_statement.
Proof.
  intros A binding_time_resolver binding_times_and_modes t element
    elt_name_mode min_name_mode min_binding_time n order Hnot Hunique
    Horder Hcandidate Hleast.
  destruct (Aliases.get_canonical_element_exn binding_time_resolver
              binding_times_and_modes t element elt_name_mode min_name_mode
              min_binding_time)
    as [answer | ] eqn:Hanswer.
  2:{ exfalso.
      exact (proj1 (no_alias A binding_time_resolver binding_times_and_modes
                      t element elt_name_mode min_name_mode min_binding_time
                      Hnot)
               Hanswer n order Horder Hcandidate). }
  destruct (earliest_alias A binding_time_resolver binding_times_and_modes t
              element elt_name_mode min_name_mode min_binding_time answer
              Hnot Hanswer)
    as (m & order_m & -> & Horder_m & Hcandidate_m & Hleast_m).
  destruct (Hleast_m n order Horder Hcandidate) as [Habove Hnot_earlier_n].
  destruct (Hleast m order_m Horder_m Hcandidate_m)
    as [Hbelow Hnot_earlier_m].
  assert (Hsame : order_m = order)
    by exact (name_mode_at_least_antisymmetric _ _ Hbelow Habove).
  subst order_m.
  destruct (name_eqb m n) eqn:Hequal.
  - apply name_eqb_eq in Hequal. subst m. reflexivity.
  - exfalso.
    assert (Hdifferent : m <> n).
    { intros Heq. apply name_eqb_eq in Heq. congruence. }
    destruct (Hunique m n Hcandidate_m Hcandidate Hdifferent)
      as [Hearlier | Hearlier].
    + rewrite (Hnot_earlier_m eq_refl) in Hearlier. discriminate.
    + rewrite (Hnot_earlier_n eq_refl) in Hearlier. discriminate.
Qed.

Theorem no_two_equally_early_by_times : no_two_equally_early_by_times_statement.
Proof.
  intros A binding_time_resolver binding_times_and_modes t canonical_element
    min_binding_time order Hsymbols Hvariables n n' Hcandidate Hcandidate'
    Hdifferent.
  destruct n as [x | s]; destruct n' as [x' | s'].
  - assert (Hvariable : x <> x') by congruence.
    pose proof (Hvariables x x' Hcandidate Hcandidate' Hvariable) as Htimes.
    assert (Hequal : name_eqb (Name_var x) (Name_var x') = false).
    { destruct (name_eqb (Name_var x) (Name_var x')) eqn:Heq;
        [ | reflexivity ].
      apply name_eqb_eq in Heq. contradiction. }
    assert (Hequal' : name_eqb (Name_var x') (Name_var x) = false).
    { destruct (name_eqb (Name_var x') (Name_var x)) eqn:Heq;
        [ | reflexivity ].
      apply name_eqb_eq in Heq. congruence. }
    unfold binding_time_in, Aliases.binding_time_and_name_mode in Htimes.
    unfold Aliases.name_defined_earlier.
    rewrite Hequal, Hequal'. simpl orb. simpl andb. cbv iota.
    unfold Binding_time.strictly_earlier, Binding_time.equal.
    destruct (Keyed.lookup name_eqb (Name_var x) binding_times_and_modes)
      as [[a time_and_mode] | ];
      destruct (Keyed.lookup name_eqb (Name_var x') binding_times_and_modes)
        as [[a' time_and_mode'] | ];
      cbn in Htimes;
      match goal with
      | |- context [?time <? ?time'] =>
        destruct (Z.ltb_spec time time');
          [ left; reflexivity
          | right; destruct (Z.ltb_spec time' time);
            [ reflexivity | exfalso; apply Htimes; lia ] ]
      end.
  - right. reflexivity.
  - left. reflexivity.
  - exfalso. apply Hdifferent. f_equal. exact (Hsymbols s s' Hcandidate
      Hcandidate').
Qed.
