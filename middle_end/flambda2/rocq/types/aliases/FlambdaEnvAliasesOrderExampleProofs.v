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


(* Proofs of the statements of FlambdaEnvAliasesOrderExampleSpec.v.
   Nothing here needs review.

   The answers of [Aliases.get_canonical_element_exn] and the boolean
   tests of FlambdaEnvAliasesInvariantSpec.v are computed. The two
   structures of each example have the same aliases because the two
   lists bind the same two different names to the same name mode. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesInvariantSpec
  FlambdaEnvAliasesInvariantProofs FlambdaEnvAliasesOrderExampleSpec.
Import ListNotations.

(* The two orders of the list give every name the same name mode. *)
Lemma lookup_symbol_lists_agree (n : name) :
  Keyed.lookup name_eqb n symbol_1_first
  = Keyed.lookup name_eqb n symbol_2_first.
Proof.
  unfold symbol_1_first, symbol_2_first.
  destruct n as [x | s]; [ reflexivity | ].
  cbn [Keyed.lookup name_eqb].
  destruct (Pos.eqb s 1), (Pos.eqb s 2); reflexivity.
Qed.

(* Where a map binds one key to one of the two lists, the aliases found
   for a canonical element give every name the same name mode. *)
Lemma lookup_aliases_of_single_binding_agree {K : Type}
    (eqb : K -> K -> bool) (key bound : K) (n : name) :
  Keyed.lookup name_eqb n
    match Keyed.lookup eqb key [(bound, symbol_1_first)] with
    | None => Aliases.Aliases_of_canonical_element.empty
    | Some aliases => aliases
    end
  = Keyed.lookup name_eqb n
      match Keyed.lookup eqb key [(bound, symbol_2_first)] with
      | None => Aliases.Aliases_of_canonical_element.empty
      | Some aliases => aliases
      end.
Proof.
  simpl. destruct (eqb key bound); [ | reflexivity ].
  exact (lookup_symbol_lists_agree n).
Qed.

Theorem earliest_symbol_of_variable_depends_on_order :
  earliest_symbol_of_variable_depends_on_order_statement.
Proof.
  unfold earliest_symbol_of_variable_depends_on_order_statement.
  split; [ | split; [ | split ] ].
  - split.
    + intros e. reflexivity.
    + intros canonical_element n.
      unfold Aliases.get_aliases_of_canonical_element.
      destruct canonical_element as [x | s | c].
      * exact (lookup_aliases_of_single_binding_agree name_eqb (Name_var x)
                 (Name_var 1%positive) n).
      * reflexivity.
      * reflexivity.
  - intros aliases Horder.
    destruct Horder as [Hfirst | Hfirst]; subst aliases;
      (split; [ | split ]).
    all: try (apply aliases_consistent_b_iff; vm_compute; reflexivity).
    all: try (apply name_modes_recorded_b_iff; vm_compute; reflexivity).
    all: intros Hearliest;
      apply canonical_elements_earliest_b_iff in Hearliest;
      vm_compute in Hearliest; discriminate Hearliest.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Theorem earliest_symbol_of_constant_depends_on_order :
  earliest_symbol_of_constant_depends_on_order_statement.
Proof.
  unfold earliest_symbol_of_constant_depends_on_order_statement.
  split; [ | split; [ | split ] ].
  - split.
    + intros e. reflexivity.
    + intros canonical_element n.
      unfold Aliases.get_aliases_of_canonical_element.
      destruct canonical_element as [x | s | c].
      * reflexivity.
      * reflexivity.
      * exact (lookup_aliases_of_single_binding_agree const_eqb c
                 (Tagged_immediate 0%Z) n).
  - intros aliases Horder.
    destruct Horder as [Hfirst | Hfirst]; subst aliases;
      apply aliases_well_formed_b_iff; vm_compute; reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

(* The two orders of the list of the third example give every name the
   same name mode. *)
Lemma lookup_variable_lists_agree (n : name) :
  Keyed.lookup name_eqb n variable_2_first
  = Keyed.lookup name_eqb n variable_3_first.
Proof.
  unfold variable_2_first, variable_3_first.
  destruct n as [x | s]; [ | reflexivity ].
  cbn [Keyed.lookup name_eqb].
  destruct (Pos.eqb x 2), (Pos.eqb x 3); reflexivity.
Qed.

(* Where a map binds one key to one of the two lists of the third
   example, the aliases found for a canonical element give every name
   the same name mode. *)
Lemma lookup_aliases_of_single_binding_agree_variables {K : Type}
    (eqb : K -> K -> bool) (key bound : K) (n : name) :
  Keyed.lookup name_eqb n
    match Keyed.lookup eqb key [(bound, variable_2_first)] with
    | None => Aliases.Aliases_of_canonical_element.empty
    | Some aliases => aliases
    end
  = Keyed.lookup name_eqb n
      match Keyed.lookup eqb key [(bound, variable_3_first)] with
      | None => Aliases.Aliases_of_canonical_element.empty
      | Some aliases => aliases
      end.
Proof.
  simpl. destruct (eqb key bound); [ | reflexivity ].
  exact (lookup_variable_lists_agree n).
Qed.

Theorem earliest_variable_of_variable_depends_on_order :
  earliest_variable_of_variable_depends_on_order_statement.
Proof.
  unfold earliest_variable_of_variable_depends_on_order_statement.
  split; [ | split; [ | split; [ | split ] ] ].
  - split.
    + intros e. reflexivity.
    + intros canonical_element n.
      unfold Aliases.get_aliases_of_canonical_element.
      destruct canonical_element as [x | s | c].
      * exact (lookup_aliases_of_single_binding_agree_variables name_eqb
                 (Name_var x) (Name_var 1%positive) n).
      * reflexivity.
      * reflexivity.
  - intros aliases Horder.
    destruct Horder as [Hfirst | Hfirst]; subst aliases;
      apply aliases_well_formed_b_iff; vm_compute; reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
