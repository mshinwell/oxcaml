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


(* Proofs of the statements of FlambdaStaticNamesOpenedSpec.v. Nothing
   here needs review.

   The renaming opened at two symbols moves a symbol as [r] does, then
   exchanges [relabel_symbol r n0] and [m]; a member of a list that is
   apart from the opening is moved by [r] to neither of the two, since
   [r] is one to one. The laws of a list of openings go by induction
   on the list, with the renaming general: one opening apart moves the
   two lists as [r] does, so the rest of the openings are apart at the
   renaming opened too. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaNominalSpec FlambdaStaticNamesSpec FlambdaStaticNamesProofs
  FlambdaExprStaticNamesSpec FlambdaExprStaticNamesProofs
  FlambdaStaticNamesOpenedSpec.
Import ListNotations.

(* ======================================================================== *)
(* One opening                                                              *)
(* ======================================================================== *)

(* The renaming opened at two symbols moves a symbol as [r] does, then
   exchanges [relabel_symbol r n0] and [m]. *)
Lemma relabel_symbol_opened_symbol (r : static_renaming) (n0 m s : symbol) :
  relabel_symbol (opened_symbol r n0 m) s
  = swap (relabel_symbol r n0) m (relabel_symbol r s).
Proof. unfold opened_symbol. rewrite relabel_symbol_compose. reflexivity. Qed.

(* The renaming opened at two code ids moves a code id as [r] does,
   then exchanges [relabel_code_id r n0] and [m]. *)
Lemma relabel_code_id_opened_code_id (r : static_renaming)
    (n0 m id : code_id) :
  relabel_code_id (opened_code_id r n0 m) id
  = swap (relabel_code_id r n0) m (relabel_code_id r id).
Proof.
  unfold opened_code_id. rewrite relabel_code_id_compose. reflexivity.
Qed.

Theorem opened_symbol_sends : opened_symbol_sends_statement.
Proof.
  intros r n0 m. rewrite relabel_symbol_opened_symbol. unfold swap.
  rewrite Pos.eqb_refl. reflexivity.
Qed.

Theorem opened_code_id_sends : opened_code_id_sends_statement.
Proof.
  intros r n0 m. rewrite relabel_code_id_opened_code_id. unfold swap.
  rewrite Pos.eqb_refl. reflexivity.
Qed.

Theorem opened_symbol_code_id : opened_symbol_code_id_statement.
Proof.
  intros r n0 m id. unfold opened_symbol.
  rewrite relabel_code_id_compose. reflexivity.
Qed.

Theorem opened_code_id_symbol : opened_code_id_symbol_statement.
Proof.
  intros r n0 m s. unfold opened_code_id.
  rewrite relabel_symbol_compose. reflexivity.
Qed.

Theorem opened_symbol_agrees : opened_symbol_agrees_statement.
Proof.
  intros r n0 m symbols Hn0 Hm s Hs.
  rewrite relabel_symbol_opened_symbol. unfold swap.
  rewrite relabel_symbol_eqb.
  destruct (Pos.eqb_spec s n0) as [-> | _]; [ contradiction | ].
  destruct (Pos.eqb_spec (relabel_symbol r s) m) as [Heq | _];
    [ | reflexivity ].
  exfalso. apply Hm. rewrite <- Heq. apply in_map. exact Hs.
Qed.

Theorem opened_code_id_agrees : opened_code_id_agrees_statement.
Proof.
  intros r n0 m code_ids Hn0 Hm id Hid.
  rewrite relabel_code_id_opened_code_id. unfold swap.
  rewrite relabel_code_id_eqb.
  destruct (Pos.eqb_spec id n0) as [-> | _]; [ contradiction | ].
  destruct (Pos.eqb_spec (relabel_code_id r id) m) as [Heq | _];
    [ | reflexivity ].
  exfalso. apply Hm. rewrite <- Heq. apply in_map. exact Hid.
Qed.

(* A function that fixes each member of a list maps no name outside
   the list into it. *)
Lemma not_in_map_fixed {A : Type} (f : A -> A) (l : list A) (a : A) :
  (∀ x : A, x ∈ l -> f x = x) -> a ∉ l -> a ∉ map f l.
Proof.
  intros Hfix Ha Hin. apply in_map_iff in Hin as (x & Hx & Hxin).
  rewrite (Hfix x Hxin) in Hx. subst x. contradiction.
Qed.

Theorem opened_symbol_fixes : opened_symbol_fixes_statement.
Proof.
  intros r n0 m symbols Hfix Hn0 Hm s Hs.
  rewrite (opened_symbol_agrees r n0 m symbols Hn0
             (not_in_map_fixed _ _ _ Hfix Hm) s Hs).
  exact (Hfix s Hs).
Qed.

Theorem opened_code_id_fixes : opened_code_id_fixes_statement.
Proof.
  intros r n0 m code_ids Hfix Hn0 Hm id Hid.
  rewrite (opened_code_id_agrees r n0 m code_ids Hn0
             (not_in_map_fixed _ _ _ Hfix Hm) id Hid).
  exact (Hfix id Hid).
Qed.

(* ======================================================================== *)
(* A list of openings                                                       *)
(* ======================================================================== *)

(* One opening apart from two lists at [r] gives a renaming that moves
   each member of the two lists as [r] does. *)
Lemma opened_agrees (r : static_renaming) (symbols : list symbol)
    (code_ids : list code_id) (step : static_opening) :
  opening_apart r symbols code_ids step ->
  (∀ s : symbol,
    s ∈ symbols -> relabel_symbol (opened r step) s = relabel_symbol r s)
  ∧ (∀ id : code_id,
      id ∈ code_ids ->
      relabel_code_id (opened r step) id = relabel_code_id r id).
Proof.
  destruct step as [n0 m | n0 m]; simpl; intros [Hn0 Hm];
    split; intros name Hin.
  - exact (opened_symbol_agrees r n0 m symbols Hn0 Hm name Hin).
  - exact (opened_symbol_code_id r n0 m name).
  - exact (opened_code_id_symbol r n0 m name).
  - exact (opened_code_id_agrees r n0 m code_ids Hn0 Hm name Hin).
Qed.

(* An opening apart from two lists at [r] is apart from them at each
   renaming that moves the members of the two lists as [r] does. *)
Lemma opening_apart_agree (r r' : static_renaming) (symbols : list symbol)
    (code_ids : list code_id) (step : static_opening) :
  (∀ s : symbol, s ∈ symbols -> relabel_symbol r' s = relabel_symbol r s) ->
  (∀ id : code_id,
    id ∈ code_ids -> relabel_code_id r' id = relabel_code_id r id) ->
  opening_apart r symbols code_ids step ->
  opening_apart r' symbols code_ids step.
Proof.
  intros Hsymbols Hids. destruct step as [n0 m | n0 m]; simpl.
  - rewrite (map_ext_in (relabel_symbol r') (relabel_symbol r) symbols
               Hsymbols).
    exact (fun Happart => Happart).
  - rewrite (map_ext_in (relabel_code_id r') (relabel_code_id r) code_ids
               Hids).
    exact (fun Happart => Happart).
Qed.

Theorem opened_all_agrees : opened_all_agrees_statement.
Proof.
  intros r symbols code_ids steps. revert r.
  induction steps as [ | step steps IH]; intros r Happart; simpl.
  - split; intros name _; reflexivity.
  - destruct (opened_agrees r symbols code_ids step
                (Happart step (or_introl eq_refl))) as [Hsymbols Hids].
    assert (Hrest : ∀ step' : static_opening,
      step' ∈ steps -> opening_apart (opened r step) symbols code_ids step').
    { intros step' Hin.
      apply (opening_apart_agree r _ _ _ _ Hsymbols Hids).
      apply Happart. right. exact Hin. }
    destruct (IH (opened r step) Hrest) as [IHsymbols IHids].
    split; intros name Hin.
    + rewrite (IHsymbols name Hin). exact (Hsymbols name Hin).
    + rewrite (IHids name Hin). exact (Hids name Hin).
Qed.

Theorem opened_all_fixes : opened_all_fixes_statement.
Proof.
  intros r symbols code_ids steps Hsymbols Hids Houtside.
  assert (Happart : ∀ step : static_opening,
    step ∈ steps -> opening_apart r symbols code_ids step).
  { intros step Hin. specialize (Houtside step Hin).
    destruct step as [n0 m | n0 m]; simpl in Houtside |- *;
      destruct Houtside as [Hn0 Hm]; split; try exact Hn0.
    - exact (not_in_map_fixed _ _ _ Hsymbols Hm).
    - exact (not_in_map_fixed _ _ _ Hids Hm). }
  destruct (opened_all_agrees r symbols code_ids steps Happart)
    as [Hagree_symbols Hagree_ids].
  split; intros name Hin.
  - rewrite (Hagree_symbols name Hin). exact (Hsymbols name Hin).
  - rewrite (Hagree_ids name Hin). exact (Hids name Hin).
Qed.

(* ======================================================================== *)
(* A term                                                                   *)
(* ======================================================================== *)

Theorem relabel_expr_opened_all : relabel_expr_opened_all_statement.
Proof.
  intros r steps e Happart.
  destruct (opened_all_agrees r _ _ steps Happart) as [Hsymbols Hids].
  exact (relabel_expr_extensional _ _ e Hsymbols Hids).
Qed.
