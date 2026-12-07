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


(* Proofs of the statements of FlambdaTypeRelabelSpec.v. Nothing here
   needs review.

   Each proof has the shape of its companion in
   FlambdaTypeRenameProofs.v: one induction over the grammar of types
   ([types_induction]), with the laws of the action on symbols, code
   ids, simples and values of FlambdaStaticNamesProofs.v at each
   leaf. The laws that hold one way for every renaming (well formed,
   the same type, the meaning) give the other way at the inverse
   renaming, which cancels the action. A lookup in a map whose keys
   are names relabelled is the lookup of the name relabelled back,
   because the action is one to one on names. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaNominalSpec
  FlambdaStaticNamesSpec FlambdaStaticNamesProofs
  FlambdaStaticNamesPrimitiveSpec FlambdaStaticNamesPrimitiveProofs
  FlambdaStaticNamesMachineProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaTypeWellFormedSpec FlambdaTypeWellFormedProofs FlambdaTypeEqualSpec
  FlambdaTypeEqualProofs FlambdaTypeRenameSpec FlambdaTypeRenameProofs
  FlambdaTypeRelabelSpec FlambdaTypeRelabelMeaningProofs.
Import ListNotations.

(* ======================================================================== *)
(* Maps that commute                                                        *)
(* ======================================================================== *)

(* Two maps one after the other give what two others give, where the
   functions agree so on each element. *)
Section Commute.

Context {A : Type}.

Lemma map_commutes_in (f g f' g' : A -> A) (l : list A) :
  (∀ a : A, a ∈ l -> f (g a) = g' (f' a)) ->
  map f (map g l) = map g' (map f' l).
Proof.
  intros Hcommutes. rewrite !map_map. apply map_ext_in. exact Hcommutes.
Qed.

Lemma or_unknown_map_commutes (f g f' g' : A -> A) (a : Or_unknown.t A) :
  (∀ x : A, a = Or_unknown.Known x -> f (g x) = g' (f' x)) ->
  or_unknown_map f (or_unknown_map g a)
  = or_unknown_map g' (or_unknown_map f' a).
Proof.
  destruct a as [x | ]; simpl; [ | reflexivity ].
  intros Hcommutes. rewrite (Hcommutes x eq_refl). reflexivity.
Qed.

Lemma or_bottom_map_commutes (f g f' g' : A -> A) (a : Or_bottom.t A) :
  (∀ x : A, a = Or_bottom.Ok x -> f (g x) = g' (f' x)) ->
  or_bottom_map f (or_bottom_map g a)
  = or_bottom_map g' (or_bottom_map f' a).
Proof.
  destruct a as [x | ]; simpl; [ | reflexivity ].
  intros Hcommutes. rewrite (Hcommutes x eq_refl). reflexivity.
Qed.

Lemma or_unknown_or_bottom_map_commutes (f g f' g' : A -> A)
    (a : or_unknown_or_bottom A) :
  (∀ x : A, a = Ok x -> f (g x) = g' (f' x)) ->
  or_unknown_or_bottom_map f (or_unknown_or_bottom_map g a)
  = or_unknown_or_bottom_map g' (or_unknown_or_bottom_map f' a).
Proof.
  destruct a as [ | x | ]; simpl; [ reflexivity | | reflexivity ].
  intros Hcommutes. rewrite (Hcommutes x eq_refl). reflexivity.
Qed.

Lemma keyed_map_values_commutes {K : Type} (f g f' g' : A -> A)
    (m : Keyed.finite_map K A) :
  (∀ (key : K) (a : A), (key, a) ∈ m -> f (g a) = g' (f' a)) ->
  Keyed.map_values f (Keyed.map_values g m)
  = Keyed.map_values g' (Keyed.map_values f' m).
Proof.
  intros Hcommutes. unfold Keyed.map_values. rewrite !map_map.
  apply map_ext_in. intros [key a] Hin. simpl.
  rewrite (Hcommutes key a Hin). reflexivity.
Qed.

End Commute.

(* ======================================================================== *)
(* A renaming that fixes every name                                         *)
(* ======================================================================== *)

Section Fixed.

Variable r : static_renaming.
Hypothesis Hsymbol : ∀ s : symbol, relabel_symbol r s = s.
Hypothesis Hcode_id : ∀ id : code_id, relabel_code_id r id = id.

Lemma relabel_name_fixed (n : name) : relabel_name r n = n.
Proof. destruct n; simpl; rewrite ?Hsymbol; reflexivity. Qed.

Lemma relabel_function_type_fixed (code : function_type) :
  relabel_function_type r code = code.
Proof.
  destruct code as [id]. unfold relabel_function_type. simpl.
  rewrite Hcode_id. reflexivity.
Qed.

Lemma relabel_descr_fixed {head : Type} (relabel_head : head -> head)
    (ty : type_descr head) :
  (∀ h : head, ty = Ok (No_alias h) -> relabel_head h = h) ->
  relabel_descr r relabel_head ty = ty.
Proof.
  intros Hhead. apply or_unknown_or_bottom_map_fixes. intros [h | s] Hty.
  - rewrite (Hhead h Hty). reflexivity.
  - rewrite relabel_simple_fixed; [ reflexivity | exact Hsymbol ].
Qed.

Lemma relabel_block_case_fixed (case : row_like_block_case) :
  P_block_case (fun t => relabel_type r t = t)
    (fun extension => relabel_env_extension r extension = extension)
    case ->
  relabel_block_case (relabel_type r) (relabel_env_extension r) case
  = case.
Proof.
  destruct case as [maps_to index extension]. unfold relabel_block_case.
  simpl. intros [Htypes Hextension]. simpl in Htypes, Hextension.
  rewrite (map_fixes _ _ Htypes), Hextension. reflexivity.
Qed.

Lemma relabel_type_fixed_all :
  (∀ t : flambda_type, relabel_type r t = t)
  ∧ (∀ head : head_of_kind_value, relabel_head_of_kind_value r head = head)
  ∧ (∀ head : head_of_kind_value_non_null,
      relabel_head_of_kind_value_non_null r head = head)
  ∧ (∀ blocks : row_like_for_blocks,
      relabel_row_like_for_blocks r blocks = blocks)
  ∧ (∀ closures : row_like_for_closures,
      relabel_row_like_for_closures r closures = closures)
  ∧ (∀ entry : closures_entry, relabel_closures_entry r entry = entry)
  ∧ (∀ extension : env_extension,
      relabel_env_extension r extension = extension).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead. simpl. rewrite relabel_descr_fixed; [ reflexivity | ].
    intros h ->. exact Hhead.
  - (* Type_naked_immediate *)
    intros ty. simpl. rewrite relabel_descr_fixed; [ reflexivity | ].
    intros [numbers relations] _.
    unfold relabel_head_of_kind_naked_immediate. simpl.
    rewrite map_fixes; [ reflexivity | ].
    intros [relation n] _. simpl. rewrite relabel_name_fixed. reflexivity.
  - intros k ty. simpl. rewrite relabel_descr_fixed; reflexivity.
  - intros ty. simpl. rewrite relabel_descr_fixed; reflexivity.
  - intros ty. simpl. rewrite relabel_descr_fixed; reflexivity.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null. simpl.
    rewrite or_unknown_or_bottom_map_fixes; [ reflexivity | ].
    intros h ->. exact Hnon_null.
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions. simpl.
    rewrite (or_unknown_map_fixes (relabel_type r) immediates),
      (or_unknown_map_fixes (relabel_row_like_for_blocks r) blocks).
    + destruct extensions as [ | when_immediate when_block];
        [ reflexivity | ].
      destruct Hextensions as [-> ->]. reflexivity.
    + intros row ->. exact Hblocks.
    + intros ty ->. exact Himmediates.
  - (* Mutable_block *)
    reflexivity.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents. simpl. rewrite Hcontents.
    reflexivity.
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures. simpl. rewrite Hclosures.
    reflexivity.
  - (* String *)
    reflexivity.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother. simpl.
    rewrite keyed_map_values_fixes, or_bottom_map_fixes; [ reflexivity | | ].
    + intros case ->. exact (relabel_block_case_fixed case Hother).
    + intros tag case Hin. apply or_unknown_map_fixes. intros case' ->.
      exact (relabel_block_case_fixed case' (Hknown tag case' Hin)).
  - (* Row_like_for_closures *)
    intros known_closures Hknown. simpl.
    rewrite map_values_fixes; [ reflexivity | ].
    intros slot [entry index extension] Hin.
    destruct (Hknown slot _ Hin) as [Hentry Hextension].
    simpl in Hentry, Hextension. unfold relabel_closures_case. simpl.
    rewrite Hentry, Hextension. reflexivity.
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosures Hslots.
    simpl.
    rewrite (map_values_fixes _ closure_types Hclosures),
      (map_values_fixes _ value_slot_types Hslots), map_values_fixes;
      [ reflexivity | ].
    intros g code _. apply or_unknown_map_fixes. intros code' _.
    apply relabel_function_type_fixed.
  - (* Env_extension *)
    intros equations Htypes. simpl. rewrite map_fixes; [ reflexivity | ].
    intros [n ty] Hin. simpl.
    rewrite relabel_name_fixed, (Htypes n ty Hin). reflexivity.
Qed.

End Fixed.

(* ======================================================================== *)
(* The composition                                                          *)
(* ======================================================================== *)

Section Compose.

Variables second first : static_renaming.

Local Abbreviation both := (compose_static_renaming second first).

Lemma relabel_name_compose (n : name) :
  relabel_name both n = relabel_name second (relabel_name first n).
Proof. destruct n; simpl; rewrite ?relabel_symbol_compose; reflexivity. Qed.

Lemma relabel_function_type_compose (code : function_type) :
  relabel_function_type both code
  = relabel_function_type second (relabel_function_type first code).
Proof.
  destruct code as [id]. unfold relabel_function_type. simpl.
  rewrite relabel_code_id_compose. reflexivity.
Qed.

Lemma relabel_descr_compose {head : Type} (f g h : head -> head)
    (ty : type_descr head) :
  (∀ x : head, ty = Ok (No_alias x) -> f x = g (h x)) ->
  relabel_descr both f ty
  = relabel_descr second g (relabel_descr first h ty).
Proof.
  intros Hhead. apply or_unknown_or_bottom_map_factors. intros [x | s] Hty.
  - rewrite (Hhead x Hty). reflexivity.
  - rewrite relabel_simple_compose. reflexivity.
Qed.

Lemma relabel_block_case_compose (case : row_like_block_case) :
  P_block_case
    (fun t => relabel_type both t = relabel_type second (relabel_type first t))
    (fun extension =>
       relabel_env_extension both extension
       = relabel_env_extension second (relabel_env_extension first extension))
    case ->
  relabel_block_case (relabel_type both) (relabel_env_extension both) case
  = relabel_block_case (relabel_type second) (relabel_env_extension second)
      (relabel_block_case (relabel_type first) (relabel_env_extension first)
         case).
Proof.
  destruct case as [maps_to index extension]. unfold relabel_block_case.
  simpl. intros [Htypes Hextension]. simpl in Htypes, Hextension.
  rewrite (map_factors _ (relabel_type second) (relabel_type first) maps_to
             Htypes), Hextension.
  reflexivity.
Qed.

Lemma relabel_type_compose_all :
  (∀ t : flambda_type,
    relabel_type both t = relabel_type second (relabel_type first t))
  ∧ (∀ head : head_of_kind_value,
      relabel_head_of_kind_value both head
      = relabel_head_of_kind_value second
          (relabel_head_of_kind_value first head))
  ∧ (∀ head : head_of_kind_value_non_null,
      relabel_head_of_kind_value_non_null both head
      = relabel_head_of_kind_value_non_null second
          (relabel_head_of_kind_value_non_null first head))
  ∧ (∀ blocks : row_like_for_blocks,
      relabel_row_like_for_blocks both blocks
      = relabel_row_like_for_blocks second
          (relabel_row_like_for_blocks first blocks))
  ∧ (∀ closures : row_like_for_closures,
      relabel_row_like_for_closures both closures
      = relabel_row_like_for_closures second
          (relabel_row_like_for_closures first closures))
  ∧ (∀ entry : closures_entry,
      relabel_closures_entry both entry
      = relabel_closures_entry second (relabel_closures_entry first entry))
  ∧ (∀ extension : env_extension,
      relabel_env_extension both extension
      = relabel_env_extension second (relabel_env_extension first extension)).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead. simpl.
    rewrite (relabel_descr_compose _ (relabel_head_of_kind_value second)
               (relabel_head_of_kind_value first) ty);
      [ reflexivity | ].
    intros h ->. exact Hhead.
  - (* Type_naked_immediate *)
    intros ty. simpl.
    rewrite (relabel_descr_compose _
               (relabel_head_of_kind_naked_immediate second)
               (relabel_head_of_kind_naked_immediate first) ty);
      [ reflexivity | ].
    intros [numbers relations] _.
    unfold relabel_head_of_kind_naked_immediate. simpl. f_equal.
    apply map_factors. intros [relation n] _. simpl.
    rewrite relabel_name_compose. reflexivity.
  - intros k ty. simpl.
    rewrite (relabel_descr_compose _ (fun numbers => numbers)
               (fun numbers => numbers) ty);
      reflexivity.
  - intros ty. simpl.
    rewrite (relabel_descr_compose _ (fun head => head) (fun head => head)
               ty);
      reflexivity.
  - intros ty. simpl.
    rewrite (relabel_descr_compose _ (fun head => head) (fun head => head)
               ty);
      reflexivity.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null. simpl.
    rewrite (or_unknown_or_bottom_map_factors _
               (relabel_head_of_kind_value_non_null second)
               (relabel_head_of_kind_value_non_null first) non_null);
      [ reflexivity | ].
    intros h ->. exact Hnon_null.
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions. simpl.
    rewrite (or_unknown_map_factors _ (relabel_type second)
               (relabel_type first) immediates),
      (or_unknown_map_factors _ (relabel_row_like_for_blocks second)
         (relabel_row_like_for_blocks first) blocks).
    + destruct extensions as [ | when_immediate when_block];
        [ reflexivity | ].
      destruct Hextensions as [-> ->]. reflexivity.
    + intros row ->. exact Hblocks.
    + intros ty ->. exact Himmediates.
  - (* Mutable_block *)
    reflexivity.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents. simpl. rewrite Hcontents.
    reflexivity.
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures. simpl. rewrite Hclosures.
    reflexivity.
  - (* String *)
    reflexivity.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother. simpl.
    rewrite
      (keyed_map_values_factors _
         (or_unknown_map
            (relabel_block_case (relabel_type second)
               (relabel_env_extension second)))
         (or_unknown_map
            (relabel_block_case (relabel_type first)
               (relabel_env_extension first)))
         known_tags),
      (or_bottom_map_factors _
         (relabel_block_case (relabel_type second)
            (relabel_env_extension second))
         (relabel_block_case (relabel_type first)
            (relabel_env_extension first))
         other_tags);
      [ reflexivity | | ].
    + intros case ->. exact (relabel_block_case_compose case Hother).
    + intros tag case Hin. apply or_unknown_map_factors. intros case' ->.
      exact (relabel_block_case_compose case' (Hknown tag case' Hin)).
  - (* Row_like_for_closures *)
    intros known_closures Hknown. simpl.
    rewrite
      (map_values_factors _
         (relabel_closures_case (relabel_closures_entry second)
            (relabel_env_extension second))
         (relabel_closures_case (relabel_closures_entry first)
            (relabel_env_extension first))
         known_closures);
      [ reflexivity | ].
    intros slot [entry index extension] Hin.
    destruct (Hknown slot _ Hin) as [Hentry Hextension].
    simpl in Hentry, Hextension. unfold relabel_closures_case. simpl.
    rewrite Hentry, Hextension. reflexivity.
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosures Hslots.
    simpl.
    rewrite
      (map_values_factors _ (relabel_type second) (relabel_type first)
         closure_types Hclosures),
      (map_values_factors _ (relabel_type second) (relabel_type first)
         value_slot_types Hslots),
      (map_values_factors _
         (or_unknown_map (relabel_function_type second))
         (or_unknown_map (relabel_function_type first)) function_types);
      [ reflexivity | ].
    intros g code _. apply or_unknown_map_factors. intros code' _.
    apply relabel_function_type_compose.
  - (* Env_extension *)
    intros equations Htypes. simpl. f_equal.
    apply map_factors. intros [n ty] Hin. simpl.
    rewrite relabel_name_compose, (Htypes n ty Hin). reflexivity.
Qed.

End Compose.

(* ======================================================================== *)
(* The laws of an action                                                    *)
(* ======================================================================== *)

Theorem relabel_type_identity : relabel_type_identity_statement.
Proof.
  destruct (relabel_type_fixed_all identity_static_renaming
              (fun s => eq_refl) (fun id => eq_refl))
    as [Htype [_ [_ [_ [_ [_ Hextension]]]]]].
  split; assumption.
Qed.

Theorem relabel_type_compose : relabel_type_compose_statement.
Proof.
  split.
  - intros second first. exact (proj1 (relabel_type_compose_all second first)).
  - intros second first.
    destruct (relabel_type_compose_all second first)
      as [_ [_ [_ [_ [_ [_ Hextension]]]]]].
    exact Hextension.
Qed.

Theorem relabel_type_inverse : relabel_type_inverse_statement.
Proof.
  split; intros r x;
    destruct (inverse_after_fixes r) as [Hsymbol Hcode_id];
    destruct (after_inverse_fixes r) as [Hsymbol' Hcode_id'];
    destruct (relabel_type_fixed_all _ Hsymbol Hcode_id)
      as [Htype [_ [_ [_ [_ [_ Hextension]]]]]];
    destruct (relabel_type_fixed_all _ Hsymbol' Hcode_id')
      as [Htype' [_ [_ [_ [_ [_ Hextension']]]]]].
  - rewrite <- !(proj1 relabel_type_compose).
    split; [ apply Htype | apply Htype' ].
  - rewrite <- !(proj2 relabel_type_compose).
    split; [ apply Hextension | apply Hextension' ].
Qed.

(* ======================================================================== *)
(* The action commutes with the renaming of variables                       *)
(* ======================================================================== *)

Section Rename.

Variables (r : static_renaming) (rho : renaming).

Lemma relabel_rename_name (n : name) :
  relabel_name r (rename_name rho n) = rename_name rho (relabel_name r n).
Proof. destruct n; reflexivity. Qed.

Lemma relabel_rename_descr {head : Type} (f g f' g' : head -> head)
    (ty : type_descr head) :
  (∀ h : head, ty = Ok (No_alias h) -> f (g h) = g' (f' h)) ->
  relabel_descr r f (rename_descr rho g ty)
  = rename_descr rho g' (relabel_descr r f' ty).
Proof.
  intros Hhead. apply or_unknown_or_bottom_map_commutes. intros [h | s] Hty.
  - rewrite (Hhead h Hty). reflexivity.
  - rewrite relabel_rename_simple. reflexivity.
Qed.

Let type_commutes (t : flambda_type) : Prop :=
  relabel_type r (rename_type rho t) = rename_type rho (relabel_type r t).

Let extension_commutes (extension : env_extension) : Prop :=
  relabel_env_extension r (rename_env_extension rho extension)
  = rename_env_extension rho (relabel_env_extension r extension).

Lemma relabel_rename_block_case (case : row_like_block_case) :
  P_block_case type_commutes extension_commutes case ->
  relabel_block_case (relabel_type r) (relabel_env_extension r)
    (rename_block_case (rename_type rho) (rename_env_extension rho) case)
  = rename_block_case (rename_type rho) (rename_env_extension rho)
      (relabel_block_case (relabel_type r) (relabel_env_extension r) case).
Proof.
  destruct case as [maps_to index extension].
  unfold relabel_block_case, rename_block_case. simpl.
  intros [Htypes Hextension]. simpl in Htypes, Hextension.
  rewrite (map_commutes_in _ _ _ _ maps_to Htypes), Hextension.
  reflexivity.
Qed.

Lemma relabel_rename_type_all :
  (∀ t : flambda_type, type_commutes t)
  ∧ (∀ head : head_of_kind_value,
      relabel_head_of_kind_value r (rename_head_of_kind_value rho head)
      = rename_head_of_kind_value rho (relabel_head_of_kind_value r head))
  ∧ (∀ head : head_of_kind_value_non_null,
      relabel_head_of_kind_value_non_null r
        (rename_head_of_kind_value_non_null rho head)
      = rename_head_of_kind_value_non_null rho
          (relabel_head_of_kind_value_non_null r head))
  ∧ (∀ blocks : row_like_for_blocks,
      relabel_row_like_for_blocks r (rename_row_like_for_blocks rho blocks)
      = rename_row_like_for_blocks rho (relabel_row_like_for_blocks r blocks))
  ∧ (∀ closures : row_like_for_closures,
      relabel_row_like_for_closures r
        (rename_row_like_for_closures rho closures)
      = rename_row_like_for_closures rho
          (relabel_row_like_for_closures r closures))
  ∧ (∀ entry : closures_entry,
      relabel_closures_entry r (rename_closures_entry rho entry)
      = rename_closures_entry rho (relabel_closures_entry r entry))
  ∧ (∀ extension : env_extension, extension_commutes extension).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead. unfold type_commutes. simpl.
    f_equal. apply relabel_rename_descr. intros h ->. exact Hhead.
  - (* Type_naked_immediate *)
    intros ty. unfold type_commutes. simpl.
    f_equal. apply relabel_rename_descr. intros [numbers relations] _.
    unfold relabel_head_of_kind_naked_immediate,
      rename_head_of_kind_naked_immediate.
    simpl. f_equal. apply map_commutes_in. intros [relation n] _. simpl.
    rewrite relabel_rename_name. reflexivity.
  - intros k ty. unfold type_commutes. simpl.
    f_equal. apply relabel_rename_descr. reflexivity.
  - intros ty. unfold type_commutes. simpl.
    f_equal. apply relabel_rename_descr. reflexivity.
  - intros ty. unfold type_commutes. simpl.
    f_equal. apply relabel_rename_descr. reflexivity.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null. simpl. f_equal.
    apply or_unknown_or_bottom_map_commutes. intros h ->. exact Hnon_null.
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions. simpl.
    assert (Himmediates' :
      or_unknown_map (relabel_type r) (or_unknown_map (rename_type rho)
        immediates)
      = or_unknown_map (rename_type rho) (or_unknown_map (relabel_type r)
          immediates)).
    { apply or_unknown_map_commutes. intros ty ->. exact Himmediates. }
    assert (Hblocks' :
      or_unknown_map (relabel_row_like_for_blocks r)
        (or_unknown_map (rename_row_like_for_blocks rho) blocks)
      = or_unknown_map (rename_row_like_for_blocks rho)
          (or_unknown_map (relabel_row_like_for_blocks r) blocks)).
    { apply or_unknown_map_commutes. intros row ->. exact Hblocks. }
    rewrite Himmediates', Hblocks'.
    destruct extensions as [ | when_immediate when_block]; [ reflexivity | ].
    destruct Hextensions as [Himmediate Hblock].
    unfold extension_commutes in Himmediate, Hblock.
    rewrite Himmediate, Hblock. reflexivity.
  - (* Mutable_block *)
    reflexivity.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents. simpl. rewrite Hcontents.
    reflexivity.
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures. simpl. rewrite Hclosures.
    reflexivity.
  - (* String *)
    reflexivity.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother. simpl. f_equal.
    + apply keyed_map_values_commutes. intros tag case Hin.
      apply or_unknown_map_commutes. intros case' ->.
      exact (relabel_rename_block_case case' (Hknown tag case' Hin)).
    + apply or_bottom_map_commutes. intros case ->.
      exact (relabel_rename_block_case case Hother).
  - (* Row_like_for_closures *)
    intros known_closures Hknown. simpl. f_equal.
    apply keyed_map_values_commutes.
    intros slot [entry index extension] Hin.
    destruct (Hknown slot _ Hin) as [Hentry Hextension].
    simpl in Hentry, Hextension.
    unfold relabel_closures_case, rename_closures_case. simpl.
    rewrite Hentry, Hextension. reflexivity.
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosures Hslots.
    simpl. f_equal; apply keyed_map_values_commutes; assumption.
  - (* Env_extension *)
    intros equations Htypes. unfold extension_commutes. simpl. f_equal.
    apply map_commutes_in. intros [n ty] Hin. simpl.
    rewrite relabel_rename_name, (Htypes n ty Hin). reflexivity.
Qed.

End Rename.

Theorem relabel_rename_type : relabel_rename_type_statement.
Proof.
  split.
  - intros r rho. exact (proj1 (relabel_rename_type_all r rho)).
  - intros r rho.
    destruct (relabel_rename_type_all r rho)
      as [_ [_ [_ [_ [_ [_ Hextension]]]]]].
    exact Hextension.
Qed.

(* ======================================================================== *)
(* The kind and the free names of a type relabelled                         *)
(* ======================================================================== *)

Lemma kind_relabelled (r : static_renaming) (t : flambda_type) :
  kind (relabel_type r t) = kind t.
Proof. destruct t; reflexivity. Qed.

Section Relabelled_names.

Variable r : static_renaming.

Lemma free_names_of_simple_relabelled (s : simple) :
  free_names_of_simple (relabel_simple r s)
  = map (relabel_name r) (free_names_of_simple s).
Proof. destruct s; reflexivity. Qed.

(* The variables that hold the results of primitives are kept. *)
Lemma free_names_of_option_relabelled (x : option variable) :
  map (relabel_name r) (free_names_of_option x) = free_names_of_option x.
Proof. destruct x; reflexivity. Qed.

Lemma free_names_of_descr_relabelled {head : Type}
    (free_names_of_head : head -> list name) (relabel_head : head -> head)
    (ty : type_descr head) :
  (∀ h : head,
    ty = Ok (No_alias h) ->
    free_names_of_head (relabel_head h)
    = map (relabel_name r) (free_names_of_head h)) ->
  free_names_of_descr free_names_of_head (relabel_descr r relabel_head ty)
  = map (relabel_name r) (free_names_of_descr free_names_of_head ty).
Proof.
  destruct ty as [ | [h | s] | ]; simpl; intros Hhead;
    [ reflexivity | exact (Hhead h eq_refl)
    | apply free_names_of_simple_relabelled | reflexivity ].
Qed.

Let type_relabelled (t : flambda_type) : Prop :=
  free_names (relabel_type r t) = map (relabel_name r) (free_names t).

Let extension_relabelled (extension : env_extension) : Prop :=
  free_names_of_env_extension (relabel_env_extension r extension)
  = map (relabel_name r) (free_names_of_env_extension extension).

Lemma free_names_of_block_case_relabelled (case : row_like_block_case) :
  P_block_case type_relabelled extension_relabelled case ->
  free_names_of_block_case free_names free_names_of_env_extension
    (relabel_block_case (relabel_type r) (relabel_env_extension r) case)
  = map (relabel_name r)
      (free_names_of_block_case free_names free_names_of_env_extension case).
Proof.
  destruct case as [maps_to index extension].
  unfold relabel_block_case, free_names_of_block_case. simpl.
  intros [Htypes Hextension]. simpl in Htypes, Hextension.
  rewrite map_app, flat_map_map', map_flat_map', Hextension. f_equal.
  apply flat_map_ext_in'. exact Htypes.
Qed.

Lemma free_names_relabelled_all :
  (∀ t : flambda_type, type_relabelled t)
  ∧ (∀ head : head_of_kind_value,
      free_names_of_head_of_kind_value (relabel_head_of_kind_value r head)
      = map (relabel_name r) (free_names_of_head_of_kind_value head))
  ∧ (∀ head : head_of_kind_value_non_null,
      free_names_of_head_of_kind_value_non_null
        (relabel_head_of_kind_value_non_null r head)
      = map (relabel_name r)
          (free_names_of_head_of_kind_value_non_null head))
  ∧ (∀ blocks : row_like_for_blocks,
      free_names_of_row_like_for_blocks
        (relabel_row_like_for_blocks r blocks)
      = map (relabel_name r) (free_names_of_row_like_for_blocks blocks))
  ∧ (∀ closures : row_like_for_closures,
      free_names_of_row_like_for_closures
        (relabel_row_like_for_closures r closures)
      = map (relabel_name r) (free_names_of_row_like_for_closures closures))
  ∧ (∀ entry : closures_entry,
      free_names_of_closures_entry (relabel_closures_entry r entry)
      = map (relabel_name r) (free_names_of_closures_entry entry))
  ∧ (∀ extension : env_extension, extension_relabelled extension).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead. unfold type_relabelled. simpl.
    apply free_names_of_descr_relabelled. intros h ->. exact Hhead.
  - (* Type_naked_immediate *)
    intros ty. unfold type_relabelled. simpl.
    apply free_names_of_descr_relabelled. intros [numbers relations] _.
    unfold free_names_of_naked_immediate. simpl. rewrite !map_map.
    reflexivity.
  - intros k ty. unfold type_relabelled. simpl.
    apply free_names_of_descr_relabelled. reflexivity.
  - intros ty. unfold type_relabelled. simpl.
    apply free_names_of_descr_relabelled. reflexivity.
  - intros ty. unfold type_relabelled. simpl.
    apply free_names_of_descr_relabelled. reflexivity.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null.
    destruct non_null as [ | head | ], is_null as [ | x]; simpl;
      rewrite ?map_app, ?Hnon_null, ?free_names_of_option_relabelled;
      reflexivity.
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions.
    destruct extensions as [ | when_immediate when_block].
    + destruct immediates as [ty | ], blocks as [row | ]; simpl;
        rewrite ?map_app, ?free_names_of_option_relabelled, ?Himmediates,
          ?Hblocks;
        reflexivity.
    + destruct Hextensions as [Himmediate Hblock].
      destruct immediates as [ty | ], blocks as [row | ]; simpl;
        rewrite ?map_app, ?free_names_of_option_relabelled, ?Himmediates,
          ?Hblocks, Himmediate, Hblock;
        reflexivity.
  - (* Mutable_block *)
    reflexivity.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents. exact Hcontents.
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures. exact Hclosures.
  - (* String *)
    reflexivity.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother. simpl.
    unfold Keyed.map_values.
    rewrite map_app, flat_map_map', map_flat_map'. f_equal.
    + apply flat_map_ext_in'. intros [tag [case | ]] Hin; simpl;
        [ | reflexivity ].
      exact (free_names_of_block_case_relabelled case (Hknown tag case Hin)).
    + destruct other_tags as [case | ]; simpl; [ | reflexivity ].
      exact (free_names_of_block_case_relabelled case Hother).
  - (* Row_like_for_closures *)
    intros known_closures Hknown. simpl. unfold map_values.
    rewrite flat_map_map', map_flat_map'. apply flat_map_ext_in'.
    intros [slot [entry index extension]] Hin.
    destruct (Hknown slot _ Hin) as [Hentry Hextension].
    simpl in Hentry, Hextension. simpl.
    rewrite map_app, Hentry, Hextension. reflexivity.
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosures Hslots.
    simpl. unfold map_values.
    rewrite !flat_map_map', map_app, !map_flat_map'. f_equal;
      apply flat_map_ext_in'; intros [slot ty] Hin; simpl;
      [ exact (Hclosures slot ty Hin) | exact (Hslots slot ty Hin) ].
  - (* Env_extension *)
    intros equations Htypes. unfold extension_relabelled. simpl.
    rewrite flat_map_map', map_flat_map'. apply flat_map_ext_in'.
    intros [n ty] Hin. simpl. rewrite (Htypes n ty Hin). reflexivity.
Qed.

End Relabelled_names.

(* A name relabelled has the variables of the name. *)
Lemma free_variables_of_name_relabelled (r : static_renaming) (n : name) :
  free_variables_of_name (relabel_name r n) = free_variables_of_name n.
Proof. destruct n; reflexivity. Qed.

Lemma flat_map_variables_relabelled (r : static_renaming)
    (names : list name) :
  flat_map free_variables_of_name (map (relabel_name r) names)
  = flat_map free_variables_of_name names.
Proof.
  rewrite flat_map_map'. apply flat_map_ext_in'.
  intros n _. apply free_variables_of_name_relabelled.
Qed.

Theorem free_variables_relabel_type : free_variables_relabel_type_statement.
Proof.
  split.
  - intros r t.
    rewrite !(proj1 free_names_variables),
      (proj1 (free_names_relabelled_all r)).
    apply flat_map_variables_relabelled.
  - intros r extension.
    destruct (free_names_relabelled_all r)
      as [_ [_ [_ [_ [_ [_ Hextension]]]]]].
    rewrite !(proj2 free_names_variables), Hextension.
    apply flat_map_variables_relabelled.
Qed.

Theorem free_names_relabel_type : free_names_relabel_type_statement.
Proof.
  split.
  - intros r t. exact (proj1 (free_names_relabelled_all r) t).
  - intros r extension.
    destruct (free_names_relabelled_all r)
      as [_ [_ [_ [_ [_ [_ Hextension]]]]]].
    exact (Hextension extension).
Qed.

(* ======================================================================== *)
(* The aliases of a type relabelled                                         *)
(* ======================================================================== *)

Section Relabelled_aliases.

Variable r : static_renaming.

Let relabel_alias (alias : simple * flambda_kind) : simple * flambda_kind :=
  (relabel_simple r (fst alias), snd alias).

(* The variables that hold the results of primitives are kept. *)
Lemma aliases_of_relation_relabelled (x : option variable) :
  map relabel_alias (aliases_of_relation x) = aliases_of_relation x.
Proof. destruct x; reflexivity. Qed.

Lemma aliases_of_descr_relabelled {head : Type} (k : flambda_kind)
    (aliases_of_head : head -> list (simple * flambda_kind))
    (relabel_head : head -> head) (ty : type_descr head) :
  (∀ h : head,
    ty = Ok (No_alias h) ->
    aliases_of_head (relabel_head h) = map relabel_alias (aliases_of_head h)) ->
  aliases_of_descr k aliases_of_head (relabel_descr r relabel_head ty)
  = map relabel_alias (aliases_of_descr k aliases_of_head ty).
Proof.
  destruct ty as [ | [h | s] | ]; simpl; intros Hhead;
    [ reflexivity | exact (Hhead h eq_refl) | reflexivity | reflexivity ].
Qed.

Let type_relabelled (t : flambda_type) : Prop :=
  aliases_with_kinds (relabel_type r t)
  = map relabel_alias (aliases_with_kinds t).

Let extension_relabelled (extension : env_extension) : Prop :=
  aliases_of_env_extension (relabel_env_extension r extension)
  = map relabel_alias (aliases_of_env_extension extension).

Lemma aliases_of_block_case_relabelled (case : row_like_block_case) :
  P_block_case type_relabelled extension_relabelled case ->
  aliases_of_block_case aliases_with_kinds aliases_of_env_extension
    (relabel_block_case (relabel_type r) (relabel_env_extension r) case)
  = map relabel_alias
      (aliases_of_block_case aliases_with_kinds aliases_of_env_extension
         case).
Proof.
  destruct case as [maps_to index extension].
  unfold relabel_block_case, aliases_of_block_case. simpl.
  intros [Htypes Hextension]. simpl in Htypes, Hextension.
  rewrite map_app, flat_map_map', map_flat_map', Hextension. f_equal.
  apply flat_map_ext_in'. exact Htypes.
Qed.

Lemma aliases_relabelled_all :
  (∀ t : flambda_type, type_relabelled t)
  ∧ (∀ head : head_of_kind_value,
      aliases_of_head_of_kind_value (relabel_head_of_kind_value r head)
      = map relabel_alias (aliases_of_head_of_kind_value head))
  ∧ (∀ head : head_of_kind_value_non_null,
      aliases_of_head_of_kind_value_non_null
        (relabel_head_of_kind_value_non_null r head)
      = map relabel_alias (aliases_of_head_of_kind_value_non_null head))
  ∧ (∀ blocks : row_like_for_blocks,
      aliases_of_row_like_for_blocks (relabel_row_like_for_blocks r blocks)
      = map relabel_alias (aliases_of_row_like_for_blocks blocks))
  ∧ (∀ closures : row_like_for_closures,
      aliases_of_row_like_for_closures
        (relabel_row_like_for_closures r closures)
      = map relabel_alias (aliases_of_row_like_for_closures closures))
  ∧ (∀ entry : closures_entry,
      aliases_of_closures_entry (relabel_closures_entry r entry)
      = map relabel_alias (aliases_of_closures_entry entry))
  ∧ (∀ extension : env_extension, extension_relabelled extension).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead. unfold type_relabelled. simpl.
    apply aliases_of_descr_relabelled. intros h ->. exact Hhead.
  - intros ty. unfold type_relabelled. simpl.
    apply aliases_of_descr_relabelled. reflexivity.
  - intros k ty. unfold type_relabelled. simpl.
    apply aliases_of_descr_relabelled. reflexivity.
  - intros ty. unfold type_relabelled. simpl.
    apply aliases_of_descr_relabelled. reflexivity.
  - intros ty. unfold type_relabelled. simpl.
    apply aliases_of_descr_relabelled. reflexivity.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null.
    destruct non_null as [ | head | ], is_null as [ | x]; simpl;
      rewrite ?map_app, ?Hnon_null, ?aliases_of_relation_relabelled;
      reflexivity.
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions.
    destruct extensions as [ | when_immediate when_block].
    + destruct immediates as [ty | ], blocks as [row | ]; simpl;
        rewrite ?map_app, ?aliases_of_relation_relabelled, ?Himmediates,
          ?Hblocks;
        reflexivity.
    + destruct Hextensions as [Himmediate Hblock].
      destruct immediates as [ty | ], blocks as [row | ]; simpl;
        rewrite ?map_app, ?aliases_of_relation_relabelled, ?Himmediates,
          ?Hblocks, Himmediate, Hblock;
        reflexivity.
  - (* Mutable_block *)
    reflexivity.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents. exact Hcontents.
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures. exact Hclosures.
  - (* String *)
    reflexivity.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother. simpl.
    unfold Keyed.map_values.
    rewrite map_app, flat_map_map', map_flat_map'. f_equal.
    + apply flat_map_ext_in'. intros [tag [case | ]] Hin; simpl;
        [ | reflexivity ].
      exact (aliases_of_block_case_relabelled case (Hknown tag case Hin)).
    + destruct other_tags as [case | ]; simpl; [ | reflexivity ].
      exact (aliases_of_block_case_relabelled case Hother).
  - (* Row_like_for_closures *)
    intros known_closures Hknown. simpl. unfold map_values.
    rewrite flat_map_map', map_flat_map'. apply flat_map_ext_in'.
    intros [slot [entry index extension]] Hin.
    destruct (Hknown slot _ Hin) as [Hentry Hextension].
    simpl in Hentry, Hextension. simpl.
    rewrite map_app, Hentry, Hextension. reflexivity.
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosures Hslots.
    simpl. unfold map_values.
    rewrite !flat_map_map', map_app, !map_flat_map'. f_equal;
      apply flat_map_ext_in'; intros [slot ty] Hin; simpl;
      [ exact (Hclosures slot ty Hin) | exact (Hslots slot ty Hin) ].
  - (* Env_extension *)
    intros equations Htypes. unfold extension_relabelled. simpl.
    rewrite flat_map_map', map_flat_map'. apply flat_map_ext_in'.
    intros [n ty] Hin. simpl. exact (Htypes n ty Hin).
Qed.

End Relabelled_aliases.

Theorem aliases_with_kinds_relabel_type :
  aliases_with_kinds_relabel_type_statement.
Proof.
  split.
  - intros r t. exact (proj1 (aliases_relabelled_all r) t).
  - intros r extension.
    destruct (aliases_relabelled_all r)
      as [_ [_ [_ [_ [_ [_ Hextension]]]]]].
    exact (Hextension extension).
Qed.

(* ======================================================================== *)
(* The names of the equations of a type relabelled                          *)
(* ======================================================================== *)

Section Relabelled_equation_names.

Variable r : static_renaming.

Let relabel_equation (equation : name * flambda_kind) : name * flambda_kind :=
  (relabel_name r (fst equation), snd equation).

Let type_relabelled (t : flambda_type) : Prop :=
  equation_names_with_kinds (relabel_type r t)
  = map relabel_equation (equation_names_with_kinds t).

Let extension_relabelled (extension : env_extension) : Prop :=
  equation_names_of_env_extension (relabel_env_extension r extension)
  = map relabel_equation (equation_names_of_env_extension extension).

Lemma equation_names_of_block_case_relabelled (case : row_like_block_case) :
  P_block_case type_relabelled extension_relabelled case ->
  equation_names_of_block_case equation_names_with_kinds
    equation_names_of_env_extension
    (relabel_block_case (relabel_type r) (relabel_env_extension r) case)
  = map relabel_equation
      (equation_names_of_block_case equation_names_with_kinds
         equation_names_of_env_extension case).
Proof.
  destruct case as [maps_to index extension].
  unfold relabel_block_case, equation_names_of_block_case. simpl.
  intros [Htypes Hextension]. simpl in Htypes, Hextension.
  rewrite map_app, flat_map_map', map_flat_map', Hextension. f_equal.
  apply flat_map_ext_in'. exact Htypes.
Qed.

Lemma equation_names_relabelled_all :
  (∀ t : flambda_type, type_relabelled t)
  ∧ (∀ head : head_of_kind_value,
      equation_names_of_head_of_kind_value
        (relabel_head_of_kind_value r head)
      = map relabel_equation (equation_names_of_head_of_kind_value head))
  ∧ (∀ head : head_of_kind_value_non_null,
      equation_names_of_head_of_kind_value_non_null
        (relabel_head_of_kind_value_non_null r head)
      = map relabel_equation
          (equation_names_of_head_of_kind_value_non_null head))
  ∧ (∀ blocks : row_like_for_blocks,
      equation_names_of_row_like_for_blocks
        (relabel_row_like_for_blocks r blocks)
      = map relabel_equation (equation_names_of_row_like_for_blocks blocks))
  ∧ (∀ closures : row_like_for_closures,
      equation_names_of_row_like_for_closures
        (relabel_row_like_for_closures r closures)
      = map relabel_equation
          (equation_names_of_row_like_for_closures closures))
  ∧ (∀ entry : closures_entry,
      equation_names_of_closures_entry (relabel_closures_entry r entry)
      = map relabel_equation (equation_names_of_closures_entry entry))
  ∧ (∀ extension : env_extension, extension_relabelled extension).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead. unfold type_relabelled.
    destruct ty as [ | [head | s] | ]; simpl; try reflexivity.
    exact Hhead.
  - intros ty. unfold type_relabelled. reflexivity.
  - intros k ty. unfold type_relabelled. reflexivity.
  - intros ty. unfold type_relabelled. reflexivity.
  - intros ty. unfold type_relabelled. reflexivity.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null.
    destruct non_null as [ | head | ]; simpl; try reflexivity.
    exact Hnon_null.
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions.
    destruct extensions as [ | when_immediate when_block].
    + destruct immediates as [ty | ], blocks as [row | ]; simpl;
        rewrite ?map_app, ?Himmediates, ?Hblocks;
        reflexivity.
    + destruct Hextensions as [Himmediate Hblock].
      destruct immediates as [ty | ], blocks as [row | ]; simpl;
        rewrite ?map_app, ?Himmediates, ?Hblocks, Himmediate, Hblock;
        reflexivity.
  - (* Mutable_block *)
    reflexivity.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents. exact Hcontents.
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures. exact Hclosures.
  - (* String *)
    reflexivity.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother. simpl.
    unfold Keyed.map_values.
    rewrite map_app, flat_map_map', map_flat_map'. f_equal.
    + apply flat_map_ext_in'. intros [tag [case | ]] Hin; simpl;
        [ | reflexivity ].
      exact (equation_names_of_block_case_relabelled case
               (Hknown tag case Hin)).
    + destruct other_tags as [case | ]; simpl; [ | reflexivity ].
      exact (equation_names_of_block_case_relabelled case Hother).
  - (* Row_like_for_closures *)
    intros known_closures Hknown. simpl. unfold map_values.
    rewrite flat_map_map', map_flat_map'. apply flat_map_ext_in'.
    intros [slot [entry index extension]] Hin.
    destruct (Hknown slot _ Hin) as [Hentry Hextension].
    simpl in Hentry, Hextension. simpl.
    rewrite map_app, Hentry, Hextension. reflexivity.
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosures Hslots.
    simpl. unfold map_values.
    rewrite !flat_map_map', map_app, !map_flat_map'. f_equal;
      apply flat_map_ext_in'; intros [slot ty] Hin; simpl;
      [ exact (Hclosures slot ty Hin) | exact (Hslots slot ty Hin) ].
  - (* Env_extension *)
    intros equations Htypes. unfold extension_relabelled. simpl.
    rewrite flat_map_map', map_flat_map'. apply flat_map_ext_in'.
    intros [n ty] Hin. simpl.
    rewrite (Htypes n ty Hin), kind_relabelled. reflexivity.
Qed.

End Relabelled_equation_names.

Theorem equation_names_relabel_type : equation_names_relabel_type_statement.
Proof.
  split.
  - intros r t. exact (proj1 (equation_names_relabelled_all r) t).
  - intros r extension.
    destruct (equation_names_relabelled_all r)
      as [_ [_ [_ [_ [_ [_ Hextension]]]]]].
    exact (Hextension extension).
Qed.

Theorem kind_relabel_type : kind_relabel_type_statement.
Proof. exact kind_relabelled. Qed.

(* ======================================================================== *)
(* The meaning                                                              *)
(* ======================================================================== *)

(* One way is [type_satisfied_relabelled_all], in
   FlambdaTypeRelabelMeaningProofs.v; the other is the same at the
   inverse renaming, which cancels the action on each of the four. *)
Theorem type_satisfied_relabel : type_satisfied_relabel_statement.
Proof.
  intros r statics vars v t. split.
  - intros Hrelabelled.
    pose proof
      (proj1
         (type_satisfied_relabelled_all (inverse_static_renaming r)
            (relabel_static_env r statics) (relabel_env r vars))
         _ _ Hrelabelled)
      as Hback.
    rewrite (proj1 (relabel_static_env_inverse r statics)),
      (proj1 (relabel_env_inverse r vars)),
      (proj1 (relabel_value_inverse r v)),
      (proj1 (proj1 relabel_type_inverse r t)) in Hback.
    exact Hback.
  - exact (proj1 (type_satisfied_relabelled_all r statics vars) t v).
Qed.

Theorem env_extension_satisfied_relabel
  : env_extension_satisfied_relabel_statement.
Proof.
  intros r statics vars extension. split.
  - intros Hrelabelled.
    destruct
      (type_satisfied_relabelled_all (inverse_static_renaming r)
         (relabel_static_env r statics) (relabel_env r vars))
      as [_ [_ [_ [_ [_ [_ Hextension]]]]]].
    pose proof (Hextension _ Hrelabelled) as Hback.
    rewrite (proj1 (relabel_static_env_inverse r statics)),
      (proj1 (relabel_env_inverse r vars)),
      (proj1 (proj2 relabel_type_inverse r extension)) in Hback.
    exact Hback.
  - destruct (type_satisfied_relabelled_all r statics vars)
      as [_ [_ [_ [_ [_ [_ Hextension]]]]]].
    exact (Hextension extension).
Qed.

(* ======================================================================== *)
(* A type relabelled is well formed when the type is                        *)
(* ======================================================================== *)

Lemma distinct_relabelled (r : static_renaming) (names : list name) :
  Keyed.distinct name_eqb (map (relabel_name r) names)
  = Keyed.distinct name_eqb names.
Proof.
  induction names as [ | n names IH]; simpl; [ reflexivity | ].
  rewrite (keyed_among_map_keys name_eqb (relabel_name r)
             (name_eqb_relabelled r)),
    IH.
  reflexivity.
Qed.

Section Relabelled_well_formed.

Variable r : static_renaming.

Lemma descr_well_formed_relabelled {head : Type}
    (head_well_formed : head -> bool) (relabel_head : head -> head)
    (ty : type_descr head) :
  (∀ h : head,
    ty = Ok (No_alias h) -> head_well_formed h = true ->
    head_well_formed (relabel_head h) = true) ->
  descr_well_formed head_well_formed ty = true ->
  descr_well_formed head_well_formed (relabel_descr r relabel_head ty)
  = true.
Proof. destruct ty as [ | [h | s] | ]; simpl; auto. Qed.

Let type_kept (t : flambda_type) : Prop :=
  type_well_formed t = true -> type_well_formed (relabel_type r t) = true.

Let extension_kept (extension : env_extension) : Prop :=
  env_extension_well_formed extension = true ->
  env_extension_well_formed (relabel_env_extension r extension) = true.

Lemma block_case_well_formed_relabelled (case : row_like_block_case) :
  P_block_case type_kept extension_kept case ->
  row_like_block_case_well_formed case = true ->
  row_like_block_case_well_formed
    (relabel_block_case (relabel_type r) (relabel_env_extension r) case)
  = true.
Proof.
  intros [Htypes Hextension].
  rewrite !(row_like_block_case_well_formed_iff _).
  unfold relabel_block_case. simpl.
  intros [Hfits [Hshape [Hwf Hext]]].
  split; [ | split; [ exact Hshape | split ] ].
  - unfold block_product_fits in *. simpl. rewrite length_map. exact Hfits.
  - intros ty' Hin. apply in_map_iff in Hin as [ty [<- Hin]].
    exact (Htypes ty Hin (Hwf ty Hin)).
  - exact (Hextension Hext).
Qed.

Lemma type_well_formed_relabelled_all :
  (∀ t : flambda_type, type_kept t)
  ∧ (∀ head : head_of_kind_value,
      head_of_kind_value_well_formed head = true ->
      head_of_kind_value_well_formed (relabel_head_of_kind_value r head)
      = true)
  ∧ (∀ head : head_of_kind_value_non_null,
      head_of_kind_value_non_null_well_formed head = true ->
      head_of_kind_value_non_null_well_formed
        (relabel_head_of_kind_value_non_null r head)
      = true)
  ∧ (∀ blocks : row_like_for_blocks,
      row_like_for_blocks_well_formed blocks = true ->
      row_like_for_blocks_well_formed (relabel_row_like_for_blocks r blocks)
      = true)
  ∧ (∀ closures : row_like_for_closures,
      row_like_for_closures_well_formed closures = true ->
      row_like_for_closures_well_formed
        (relabel_row_like_for_closures r closures)
      = true)
  ∧ (∀ (entry : closures_entry)
       (index : row_like_index set_of_closures_contents unit),
      closures_entry_well_formed index entry = true ->
      closures_entry_well_formed index (relabel_closures_entry r entry)
      = true)
  ∧ (∀ extension : env_extension, extension_kept extension).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead. unfold type_kept. simpl.
    apply descr_well_formed_relabelled. intros h ->. exact Hhead.
  - (* Type_naked_immediate *)
    intros ty. unfold type_kept. simpl.
    apply descr_well_formed_relabelled. intros [numbers relations] _ Hhead.
    exact Hhead.
  - intros k ty. unfold type_kept. simpl. rewrite !andb_true_iff.
    intros [Hk Hty]. split; [ exact Hk | ]. revert Hty.
    apply descr_well_formed_relabelled. auto.
  - intros ty. unfold type_kept. simpl. auto.
  - intros ty. unfold type_kept. simpl. auto.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null. simpl.
    destruct non_null as [ | head | ]; simpl; auto.
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions. simpl.
    rewrite !andb_true_iff. intros [[Himmediate Hrow] Hextension].
    split; [ split | ].
    + destruct immediates as [ty | ]; simpl; [ | reflexivity ].
      apply andb_true_iff in Himmediate as [Hkind Hty].
      rewrite kind_relabelled, Hkind. exact (Himmediates Hty).
    + destruct blocks as [row | ]; simpl; [ | reflexivity ].
      exact (Hblocks Hrow).
    + destruct extensions as [ | when_immediate when_block]; simpl;
        [ reflexivity | ].
      apply andb_true_iff in Hextension as [Himmediate_ext Hblock_ext].
      rewrite (proj1 Hextensions Himmediate_ext),
        (proj2 Hextensions Hblock_ext).
      reflexivity.
  - (* Mutable_block *)
    intros alloc_mode. simpl. auto.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents. simpl.
    rewrite !andb_true_iff, kind_relabelled. intros [Hkind Hty].
    split; [ exact Hkind | exact (Hcontents Hty) ].
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures. exact Hclosures.
  - (* String *)
    intros strs. simpl. auto.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother.
    simpl relabel_row_like_for_blocks.
    rewrite !(row_like_for_blocks_well_formed_iff _ _ _).
    intros [Hdistinct [Hcases Hother_wf]].
    split; [ rewrite keys_map_values; exact Hdistinct | ]. split.
    + intros tag case' Hlookup. rewrite keyed_lookup_map_values in Hlookup.
      destruct (Keyed.lookup Z.eqb tag known_tags) as [[case | ] | ]
        eqn:Hfound;
        simpl in Hlookup; try discriminate Hlookup.
      injection Hlookup as <-.
      apply block_case_well_formed_relabelled.
      * exact (Hknown tag case (keyed_lookup_in Z.eqb Z.eqb_eq _ _ _ Hfound)).
      * exact (Hcases tag case Hfound).
    + destruct other_tags as [case | ]; simpl; [ | exact I ].
      exact (block_case_well_formed_relabelled case Hother Hother_wf).
  - (* Row_like_for_closures *)
    intros known_closures Hknown. simpl relabel_row_like_for_closures.
    rewrite !(row_like_for_closures_well_formed_iff _).
    intros [Hdistinct Hcases].
    split; [ rewrite (keys_map_values _ known_closures); exact Hdistinct | ].
    intros slot case' Hlookup. rewrite lookup_map_values in Hlookup.
    destruct (lookup slot known_closures) as [case | ] eqn:Hfound;
      [ | discriminate Hlookup ].
    injection Hlookup as <-.
    destruct (Hknown slot case (lookup_in _ _ _ Hfound))
      as [Hentry Hextension].
    pose proof (Hcases slot case Hfound) as Hcase.
    unfold row_like_closures_case_well_formed in *. simpl.
    rewrite !andb_true_iff in *. destruct Hcase as [[Hslot Hentry_wf] Hext].
    split; [ split; [ exact Hslot | exact (Hentry _ Hentry_wf) ] | ].
    exact (Hextension Hext).
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosures Hslots
      index.
    simpl relabel_closures_entry.
    rewrite !(closures_entry_well_formed_iff _ _ _ _).
    intros [Hfit [[Hfunctions [Hclosure_keys Hslot_keys]]
                    [Hclosure_wf Hslot_wf]]].
    split; [ rewrite !domain_map_values; exact Hfit | ].
    split.
    { rewrite (keys_map_values _ function_types),
        (keys_map_values _ closure_types),
        (keys_map_values _ value_slot_types).
      split; [ exact Hfunctions | split; assumption ]. }
    split.
    + intros g ty' Hlookup. rewrite lookup_map_values in Hlookup.
      destruct (lookup g closure_types) as [ty | ] eqn:Hfound;
        [ | discriminate Hlookup ].
      injection Hlookup as <-.
      destruct (Hclosure_wf g ty Hfound) as [Hkind Hty].
      split; [ rewrite kind_relabelled; exact Hkind | ].
      exact (Hclosures g ty (lookup_in _ _ _ Hfound) Hty).
    + intros w ty' Hlookup. rewrite lookup_map_values in Hlookup.
      destruct (lookup w value_slot_types) as [ty | ] eqn:Hfound;
        [ | discriminate Hlookup ].
      injection Hlookup as <-.
      exact (Hslots w ty (lookup_in _ _ _ Hfound) (Hslot_wf w ty Hfound)).
  - (* Env_extension *)
    intros equations Htypes. unfold extension_kept.
    simpl relabel_env_extension.
    rewrite !(env_extension_well_formed_iff _).
    intros [Hdistinct Hwf]. split.
    + unfold keys. rewrite map_map. simpl.
      rewrite <- (map_map fst (relabel_name r)), distinct_relabelled.
      exact Hdistinct.
    + intros n ty' Hlookup.
      rewrite keyed_lookup_relabelled_keys in Hlookup.
      destruct
        (Keyed.lookup name_eqb (relabel_name (inverse_static_renaming r) n)
           equations)
        as [ty | ] eqn:Hfound;
        [ | discriminate Hlookup ].
      injection Hlookup as <-.
      exact (Htypes _ ty (keyed_lookup_in name_eqb name_eqb_eq _ _ _ Hfound)
               (Hwf _ ty Hfound)).
Qed.

End Relabelled_well_formed.

Theorem type_well_formed_relabel : type_well_formed_relabel_statement.
Proof.
  split.
  - intros r t. apply eq_true_iff_eq. split.
    + intros Hrelabelled. rewrite <- (proj1 (proj1 relabel_type_inverse r t)).
      exact (proj1 (type_well_formed_relabelled_all
                      (inverse_static_renaming r)) _ Hrelabelled).
    + exact (proj1 (type_well_formed_relabelled_all r) t).
  - intros r extension. apply eq_true_iff_eq. split.
    + intros Hrelabelled.
      rewrite <- (proj1 (proj2 relabel_type_inverse r extension)).
      destruct (type_well_formed_relabelled_all (inverse_static_renaming r))
        as [_ [_ [_ [_ [_ [_ Hextension]]]]]].
      exact (Hextension _ Hrelabelled).
    + destruct (type_well_formed_relabelled_all r)
        as [_ [_ [_ [_ [_ [_ Hextension]]]]]].
      exact (Hextension extension).
Qed.

(* ======================================================================== *)
(* Two types relabelled are the same type when the types are                *)
(* ======================================================================== *)

Lemma simple_eqb_relabelled (r : static_renaming) (s s' : simple) :
  simple_eqb (relabel_simple r s) (relabel_simple r s') = simple_eqb s s'.
Proof.
  destruct s, s'; simpl; try reflexivity. apply relabel_symbol_eqb.
Qed.

Section Relabelled_equal.

Variable r : static_renaming.

Lemma descr_eqb_relabelled {head : Type} (head_eqb : head -> head -> bool)
    (relabel_head : head -> head) (ty ty' : type_descr head) :
  (∀ h h' : head,
    ty = Ok (No_alias h) -> head_eqb h h' = true ->
    head_eqb (relabel_head h) (relabel_head h') = true) ->
  descr_eqb head_eqb ty ty' = true ->
  descr_eqb head_eqb (relabel_descr r relabel_head ty)
    (relabel_descr r relabel_head ty')
  = true.
Proof.
  destruct ty as [ | [h | s] | ], ty' as [ | [h' | s'] | ]; simpl;
    try discriminate; auto.
  intros _. rewrite simple_eqb_relabelled. auto.
Qed.

Let type_kept (t : flambda_type) : Prop :=
  ∀ t' : flambda_type,
    type_eqb t t' = true ->
    type_eqb (relabel_type r t) (relabel_type r t') = true.

Let extension_kept (extension : env_extension) : Prop :=
  ∀ extension' : env_extension,
    env_extension_eqb extension extension' = true ->
    env_extension_eqb (relabel_env_extension r extension)
      (relabel_env_extension r extension')
    = true.

Lemma block_case_eqb_relabelled (case case' : row_like_block_case) :
  P_block_case type_kept extension_kept case ->
  block_case_eqb type_eqb env_extension_eqb case case' = true ->
  block_case_eqb type_eqb env_extension_eqb
    (relabel_block_case (relabel_type r) (relabel_env_extension r) case)
    (relabel_block_case (relabel_type r) (relabel_env_extension r) case')
  = true.
Proof.
  intros [Htypes Hextension]. unfold block_case_eqb, relabel_block_case.
  simpl. rewrite !andb_true_iff. intros [[Hindex Hfields] Hext].
  split; [ split; [ exact Hindex | ] | exact (Hextension _ Hext) ].
  apply lists_eqb_map; [ | exact Hfields ].
  intros ty ty' Hin. exact (Htypes ty Hin ty').
Qed.

Lemma type_eqb_relabelled_all :
  (∀ t : flambda_type, type_kept t)
  ∧ (∀ head head' : head_of_kind_value,
      head_of_kind_value_eqb head head' = true ->
      head_of_kind_value_eqb (relabel_head_of_kind_value r head)
        (relabel_head_of_kind_value r head')
      = true)
  ∧ (∀ head head' : head_of_kind_value_non_null,
      head_of_kind_value_non_null_eqb head head' = true ->
      head_of_kind_value_non_null_eqb
        (relabel_head_of_kind_value_non_null r head)
        (relabel_head_of_kind_value_non_null r head')
      = true)
  ∧ (∀ blocks blocks' : row_like_for_blocks,
      row_like_for_blocks_eqb blocks blocks' = true ->
      row_like_for_blocks_eqb (relabel_row_like_for_blocks r blocks)
        (relabel_row_like_for_blocks r blocks')
      = true)
  ∧ (∀ closures closures' : row_like_for_closures,
      row_like_for_closures_eqb closures closures' = true ->
      row_like_for_closures_eqb (relabel_row_like_for_closures r closures)
        (relabel_row_like_for_closures r closures')
      = true)
  ∧ (∀ entry entry' : closures_entry,
      closures_entry_eqb entry entry' = true ->
      closures_entry_eqb (relabel_closures_entry r entry)
        (relabel_closures_entry r entry')
      = true)
  ∧ (∀ extension : env_extension, extension_kept extension).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead [ty' | ty' | k' ty' | ty' | ty']; simpl;
      try discriminate.
    apply descr_eqb_relabelled. intros h h' ->. exact (Hhead h').
  - (* Type_naked_immediate *)
    intros ty [ty' | ty' | k' ty' | ty' | ty']; simpl; try discriminate.
    apply descr_eqb_relabelled.
    intros [numbers relations] [numbers' relations'] _.
    unfold head_of_kind_naked_immediate_eqb. simpl.
    rewrite !andb_true_iff. intros [Hnumbers Hrelations].
    split; [ exact Hnumbers | ].
    rewrite keyed_same_keys_b_map; [ exact Hrelations | ].
    intros [relation n] [relation' n']. simpl.
    rewrite name_eqb_relabelled. reflexivity.
  - (* Type_naked_number *)
    intros k ty [ty' | ty' | k' ty' | ty' | ty']; simpl; try discriminate.
    rewrite !andb_true_iff. intros [Hk Hty]. split; [ exact Hk | ].
    revert Hty. apply descr_eqb_relabelled. auto.
  - intros ty [ty' | ty' | k' ty' | ty' | ty']; simpl; try discriminate.
    apply descr_eqb_relabelled. auto.
  - intros ty [ty' | ty' | k' ty' | ty' | ty']; simpl; try discriminate.
    apply descr_eqb_relabelled. auto.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null [non_null' is_null']. simpl.
    rewrite !andb_true_iff. intros [Hhead Hnull].
    split; [ | exact Hnull ].
    destruct non_null as [ | head | ], non_null' as [ | head' | ];
      simpl in *; try discriminate; auto.
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions head'.
    destruct head'
      as [is_int' immediates' get_tag' blocks' extensions' is_unique'
         | alloc_mode' | k' contents' alloc_mode'
         | by_function_slot' alloc_mode' | strs'];
      simpl; try discriminate.
    rewrite !andb_true_iff.
    intros [[[[[His_int Himmediate] Hget_tag] Hrow] Hextension] Hunique].
    repeat split; try assumption.
    + destruct immediates as [ty | ], immediates' as [ty' | ]; simpl in *;
        try discriminate; auto.
    + destruct blocks as [row | ], blocks' as [row' | ]; simpl in *;
        try discriminate; auto.
    + destruct extensions as [ | when_immediate when_block],
        extensions' as [ | when_immediate' when_block'];
        simpl in *; try discriminate; auto.
      apply andb_true_iff in Hextension as [Himmediate_ext Hblock_ext].
      rewrite (proj1 Hextensions _ Himmediate_ext),
        (proj2 Hextensions _ Hblock_ext).
      reflexivity.
  - (* Mutable_block *)
    intros alloc_mode head'. destruct head'; simpl; try discriminate; auto.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents head'.
    destruct head'; simpl; try discriminate.
    rewrite !andb_true_iff. intros [[Hk Hty] Hmode].
    split; [ split; [ exact Hk | exact (Hcontents _ Hty) ] | exact Hmode ].
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures head'.
    destruct head'; simpl; try discriminate.
    rewrite !andb_true_iff. intros [Hrow Hmode].
    split; [ exact (Hclosures _ Hrow) | exact Hmode ].
  - (* String *)
    intros strs head'. destruct head'; simpl; try discriminate; auto.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother
      [known_tags' other_tags' alloc_mode'].
    simpl. rewrite !andb_true_iff. intros [[Hmaps Hothers] Hmode].
    split; [ split | exact Hmode ].
    + apply (map_eqb_map_values Z.eqb Z.eqb_eq); [ | exact Hmaps ].
      intros tag [case | ] [case' | ] Hin; simpl; try discriminate; auto.
      exact (block_case_eqb_relabelled case case' (Hknown tag case Hin)).
    + destruct other_tags as [case | ], other_tags' as [case' | ];
        simpl in *; try discriminate; auto.
      exact (block_case_eqb_relabelled case case' Hother Hothers).
  - (* Row_like_for_closures *)
    intros known_closures Hknown [known_closures']. simpl.
    apply (map_eqb_map_values Pos.eqb Pos.eqb_eq).
    intros slot case case' Hin.
    destruct (Hknown slot case Hin) as [Hentry Hextension].
    unfold closures_case_eqb, relabel_closures_case. simpl.
    rewrite !andb_true_iff. intros [[Hindex Hsame] Hext].
    split; [ split; [ exact Hindex | exact (Hentry _ Hsame) ] | ].
    exact (Hextension _ Hext).
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosures Hslots
      [function_types' closure_types' value_slot_types'].
    simpl. rewrite !andb_true_iff. intros [[Hfunctions Hclosure] Hslot].
    split; [ split | ].
    + apply (map_eqb_map_values Pos.eqb Pos.eqb_eq); [ | exact Hfunctions ].
      intros g [code | ] [code' | ] _; simpl; try discriminate; auto.
      unfold function_type_eqb, relabel_function_type. simpl.
      rewrite relabel_code_id_eqb. auto.
    + apply (map_eqb_map_values Pos.eqb Pos.eqb_eq); [ | exact Hclosure ].
      intros g ty ty' Hin. exact (Hclosures g ty Hin ty').
    + apply (map_eqb_map_values Pos.eqb Pos.eqb_eq); [ | exact Hslot ].
      intros w ty ty' Hin. exact (Hslots w ty Hin ty').
  - (* Env_extension *)
    intros equations Htypes [equations']. simpl.
    rewrite !(map_eqb_iff name name_eqb name_eqb_eq). intros Hsame n.
    rewrite !keyed_lookup_relabelled_keys.
    specialize (Hsame (relabel_name (inverse_static_renaming r) n)).
    destruct
      (Keyed.lookup name_eqb (relabel_name (inverse_static_renaming r) n)
         equations)
      as [ty | ] eqn:Hfound,
      (Keyed.lookup name_eqb (relabel_name (inverse_static_renaming r) n)
         equations')
      as [ty' | ];
      simpl; auto.
    exact (Htypes _ ty (keyed_lookup_in name_eqb name_eqb_eq _ _ _ Hfound)
             ty' Hsame).
Qed.

End Relabelled_equal.

Theorem type_eqb_relabel : type_eqb_relabel_statement.
Proof.
  split.
  - intros r t t'. apply eq_true_iff_eq. split.
    + intros Hrelabelled.
      rewrite <- (proj1 (proj1 relabel_type_inverse r t)),
        <- (proj1 (proj1 relabel_type_inverse r t')).
      exact (proj1 (type_eqb_relabelled_all (inverse_static_renaming r)) _ _
               Hrelabelled).
    + exact (proj1 (type_eqb_relabelled_all r) t t').
  - intros r extension extension'. apply eq_true_iff_eq. split.
    + intros Hrelabelled.
      rewrite <- (proj1 (proj2 relabel_type_inverse r extension)),
        <- (proj1 (proj2 relabel_type_inverse r extension')).
      destruct (type_eqb_relabelled_all (inverse_static_renaming r))
        as [_ [_ [_ [_ [_ [_ Hextension]]]]]].
      exact (Hextension _ _ Hrelabelled).
    + destruct (type_eqb_relabelled_all r)
        as [_ [_ [_ [_ [_ [_ Hextension]]]]]].
      exact (Hextension extension extension').
Qed.

(* ======================================================================== *)
(* Bottom, unknown and an alias                                             *)
(* ======================================================================== *)

Theorem is_obviously_relabel_type : is_obviously_relabel_type_statement.
Proof.
  intros r. split; [ | split ].
  - intros [ty | ty | k ty | ty | ty];
      destruct ty as [ | [head | s] | ]; reflexivity.
  - intros [ty | ty | k ty | ty | ty];
      destruct ty as [ | [head | s] | ]; reflexivity.
  - intros [[ | binding known_tags] [other | ] alloc_mode]; reflexivity.
Qed.

Theorem relabel_type_alias : relabel_type_alias_statement.
Proof.
  intros r. split.
  - intros k s. destruct k as [ | [] | | ]; reflexivity.
  - intros [ty | ty | k ty | ty | ty];
      destruct ty as [ | [head | s] | ]; reflexivity.
Qed.
