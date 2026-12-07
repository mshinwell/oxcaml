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


(* Proofs of the statements of FlambdaModelTagsReadTestSpec.v. Nothing
   here needs review but that each theorem has the statement of its
   name. The proof goes as the model's proof that its test of the
   meaning of types decides the meaning ([type_satisfied_b_all],
   FlambdaTypeMeaningBoolProofs.v): one case for each constructor,
   by the model's induction on types. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaWellFormedSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaTypeMeaningBoolProofs FlambdaBindingTime FlambdaTypingEnv.
From SimplifyAgainstModel Require Import FlambdaModelTagsReadSpec
  FlambdaModelTagsReadTestSpec.
Import ListNotations.

(* ======================================================================== *)
(* The parts                                                                *)
(* ======================================================================== *)

Lemma always_true_reflects : true = true <-> True.
Proof. split; [ intros _; exact I | reflexivity ]. Qed.

Lemma andb_reflects (a b : bool) (A B : Prop) :
  (a = true <-> A) -> (b = true <-> B) -> (a && b = true <-> A ∧ B).
Proof. intros Ha Hb. rewrite andb_true_iff, Ha, Hb. reflexivity. Qed.

Lemma holds_immediate_value_b_eq (w : value) :
  holds_immediate_value_b w = true <-> is_immediate w.
Proof.
  split.
  - destruct w as [c | | | | | | | | ]; try discriminate.
    destruct c; try discriminate. intros _. eexists. reflexivity.
  - intros [i ->]. reflexivity.
Qed.

Lemma relations_of_blocks_b_eq (vars : env)
    (head : head_of_kind_naked_immediate) :
  relations_of_blocks_b vars head = true <-> relations_of_blocks vars head.
Proof.
  unfold relations_of_blocks_b, relations_of_blocks.
  rewrite forallb_forall. split.
  - intros Hall n w Hin Hvalue Himmediate.
    specialize (Hall (Relation.Get_tag, n) Hin). simpl in Hall.
    rewrite Hvalue in Hall.
    apply holds_immediate_value_b_eq in Himmediate.
    rewrite Himmediate in Hall. discriminate Hall.
  - intros Hall [relation n] Hin. simpl.
    destruct relation; try reflexivity.
    destruct (value_of_name vars n) as [w | ] eqn:Hvalue; [ | reflexivity ].
    destruct (holds_immediate_value_b w) eqn:Hb; [ | reflexivity ].
    destruct (Hall n w Hin Hvalue). apply holds_immediate_value_b_eq.
    exact Hb.
Qed.

(* The test of a type that may be unknown, bottom or an alias is right
   if that of its head is. *)
Lemma descr_tags_read_b_reflects {head : Type} (head_b : head -> bool)
    (head_P : head -> Prop) (ty : type_descr head) :
  match ty with
  | Ok (No_alias head) => head_b head = true <-> head_P head
  | _ => True
  end ->
  (descr_tags_read_b head_b ty = true <-> descr_tags_read head_P ty).
Proof.
  destruct ty as [ | [head' | s] | ]; simpl; intros Hhead;
    try exact always_true_reflects.
  exact Hhead.
Qed.

Lemma fields_tags_read_b_reflects (type_b : value -> flambda_type -> bool)
    (type_P : value -> flambda_type -> Prop) (tys : list flambda_type)
    (fields : list value) :
  (∀ ty : flambda_type,
    ty ∈ tys -> ∀ field : value, type_b field ty = true <-> type_P field ty) ->
  (fields_tags_read_b type_b tys fields = true
   <-> fields_tags_read type_P tys fields).
Proof.
  revert fields. induction tys as [ | ty tys IH]; intros fields Hreflects;
    simpl.
  - exact always_true_reflects.
  - destruct fields as [ | field fields]; [ exact always_true_reflects | ].
    apply andb_reflects; [ exact (Hreflects ty (or_introl eq_refl) field) | ].
    apply IH. intros ty' Hin. apply Hreflects. right. exact Hin.
Qed.

Lemma block_case_tags_read_b_reflects
    (type_b : value -> flambda_type -> bool)
    (type_P : value -> flambda_type -> Prop)
    (extension_b : env_extension -> bool)
    (extension_P : env_extension -> Prop) (fields : list value)
    (case : row_like_block_case) :
  (∀ ty : flambda_type,
    ty ∈ case_maps_to case ->
    ∀ field : value, type_b field ty = true <-> type_P field ty) ->
  (extension_b (case_env_extension case) = true
   <-> extension_P (case_env_extension case)) ->
  (block_case_tags_read_b type_b extension_b fields case = true
   <-> block_case_tags_read type_P extension_P fields case).
Proof.
  intros Htypes Hextension.
  unfold block_case_tags_read_b, block_case_tags_read.
  apply andb_reflects; [ | exact Hextension ].
  apply fields_tags_read_b_reflects. exact Htypes.
Qed.

Lemma closures_case_tags_read_b_reflects (entry_b : closures_entry -> bool)
    (entry_P : closures_entry -> Prop) (extension_b : env_extension -> bool)
    (extension_P : env_extension -> Prop) (case : row_like_closures_case) :
  (entry_b (case_maps_to case) = true <-> entry_P (case_maps_to case)) ->
  (extension_b (case_env_extension case) = true
   <-> extension_P (case_env_extension case)) ->
  (closures_case_tags_read_b entry_b extension_b case = true
   <-> closures_case_tags_read entry_P extension_P case).
Proof.
  intros Hentry Hextension.
  unfold closures_case_tags_read_b, closures_case_tags_read.
  apply andb_reflects; assumption.
Qed.

(* What is asked where a map has no binding of a key. *)
Lemma lookup_or_other_reflects {K A : Type} (eqb : K -> K -> bool) (key : K)
    (bindings : Keyed.finite_map K A) (b : bool) (B : Prop) :
  (b = true <-> B) ->
  (match Keyed.lookup eqb key bindings with
   | Some _ => true
   | None => b
   end
   = true
   <-> (Keyed.lookup eqb key bindings = None -> B)).
Proof.
  intros Hb. destruct (Keyed.lookup eqb key bindings) as [found | ]; split.
  - intros _ Hnone. discriminate Hnone.
  - reflexivity.
  - intros Hbt _. apply Hb. exact Hbt.
  - intros Hall. apply Hb. apply Hall. reflexivity.
Qed.

(* The test of a variant, of a value that is no tagged immediate. *)
Lemma variant_tags_read_b_other (statics : static_env) (vars : env)
    (v : value) (is_int : option variable)
    (immediates : Or_unknown.t flambda_type) (get_tag : option variable)
    (blocks : Or_unknown.t row_like_for_blocks)
    (extensions : variant_extensions) (is_unique : bool) :
  (∀ i : Z, v <> Value_const (Tagged_immediate i)) ->
  head_of_kind_value_non_null_tags_read_b statics vars v
    (Variant is_int immediates get_tag blocks extensions is_unique)
  = match block_of statics v with
    | Some (tag, fields) =>
      match blocks with
      | Or_unknown.Unknown => true
      | Or_unknown.Known blocks =>
        row_like_for_blocks_tags_read_b statics vars tag fields blocks
      end
      && match extensions with
         | No_extensions => true
         | Ext _ when_block =>
           env_extension_tags_read_b statics vars when_block
         end
    | None => true
    end.
Proof.
  intros Hother. destruct v as [c | | | | | | | | ]; try reflexivity.
  destruct c; try reflexivity. destruct (Hother _ eq_refl).
Qed.

(* ======================================================================== *)
(* Each test answers [true] exactly when the property holds                 *)
(* ======================================================================== *)

Lemma tags_read_b_all (statics : static_env) (vars : env) :
  (∀ (t : flambda_type) (v : value),
    type_tags_read_b statics vars v t = true
    <-> type_tags_read statics vars v t)
  ∧ (∀ (head : head_of_kind_value) (v : value),
      head_of_kind_value_tags_read_b statics vars v head = true
      <-> head_of_kind_value_tags_read statics vars v head)
  ∧ (∀ (head : head_of_kind_value_non_null) (v : value),
      head_of_kind_value_non_null_tags_read_b statics vars v head = true
      <-> head_of_kind_value_non_null_tags_read statics vars v head)
  ∧ (∀ (blocks : row_like_for_blocks) (tag : Z) (fields : list value),
      row_like_for_blocks_tags_read_b statics vars tag fields blocks = true
      <-> row_like_for_blocks_tags_read statics vars tag fields blocks)
  ∧ (∀ (closures : row_like_for_closures) (v : value) (slot : function_slot)
       (value_slots : list (value_slot * value)),
      row_like_for_closures_tags_read_b statics vars v slot value_slots
        closures
      = true
      <-> row_like_for_closures_tags_read statics vars v slot value_slots
            closures)
  ∧ (∀ (entry : closures_entry) (v : value) (slot : function_slot)
       (value_slots : list (value_slot * value)),
      closures_entry_tags_read_b statics vars v slot value_slots entry
      = true
      <-> closures_entry_tags_read statics vars v slot value_slots entry)
  ∧ (∀ extension : env_extension,
      env_extension_tags_read_b statics vars extension = true
      <-> env_extension_tags_read statics vars extension).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead v. cbn [type_tags_read_b type_tags_read].
    apply descr_tags_read_b_reflects.
    destruct ty as [ | [head | s] | ]; try exact I. exact (Hhead v).
  - (* Type_naked_immediate *)
    intros ty v. cbn [type_tags_read_b type_tags_read].
    apply descr_tags_read_b_reflects.
    destruct ty as [ | [head | s] | ]; try exact I.
    apply relations_of_blocks_b_eq.
  - (* Type_naked_number *)
    intros k ty v. exact always_true_reflects.
  - (* Type_rec_info *)
    intros ty v. exact always_true_reflects.
  - (* Type_region *)
    intros ty v. exact always_true_reflects.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null v.
    cbn [head_of_kind_value_tags_read_b head_of_kind_value_tags_read].
    destruct non_null as [ | head | ];
      [ exact always_true_reflects | exact (Hnon_null v)
      | exact always_true_reflects ].
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions v.
    assert (Himm :
      ∀ i : Z,
        match immediates with
        | Or_unknown.Unknown => true
        | Or_unknown.Known ty =>
          type_tags_read_b statics vars (Value_const (Naked_immediate i)) ty
        end
        = true
        <-> match immediates with
            | Or_unknown.Unknown => True
            | Or_unknown.Known ty =>
              type_tags_read statics vars (Value_const (Naked_immediate i))
                ty
            end).
    { intros i. destruct immediates as [ty | ];
        [ exact (Himmediates _) | exact always_true_reflects ]. }
    assert (Hrows :
      ∀ (tag : Z) (fields : list value),
        match blocks with
        | Or_unknown.Unknown => true
        | Or_unknown.Known blocks =>
          row_like_for_blocks_tags_read_b statics vars tag fields blocks
        end
        = true
        <-> match blocks with
            | Or_unknown.Unknown => True
            | Or_unknown.Known blocks =>
              row_like_for_blocks_tags_read statics vars tag fields blocks
            end).
    { intros tag fields. destruct blocks as [blocks | ];
        [ exact (Hblocks tag fields) | exact always_true_reflects ]. }
    assert (Hwhen_immediate :
      match extensions with
      | No_extensions => true
      | Ext when_immediate _ =>
        env_extension_tags_read_b statics vars when_immediate
      end
      = true
      <-> match extensions with
          | No_extensions => True
          | Ext when_immediate _ =>
            env_extension_tags_read statics vars when_immediate
          end).
    { destruct extensions as [ | when_immediate when_block];
        [ exact always_true_reflects | exact (proj1 Hextensions) ]. }
    assert (Hwhen_block :
      match extensions with
      | No_extensions => true
      | Ext _ when_block => env_extension_tags_read_b statics vars when_block
      end
      = true
      <-> match extensions with
          | No_extensions => True
          | Ext _ when_block =>
            env_extension_tags_read statics vars when_block
          end).
    { destruct extensions as [ | when_immediate when_block];
        [ exact always_true_reflects | exact (proj2 Hextensions) ]. }
    destruct (tagged_immediate_or_other v) as [[i ->] | Hother].
    + cbn [head_of_kind_value_non_null_tags_read_b
             head_of_kind_value_non_null_tags_read].
      rewrite (andb_reflects _ _ _ _ (Himm i) Hwhen_immediate). split.
      * intros [Hi He]. split.
        -- intros i' [= <-]. split; assumption.
        -- intros tag fields Hblock. simpl in Hblock. discriminate Hblock.
      * intros [Hall _]. exact (Hall i eq_refl).
    + rewrite (variant_tags_read_b_other _ _ _ _ _ _ _ _ _ Hother).
      cbn [head_of_kind_value_non_null_tags_read].
      destruct (block_of statics v) as [[tag fields] | ] eqn:Hblock.
      * rewrite (andb_reflects _ _ _ _ (Hrows tag fields) Hwhen_block).
        split.
        -- intros [Hr He]. split.
           ++ intros i Hv. destruct (Hother i Hv).
           ++ intros tag' fields' [= <- <-]. split; assumption.
        -- intros [_ Hall]. exact (Hall tag fields eq_refl).
      * split; [ | reflexivity ]. intros _. split.
        -- intros i Hv. destruct (Hother i Hv).
        -- intros tag fields Hsome. discriminate Hsome.
  - (* Mutable_block *)
    intros alloc_mode v. exact always_true_reflects.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents v.
    cbn [head_of_kind_value_non_null_tags_read_b
           head_of_kind_value_non_null_tags_read].
    destruct (boxed_number_of statics v) as [c | ]; split.
    + intros Hb c' [= <-]. apply Hcontents. exact Hb.
    + intros Hall. apply Hcontents. apply Hall. reflexivity.
    + intros _ c Hsome. discriminate Hsome.
    + reflexivity.
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures v.
    cbn [head_of_kind_value_non_null_tags_read_b
           head_of_kind_value_non_null_tags_read].
    destruct (closure_in_set statics v) as [[[slot functions] value_slots] | ];
      split.
    + intros Hb slot' functions' value_slots' [= <- <- <-].
      apply Hclosures. exact Hb.
    + intros Hall. apply Hclosures.
      exact (Hall slot functions value_slots eq_refl).
    + intros _ slot functions value_slots Hsome. discriminate Hsome.
    + reflexivity.
  - (* String *)
    intros strs v. exact always_true_reflects.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother tag fields.
    cbn [row_like_for_blocks_tags_read_b row_like_for_blocks_tags_read].
    assert (Hcase :
      ∀ case : row_like_block_case,
        (∀ ty : flambda_type,
          ty ∈ case_maps_to case ->
          ∀ v : value,
            type_tags_read_b statics vars v ty = true
            <-> type_tags_read statics vars v ty)
        ∧ (env_extension_tags_read_b statics vars (case_env_extension case)
           = true
           <-> env_extension_tags_read statics vars
                 (case_env_extension case)) ->
        (block_case_tags_read_b (type_tags_read_b statics vars)
           (env_extension_tags_read_b statics vars) fields case
         = true
         <-> block_case_tags_read (type_tags_read statics vars)
               (env_extension_tags_read statics vars) fields case)).
    { intros case [Htypes Hextension].
      apply block_case_tags_read_b_reflects; assumption. }
    apply andb_reflects.
    + apply keyed_at_binding_b_reflects. intros case Hlookup.
      destruct case as [case | ]; [ | exact always_true_reflects ].
      apply Hcase.
      exact (Hknown tag case
               (keyed_lookup_in Z.eqb Z.eqb_eq _ _ _ Hlookup)).
    + assert (Hother' :
        match other_tags with
        | Or_bottom.Bottom => true
        | Or_bottom.Ok case =>
          block_case_tags_read_b (type_tags_read_b statics vars)
            (env_extension_tags_read_b statics vars) fields case
        end
        = true
        <-> match other_tags with
            | Or_bottom.Bottom => True
            | Or_bottom.Ok case =>
              block_case_tags_read (type_tags_read statics vars)
                (env_extension_tags_read statics vars) fields case
            end).
      { destruct other_tags as [case | ];
          [ exact (Hcase case Hother) | exact always_true_reflects ]. }
      exact (lookup_or_other_reflects Z.eqb tag known_tags _ _ Hother').
  - (* Row_like_for_closures *)
    intros known_closures Hknown v slot value_slots.
    cbn [row_like_for_closures_tags_read_b row_like_for_closures_tags_read].
    apply keyed_at_binding_b_reflects. intros case Hlookup.
    destruct (Hknown slot case
                (keyed_lookup_in Pos.eqb Pos.eqb_eq _ _ _ Hlookup))
      as [Hentry Hextension].
    apply closures_case_tags_read_b_reflects;
      [ exact (Hentry v slot value_slots) | exact Hextension ].
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosure_types
      Hvalue_slot_types v slot value_slots.
    cbn [closures_entry_tags_read_b closures_entry_tags_read].
    apply andb_reflects.
    + apply (keyed_for_all_bindings_b_reflects Pos.eqb Pos.eqb_eq).
      intros g ty Hlookup.
      assert (Hty := Hclosure_types g ty
                       (keyed_lookup_in Pos.eqb Pos.eqb_eq _ _ _ Hlookup)).
      destruct (project_function_slot statics slot g v) as [closure | ];
        split.
      * intros Hb closure' [= <-]. apply Hty. exact Hb.
      * intros Hall. apply Hty. apply Hall. reflexivity.
      * intros _ closure Hsome. discriminate Hsome.
      * reflexivity.
    + apply (keyed_for_all_bindings_b_reflects Pos.eqb Pos.eqb_eq).
      intros w ty Hlookup.
      assert (Hty := Hvalue_slot_types w ty
                       (keyed_lookup_in Pos.eqb Pos.eqb_eq _ _ _ Hlookup)).
      destruct (lookup w value_slots) as [contents | ]; split.
      * intros Hb contents' [= <-]. apply Hty. exact Hb.
      * intros Hall. apply Hty. apply Hall. reflexivity.
      * intros _ contents Hsome. discriminate Hsome.
      * reflexivity.
  - (* Env_extension *)
    intros equations Hequations.
    cbn [env_extension_tags_read_b env_extension_tags_read].
    apply (keyed_for_all_bindings_b_reflects name_eqb
             name_eqb_decides_equality).
    intros n ty Hlookup.
    assert (Hty := Hequations n ty
                     (keyed_lookup_in name_eqb name_eqb_decides_equality _ _
                        _ Hlookup)).
    destruct (value_of_name vars n) as [v | ]; split.
    + intros Hb v' [= <-]. apply Hty. exact Hb.
    + intros Hall. apply Hty. apply Hall. reflexivity.
    + intros _ v Hsome. discriminate Hsome.
    + reflexivity.
Qed.

(* ======================================================================== *)
(* The theorems                                                             *)
(* ======================================================================== *)

Theorem type_tags_read_b_iff : type_tags_read_b_iff_statement.
Proof.
  intros statics vars v ty.
  exact (proj1 (tags_read_b_all statics vars) ty v).
Qed.

Theorem tags_read_b_iff : tags_read_b_iff_statement.
Proof.
  intros statics valuation tenv. unfold tags_read_b, tags_read.
  rewrite forallb_forall. split.
  - intros Hall n ty mode v Hlookup Hvalue.
    specialize (Hall (n, (ty, mode))
                  (keyed_lookup_in name_eqb name_eqb_decides_equality _ _ _
                     Hlookup)).
    simpl in Hall. rewrite Hlookup, Hvalue in Hall.
    apply type_tags_read_b_iff. exact Hall.
  - intros Hall [n entry] _. simpl.
    destruct (Keyed.lookup name_eqb n (Typing_env.names_to_types tenv))
      as [[ty mode] | ] eqn:Hlookup; [ | reflexivity ].
    destruct (value_of_name valuation n) as [v | ] eqn:Hvalue;
      [ | reflexivity ].
    apply type_tags_read_b_iff. exact (Hall n ty mode v Hlookup Hvalue).
Qed.
