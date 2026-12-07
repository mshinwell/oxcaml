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


(* Helper lemmas of FlambdaTypeRelabelProofs.v: the action of a
   renaming of symbols and code ids on names, on the maps whose keys
   are names, and on what the meaning of a type reads. Nothing here
   needs review.

   The main lemma is one direction of the meaning of a type
   relabelled, for every renaming: a value that has a type under a
   static environment and the values of the variables has the type
   relabelled, the value, the static environment and the values all
   relabelled. It goes by [types_induction], with at each leaf the
   observation of the machine that commutes with the action
   (FlambdaStaticNamesPrimitiveProofs.v). The other direction is the
   same lemma at the inverse renaming. *)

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
  FlambdaTypeRenameSpec FlambdaTypeRenameProofs FlambdaTypeRelabelSpec.
Import ListNotations.

(* ======================================================================== *)
(* Names                                                                    *)
(* ======================================================================== *)

(* Two names relabelled are the same exactly when the names are. *)
Lemma name_eqb_relabelled (r : static_renaming) (n n' : name) :
  name_eqb (relabel_name r n) (relabel_name r n') = name_eqb n n'.
Proof. destruct n, n'; simpl; rewrite ?relabel_symbol_eqb; reflexivity. Qed.

Lemma relabel_name_inverse (r : static_renaming) (n : name) :
  relabel_name (inverse_static_renaming r) (relabel_name r n) = n
  ∧ relabel_name r (relabel_name (inverse_static_renaming r) n) = n.
Proof.
  destruct n as [x | s]; simpl; [ split; reflexivity | ].
  destruct (relabel_names_inverse r s) as [Hafter [Hbefore _]].
  rewrite Hafter, Hbefore. split; reflexivity.
Qed.

Lemma relabel_name_injective (r : static_renaming) (n n' : name) :
  relabel_name r n = relabel_name r n' -> n = n'.
Proof.
  intros Hsame. rewrite <- (proj1 (relabel_name_inverse r n)), Hsame.
  apply relabel_name_inverse.
Qed.

Lemma simple_of_relabel_name (r : static_renaming) (n : name) :
  simple_of_name (relabel_name r n) = relabel_simple r (simple_of_name n).
Proof. destruct n; reflexivity. Qed.

(* The value of a name relabelled, under the values of the variables
   relabelled, is the value of the name relabelled. *)
Lemma value_of_name_relabelled (r : static_renaming) (vars : env)
    (n : name) :
  value_of_name (relabel_env r vars) (relabel_name r n)
  = option_map (relabel_value r) (value_of_name vars n).
Proof.
  unfold value_of_name. rewrite simple_of_relabel_name.
  apply eval_simple_relabelled.
Qed.

(* A lookup in a map whose keys are names relabelled, and whose values
   are mapped by [f], is the lookup of the name relabelled back, mapped
   by [f]: the action is one to one on names. *)
Lemma keyed_lookup_relabelled_keys {A B : Type} (f : A -> B)
    (r : static_renaming) (n : name) (bindings : Keyed.finite_map name A) :
  Keyed.lookup name_eqb n
    (map (fun binding => (relabel_name r (fst binding), f (snd binding)))
       bindings)
  = option_map f
      (Keyed.lookup name_eqb (relabel_name (inverse_static_renaming r) n)
         bindings).
Proof.
  induction bindings as [ | [n1 a1] bindings IH]; simpl; [ reflexivity | ].
  replace (name_eqb n (relabel_name r n1))
    with (name_eqb (relabel_name (inverse_static_renaming r) n) n1).
  - destruct (name_eqb (relabel_name (inverse_static_renaming r) n) n1);
      [ reflexivity | exact IH ].
  - rewrite <- (name_eqb_relabelled r), (proj2 (relabel_name_inverse r n)).
    reflexivity.
Qed.

(* The same, at a name relabelled. *)
Lemma keyed_lookup_relabelled_key {A B : Type} (f : A -> B)
    (r : static_renaming) (n : name) (bindings : Keyed.finite_map name A) :
  Keyed.lookup name_eqb (relabel_name r n)
    (map (fun binding => (relabel_name r (fst binding), f (snd binding)))
       bindings)
  = option_map f (Keyed.lookup name_eqb n bindings).
Proof.
  rewrite keyed_lookup_relabelled_keys, (proj1 (relabel_name_inverse r n)).
  reflexivity.
Qed.

(* ======================================================================== *)
(* Values and environments                                                  *)
(* ======================================================================== *)

(* A value relabelled is a constant exactly when the value is that
   constant. *)
Lemma relabel_value_const (r : static_renaming) (v : value) (c : const) :
  relabel_value r v = Value_const c <-> v = Value_const c.
Proof. destruct v; simpl; split; intros Hv; congruence. Qed.

Lemma relabel_value_injective (r : static_renaming) (v w : value) :
  relabel_value r v = relabel_value r w -> v = w.
Proof.
  intros Hsame. rewrite <- (proj1 (relabel_value_inverse r v)), Hsame.
  apply relabel_value_inverse.
Qed.

Lemma relabel_env_inverse (r : static_renaming) (vars : env) :
  relabel_env (inverse_static_renaming r) (relabel_env r vars) = vars
  ∧ relabel_env r (relabel_env (inverse_static_renaming r) vars) = vars.
Proof.
  split; rewrite <- relabel_env_compose; apply relabel_env_fixed;
    first
      [ apply (proj1 (inverse_after_fixes r))
      | apply (proj2 (inverse_after_fixes r))
      | apply (proj1 (after_inverse_fixes r))
      | apply (proj2 (after_inverse_fixes r)) ].
Qed.

Section Observations.

Variable r : static_renaming.

(* The variable of a type that holds the result of a primitive holds
   it under the values of the variables relabelled: it holds a
   number. *)
Lemma variable_is_relabelled (vars : env) (x : option variable) (n : Z) :
  variable_is vars x n -> variable_is (relabel_env r vars) x n.
Proof.
  destruct x as [x | ]; simpl; [ | auto ].
  intros Hx. rewrite lookup_relabel_env, Hx. reflexivity.
Qed.

Lemma is_immediate_relabelled (v : value) :
  is_immediate v -> is_immediate (relabel_value r v).
Proof. intros [i ->]. exists i. reflexivity. Qed.

Lemma block_of_relabelled (statics : static_env) (v : value) (tag : Z)
    (fields : list value) :
  block_of statics v = Some (tag, fields) ->
  block_of (relabel_static_env r statics) (relabel_value r v)
  = Some (tag, map (relabel_value r) fields).
Proof. intros Hblock. rewrite block_of_relabel, Hblock. reflexivity. Qed.

(* A relation that holds of a value and a number holds of the value
   relabelled and the number, under the static environment
   relabelled. *)
Lemma relation_holds_relabelled (statics : static_env)
    (relation : Relation.t) (w : value) (i : Z) :
  relation_holds statics relation w i ->
  relation_holds (relabel_static_env r statics) relation (relabel_value r w)
    i.
Proof.
  destruct relation; simpl.
  - intros [[Hw Hi] | [Hkind [Hnot_null Hi]]].
    + left. rewrite Hw. split; [ reflexivity | exact Hi ].
    + right. rewrite kind_of_relabel_value.
      split; [ exact Hkind | ]. split; [ | exact Hi ].
      intros Hnull. apply Hnot_null.
      exact (proj1 (relabel_value_const r w Null) Hnull).
  - intros [[Himmediate Hi] | [[tag [fields Hblock]] Hi]].
    + left. split; [ exact (is_immediate_relabelled w Himmediate) | exact Hi ].
    + right. split; [ | exact Hi ].
      exists tag, (map (relabel_value r) fields).
      exact (block_of_relabelled statics w tag fields Hblock).
  - intros [Himmediate | [[fields Hblock] Htag]].
    + left. exact (is_immediate_relabelled w Himmediate).
    + right. split; [ | exact Htag ].
      exists (map (relabel_value r) fields).
      exact (block_of_relabelled statics w i fields Hblock).
Qed.

(* The index of a case of blocks admits the fields relabelled where it
   admits the fields: they have the same number and the same kinds. *)
Lemma block_index_satisfied_relabelled (tag : Z) (fields : list value)
    (index : row_like_index nat block_shape) :
  block_index_satisfied tag fields index ->
  block_index_satisfied tag (map (relabel_value r) fields) index.
Proof.
  unfold block_index_satisfied, block_has_shape.
  rewrite length_map, kinds_relabel. auto.
Qed.

Lemma fields_satisfied_relabelled (P Q : value -> flambda_type -> Prop)
    (f : flambda_type -> flambda_type) (tys : list flambda_type)
    (fields : list value) :
  (∀ ty : flambda_type,
    ty ∈ tys -> ∀ v : value, P v ty -> Q (relabel_value r v) (f ty)) ->
  fields_satisfied P tys fields ->
  fields_satisfied Q (map f tys) (map (relabel_value r) fields).
Proof.
  revert fields. induction tys as [ | ty tys IH]; intros fields Himpl.
  - auto.
  - destruct fields as [ | field fields]; simpl; [ auto | ].
    intros [Hfield Hfields]. split.
    + exact (Himpl ty (or_introl eq_refl) field Hfield).
    + apply IH; [ | exact Hfields ].
      intros ty' Hin. exact (Himpl ty' (or_intror Hin)).
Qed.

(* The value slots of a set of closures, relabelled. *)
Definition relabel_slot_values (value_slots : list (value_slot * value))
    : list (value_slot * value) :=
  map (fun slot => (fst slot, relabel_value r (snd slot))) value_slots.

(* The index of a case of closures reads the slots of a set, which the
   action keeps. *)
Lemma closures_index_satisfied_relabelled
    (functions : list (function_slot * code_id))
    (value_slots : list (value_slot * value))
    (index : row_like_index set_of_closures_contents unit) :
  closures_index_satisfied functions value_slots index ->
  closures_index_satisfied (relabel_function_decls r functions)
    (relabel_slot_values value_slots) index.
Proof.
  assert (Hfunctions :
    domain (relabel_function_decls r functions) = domain functions)
    by apply domain_map_values.
  assert (Hslots :
    domain (relabel_slot_values value_slots) = domain value_slots)
    by apply domain_map_values.
  unfold closures_index_satisfied. rewrite Hfunctions, Hslots. auto.
Qed.

End Observations.

(* ======================================================================== *)
(* The meaning of a type relabelled, one way                                *)
(* ======================================================================== *)

Section Relabelled_meaning.

Variable r : static_renaming.
Variable statics : static_env.
Variable vars : env.

Local Abbreviation statics' := (relabel_static_env r statics).
Local Abbreviation vars' := (relabel_env r vars).

Lemma descr_relabelled {head : Type} (k : flambda_kind)
    (head_satisfied head_satisfied' : head -> Prop)
    (relabel_head : head -> head) (v : value) (ty : type_descr head) :
  (∀ h : head,
    ty = Ok (No_alias h) -> head_satisfied h ->
    head_satisfied' (relabel_head h)) ->
  descr_satisfied vars k head_satisfied v ty ->
  descr_satisfied vars' k head_satisfied' (relabel_value r v)
    (relabel_descr r relabel_head ty).
Proof.
  destruct ty as [ | [h | s] | ]; simpl.
  - intros _ Hkind. rewrite kind_of_relabel_value. exact Hkind.
  - intros Hhead. exact (Hhead h eq_refl).
  - intros _ [Hs Hkind]. rewrite eval_simple_relabelled, Hs.
    rewrite kind_of_relabel_value. split; [ reflexivity | exact Hkind ].
  - intros _ [].
Qed.

Lemma type_satisfied_relabelled_all :
  (∀ (t : flambda_type) (v : value),
    type_satisfied statics vars v t ->
    type_satisfied statics' vars' (relabel_value r v) (relabel_type r t))
  ∧ (∀ (head : head_of_kind_value) (v : value),
      head_of_kind_value_satisfied statics vars v head ->
      head_of_kind_value_satisfied statics' vars' (relabel_value r v)
        (relabel_head_of_kind_value r head))
  ∧ (∀ (head : head_of_kind_value_non_null) (v : value),
      head_of_kind_value_non_null_satisfied statics vars v head ->
      head_of_kind_value_non_null_satisfied statics' vars'
        (relabel_value r v) (relabel_head_of_kind_value_non_null r head))
  ∧ (∀ (blocks : row_like_for_blocks) (tag : Z) (fields : list value),
      row_like_for_blocks_satisfied statics vars tag fields blocks ->
      row_like_for_blocks_satisfied statics' vars' tag
        (map (relabel_value r) fields) (relabel_row_like_for_blocks r blocks))
  ∧ (∀ (closures : row_like_for_closures) (v : value) (slot : function_slot)
       (functions : list (function_slot * code_id))
       (value_slots : list (value_slot * value)),
      row_like_for_closures_satisfied statics vars v slot functions
        value_slots closures ->
      row_like_for_closures_satisfied statics' vars' (relabel_value r v) slot
        (relabel_function_decls r functions)
        (relabel_slot_values r value_slots)
        (relabel_row_like_for_closures r closures))
  ∧ (∀ (entry : closures_entry) (v : value) (slot : function_slot)
       (functions : list (function_slot * code_id))
       (value_slots : list (value_slot * value)),
      closures_entry_satisfied statics vars v slot functions value_slots
        entry ->
      closures_entry_satisfied statics' vars' (relabel_value r v) slot
        (relabel_function_decls r functions)
        (relabel_slot_values r value_slots) (relabel_closures_entry r entry))
  ∧ (∀ extension : env_extension,
      env_extension_satisfied statics vars extension ->
      env_extension_satisfied statics' vars'
        (relabel_env_extension r extension)).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead v. simpl relabel_type. autorewrite with type_satisfied.
    apply descr_relabelled. intros h ->. exact (Hhead v).
  - (* Type_naked_immediate *)
    intros ty v. simpl relabel_type. autorewrite with type_satisfied.
    apply descr_relabelled. intros head _.
    intros [i [Hv [Hnumbers Hrelations]]]. exists i.
    split; [ rewrite Hv; reflexivity | ]. split; [ exact Hnumbers | ].
    intros relation n Hin. simpl in Hin.
    apply in_map_iff in Hin as [[relation0 n0] [Hrelabelled Hin]].
    simpl in Hrelabelled. injection Hrelabelled as <- <-.
    destruct (Hrelations relation0 n0 Hin) as [w [Hw Hholds]].
    exists (relabel_value r w).
    rewrite value_of_name_relabelled, Hw.
    split; [ reflexivity | ].
    exact (relation_holds_relabelled r statics relation0 w i Hholds).
  - (* Type_naked_number *)
    intros k ty v. simpl relabel_type. autorewrite with type_satisfied.
    apply descr_relabelled. intros numbers _ [c [n [Hv Hrest]]].
    exists c, n. rewrite Hv. split; [ reflexivity | exact Hrest ].
  - (* Type_rec_info *)
    intros ty v. simpl relabel_type. autorewrite with type_satisfied.
    apply descr_relabelled. intros h _ Hkind. simpl.
    rewrite kind_of_relabel_value. exact Hkind.
  - (* Type_region *)
    intros ty v. simpl relabel_type. autorewrite with type_satisfied.
    apply descr_relabelled. intros h _ Hkind. simpl.
    rewrite kind_of_relabel_value. exact Hkind.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null v. simpl relabel_head_of_kind_value.
    autorewrite with type_satisfied.
    intros [[Hnull His_null] | [Hnot_null [Hhead His_null]]].
    + left. split; [ rewrite Hnull; reflexivity | ].
      destruct is_null as [ | is_null]; [ exact His_null | ].
      exact (variable_is_relabelled r vars _ _ His_null).
    + right. split.
      { intros Hnull. apply Hnot_null.
        exact (proj1 (relabel_value_const r v Null) Hnull). }
      split.
      * destruct non_null as [ | head | ]; simpl.
        -- rewrite kind_of_relabel_value. exact Hhead.
        -- exact (Hnon_null v Hhead).
        -- exact Hhead.
      * destruct is_null as [ | is_null]; [ exact His_null | ].
        exact (variable_is_relabelled r vars _ _ His_null).
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions v.
    simpl relabel_head_of_kind_value_non_null.
    autorewrite with type_satisfied.
    intros [[i [Hv [His_int [Himmediate Hextension]]]]
           | [tag [fields [Hblock [His_int [Hget_tag [Hrow Hextension]]]]]]].
    + left. exists i. split; [ rewrite Hv; reflexivity | ].
      split; [ exact (variable_is_relabelled r vars _ _ His_int) | ]. split.
      * destruct immediates as [ty | ]; [ | exact I ].
        exact (Himmediates _ Himmediate).
      * destruct extensions as [ | when_immediate when_block]; [ exact I | ].
        exact (proj1 Hextensions Hextension).
    + right. exists tag, (map (relabel_value r) fields).
      split; [ exact (block_of_relabelled r statics v tag fields Hblock) | ].
      split; [ exact (variable_is_relabelled r vars _ _ His_int) | ].
      split; [ exact (variable_is_relabelled r vars _ _ Hget_tag) | ]. split.
      * destruct blocks as [blocks | ]; [ | exact I ].
        exact (Hblocks tag fields Hrow).
      * destruct extensions as [ | when_immediate when_block]; [ exact I | ].
        exact (proj2 Hextensions Hextension).
  - (* Mutable_block *)
    intros alloc_mode v. simpl relabel_head_of_kind_value_non_null.
    autorewrite with type_satisfied. auto.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents v.
    simpl relabel_head_of_kind_value_non_null.
    autorewrite with type_satisfied.
    intros [c [Hboxed [Hkind Hc]]]. exists c.
    split; [ rewrite boxed_number_of_relabel; exact Hboxed | ].
    split; [ exact Hkind | ]. exact (Hcontents _ Hc).
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures v.
    simpl relabel_head_of_kind_value_non_null.
    autorewrite with type_satisfied.
    intros [slot [functions [value_slots [Hclosure Hrow]]]].
    exists slot, (relabel_function_decls r functions),
      (relabel_slot_values r value_slots).
    split; [ rewrite closure_in_set_relabel, Hclosure; reflexivity | ].
    exact (Hclosures v slot functions value_slots Hrow).
  - (* String *)
    intros strs v. simpl relabel_head_of_kind_value_non_null.
    autorewrite with type_satisfied. rewrite string_of_relabel. auto.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother tag fields.
    simpl relabel_row_like_for_blocks.
    rewrite !row_like_for_blocks_find_iff, keyed_lookup_map_values.
    assert (Hcase :
      ∀ case : row_like_block_case,
        P_block_case
          (fun t =>
             ∀ v : value,
               type_satisfied statics vars v t ->
               type_satisfied statics' vars' (relabel_value r v)
                 (relabel_type r t))
          (fun extension =>
             env_extension_satisfied statics vars extension ->
             env_extension_satisfied statics' vars'
               (relabel_env_extension r extension))
          case ->
        row_like_block_case_satisfied statics vars tag fields case ->
        row_like_block_case_satisfied statics' vars' tag
          (map (relabel_value r) fields)
          (relabel_block_case (relabel_type r) (relabel_env_extension r)
             case)).
    { intros case [Htypes Hextension] [Hindex [Hfields Hext]].
      split; [ exact (block_index_satisfied_relabelled r _ _ _ Hindex) | ].
      split; [ | exact (Hextension Hext) ].
      exact (fields_satisfied_relabelled r _ _ _ _ _ Htypes Hfields). }
    destruct (Keyed.lookup Z.eqb tag known_tags) as [[case | ] | ] eqn:Hfind;
      simpl.
    + apply (keyed_lookup_in Z.eqb Z.eqb_eq) in Hfind.
      exact (Hcase case (Hknown tag case Hfind)).
    + auto.
    + destruct other_tags as [case | ]; simpl; [ | auto ].
      exact (Hcase case Hother).
  - (* Row_like_for_closures *)
    intros known_closures Hknown v slot functions value_slots.
    simpl relabel_row_like_for_closures.
    rewrite !row_like_for_closures_lookup_iff.
    intros [case [Hlookup [Hindex [Hentry Hextension]]]].
    exists (relabel_closures_case (relabel_closures_entry r)
              (relabel_env_extension r) case).
    rewrite lookup_map_values, Hlookup. split; [ reflexivity | ].
    apply lookup_in in Hlookup.
    destruct (Hknown slot case Hlookup) as [IHentry IHextension].
    split; [ exact (closures_index_satisfied_relabelled r _ _ _ Hindex) | ].
    split; [ | exact (IHextension Hextension) ].
    exact (IHentry v slot functions value_slots Hentry).
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosures Hslots
      v slot functions value_slots.
    simpl relabel_closures_entry.
    rewrite !closures_entry_lookup_iff.
    intros [Hfunctions [Hclosure_types Hvalue_slots]]. split; [ | split ].
    + intros g function_type' code' Hlookup Hcode.
      rewrite lookup_map_values in Hlookup.
      destruct (lookup g function_types) as [[function_type | ] | ]
        eqn:Hfound;
        simpl in Hlookup; try discriminate Hlookup.
      injection Hlookup as <-.
      rewrite lookup_relabel_decls in Hcode.
      destruct (lookup g functions) as [code | ] eqn:Hcode_found;
        simpl in Hcode; [ | discriminate Hcode ].
      injection Hcode as <-.
      rewrite (Hfunctions g function_type code Hfound Hcode_found).
      reflexivity.
    + intros g ty' closure' Hlookup Hproject.
      rewrite lookup_map_values in Hlookup.
      destruct (lookup g closure_types) as [ty | ] eqn:Hfound;
        [ | discriminate Hlookup ].
      injection Hlookup as <-.
      rewrite project_function_slot_relabel in Hproject.
      destruct (project_function_slot statics slot g v) as [closure | ]
        eqn:Hprojected;
        [ | discriminate Hproject ].
      injection Hproject as <-.
      apply (Hclosures g ty (lookup_in _ _ _ Hfound)).
      exact (Hclosure_types g ty closure Hfound Hprojected).
    + intros w ty' contents' Hlookup Hcontents.
      rewrite lookup_map_values in Hlookup.
      destruct (lookup w value_slot_types) as [ty | ] eqn:Hfound;
        [ | discriminate Hlookup ].
      injection Hlookup as <-.
      unfold relabel_slot_values in Hcontents.
      rewrite lookup_relabel_slots in Hcontents.
      destruct (lookup w value_slots) as [contents | ] eqn:Hcontents_found;
        [ | discriminate Hcontents ].
      injection Hcontents as <-.
      apply (Hslots w ty (lookup_in _ _ _ Hfound)).
      exact (Hvalue_slots w ty contents Hfound Hcontents_found).
  - (* Env_extension *)
    intros equations Htypes. simpl relabel_env_extension.
    rewrite !env_extension_lookup_iff.
    intros Hequations n ty' Hlookup.
    rewrite keyed_lookup_relabelled_keys in Hlookup.
    destruct
      (Keyed.lookup name_eqb (relabel_name (inverse_static_renaming r) n)
         equations)
      as [ty | ] eqn:Hfound;
      [ | discriminate Hlookup ].
    injection Hlookup as <-.
    destruct (Hequations _ ty Hfound) as [v [Hv Hty]].
    exists (relabel_value r v).
    rewrite <- (proj2 (relabel_name_inverse r n)), value_of_name_relabelled,
      Hv.
    split; [ reflexivity | ].
    exact (Htypes _ ty (keyed_lookup_in name_eqb name_eqb_eq _ _ _ Hfound)
             v Hty).
Qed.

End Relabelled_meaning.
