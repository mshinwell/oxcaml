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

(* Proofs of the statements of FlambdaModelTagsReadSpec.v. Nothing
   here needs review but that each theorem has the statement of its
   name. The two definitions of that file whose names end in
   [_not_proved] have no theorem: they are not proved. The proofs of
   the two statements about a type go by the model's induction on
   types ([types_induction], FlambdaTypeGrammarProofs.v), one case
   for each constructor; those of the steps of the environment go as
   the proofs of the same steps for [tags_of_blocks]
   (FlambdaModelExitsProofs.v), with the model's lemmas on the
   functions of the environment. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaWellFormedSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaJoinEnv FlambdaJoinSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelTagsReadSpec.
Import ListNotations.

(* ======================================================================== *)
(* The old property of a type gives this one                                *)
(* ======================================================================== *)

(* The names of one list of relations that are under [Get_tag]: what
   [tag_names] gives to [names_in]. *)
Definition tags_of_relations : list (Relation.t * name) -> list name :=
  flat_map
    (fun relation : Relation.t * name =>
       match fst relation with
       | Relation.Get_tag => [snd relation]
       | Relation.Is_null | Relation.Is_int => []
       end).

(* No name of the list holds an immediate. *)
Definition no_immediates (vars : env) (names : list name) : Prop :=
  ∀ (x : name) (w : value),
    x ∈ names -> value_of_name vars x = Some w -> ~ is_immediate w.

Lemma no_immediates_app (vars : env) (names names' : list name) :
  no_immediates vars (names ++ names') ->
  no_immediates vars names ∧ no_immediates vars names'.
Proof.
  intros Hall. split; intros x w Hin; apply Hall; apply in_or_app;
    [ left | right ]; exact Hin.
Qed.

Lemma no_immediates_flat_map {A : Type} (vars : env) (f : A -> list name)
    (l : list A) (a : A) :
  no_immediates vars (flat_map f l) -> a ∈ l -> no_immediates vars (f a).
Proof.
  intros Hall Hin x w Hx. apply Hall. apply in_flat_map. exists a.
  split; assumption.
Qed.

(* The fields have the property if every type of the case has it of
   every value. *)
Lemma fields_tags_read_of_all (P : value -> flambda_type -> Prop)
    (tys : list flambda_type) (fields : list value) :
  (∀ ty : flambda_type, ty ∈ tys -> ∀ field : value, P field ty) ->
  fields_tags_read P tys fields.
Proof.
  revert fields. induction tys as [ | ty tys IH]; intros fields Hall; simpl;
    [ exact I | ].
  destruct fields as [ | field fields]; [ exact I | ]. split.
  - exact (Hall ty (or_introl eq_refl) field).
  - apply IH. intros ty' Hin. apply Hall. right. exact Hin.
Qed.

Lemma block_case_gives_tags_read (statics : static_env) (vars : env)
    (case : row_like_block_case) (fields : list value) :
  (∀ ty : flambda_type,
    ty ∈ case_maps_to case ->
    no_immediates vars (names_in tags_of_relations ty) ->
    ∀ v : value, type_tags_read statics vars v ty) ->
  (no_immediates vars
     (names_of_env_extension tags_of_relations (case_env_extension case)) ->
   env_extension_tags_read statics vars (case_env_extension case)) ->
  no_immediates vars
    (names_of_block_case (names_in tags_of_relations)
       (names_of_env_extension tags_of_relations) case) ->
  block_case_tags_read (type_tags_read statics vars)
    (env_extension_tags_read statics vars) fields case.
Proof.
  intros Htypes Hextension Hgood. unfold names_of_block_case in Hgood.
  apply no_immediates_app in Hgood as [Hgood_types Hgood_extension].
  split; [ | exact (Hextension Hgood_extension) ].
  apply fields_tags_read_of_all. intros ty Hin field.
  apply (Htypes ty Hin).
  exact (no_immediates_flat_map vars _ _ ty Hgood_types Hin).
Qed.

Lemma tags_give_tags_read_all (statics : static_env) (vars : env) :
  (∀ t : flambda_type,
    no_immediates vars (names_in tags_of_relations t) ->
    ∀ v : value, type_tags_read statics vars v t)
  ∧ (∀ head : head_of_kind_value,
      no_immediates vars
        (names_of_head_of_kind_value tags_of_relations head) ->
      ∀ v : value, head_of_kind_value_tags_read statics vars v head)
  ∧ (∀ head : head_of_kind_value_non_null,
      no_immediates vars
        (names_of_head_of_kind_value_non_null tags_of_relations head) ->
      ∀ v : value, head_of_kind_value_non_null_tags_read statics vars v head)
  ∧ (∀ blocks : row_like_for_blocks,
      no_immediates vars
        (names_of_row_like_for_blocks tags_of_relations blocks) ->
      ∀ (tag : Z) (fields : list value),
        row_like_for_blocks_tags_read statics vars tag fields blocks)
  ∧ (∀ closures : row_like_for_closures,
      no_immediates vars
        (names_of_row_like_for_closures tags_of_relations closures) ->
      ∀ (v : value) (slot : function_slot)
        (value_slots : list (value_slot * value)),
        row_like_for_closures_tags_read statics vars v slot value_slots
          closures)
  ∧ (∀ entry : closures_entry,
      no_immediates vars (names_of_closures_entry tags_of_relations entry) ->
      ∀ (v : value) (slot : function_slot)
        (value_slots : list (value_slot * value)),
        closures_entry_tags_read statics vars v slot value_slots entry)
  ∧ (∀ extension : env_extension,
      no_immediates vars
        (names_of_env_extension tags_of_relations extension) ->
      env_extension_tags_read statics vars extension).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead. destruct ty as [ | [head | s] | ];
      try (intros _ v; exact I).
    exact Hhead.
  - (* Type_naked_immediate *)
    intros ty. destruct ty as [ | [head | s] | ]; try (intros _ v; exact I).
    intros Hgood v n w Hin Hvalue. apply (Hgood n w); [ | exact Hvalue ].
    cbn [names_in names_of_descr]. unfold tags_of_relations.
    apply in_flat_map. exists (Relation.Get_tag, n).
    split; [ exact Hin | left; reflexivity ].
  - (* Type_naked_number *)
    intros k ty _ v. exact I.
  - (* Type_rec_info *)
    intros ty _ v. exact I.
  - (* Type_region *)
    intros ty _ v. exact I.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null.
    destruct non_null as [ | head | ]; try (intros _ v; exact I).
    exact Hnon_null.
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions Hgood v.
    cbn [names_of_head_of_kind_value_non_null] in Hgood.
    apply no_immediates_app in Hgood as [Hgood_immediates Hgood].
    apply no_immediates_app in Hgood as [Hgood_blocks Hgood_extensions].
    cbn [head_of_kind_value_non_null_tags_read]. split.
    + intros i _. split.
      * destruct immediates as [ty | ];
          [ exact (Himmediates Hgood_immediates _) | exact I ].
      * destruct extensions as [ | when_immediate when_block];
          [ exact I | ].
        apply (proj1 Hextensions).
        exact (proj1 (no_immediates_app _ _ _ Hgood_extensions)).
    + intros tag fields _. split.
      * destruct blocks as [blocks | ];
          [ exact (Hblocks Hgood_blocks tag fields) | exact I ].
      * destruct extensions as [ | when_immediate when_block];
          [ exact I | ].
        apply (proj2 Hextensions).
        exact (proj2 (no_immediates_app _ _ _ Hgood_extensions)).
  - (* Mutable_block *)
    intros alloc_mode _ v. exact I.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents Hgood v c _.
    exact (Hcontents Hgood _).
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures Hgood v slot functions
      value_slots _.
    exact (Hclosures Hgood v slot value_slots).
  - (* String *)
    intros strs _ v. exact I.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother Hgood tag fields.
    cbn [names_of_row_like_for_blocks] in Hgood.
    apply no_immediates_app in Hgood as [Hgood_known Hgood_other].
    cbn [row_like_for_blocks_tags_read]. split.
    + apply (keyed_at_binding_lookup Z Z.eqb). intros case Hlookup.
      destruct case as [case | ]; [ | exact I ].
      assert (Hin := keyed_lookup_in Z.eqb Z.eqb_eq _ _ _ Hlookup).
      destruct (Hknown tag case Hin) as [Htypes Hextension].
      apply block_case_gives_tags_read; [ exact Htypes | exact Hextension | ].
      exact (no_immediates_flat_map vars _ _ _ Hgood_known Hin).
    + intros _. destruct other_tags as [case | ]; [ | exact I ].
      destruct Hother as [Htypes Hextension].
      apply block_case_gives_tags_read; assumption.
  - (* Row_like_for_closures *)
    intros known_closures Hknown Hgood v slot value_slots.
    cbn [names_of_row_like_for_closures] in Hgood.
    cbn [row_like_for_closures_tags_read].
    apply (keyed_at_binding_lookup function_slot Pos.eqb).
    intros case Hlookup.
    assert (Hin := keyed_lookup_in Pos.eqb Pos.eqb_eq _ _ _ Hlookup).
    destruct (Hknown slot case Hin) as [Hentry Hextension].
    assert (Hgood_case := no_immediates_flat_map vars _ _ _ Hgood Hin).
    apply no_immediates_app in Hgood_case as [Hgood_entry Hgood_extension].
    split; [ exact (Hentry Hgood_entry v slot value_slots) | ].
    exact (Hextension Hgood_extension).
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosure_types
      Hvalue_slot_types Hgood v slot value_slots.
    cbn [names_of_closures_entry] in Hgood.
    apply no_immediates_app in Hgood as [Hgood_closures Hgood_value_slots].
    cbn [closures_entry_tags_read]. split.
    + apply (keyed_for_all_bindings_lookup function_slot Pos.eqb Pos.eqb_eq).
      intros g ty Hlookup closure _.
      assert (Hin := keyed_lookup_in Pos.eqb Pos.eqb_eq _ _ _ Hlookup).
      apply (Hclosure_types g ty Hin).
      exact (no_immediates_flat_map vars _ _ _ Hgood_closures Hin).
    + apply (keyed_for_all_bindings_lookup value_slot Pos.eqb Pos.eqb_eq).
      intros w ty Hlookup contents _.
      assert (Hin := keyed_lookup_in Pos.eqb Pos.eqb_eq _ _ _ Hlookup).
      apply (Hvalue_slot_types w ty Hin).
      exact (no_immediates_flat_map vars _ _ _ Hgood_value_slots Hin).
  - (* Env_extension *)
    intros equations Hequations Hgood.
    cbn [names_of_env_extension] in Hgood. cbn [env_extension_tags_read].
    apply (keyed_for_all_bindings_lookup name name_eqb
             name_eqb_decides_equality).
    intros n ty Hlookup v _.
    assert (Hin := keyed_lookup_in name_eqb name_eqb_decides_equality _ _ _
                     Hlookup).
    apply (Hequations n ty Hin).
    exact (no_immediates_flat_map vars _ _ _ Hgood Hin).
Qed.

Theorem type_tags_give_tags_read : type_tags_give_tags_read_statement.
Proof.
  intros statics valuation v ty Hold.
  exact (proj1 (tags_give_tags_read_all statics valuation) ty Hold v).
Qed.

Theorem tags_give_tags_read : tags_give_tags_read_statement.
Proof.
  intros statics valuation tenv Hold n ty mode v Hlookup _.
  apply type_tags_give_tags_read. exact (Hold n ty mode Hlookup).
Qed.

(* ======================================================================== *)
(* The property depends on the variables that the type mentions             *)
(* ======================================================================== *)

(* The second valuation has what the first has of each variable of the
   list. *)
Definition agree_on (vars vars' : env) (xs : list variable) : Prop :=
  ∀ x : variable, x ∈ xs -> lookup x vars' = lookup x vars.

Lemma agree_on_app (vars vars' : env) (xs xs' : list variable) :
  agree_on vars vars' (xs ++ xs') ->
  agree_on vars vars' xs ∧ agree_on vars vars' xs'.
Proof.
  intros Hall. split; intros x Hin; apply Hall; apply in_or_app;
    [ left | right ]; exact Hin.
Qed.

Lemma agree_on_flat_map {A : Type} (vars vars' : env)
    (f : A -> list variable) (l : list A) (a : A) :
  agree_on vars vars' (flat_map f l) -> a ∈ l -> agree_on vars vars' (f a).
Proof.
  intros Hall Hin x Hx. apply Hall. apply in_flat_map. exists a.
  split; assumption.
Qed.

Lemma value_of_name_agree (vars vars' : env) (n : name) :
  agree_on vars vars' (free_variables_of_name n) ->
  value_of_name vars' n = value_of_name vars n.
Proof.
  destruct n as [x | s]; intros Hagree; [ | reflexivity ].
  apply Hagree. left. reflexivity.
Qed.

Lemma fields_tags_read_impl (P Q : value -> flambda_type -> Prop)
    (tys : list flambda_type) (fields : list value) :
  (∀ ty : flambda_type,
    ty ∈ tys -> ∀ field : value, P field ty -> Q field ty) ->
  fields_tags_read P tys fields -> fields_tags_read Q tys fields.
Proof.
  revert fields. induction tys as [ | ty tys IH]; intros fields Himpl; simpl;
    [ intros _; exact I | ].
  destruct fields as [ | field fields]; [ intros _; exact I | ].
  intros [Hfield Hfields]. split.
  - exact (Himpl ty (or_introl eq_refl) field Hfield).
  - revert Hfields. apply IH. intros ty' Hin. apply Himpl. right. exact Hin.
Qed.

Lemma block_case_tags_read_agree (statics : static_env) (vars vars' : env)
    (case : row_like_block_case) (fields : list value) :
  (∀ ty : flambda_type,
    ty ∈ case_maps_to case ->
    agree_on vars vars' (free_variables ty) ->
    ∀ v : value,
      type_tags_read statics vars v ty -> type_tags_read statics vars' v ty) ->
  (agree_on vars vars'
     (free_variables_of_env_extension (case_env_extension case)) ->
   env_extension_tags_read statics vars (case_env_extension case) ->
   env_extension_tags_read statics vars' (case_env_extension case)) ->
  agree_on vars vars'
    (free_variables_of_block_case free_variables
       free_variables_of_env_extension case) ->
  block_case_tags_read (type_tags_read statics vars)
    (env_extension_tags_read statics vars) fields case ->
  block_case_tags_read (type_tags_read statics vars')
    (env_extension_tags_read statics vars') fields case.
Proof.
  intros Htypes Hextension Hagree [Hfields Hread].
  unfold free_variables_of_block_case in Hagree.
  apply agree_on_app in Hagree as [Hagree_types Hagree_extension].
  split; [ | exact (Hextension Hagree_extension Hread) ].
  revert Hfields. apply fields_tags_read_impl. intros ty Hin field.
  apply (Htypes ty Hin).
  exact (agree_on_flat_map vars vars' _ _ ty Hagree_types Hin).
Qed.

Lemma tags_read_agreeing_all (statics : static_env) (vars vars' : env) :
  (∀ t : flambda_type,
    agree_on vars vars' (free_variables t) ->
    ∀ v : value,
      type_tags_read statics vars v t -> type_tags_read statics vars' v t)
  ∧ (∀ head : head_of_kind_value,
      agree_on vars vars' (free_variables_of_head_of_kind_value head) ->
      ∀ v : value,
        head_of_kind_value_tags_read statics vars v head ->
        head_of_kind_value_tags_read statics vars' v head)
  ∧ (∀ head : head_of_kind_value_non_null,
      agree_on vars vars'
        (free_variables_of_head_of_kind_value_non_null head) ->
      ∀ v : value,
        head_of_kind_value_non_null_tags_read statics vars v head ->
        head_of_kind_value_non_null_tags_read statics vars' v head)
  ∧ (∀ blocks : row_like_for_blocks,
      agree_on vars vars' (free_variables_of_row_like_for_blocks blocks) ->
      ∀ (tag : Z) (fields : list value),
        row_like_for_blocks_tags_read statics vars tag fields blocks ->
        row_like_for_blocks_tags_read statics vars' tag fields blocks)
  ∧ (∀ closures : row_like_for_closures,
      agree_on vars vars' (free_variables_of_row_like_for_closures closures) ->
      ∀ (v : value) (slot : function_slot)
        (value_slots : list (value_slot * value)),
        row_like_for_closures_tags_read statics vars v slot value_slots
          closures ->
        row_like_for_closures_tags_read statics vars' v slot value_slots
          closures)
  ∧ (∀ entry : closures_entry,
      agree_on vars vars' (free_variables_of_closures_entry entry) ->
      ∀ (v : value) (slot : function_slot)
        (value_slots : list (value_slot * value)),
        closures_entry_tags_read statics vars v slot value_slots entry ->
        closures_entry_tags_read statics vars' v slot value_slots entry)
  ∧ (∀ extension : env_extension,
      agree_on vars vars' (free_variables_of_env_extension extension) ->
      env_extension_tags_read statics vars extension ->
      env_extension_tags_read statics vars' extension).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead. destruct ty as [ | [head | s] | ];
      try (intros _ v _; exact I).
    exact Hhead.
  - (* Type_naked_immediate *)
    intros ty. destruct ty as [ | [head | s] | ];
      try (intros _ v _; exact I).
    intros Hagree v Hread n w Hin Hvalue. apply (Hread n w Hin).
    rewrite <- Hvalue. symmetry. apply value_of_name_agree.
    intros x Hx. apply Hagree.
    cbn [free_variables free_variables_of_descr].
    unfold free_variables_of_naked_immediate. apply in_flat_map.
    exists (Relation.Get_tag, n). split; [ exact Hin | exact Hx ].
  - (* Type_naked_number *)
    intros k ty _ v _. exact I.
  - (* Type_rec_info *)
    intros ty _ v _. exact I.
  - (* Type_region *)
    intros ty _ v _. exact I.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null Hagree v.
    cbn [free_variables_of_head_of_kind_value] in Hagree.
    apply agree_on_app in Hagree as [Hagree _].
    destruct non_null as [ | head | ]; try (intros _; exact I).
    exact (Hnon_null Hagree v).
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions Hagree v.
    cbn [free_variables_of_head_of_kind_value_non_null] in Hagree.
    apply agree_on_app in Hagree as [_ Hagree].
    apply agree_on_app in Hagree as [Hagree_immediates Hagree].
    apply agree_on_app in Hagree as [_ Hagree].
    apply agree_on_app in Hagree as [Hagree_blocks Hagree_extensions].
    cbn [head_of_kind_value_non_null_tags_read].
    intros [Hwhen_immediate Hwhen_block]. split.
    + intros i Hv. destruct (Hwhen_immediate i Hv) as [Hty Hextension].
      split.
      * destruct immediates as [ty | ];
          [ exact (Himmediates Hagree_immediates _ Hty) | exact I ].
      * destruct extensions as [ | when_immediate when_block];
          [ exact I | ].
        apply (proj1 Hextensions); [ | exact Hextension ].
        exact (proj1 (agree_on_app _ _ _ _ Hagree_extensions)).
    + intros tag fields Hblock.
      destruct (Hwhen_block tag fields Hblock) as [Hrow Hextension]. split.
      * destruct blocks as [blocks | ];
          [ exact (Hblocks Hagree_blocks tag fields Hrow) | exact I ].
      * destruct extensions as [ | when_immediate when_block];
          [ exact I | ].
        apply (proj2 Hextensions); [ | exact Hextension ].
        exact (proj2 (agree_on_app _ _ _ _ Hagree_extensions)).
  - (* Mutable_block *)
    intros alloc_mode _ v _. exact I.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents Hagree v Hread c Hboxed.
    exact (Hcontents Hagree _ (Hread c Hboxed)).
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures Hagree v Hread slot
      functions value_slots Hclosure.
    exact (Hclosures Hagree v slot value_slots
             (Hread slot functions value_slots Hclosure)).
  - (* String *)
    intros strs _ v _. exact I.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother Hagree tag fields.
    cbn [free_variables_of_row_like_for_blocks] in Hagree.
    apply agree_on_app in Hagree as [Hagree_known Hagree_other].
    cbn [row_like_for_blocks_tags_read]. intros [Hat Hothers]. split.
    + revert Hat. apply keyed_at_binding_impl. intros case Hlookup.
      destruct case as [case | ]; [ | intros _; exact I ].
      assert (Hin := keyed_lookup_in Z.eqb Z.eqb_eq _ _ _ Hlookup).
      destruct (Hknown tag case Hin) as [Htypes Hextension].
      apply block_case_tags_read_agree;
        [ exact Htypes | exact Hextension | ].
      exact (agree_on_flat_map vars vars' _ _ _ Hagree_known Hin).
    + intros Hnone. specialize (Hothers Hnone).
      destruct other_tags as [case | ]; [ | exact I ].
      destruct Hother as [Htypes Hextension]. revert Hothers.
      apply block_case_tags_read_agree; assumption.
  - (* Row_like_for_closures *)
    intros known_closures Hknown Hagree v slot value_slots.
    cbn [free_variables_of_row_like_for_closures] in Hagree.
    cbn [row_like_for_closures_tags_read].
    apply (keyed_at_binding_impl Pos.eqb). intros case Hlookup [Hentry Hext].
    assert (Hin := keyed_lookup_in Pos.eqb Pos.eqb_eq _ _ _ Hlookup).
    destruct (Hknown slot case Hin) as [IHentry IHextension].
    assert (Hagree_case := agree_on_flat_map vars vars' _ _ _ Hagree Hin).
    apply agree_on_app in Hagree_case as [Hagree_entry Hagree_extension].
    split; [ exact (IHentry Hagree_entry v slot value_slots Hentry) | ].
    exact (IHextension Hagree_extension Hext).
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosure_types
      Hvalue_slot_types Hagree v slot value_slots.
    cbn [free_variables_of_closures_entry] in Hagree.
    apply agree_on_app in Hagree as [Hagree_closures Hagree_value_slots].
    cbn [closures_entry_tags_read]. intros [Hclosures Hvalue_slots]. split.
    + revert Hclosures. apply (keyed_for_all_bindings_impl Pos.eqb).
      intros g ty Hlookup Hread closure Hproject.
      assert (Hin := keyed_lookup_in Pos.eqb Pos.eqb_eq _ _ _ Hlookup).
      apply (Hclosure_types g ty Hin); [ | exact (Hread closure Hproject) ].
      exact (agree_on_flat_map vars vars' _ _ _ Hagree_closures Hin).
    + revert Hvalue_slots. apply (keyed_for_all_bindings_impl Pos.eqb).
      intros w ty Hlookup Hread contents Hcontents.
      assert (Hin := keyed_lookup_in Pos.eqb Pos.eqb_eq _ _ _ Hlookup).
      apply (Hvalue_slot_types w ty Hin);
        [ | exact (Hread contents Hcontents) ].
      exact (agree_on_flat_map vars vars' _ _ _ Hagree_value_slots Hin).
  - (* Env_extension *)
    intros equations Hequations Hagree.
    cbn [free_variables_of_env_extension] in Hagree.
    cbn [env_extension_tags_read]. apply keyed_for_all_bindings_impl.
    intros n ty Hlookup Hread v Hvalue.
    assert (Hin := keyed_lookup_in name_eqb name_eqb_decides_equality _ _ _
                     Hlookup).
    assert (Hagree_equation
              := agree_on_flat_map vars vars' _ _ _ Hagree Hin).
    apply agree_on_app in Hagree_equation as [Hagree_name Hagree_type].
    apply (Hequations n ty Hin Hagree_type). apply Hread.
    rewrite <- Hvalue. symmetry. exact (value_of_name_agree _ _ _ Hagree_name).
Qed.

Theorem type_tags_read_agreeing : type_tags_read_agreeing_statement.
Proof.
  intros statics valuation valuation' v ty Hagree.
  exact (proj1 (tags_read_agreeing_all statics valuation valuation') ty
           Hagree v).
Qed.

(* A variable that the environment has a type for is known to it. *)
Lemma bound_variable_known (tenv : Typing_env.t) (x : variable) :
  Keyed.is_bound name_eqb (Name_var x) (Typing_env.names_to_types tenv)
  = true ->
  knows tenv x.
Proof.
  intros Hbound. apply keyed_is_bound_lookup in Hbound as [[ty mode] Hlookup].
  apply mem_var_lookup. exists ty, mode. exact Hlookup.
Qed.

Theorem tags_read_agreeing : tags_read_agreeing_statement.
Proof.
  intros statics valuation valuation' tenv Hwell_formed Hagree Hread n ty
    mode v Hlookup Hvalue.
  apply typing_env_well_formed_iff in Hwell_formed.
  destruct Hwell_formed as [(_ & _ & _ & Hclosed & _) _].
  apply (type_tags_read_agreeing statics valuation valuation').
  - intros x Hin. apply Hagree. apply bound_variable_known.
    exact (Hclosed n ty mode x Hlookup Hin).
  - apply (Hread n ty mode v Hlookup). rewrite <- Hvalue. symmetry.
    apply value_of_name_agree. destruct n as [x | s]; intros y Hy;
      [ | destruct Hy ].
    destruct Hy as [<- | []]. apply Hagree. apply mem_var_lookup.
    exists ty, mode. exact Hlookup.
Qed.

(* ======================================================================== *)
(* What the Switch on a tag takes                                           *)
(* ======================================================================== *)

Theorem tags_read_blocks : tags_read_blocks_statement.
Proof.
  intros statics valuation tenv n m mode v (_ & Htypes & _) Hread Hlookup
    Hvalue.
  destruct (Htypes n _ mode v Hlookup Hvalue) as [[[] _] | Hty].
  apply get_tag_for_block_satisfied in Hty.
  destruct Hty as (i & w & -> & Hw & [Himmediate | [[fields Hblock] Htag]]).
  - exfalso.
    exact (Hread n _ mode _ Hlookup Hvalue m w (or_introl eq_refl) Hw
             Himmediate).
  - exists i, w, fields. auto.
Qed.

(* ======================================================================== *)
(* The steps of the environment                                             *)
(* ======================================================================== *)

Theorem tags_read_create : tags_read_create_statement.
Proof. intros statics valuation n ty mode v Hlookup. discriminate Hlookup. Qed.

(* An unknown type asks nothing. *)
Lemma type_tags_read_unknown (statics : static_env) (vars : env) (v : value)
    (kind : flambda_kind) :
  type_tags_read statics vars v (unknown kind).
Proof. destruct kind as [ | nk | | ]; [ | destruct nk | | ]; exact I. Qed.

(* A binding of a variable changes the value of no other name. *)
Lemma value_of_other_name (valuation : env) (x : variable) (v : value)
    (n : name) :
  n <> Name_var x ->
  value_of_name ((x, v) :: valuation) n = value_of_name valuation n.
Proof.
  intros Hne. destruct n as [y | sym]; [ | reflexivity ].
  rewrite !value_of_name_var. apply lookup_other. intros ->.
  exact (Hne eq_refl).
Qed.

Theorem tags_read_defined : tags_read_defined_statement.
Proof.
  intros statics valuation tenv x kind mode v Hwf Hfresh Hread n ty btm w
    Hlookup Hvalue.
  rewrite add_variable_definition_lookup in Hlookup.
  destruct (keyed_eqb_spec name_eqb name_eqb_eq n (Name_var x))
    as [Heq | Hne].
  - injection Hlookup as <- _. apply type_tags_read_unknown.
  - rewrite (value_of_other_name valuation x v n Hne) in Hvalue.
    apply (type_tags_read_agreeing statics valuation);
      [ | exact (Hread n ty btm w Hlookup Hvalue) ].
    intros y Hin. apply lookup_other. intros ->.
    apply (well_formed_not_mentioned tenv x Hwf Hfresh).
    right. left. exists n, ty, btm. split; [ exact Hlookup | exact Hin ].
Qed.

Theorem tags_read_params : tags_read_params_statement.
Proof.
  intros statics valuation valuation' tenv params. revert tenv valuation.
  induction params as [ | [x kind] params IH];
    intros tenv valuation vs Hinvariant Hdistinct Hfresh Hbind Hread.
  - destruct vs; [ | discriminate Hbind ]. injection Hbind as <-.
    exact Hread.
  - destruct vs as [ | v vs]; [ discriminate Hbind | ]. simpl in Hbind.
    change (negb (among x (map fst params)) && distinct (map fst params)
            = true) in Hdistinct.
    apply andb_true_iff in Hdistinct. destruct Hdistinct as [Hx Hdistinct].
    apply negb_true_iff in Hx.
    assert (Hfresh_x : Typing_env.mem None tenv (Name_var x) = false).
    { apply Hfresh. left. reflexivity. }
    apply (IH (Typing_env.add_variable_definition tenv x kind
                 Name_mode.normal) ((x, v) :: valuation) vs).
    + apply add_variable_definition_invariant; assumption.
    + exact Hdistinct.
    + intros y Hin. rewrite mem_add_variable_definition.
      * apply Hfresh. right. exact Hin.
      * intros ->. apply among_In in Hin. congruence.
    + exact Hbind.
    + apply tags_read_defined;
        [ exact (proj1 Hinvariant) | exact Hfresh_x | exact Hread ].
Qed.

Theorem tags_read_typed : tags_read_typed_statement.
Proof.
  intros statics valuation tenv n ty Hread Hty m ty1 btm w Hlookup Hvalue.
  destruct (replace_equation_lookup_cases tenv n ty m ty1 btm Hlookup)
    as [[-> ->] | Hold];
    [ exact (Hty w Hvalue) | exact (Hread m ty1 btm w Hold Hvalue) ].
Qed.

Theorem tags_read_aliased : tags_read_aliased_statement.
Proof.
  intros statics valuation tenv c1 c2 result Hadd Hread n ty btm w Hlookup.
  pose proof (add_alias_frame tenv c1 c2 result Hadd) as Hframe.
  cbv zeta in Hframe.
  destruct Hframe as [_ [_ [_ [_ [Hnames _]]]]].
  rewrite Hnames in Hlookup. exact (Hread n ty btm w Hlookup).
Qed.
