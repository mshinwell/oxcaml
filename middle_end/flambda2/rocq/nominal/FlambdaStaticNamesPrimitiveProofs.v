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

(* Proofs of the statements of FlambdaStaticNamesPrimitiveSpec.v.
   Nothing here needs review.

   Each evaluation is taken apart into the observations of values that
   it makes, and each observation is shown to commute with the renaming
   by an equation. A lookup in the renamed static environment is the
   lookup renamed, and a test of two names by equality or by membership
   gives the same answer on the names renamed, because a permutation is
   one to one. The heap keeps its keys, so an allocation chooses the
   same location before and after the renaming. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec
  FlambdaSemanticsStateSpec FlambdaSemanticsLetSpec FlambdaSemanticsSpec
  FlambdaHeapExecNamedSpec FlambdaHeapLawsSpec FlambdaHeapLawsProofs
  FlambdaNominalSpec FlambdaNominalProofs FlambdaStaticNamesSpec
  FlambdaStaticNamesProofs FlambdaStaticNamesPrimitiveSpec.
Import ListNotations.

#[local] Arguments relabel_heap : simpl never.
#[local] Arguments relabel_env : simpl never.

(* ======================================================================== *)
(* Lookups and lists                                                        *)
(* ======================================================================== *)

Section Observations.

Variable r : static_renaming.

Lemma lookup_relabel_values (statics : static_env) (s : symbol) :
  lookup (relabel_symbol r s) (static_values (relabel_static_env r statics))
  = option_map (relabel_static_value r) (lookup s (static_values statics)).
Proof. exact (proj1 (lookup_relabel_statics r statics s s)). Qed.

(* The same, with the static environment renamed unfolded, as [simpl]
   leaves it. *)
Lemma lookup_relabel_values_unfolded (statics : static_env) (s : symbol) :
  lookup (relabel_symbol r s)
    (map
       (fun entry =>
          (relabel_symbol r (fst entry), relabel_static_value r (snd entry)))
       (static_values statics))
  = option_map (relabel_static_value r) (lookup s (static_values statics)).
Proof. exact (proj1 (lookup_relabel_statics r statics s s)). Qed.

Lemma lookup_relabel_code (statics : static_env) (id : code_id) :
  lookup (relabel_code_id r id) (static_code (relabel_static_env r statics))
  = option_map (relabel_code r) (lookup id (static_code statics)).
Proof. exact (proj2 (lookup_relabel_statics r statics id id)). Qed.

Lemma lookup_relabel_decls (decls : list (function_slot * code_id))
    (slot : function_slot) :
  lookup slot (relabel_function_decls r decls)
  = option_map (relabel_code_id r) (lookup slot decls).
Proof. apply lookup_map_values. Qed.

Lemma lookup_relabel_slots (slots : list (value_slot * value))
    (slot : value_slot) :
  lookup slot (map (fun slot => (fst slot, relabel_value r (snd slot))) slots)
  = option_map (relabel_value r) (lookup slot slots).
Proof. apply lookup_map_values. Qed.

Lemma lookup_relabel_closure_symbols (syms : list (function_slot * symbol))
    (slot : function_slot) :
  lookup slot
    (map (fun entry => (fst entry, relabel_symbol r (snd entry))) syms)
  = option_map (relabel_symbol r) (lookup slot syms).
Proof. apply lookup_map_values. Qed.

(* A name renamed is among the names renamed exactly where the name is
   among the names. *)
Lemma among_relabel_code_ids (id : code_id) (ids : list code_id) :
  among (relabel_code_id r id) (map (relabel_code_id r) ids) = among id ids.
Proof.
  unfold among. induction ids as [ | id' ids IH]; simpl; [ reflexivity | ].
  rewrite relabel_code_id_eqb, IH. reflexivity.
Qed.

Lemma is_some_option_map {A B : Type} (f : A -> B) (o : option A) :
  is_some (option_map f o) = is_some o.
Proof. destruct o; reflexivity. Qed.

Lemma forallb_map_relabel {A : Type} (f g : A -> bool) (act : A -> A)
    (l : list A) :
  (∀ x : A, f (act x) = g x) -> forallb f (map act l) = forallb g l.
Proof.
  intros Hf. induction l as [ | x l IH]; simpl; [ reflexivity | ].
  rewrite Hf, IH. reflexivity.
Qed.

(* ======================================================================== *)
(* The observations of values                                               *)
(* ======================================================================== *)

Lemma int_of_relabel_value (kind : standard_int) (v : value) :
  int_of_value kind (relabel_value r v) = int_of_value kind v.
Proof. destruct v; try reflexivity; destruct kind; reflexivity. Qed.

Lemma is_tagged_immediate_relabel (v : value) :
  is_tagged_immediate (relabel_value r v) = is_tagged_immediate v.
Proof.
  unfold is_tagged_immediate. rewrite int_of_relabel_value. reflexivity.
Qed.

Lemma kinds_relabel (vs : list value) :
  map kind_of_value (map (relabel_value r) vs) = map kind_of_value vs.
Proof.
  rewrite map_map. apply map_ext. intros v. apply kind_of_relabel_value.
Qed.

Lemma block_of_relabel (statics : static_env) (v : value) :
  block_of (relabel_static_env r statics) (relabel_value r v)
  = option_map (fun block => (fst block, map (relabel_value r) (snd block)))
      (block_of statics v).
Proof.
  destruct v; simpl; try reflexivity.
  rewrite lookup_relabel_values_unfolded.
  destruct (lookup s (static_values statics))
    as [[ | | tag fields | | | | ] | ];
    reflexivity.
Qed.

Lemma boxed_number_of_relabel (statics : static_env) (v : value) :
  boxed_number_of (relabel_static_env r statics) (relabel_value r v)
  = boxed_number_of statics v.
Proof.
  destruct v; simpl; try reflexivity.
  rewrite lookup_relabel_values_unfolded.
  destruct (lookup s (static_values statics))
    as [[ | | | contents | | | ] | ]; simpl; try reflexivity.
  destruct contents; reflexivity.
Qed.

Lemma string_of_relabel (statics : static_env) (v : value) :
  string_of (relabel_static_env r statics) (relabel_value r v)
  = string_of statics v.
Proof.
  destruct v; simpl; try reflexivity.
  rewrite lookup_relabel_values_unfolded.
  destruct (lookup s (static_values statics))
    as [[ | | | | bytes | | ] | ];
    reflexivity.
Qed.

Lemma array_of_relabel (statics : static_env) (v : value) :
  array_of (relabel_static_env r statics) (relabel_value r v)
  = option_map (map (relabel_value r)) (array_of statics v).
Proof.
  destruct v; simpl; try reflexivity.
  rewrite lookup_relabel_values_unfolded.
  destruct (lookup s (static_values statics))
    as [[ | | | | | elements | ] | ];
    reflexivity.
Qed.

(* A closure renamed has its code id renamed and the values of its
   value slots renamed. *)
Lemma closure_of_relabel (statics : static_env) (v : value) :
  closure_of (relabel_static_env r statics) (relabel_value r v)
  = option_map
      (fun called =>
         (relabel_code_id r (fst called),
          map (fun slot => (fst slot, relabel_value r (snd slot)))
            (snd called)))
      (closure_of statics v).
Proof.
  destruct v as [c | code slots | fslot decls slots | s | tag fields
    | elements | c | l | callee applied applied_arity];
    simpl; try reflexivity.
  - rewrite lookup_relabel_decls. destruct (lookup fslot decls); reflexivity.
  - rewrite lookup_relabel_values_unfolded.
    destruct (lookup s (static_values statics))
      as [[code slots | fslot syms decls slots | | | | | ] | ]; simpl;
      try reflexivity.
    rewrite lookup_relabel_decls. destruct (lookup fslot decls); reflexivity.
Qed.

Lemma closure_in_set_relabel (statics : static_env) (v : value) :
  closure_in_set (relabel_static_env r statics) (relabel_value r v)
  = option_map
      (fun set =>
         (fst (fst set), relabel_function_decls r (snd (fst set)),
          map (fun slot => (fst slot, relabel_value r (snd slot)))
            (snd set)))
      (closure_in_set statics v).
Proof.
  destruct v as [c | code slots | fslot decls slots | s | tag fields
    | elements | c | l | callee applied applied_arity];
    simpl; try reflexivity.
  - rewrite lookup_relabel_decls. destruct (lookup fslot decls); reflexivity.
  - rewrite lookup_relabel_values_unfolded.
    destruct (lookup s (static_values statics))
      as [[code slots | fslot syms decls slots | | | | | ] | ]; simpl;
      try reflexivity.
    rewrite lookup_relabel_decls. destruct (lookup fslot decls); reflexivity.
Qed.

Lemma project_value_slot_relabel (statics : static_env)
    (project_from : function_slot) (slot : value_slot) (v : value) :
  project_value_slot (relabel_static_env r statics) project_from slot
    (relabel_value r v)
  = option_map (relabel_value r)
      (project_value_slot statics project_from slot v).
Proof.
  unfold project_value_slot. rewrite closure_in_set_relabel.
  destruct (closure_in_set statics v) as [[[at_slot decls] slots] | ];
    simpl; [ | reflexivity ].
  destruct (Pos.eqb at_slot project_from);
    [ apply lookup_relabel_slots | reflexivity ].
Qed.

Lemma project_function_slot_relabel (statics : static_env)
    (move_from move_to : function_slot) (v : value) :
  project_function_slot (relabel_static_env r statics) move_from move_to
    (relabel_value r v)
  = option_map (relabel_value r)
      (project_function_slot statics move_from move_to v).
Proof.
  unfold project_function_slot.
  destruct v as [c | code slots | fslot decls slots | s | tag fields
    | elements | c | l | callee applied applied_arity];
    cbn [relabel_value]; try reflexivity.
  - (* A closure of one function. *)
    destruct (Pos.eqb move_from unnamed_function_slot),
      (Pos.eqb move_to unnamed_function_slot);
      reflexivity.
  - (* A closure of a set. *)
    destruct (Pos.eqb fslot move_from); [ | reflexivity ].
    rewrite !lookup_relabel_decls.
    destruct (lookup fslot decls); [ | reflexivity ]. cbn [option_map].
    destruct (lookup move_to decls); reflexivity.
  - (* A symbol. *)
    rewrite lookup_relabel_values.
    destruct (lookup s (static_values statics))
      as [[code slots | fslot syms decls slots | | | | | ] | ];
      cbn [option_map relabel_static_value]; try reflexivity.
    + destruct (Pos.eqb move_from unnamed_function_slot),
        (Pos.eqb move_to unnamed_function_slot);
        reflexivity.
    + destruct (Pos.eqb fslot move_from); [ | reflexivity ].
      rewrite !lookup_relabel_decls.
      destruct (lookup fslot decls); [ | reflexivity ]. cbn [option_map].
      destruct (lookup move_to decls); [ | reflexivity ]. cbn [option_map].
      rewrite lookup_relabel_closure_symbols.
      destruct (lookup move_to syms); reflexivity.
Qed.

Lemma partial_application_of_relabel (v : value) :
  partial_application_of (relabel_value r v)
  = option_map
      (fun partial =>
         (relabel_value r (fst (fst partial)),
          map (relabel_value r) (snd (fst partial)), snd partial))
      (partial_application_of v).
Proof. destruct v; reflexivity. Qed.

Lemma is_allocated_relabel (statics : static_env) (v : value) :
  is_allocated (relabel_static_env r statics) (relabel_value r v)
  = is_allocated statics v.
Proof.
  unfold is_allocated.
  rewrite closure_of_relabel, block_of_relabel, boxed_number_of_relabel,
    string_of_relabel, array_of_relabel, partial_application_of_relabel,
    !is_some_option_map.
  reflexivity.
Qed.

Lemma imported_of_relabel (statics : static_env) (v : value) :
  imported_of (relabel_static_env r statics) (relabel_value r v)
  = option_map (fun i => (relabel_symbol r (fst i), snd i))
      (imported_of statics v).
Proof.
  destruct v; cbn [relabel_value imported_of]; try reflexivity.
  rewrite lookup_relabel_values.
  destruct (lookup s (static_values statics))
    as [[ | | | | | | class] | ];
    reflexivity.
Qed.

Lemma is_imported_pointer_relabel (statics : static_env) (v : value) :
  is_imported_pointer (relabel_static_env r statics) (relabel_value r v)
  = is_imported_pointer statics v.
Proof.
  unfold is_imported_pointer. rewrite imported_of_relabel.
  destruct (imported_of statics v) as [[s [ | | ]] | ]; reflexivity.
Qed.

Lemma identity_of_relabel (statics : static_env) (v : value) :
  identity_of (relabel_static_env r statics) (relabel_value r v)
  = option_map (relabel_symbol r) (identity_of statics v).
Proof.
  unfold identity_of. rewrite imported_of_relabel.
  destruct (imported_of statics v) as [[s [ | | ]] | ]; reflexivity.
Qed.

Lemma bound_if_symbol_relabel (statics : static_env) (v : value) :
  bound_if_symbol (relabel_static_env r statics) (relabel_value r v)
  = bound_if_symbol statics v.
Proof.
  destruct v; cbn [relabel_value bound_if_symbol]; try reflexivity.
  rewrite lookup_relabel_values, is_some_option_map. reflexivity.
Qed.

(* Two identities are compared by their symbols, and the renaming keeps
   the answer. *)
Lemma eval_phys_equal_relabel (statics : static_env) (v1 v2 : value) :
  eval_phys_equal (relabel_static_env r statics) (relabel_value r v1)
    (relabel_value r v2)
  = eval_phys_equal statics v1 v2.
Proof.
  unfold eval_phys_equal.
  rewrite !int_of_relabel_value, !is_allocated_relabel,
    !is_imported_pointer_relabel, !identity_of_relabel.
  destruct (int_of_value Standard_tagged_immediate v1),
    (int_of_value Standard_tagged_immediate v2);
    try reflexivity.
  destruct (identity_of statics v1) as [s1 | ],
    (identity_of statics v2) as [s2 | ];
    cbn [option_map]; try reflexivity.
  rewrite relabel_symbol_eqb. reflexivity.
Qed.

Lemma eval_is_int_relabel (statics : static_env) (variant_only : bool)
    (v : value) :
  eval_is_int (relabel_static_env r statics) variant_only (relabel_value r v)
  = eval_is_int statics variant_only v.
Proof.
  unfold eval_is_int.
  rewrite is_tagged_immediate_relabel, block_of_relabel, is_some_option_map,
    is_allocated_relabel.
  reflexivity.
Qed.

(* Whether a value is the constant null. *)
Definition is_null_value (v : value) : bool :=
  match v with
  | Value_const Null => true
  | _ => false
  end.

(* [eval_is_null] with its test of the constant null taken out. *)
Lemma eval_is_null_cases (statics : static_env) (v : value) :
  eval_is_null statics v
  = if is_null_value v then Some true
    else if is_tagged_immediate v || is_allocated statics v then Some false
    else None.
Proof. destruct v; try destruct c; reflexivity. Qed.

Lemma eval_is_null_relabel (statics : static_env) (v : value) :
  eval_is_null (relabel_static_env r statics) (relabel_value r v)
  = eval_is_null statics v.
Proof.
  rewrite !eval_is_null_cases, is_tagged_immediate_relabel,
    is_allocated_relabel.
  replace (is_null_value (relabel_value r v)) with (is_null_value v)
    by (destruct v; reflexivity).
  reflexivity.
Qed.

(* ======================================================================== *)
(* Arrays and fields                                                        *)
(* ======================================================================== *)

Lemma array_element_ok_relabel (kind : array_kind) (v : value) :
  array_element_ok kind (relabel_value r v) = array_element_ok kind v.
Proof.
  destruct kind; simpl;
    first
      [ apply is_tagged_immediate_relabel
      | rewrite kind_of_relabel_value; reflexivity ].
Qed.

Lemma array_made_relabel (kind : array_kind) (vs : list value) :
  array_made kind (map (relabel_value r) vs)
  = option_map (map (relabel_value r)) (array_made kind vs).
Proof.
  unfold array_made.
  rewrite (forallb_map_relabel _ (array_element_ok kind))
    by (intros v; apply array_element_ok_relabel).
  destruct (forallb (array_element_ok kind) vs); reflexivity.
Qed.

Lemma array_index_relabel (elements : list value) (index : value) :
  array_index (map (relabel_value r) elements) (relabel_value r index)
  = array_index elements index.
Proof.
  unfold array_index. rewrite int_of_relabel_value, length_map.
  reflexivity.
Qed.

Lemma array_loaded_relabel (load_kind : array_load_kind)
    (elements : list value) (index : value) :
  array_loaded load_kind (map (relabel_value r) elements)
    (relabel_value r index)
  = option_map (relabel_value r) (array_loaded load_kind elements index).
Proof.
  unfold array_loaded. rewrite array_index_relabel.
  destruct (array_index elements index) as [i | ]; simpl; [ | reflexivity ].
  rewrite nth_error_map.
  destruct (nth_error elements i) as [v | ]; simpl; [ | reflexivity ].
  rewrite array_element_ok_relabel.
  destruct (array_element_ok _ v); reflexivity.
Qed.

Lemma replace_nth_map {A : Type} (f : A -> A) (n : nat) (x : A)
    (l : list A) :
  replace_nth n (f x) (map f l) = option_map (map f) (replace_nth n x l).
Proof.
  revert l. induction n as [ | n IH]; intros [ | y l]; simpl;
    try reflexivity.
  rewrite IH. destruct (replace_nth n x l); reflexivity.
Qed.

Lemma array_stored_relabel (set_kind : array_set_kind) (kind : array_kind)
    (elements : list value) (index new : value) :
  array_stored set_kind kind (map (relabel_value r) elements)
    (relabel_value r index) (relabel_value r new)
  = option_map (map (relabel_value r))
      (array_stored set_kind kind elements index new).
Proof.
  unfold array_stored.
  rewrite !array_element_ok_relabel, array_index_relabel.
  destruct (_ && _); [ | reflexivity ].
  destruct (array_index elements index) as [i | ]; simpl; [ | reflexivity ].
  apply replace_nth_map.
Qed.

Lemma array_length_of_relabel (elements : list value) :
  array_length_of (map (relabel_value r) elements)
  = option_map (relabel_value r) (array_length_of elements).
Proof.
  unfold array_length_of. rewrite length_map.
  destruct (in_range _ _); reflexivity.
Qed.

Lemma load_field_relabel (kind : block_access_kind) (field : Z) (tag : Z)
    (fields : list value) :
  load_field kind field tag (map (relabel_value r) fields)
  = option_map (relabel_value r) (load_field kind field tag fields).
Proof.
  destruct kind as [known_tag size field_kind]. simpl. rewrite length_map.
  destruct (_ && _); [ | reflexivity ].
  rewrite nth_error_map.
  destruct (nth_error fields (Z.to_nat field)) as [v | ]; simpl;
    [ | reflexivity ].
  rewrite kind_of_relabel_value, is_tagged_immediate_relabel.
  destruct
    match field_kind with
    | Any_value => kind_eqb (kind_of_value v) Value
    | Immediate => is_tagged_immediate v
    end;
    reflexivity.
Qed.

Lemma store_field_relabel (kind : block_access_kind) (field : Z)
    (new : value) (tag : Z) (fields : list value) :
  store_field kind field (relabel_value r new) tag
    (map (relabel_value r) fields)
  = option_map (map (relabel_value r))
      (store_field kind field new tag fields).
Proof.
  destruct kind as [known_tag size field_kind]. simpl. rewrite length_map.
  rewrite kind_of_relabel_value, is_tagged_immediate_relabel.
  destruct (_ && _); [ | reflexivity ].
  apply replace_nth_map.
Qed.

(* ======================================================================== *)
(* The primitives with no heap                                              *)
(* ======================================================================== *)

Lemma eval_block_load_relabel (statics : static_env)
    (kind : block_access_kind) (field : Z) (v : value) :
  eval_block_load (relabel_static_env r statics) kind field
    (relabel_value r v)
  = option_map (relabel_value r) (eval_block_load statics kind field v).
Proof.
  destruct kind as [tag size field_kind]. unfold eval_block_load.
  rewrite block_of_relabel.
  destruct (block_of statics v) as [[block_tag fields] | ];
    cbn [option_map fst snd]; [ | reflexivity ].
  rewrite length_map.
  destruct (_ && _ && _); [ | reflexivity ].
  rewrite nth_error_map.
  destruct (nth_error fields (Z.to_nat field)) as [loaded | ];
    cbn [option_map]; [ | reflexivity ].
  destruct field_kind;
    [ rewrite kind_of_relabel_value;
      destruct (kind_eqb (kind_of_value loaded) Value)
    | rewrite is_tagged_immediate_relabel;
      destruct (is_tagged_immediate loaded) ];
    reflexivity.
Qed.

Lemma eval_unary_relabel (statics : static_env) (u : unary_primitive)
    (v : value) :
  eval_unary_primitive (relabel_static_env r statics) u (relabel_value r v)
  = option_map (relabel_value r) (eval_unary_primitive statics u v).
Proof.
  destruct u as [kind mut field | variant_only | | | lkind | | kind
    | kind op | src dst | | kind | kind | | | reinterpret];
    cbn [eval_unary_primitive].
  - apply eval_block_load_relabel.
  - rewrite eval_is_int_relabel.
    destruct (eval_is_int statics variant_only v); reflexivity.
  - rewrite eval_is_null_relabel.
    destruct (eval_is_null statics v); reflexivity.
  - rewrite block_of_relabel.
    destruct (block_of statics v) as [[tag fields] | ]; reflexivity.
  - rewrite array_of_relabel.
    destruct (array_of statics v) as [elements | ]; cbn [option_map];
      [ apply array_length_of_relabel | reflexivity ].
  - rewrite string_of_relabel.
    destruct (string_of statics v) as [bytes | ]; [ | reflexivity ].
    cbv zeta. destruct (in_range _ _); reflexivity.
  - rewrite kind_of_relabel_value, bound_if_symbol_relabel.
    destruct (_ && _); reflexivity.
  - rewrite int_of_relabel_value.
    destruct (int_of_value kind v); reflexivity.
  - rewrite int_of_relabel_value.
    destruct (int_of_value src v); reflexivity.
  - rewrite int_of_relabel_value.
    destruct (int_of_value Standard_tagged_immediate v) as [i | ];
      [ | reflexivity ].
    destruct (Z.eqb i 0), (Z.eqb i 1); reflexivity.
  - rewrite boxed_number_of_relabel.
    destruct (boxed_number_of statics v) as [c | ]; [ | reflexivity ].
    destruct (is_number_of_kind kind c); reflexivity.
  - destruct v; cbn [relabel_value]; try reflexivity.
    destruct (is_number_of_kind kind c); reflexivity.
  - rewrite int_of_relabel_value.
    destruct (int_of_value Standard_tagged_immediate v); reflexivity.
  - rewrite int_of_relabel_value.
    destruct (int_of_value Standard_naked_immediate v); reflexivity.
  - destruct reinterpret; cbn [eval_reinterpret_64_bit_word];
      rewrite int_of_relabel_value;
      [ destruct (int_of_value Standard_tagged_immediate v)
      | destruct (int_of_value Standard_naked_int64 v) ];
      reflexivity.
Qed.

Lemma eval_string_load_relabel (statics : static_env)
    (width : string_accessor_width) (v1 v2 : value) :
  eval_string_load (relabel_static_env r statics) width (relabel_value r v1)
    (relabel_value r v2)
  = option_map (relabel_value r) (eval_string_load statics width v1 v2).
Proof.
  unfold eval_string_load. rewrite string_of_relabel, int_of_relabel_value.
  destruct (string_of statics v1) as [bytes | ]; [ | reflexivity ].
  destruct (int_of_value Standard_naked_nativeint v2) as [index | ];
    [ | reflexivity ].
  cbv zeta. destruct (_ && _); reflexivity.
Qed.

Lemma eval_binary_relabel (statics : static_env) (b : binary_primitive)
    (v1 v2 : value) :
  eval_binary_primitive (relabel_static_env r statics) b (relabel_value r v1)
    (relabel_value r v2)
  = option_map (relabel_value r) (eval_binary_primitive statics b v1 v2).
Proof.
  destruct b as [akind load_kind lmut | width | op | kind op | kind op
    | kind behaviour];
    cbn [eval_binary_primitive].
  - rewrite array_of_relabel.
    destruct (array_of statics v1) as [elements | ]; cbn [option_map];
      [ apply array_loaded_relabel | reflexivity ].
  - apply eval_string_load_relabel.
  - rewrite eval_phys_equal_relabel.
    destruct (eval_phys_equal statics v1 v2); reflexivity.
  - rewrite !int_of_relabel_value.
    destruct (int_of_value kind v1), (int_of_value kind v2);
      try reflexivity.
    destruct (eval_int_arith _ _ _ _); reflexivity.
  - rewrite !int_of_relabel_value.
    destruct (int_of_value kind v1),
      (int_of_value Standard_naked_immediate v2);
      try reflexivity.
    destruct (_ && _); reflexivity.
  - rewrite !int_of_relabel_value.
    destruct (int_of_value kind v1), (int_of_value kind v2); reflexivity.
Qed.

Lemma eval_variadic_relabel (statics : static_env)
    (p : variadic_primitive) (vs : list value) :
  eval_variadic_primitive (relabel_static_env r statics) p
    (map (relabel_value r) vs)
  = option_map (relabel_value r) (eval_variadic_primitive statics p vs).
Proof.
  destruct p as [[tag] | kind]; cbn [eval_variadic_primitive].
  - rewrite
      (forallb_map_relabel (fun v => kind_eqb (kind_of_value v) Value)
         (fun v => kind_eqb (kind_of_value v) Value))
      by (intros v; rewrite kind_of_relabel_value; reflexivity).
    rewrite
      (forallb_map_relabel (bound_if_symbol (relabel_static_env r statics))
         (bound_if_symbol statics))
      by (intros v; apply bound_if_symbol_relabel).
    destruct (_ && _); reflexivity.
  - rewrite array_made_relabel.
    destruct (array_made kind vs) as [elements | ]; cbn [option_map];
      [ | reflexivity ].
    rewrite
      (forallb_map_relabel (bound_if_symbol (relabel_static_env r statics))
         (bound_if_symbol statics))
      by (intros v; apply bound_if_symbol_relabel).
    destruct (forallb (bound_if_symbol statics) vs); reflexivity.
Qed.

End Observations.

Theorem eval_prim_relabelled : eval_prim_relabelled_statement.
Proof.
  intros r statics prim vs.
  destruct prim as [u | b | vp | hp | rp].
  - destruct vs as [ | v [ | v2 vs]]; try reflexivity.
    cbn [map eval_prim]. apply eval_unary_relabel.
  - destruct vs as [ | v1 [ | v2 [ | v3 vs]]]; try reflexivity.
    cbn [map eval_prim]. apply eval_binary_relabel.
  - cbn [eval_prim]. apply eval_variadic_relabel.
  - reflexivity.
  - reflexivity.
Qed.

Theorem eval_simple_relabelled : eval_simple_relabelled_statement.
Proof.
  intros r vars s.
  destruct s; cbn [relabel_simple eval_simple];
    [ apply lookup_relabel_env | reflexivity | reflexivity ].
Qed.

(* ======================================================================== *)
(* The primitives on the heap                                               *)
(* ======================================================================== *)

Section Heap.

Variable r : static_renaming.

Lemma location_of_relabel (v : value) :
  location_of (relabel_value r v) = location_of v.
Proof. destruct v; reflexivity. Qed.

Lemma is_location_relabel (v : value) :
  is_location (relabel_value r v) = is_location v.
Proof. destruct v; reflexivity. Qed.

Lemma is_bound_relabel_heap (h : heap) (l : location) :
  is_bound l (relabel_heap r h) = is_bound l h.
Proof.
  unfold is_bound. rewrite lookup_relabel_heap.
  destruct (lookup l h); reflexivity.
Qed.

(* The action keeps the keys of the heap, so an allocation chooses the
   same location in the heap renamed. *)
Lemma fresh_location_relabel (h : heap) :
  FlambdaHeapSpec.fresh_location (relabel_heap r h)
  = FlambdaHeapSpec.fresh_location h.
Proof.
  apply fresh_location_keys. unfold relabel_heap, map_values.
  rewrite map_map. reflexivity.
Qed.

Lemma argument_bound_relabel (statics : static_env) (h : heap) (v : value) :
  argument_bound (relabel_static_env r statics) (relabel_heap r h)
    (relabel_value r v)
  = argument_bound statics h v.
Proof.
  destruct v; cbn [relabel_value argument_bound]; try reflexivity.
  - unfold is_bound. rewrite lookup_relabel_values.
    destruct (lookup s (static_values statics)); reflexivity.
  - apply is_bound_relabel_heap.
Qed.

Lemma arguments_bound_relabel (statics : static_env) (h : heap)
    (vs : list value) :
  forallb (argument_bound (relabel_static_env r statics) (relabel_heap r h))
    (map (relabel_value r) vs)
  = forallb (argument_bound statics h) vs.
Proof.
  apply forallb_map_relabel. intros v. apply argument_bound_relabel.
Qed.

Lemma exec_unary_on_cell_relabel (u : unary_primitive) (l : location)
    (c : cell) :
  exec_unary_on_cell u l (relabel_cell r c)
  = option_map (relabel_value r) (exec_unary_on_cell u l c).
Proof.
  destruct c as [mut tag fields | kind elements]; destruct u;
    cbn [relabel_cell exec_unary_on_cell]; try reflexivity;
    first
      [ destruct (load_allowed _ _);
        [ apply load_field_relabel | reflexivity ]
      | destruct (kind_eqb _ _); reflexivity
      | apply array_length_of_relabel
      | destruct variant_only; reflexivity ].
Qed.

Lemma exec_binary_on_cell_relabel (b : binary_primitive) (l : location)
    (c : cell) (v2 : value) :
  exec_binary_on_cell b l (relabel_cell r c) (relabel_value r v2)
  = option_map (relabel_value r) (exec_binary_on_cell b l c v2).
Proof.
  destruct c as [mut tag fields | kind elements]; destruct b;
    cbn [relabel_cell exec_binary_on_cell]; try reflexivity.
  destruct (load_allowed _ _); [ apply array_loaded_relabel | reflexivity ].
Qed.

Lemma eval_phys_equal_location_relabel (statics : static_env)
    (v1 v2 : value) :
  eval_phys_equal_location (relabel_static_env r statics)
    (relabel_value r v1) (relabel_value r v2)
  = eval_phys_equal_location statics v1 v2.
Proof.
  rewrite !eval_phys_equal_location_cases, !location_of_relabel,
    !int_of_relabel_value, !is_allocated_relabel,
    !is_imported_pointer_relabel.
  reflexivity.
Qed.

Lemma phys_equal_on_location_relabel (b : binary_primitive)
    (vs : list value) :
  phys_equal_on_location b (map (relabel_value r) vs)
  = phys_equal_on_location b vs.
Proof.
  destruct b; destruct vs as [ | v1 [ | v2 [ | v3 vs]]]; simpl;
    try reflexivity.
  rewrite !is_location_relabel. reflexivity.
Qed.

Lemma binary_on_cell_relabel (b : binary_primitive) (vs : list value) :
  binary_on_cell b (map (relabel_value r) vs)
  = option_map (fun read => (fst read, relabel_value r (snd read)))
      (binary_on_cell b vs).
Proof.
  destruct b; destruct vs as [ | v1 [ | v2 [ | v3 vs]]]; try reflexivity;
    destruct v1; reflexivity.
Qed.

(* A primitive that leaves the heap as it is. *)
Lemma pure_relabel (statics : static_env) (h : heap) (prim : prim)
    (vs : list value) :
  (let* v :=
     eval_prim (relabel_static_env r statics) prim
       (map (relabel_value r) vs)
   in
   Some (v, relabel_heap r h))
  = option_map (relabel_value_and_heap r)
      (let* v := eval_prim statics prim vs in Some (v, h)).
Proof.
  rewrite eval_prim_relabelled.
  destruct (eval_prim statics prim vs); reflexivity.
Qed.

(* A primitive of the heap: an allocation binds the same location, and
   a write replaces the same cell, with its values renamed. *)
Lemma exec_heap_primitive_relabel (statics : static_env) (h : heap)
    (hp : heap_primitive) (vs : list value) :
  exec_heap_primitive (relabel_static_env r statics) (relabel_heap r h) hp
    (map (relabel_value r) vs)
  = option_map (relabel_value_and_heap r)
      (exec_heap_primitive statics h hp vs).
Proof.
  destruct hp as [mut tag | kind init field | kind | akind set_kind].
  - cbn [exec_heap_primitive].
    rewrite
      (forallb_map_relabel (fun v => kind_eqb (kind_of_value v) Value)
         (fun v => kind_eqb (kind_of_value v) Value))
      by (intros v; rewrite kind_of_relabel_value; reflexivity).
    destruct (forallb _ vs); [ | reflexivity ].
    rewrite fresh_location_relabel. reflexivity.
  - destruct vs as [ | v [ | new [ | v3 vs]]]; try reflexivity.
    change (map (relabel_value r) [v; new])
      with [relabel_value r v; relabel_value r new].
    rewrite !exec_block_set, location_of_relabel.
    destruct (location_of v) as [l | ]; [ | reflexivity ].
    rewrite lookup_relabel_heap.
    destruct (lookup l h) as [[[ | ] tag fields | akind elements] | ];
      try reflexivity.
    cbn [option_map relabel_cell]. rewrite store_field_relabel.
    destruct (store_field kind field new tag fields); reflexivity.
  - destruct vs as [ | v vs]; [ reflexivity | ].
    cbn [exec_heap_primitive].
    change (relabel_value r v :: map (relabel_value r) vs)
      with (map (relabel_value r) (v :: vs)).
    rewrite array_made_relabel.
    destruct (array_made kind (v :: vs)); [ | reflexivity ].
    cbn [option_map]. rewrite fresh_location_relabel. reflexivity.
  - destruct vs as [ | v [ | index [ | new [ | v4 vs]]]]; try reflexivity.
    change (map (relabel_value r) [v; index; new])
      with [relabel_value r v; relabel_value r index; relabel_value r new].
    rewrite !exec_array_set, location_of_relabel.
    destruct (location_of v) as [l | ]; [ | reflexivity ].
    rewrite lookup_relabel_heap.
    destruct (lookup l h) as [[mut tag fields | kind elements] | ];
      try reflexivity.
    cbn [option_map relabel_cell]. rewrite array_stored_relabel.
    destruct (array_stored set_kind kind elements index new); reflexivity.
Qed.

(* A primitive whose arguments are bound, by the cases of
   FlambdaHeapSpec.exec_bound_prim: on a location, on a cell, or with
   no heap. *)
Lemma exec_bound_prim_relabel (statics : static_env) (h : heap)
    (prim : prim) (vs : list value) :
  exec_bound_prim (relabel_static_env r statics) (relabel_heap r h) prim
    (map (relabel_value r) vs)
  = option_map (relabel_value_and_heap r)
      (exec_bound_prim statics h prim vs).
Proof.
  destruct prim as [u | b | vp | hp | rp].
  - destruct vs as [ | v [ | v2 vs]].
    + exact (pure_relabel statics h (Unary u) []).
    + change (map (relabel_value r) [v]) with [relabel_value r v].
      rewrite !exec_bound_prim_unary, location_of_relabel.
      destruct (location_of v) as [l | ].
      * rewrite lookup_relabel_heap.
        destruct (lookup l h) as [c | ]; cbn [option_map];
          [ | reflexivity ].
        rewrite exec_unary_on_cell_relabel.
        destruct (exec_unary_on_cell u l c); reflexivity.
      * rewrite eval_unary_relabel.
        destruct (eval_unary_primitive statics u v); reflexivity.
    + destruct v;
        match goal with
        | |- context [exec_bound_prim statics h (Unary u) ?l] =>
          exact (pure_relabel statics h (Unary u) l)
        end.
  - rewrite !exec_bound_prim_binary, phys_equal_on_location_relabel,
      binary_on_cell_relabel.
    destruct (phys_equal_on_location b vs).
    + destruct b; try reflexivity.
      destruct vs as [ | v1 [ | v2 [ | v3 vs]]]; try reflexivity.
      cbn [map]. rewrite eval_phys_equal_location_relabel.
      destruct (eval_phys_equal_location statics v1 v2); reflexivity.
    + destruct (binary_on_cell b vs) as [[l v2] | ];
        cbn [option_map fst snd].
      * rewrite lookup_relabel_heap.
        destruct (lookup l h) as [c | ]; cbn [option_map];
          [ | reflexivity ].
        rewrite exec_binary_on_cell_relabel.
        destruct (exec_binary_on_cell b l c v2); reflexivity.
      * exact (pure_relabel statics h (Binary b) vs).
  - exact (pure_relabel statics h (Variadic vp) vs).
  - exact (exec_heap_primitive_relabel statics h hp vs).
  - exact (pure_relabel statics h (Region_primitive rp) vs).
Qed.

End Heap.

Theorem exec_prim_relabelled : exec_prim_relabelled_statement.
Proof.
  intros r statics h prim vs. unfold exec_prim.
  rewrite arguments_bound_relabel.
  destruct (forallb (argument_bound statics h) vs);
    [ apply exec_bound_prim_relabel | reflexivity ].
Qed.

(* ======================================================================== *)
(* Defining expressions                                                     *)
(* ======================================================================== *)

Section Named.

Variable r : static_renaming.

Lemma eval_simples_relabel (vars : env) (args : list simple) :
  eval_simples (relabel_env r vars) (map (relabel_simple r) args)
  = option_map (map (relabel_value r)) (eval_simples vars args).
Proof.
  induction args as [ | s args IH]; cbn [map eval_simples];
    [ reflexivity | ].
  rewrite eval_simple_relabelled, IH.
  destruct (eval_simple vars s); cbn [option_map]; [ | reflexivity ].
  destruct (eval_simples vars args); reflexivity.
Qed.

Lemma eval_value_slots_relabel (vars : env)
    (slots : list (value_slot * simple)) :
  eval_value_slots (relabel_env r vars) (relabel_slot_simples r slots)
  = option_map
      (map (fun slot => (fst slot, relabel_value r (snd slot))))
      (eval_value_slots vars slots).
Proof.
  induction slots as [ | [slot s] slots IH]; [ reflexivity | ].
  change (relabel_slot_simples r ((slot, s) :: slots))
    with ((slot, relabel_simple r s) :: relabel_slot_simples r slots).
  cbn [eval_value_slots]. rewrite eval_simple_relabelled, IH.
  destruct (eval_simple vars s); cbn [option_map]; [ | reflexivity ].
  destruct (eval_value_slots vars slots); reflexivity.
Qed.

End Named.

Theorem eval_named_relabelled : eval_named_relabelled_statement.
Proof.
  intros r statics vars d.
  destruct d as [s | prim args | code slots | fslot decls slots
    | slot closure | pfrom slot closure | move_from move_to closure];
    cbn [relabel_named eval_named].
  - apply eval_simple_relabelled.
  - rewrite eval_simples_relabel.
    destruct (eval_simples vars args) as [vs | ]; cbn [option_map];
      [ apply eval_prim_relabelled | reflexivity ].
  - rewrite eval_value_slots_relabel.
    destruct (eval_value_slots vars slots); reflexivity.
  - rewrite lookup_relabel_decls.
    destruct (lookup fslot decls); cbn [option_map]; [ | reflexivity ].
    rewrite eval_value_slots_relabel.
    destruct (eval_value_slots vars slots); reflexivity.
  - rewrite eval_simple_relabelled.
    destruct (eval_simple vars closure) as [v | ]; cbn [option_map];
      [ | reflexivity ].
    rewrite closure_of_relabel.
    destruct (closure_of statics v) as [[code slots] | ];
      cbn [option_map fst snd];
      [ apply lookup_relabel_slots | reflexivity ].
  - rewrite eval_simple_relabelled.
    destruct (eval_simple vars closure) as [v | ]; cbn [option_map];
      [ | reflexivity ].
    apply project_value_slot_relabel.
  - rewrite eval_simple_relabelled.
    destruct (eval_simple vars closure) as [v | ]; cbn [option_map];
      [ | reflexivity ].
    apply project_function_slot_relabel.
Qed.

Theorem heap_exec_named_relabelled : heap_exec_named_relabelled_statement.
Proof.
  intros r statics h vars d.
  pose proof (eval_named_relabelled r statics vars d) as Heval.
  destruct d as [s | prim args | code slots | fslot decls slots
    | slot closure | pfrom slot closure | move_from move_to closure];
    cbn [relabel_named heap_exec_named] in *;
    try (rewrite Heval; destruct (eval_named statics vars _); reflexivity).
  rewrite eval_simples_relabel.
  destruct (eval_simples vars args) as [vs | ]; cbn [option_map];
    [ apply exec_prim_relabelled | reflexivity ].
Qed.

(* The same of FlambdaSemanticsLetSpec.exec_named, which the rule of a [Let]
   asks: it gives back the read record that it is given. *)
Lemma exec_named_relabel (r : static_renaming) (statics : static_env)
    (h : heap) (rd : read_record) (vars : env) (d : named) :
  exec_named (relabel_static_env r statics) (relabel_heap r h) rd
    (relabel_env r vars) (relabel_named r d)
  = option_map
      (fun result =>
         (relabel_value r (fst (fst result)),
          relabel_heap r (snd (fst result)), snd result))
      (exec_named statics h rd vars d).
Proof.
  pose proof (eval_named_relabelled r statics vars d) as Heval.
  destruct d as [s | prim args | code slots | fslot decls slots
    | slot closure | pfrom slot closure | move_from move_to closure];
    cbn [relabel_named exec_named] in *;
    try (rewrite Heval; destruct (eval_named statics vars _); reflexivity).
  rewrite eval_simples_relabel.
  destruct (eval_simples vars args) as [vs | ]; cbn [option_map];
    [ | reflexivity ].
  rewrite exec_prim_relabelled.
  destruct (exec_prim statics h prim vs) as [[v h'] | ]; reflexivity.
Qed.

(* ======================================================================== *)
(* The bindings of a [Let_static]                                           *)
(* ======================================================================== *)

(* A static constant renamed has the value renamed: its code ids and
   the symbols of the closures of a static set move with it. *)
Lemma eval_static_const_relabel (r : static_renaming) (vars : env)
    (const : static_const) :
  eval_static_const (relabel_env r vars) (relabel_static_const r const)
  = option_map (relabel_static_value r) (eval_static_const vars const).
Proof.
  destruct const as [code slots | fslot syms decls slots | tag fields
    | contents | bytes | elements];
    cbn [relabel_static_const eval_static_const].
  - rewrite eval_value_slots_relabel.
    destruct (eval_value_slots vars slots); reflexivity.
  - rewrite lookup_relabel_decls.
    destruct (lookup fslot decls); cbn [option_map]; [ | reflexivity ].
    rewrite eval_value_slots_relabel.
    destruct (eval_value_slots vars slots); reflexivity.
  - rewrite eval_simples_relabel.
    destruct (eval_simples vars fields); reflexivity.
  - rewrite eval_simple_relabelled.
    destruct (eval_simple vars contents); reflexivity.
  - reflexivity.
  - rewrite eval_simples_relabel.
    destruct (eval_simples vars elements); reflexivity.
Qed.

Theorem eval_static_bindings_relabelled :
  eval_static_bindings_relabelled_statement.
Proof.
  intros r vars bindings.
  induction bindings as [ | [id c | id | sym const] bindings IH];
    intros statics; cbn [map relabel_static_binding eval_static_bindings];
    [ reflexivity | | apply IH | ].
  - rewrite lookup_relabel_code.
    destruct (lookup id (static_code statics)); [ reflexivity | ].
    exact
      (IH (Static_env ((id, c) :: static_code statics)
             (static_values statics))).
  - rewrite lookup_relabel_values.
    destruct (lookup sym (static_values statics)); [ reflexivity | ].
    cbn [option_map]. rewrite eval_static_const_relabel.
    destruct (eval_static_const vars const) as [allocated | ];
      [ | reflexivity ].
    exact
      (IH (Static_env (static_code statics)
             ((sym, allocated) :: static_values statics))).
Qed.
