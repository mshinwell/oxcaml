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


(* This file defines boolean tests of the property of the tags,
   [type_tags_read] and [tags_read] (FlambdaModelTagsReadSpec.v), and states
   that the tests decide it. The property asks that each [Get_tag] relation
   be on a name that holds no immediate, in the parts of the type that the
   value selects, such as the case of the tag of a block. The file is about
   the model only; the proofs are in FlambdaModelTagsReadTestProofs.v.

   The recursion on types follows [type_satisfied_b] in
   FlambdaTypeMeaningBoolSpec.v. For a variant, the test returns [true] if
   the value is neither a tagged immediate nor a block. For a boxed-number
   type, it returns [true] if [boxed_number_of] finds no boxed number.

   [type_tags_read_b_iff_statement] states that the test of a type answers
   [true] exactly when [type_tags_read] holds of the value and the type.
   [tags_read_b_iff_statement] states the same of a typing environment.
   Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaWellFormedSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv.
From SimplifyAgainstModel Require Import FlambdaModelTagsReadSpec.
Import ListNotations.

(* The test of [is_immediate]. *)
Definition holds_immediate_value_b (w : value) : bool :=
  match w with
  | Value_const (Tagged_immediate _) => true
  | _ => false
  end.

(* The test of [relations_of_blocks]. *)
Definition relations_of_blocks_b (vars : env)
    (head : head_of_kind_naked_immediate) : bool :=
  every_b
    (fun relation =>
       match fst relation with
       | Relation.Get_tag =>
         match value_of_name vars (snd relation) with
         | Some w => negb (holds_immediate_value_b w)
         | None => true
         end
       | Relation.Is_null | Relation.Is_int => true
       end)
    (inverse_relations head).

(* The test of [descr_tags_read]. *)
Definition descr_tags_read_b {head : Type} (head_tags_read_b : head -> bool)
    (ty : type_descr head) : bool :=
  match ty with
  | Ok (No_alias head) => head_tags_read_b head
  | Ok (Equals _) | Unknown | Bottom => true
  end.

(* The test of [fields_tags_read]. *)
Definition fields_tags_read_b
    (type_tags_read_b : value -> flambda_type -> bool)
    : list flambda_type -> list value -> bool :=
  fix fields_tags_read_b (tys : list flambda_type) (fields : list value)
      : bool :=
    match tys, fields with
    | ty :: tys, field :: fields =>
      type_tags_read_b field ty && fields_tags_read_b tys fields
    | _, _ => true
    end.

(* The test of [block_case_tags_read]. *)
Definition block_case_tags_read_b
    (type_tags_read_b : value -> flambda_type -> bool)
    (env_extension_tags_read_b : env_extension -> bool)
    (fields : list value) (case : row_like_block_case) : bool :=
  fields_tags_read_b type_tags_read_b (case_maps_to case) fields
  && env_extension_tags_read_b (case_env_extension case).

(* The test of [closures_case_tags_read]. *)
Definition closures_case_tags_read_b
    (closures_entry_tags_read_b : closures_entry -> bool)
    (env_extension_tags_read_b : env_extension -> bool)
    (case : row_like_closures_case) : bool :=
  closures_entry_tags_read_b (case_maps_to case)
  && env_extension_tags_read_b (case_env_extension case).

(* The tests of [type_tags_read] and of the six functions defined with it. *)
Fixpoint type_tags_read_b (statics : static_env) (vars : env) (v : value)
    (t : flambda_type) {struct t} : bool :=
  match t with
  | Type_value ty =>
    descr_tags_read_b (head_of_kind_value_tags_read_b statics vars v) ty
  | Type_naked_immediate ty =>
    descr_tags_read_b (relations_of_blocks_b vars) ty
  | Type_naked_number _ _ | Type_rec_info _ | Type_region _ => true
  end

with head_of_kind_value_tags_read_b (statics : static_env) (vars : env)
    (v : value) (head : head_of_kind_value) {struct head} : bool :=
  match head with
  | Head_of_kind_value non_null _ =>
    match non_null with
    | Ok head => head_of_kind_value_non_null_tags_read_b statics vars v head
    | Unknown | Bottom => true
    end
  end

with head_of_kind_value_non_null_tags_read_b (statics : static_env)
    (vars : env) (v : value) (head : head_of_kind_value_non_null)
    {struct head} : bool :=
  match head with
  | Variant _ immediates _ blocks extensions _ =>
    match v with
    | Value_const (Tagged_immediate i) =>
      match immediates with
      | Or_unknown.Unknown => true
      | Or_unknown.Known ty =>
        type_tags_read_b statics vars (Value_const (Naked_immediate i)) ty
      end
      && match extensions with
         | No_extensions => true
         | Ext when_immediate _ =>
           env_extension_tags_read_b statics vars when_immediate
         end
    | _ =>
      match block_of statics v with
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
      end
    end
  | Mutable_block _ | String _ => true
  | Boxed_number _ contents _ =>
    match boxed_number_of statics v with
    | Some c => type_tags_read_b statics vars (Value_const c) contents
    | None => true
    end
  | Closures by_function_slot _ =>
    match closure_in_set statics v with
    | Some (slot, functions, value_slots) =>
      row_like_for_closures_tags_read_b statics vars v slot value_slots
        by_function_slot
    | None => true
    end
  end

with row_like_for_blocks_tags_read_b (statics : static_env) (vars : env)
    (tag : Z) (fields : list value) (blocks : row_like_for_blocks)
    {struct blocks} : bool :=
  match blocks with
  | Row_like_for_blocks known_tags other_tags _ =>
    Keyed.at_binding_b Z.eqb
      (fun case =>
         match case with
         | Or_unknown.Unknown => true
         | Or_unknown.Known case =>
           block_case_tags_read_b (type_tags_read_b statics vars)
             (env_extension_tags_read_b statics vars) fields case
         end)
      tag known_tags
    && match Keyed.lookup Z.eqb tag known_tags with
       | Some _ => true
       | None =>
         match other_tags with
         | Or_bottom.Bottom => true
         | Or_bottom.Ok case =>
           block_case_tags_read_b (type_tags_read_b statics vars)
             (env_extension_tags_read_b statics vars) fields case
         end
       end
  end

with row_like_for_closures_tags_read_b (statics : static_env) (vars : env)
    (v : value) (slot : function_slot)
    (value_slots : list (value_slot * value))
    (closures : row_like_for_closures) {struct closures} : bool :=
  match closures with
  | Row_like_for_closures known_closures =>
    at_binding_b
      (closures_case_tags_read_b
         (closures_entry_tags_read_b statics vars v slot value_slots)
         (env_extension_tags_read_b statics vars))
      slot known_closures
  end

with closures_entry_tags_read_b (statics : static_env) (vars : env)
    (v : value) (slot : function_slot)
    (value_slots : list (value_slot * value)) (entry : closures_entry)
    {struct entry} : bool :=
  match entry with
  | Closures_entry _ closure_types value_slot_types =>
    for_all_bindings_b
      (fun g ty =>
         match project_function_slot statics slot g v with
         | Some closure => type_tags_read_b statics vars closure ty
         | None => true
         end)
      closure_types
    && for_all_bindings_b
         (fun w ty =>
            match lookup w value_slots with
            | Some contents => type_tags_read_b statics vars contents ty
            | None => true
            end)
         value_slot_types
  end

with env_extension_tags_read_b (statics : static_env) (vars : env)
    (extension : env_extension) {struct extension} : bool :=
  match extension with
  | Env_extension equations =>
    Keyed.for_all_bindings_b name_eqb
      (fun n ty =>
         match value_of_name vars n with
         | Some v => type_tags_read_b statics vars v ty
         | None => true
         end)
      equations
  end.

(* The test of [tags_read]: [type_tags_read] holds of the value of each name
   that has one and of the type that the environment gives the name, which is
   the type that [Keyed.lookup] answers, not an older equation of the name. *)
Definition tags_read_b (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) : bool :=
  forallb
    (fun entry =>
       match
         Keyed.lookup name_eqb (fst entry) (Typing_env.names_to_types tenv),
         value_of_name valuation (fst entry)
       with
       | Some (ty, _), Some v => type_tags_read_b statics valuation v ty
       | _, _ => true
       end)
    (Typing_env.names_to_types tenv).

(* ======================================================================== *)
(* The test decides the property                                            *)
(* ======================================================================== *)

Definition type_tags_read_b_iff_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (v : value) (ty : flambda_type),
    type_tags_read_b statics vars v ty = true
    <-> type_tags_read statics vars v ty.

Definition tags_read_b_iff_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t),
    tags_read_b statics valuation tenv = true
    <-> tags_read statics valuation tenv.
