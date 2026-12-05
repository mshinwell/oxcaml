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


(* The action of a renaming of symbols and code ids on a type.

   A renaming of symbols and code ids
   (FlambdaStaticNamesSpec.static_renaming) is a permutation of the
   symbols and a permutation of the code ids. [relabel_type r t] moves
   every symbol and every code id that the type [t] holds:
   - the symbol of an alias (the simple of an [Equals]);
   - the symbol of a name of which a naked immediate is the result of
     a relation;
   - in an environment extension, the symbol of a name that has an
     equation, and the type of the equation;
   - the code id of a function type.
   It moves no variable, and keeps every tag, slot, kind and number.
   FlambdaTypeRenameSpec.rename_type is the action of a renaming of
   variables; it keeps the symbols and the code ids. [relabel_type]
   goes through a type as [rename_type] does, and acts on symbols and
   code ids in the place of variables. So [relabel_function_type] has
   no companion there, and [rename_is_null] has none here.

   The meaning of a type (FlambdaTypeMeaningSpec.type_satisfied) takes
   a static environment, the values of the variables, and a value.
   Each of the three may hold symbols and code ids, and
   FlambdaStaticNamesSpec.v has the action on each:
   [relabel_static_env], [relabel_env] and [relabel_value].

   What is stated, in this order. The laws, the statement that the two
   actions commute, the four statements of lists, and the tests of
   well-formedness and of equality are each of a type and of an
   environment extension. The meaning has one statement for a type and
   one for an environment extension.
   - The laws of an action: the renaming that moves nothing leaves a
     type as it is; [compose_static_renaming second first] acts as
     [first], then [second]; a renaming and its inverse cancel, in
     either order.
   - The action commutes with [rename_type].
   - What a type relabelled has: the free variables of the type; its
     free names, its aliases and the names of its equations, each
     relabelled, in the same order and with the same kinds; the kind
     of the type.
   - The meaning: one renaming is applied to the type, the value, the
     static environment and the values of the variables. The value
     relabelled has the type relabelled, under the static environment
     relabelled and the values relabelled, exactly when the value has
     the type under the static environment and the values.
   - The tests: a type relabelled is well formed exactly when the type
     is; two types relabelled by one renaming are the same for
     FlambdaTypeEqualSpec.type_eqb exactly when the two types are; a
     type relabelled is written as bottom, or as unknown, exactly when
     the type is, and a row of blocks relabelled is written as bottom
     exactly when the row is.
   - An alias: the alias type of a simple, relabelled, is the alias
     type of the simple relabelled, and the alias that a type
     relabelled shows is the alias of the type, relabelled.
   The proofs are in FlambdaTypeRelabelProofs.v, and their lemmas
   about the meaning in FlambdaTypeRelabelMeaningProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaTypeEqualSpec
  FlambdaTypeRenameSpec.
Import ListNotations.

(* ======================================================================== *)
(* The action                                                               *)
(* ======================================================================== *)

(* A name: a symbol is moved, a variable is not. *)
Definition relabel_name (r : static_renaming) (n : name) : name :=
  match n with
  | Name_var x => Name_var x
  | Name_symbol s => Name_symbol (relabel_symbol r s)
  end.

(* A function type: its code id is moved. *)
Definition relabel_function_type (r : static_renaming) (code : function_type)
    : function_type :=
  Function_type (relabel_code_id r (function_type_code_id code)).

(* A type that is unknown, bottom, an alias or given by a head. The
   simple of an alias is moved by
   FlambdaStaticNamesSpec.relabel_simple, which moves a symbol and
   keeps a variable and a constant. *)
Definition relabel_descr {head : Type} (r : static_renaming)
    (relabel_head : head -> head) (ty : type_descr head) : type_descr head :=
  or_unknown_or_bottom_map
    (fun descr =>
       match descr with
       | No_alias head => No_alias (relabel_head head)
       | Equals s => Equals (relabel_simple r s)
       end)
    ty.

(* The head of a naked immediate: the symbol of each name of its
   relations is moved; the relations, the variables and the numbers
   are kept. *)
Definition relabel_head_of_kind_naked_immediate (r : static_renaming)
    (head : head_of_kind_naked_immediate) : head_of_kind_naked_immediate :=
  Head_of_kind_naked_immediate (naked_immediates head)
    (map (fun relation => (fst relation, relabel_name r (snd relation)))
       (inverse_relations head)).

(* A case of blocks. The two arguments stand for the functions being
   defined below. *)
Definition relabel_block_case (relabel_type : flambda_type -> flambda_type)
    (relabel_env_extension : env_extension -> env_extension)
    (case : row_like_block_case) : row_like_block_case :=
  Row_like_case (map relabel_type (case_maps_to case)) (case_index case)
    (relabel_env_extension (case_env_extension case)).

(* A case of closures: the index has slots only. *)
Definition relabel_closures_case
    (relabel_closures_entry : closures_entry -> closures_entry)
    (relabel_env_extension : env_extension -> env_extension)
    (case : row_like_closures_case) : row_like_closures_case :=
  Row_like_case (relabel_closures_entry (case_maps_to case)) (case_index case)
    (relabel_env_extension (case_env_extension case)).

(* The action on a type, and one function for each structure of the
   grammar; the extensions of a variant are moved where the variant
   is. A map keyed by tags or by slots keeps its keys. The
   variables that hold the results of [Is_int], [Get_tag] and
   [Is_null] are kept. The function types of an entry of closures are
   moved; [rename_closures_entry] keeps them. The equations of an
   environment extension are moved on both sides. *)
Fixpoint relabel_type (r : static_renaming) (t : flambda_type) {struct t}
    : flambda_type :=
  match t with
  | Type_value ty =>
    Type_value (relabel_descr r (relabel_head_of_kind_value r) ty)
  | Type_naked_immediate ty =>
    Type_naked_immediate
      (relabel_descr r (relabel_head_of_kind_naked_immediate r) ty)
  | Type_naked_number k ty =>
    Type_naked_number k (relabel_descr r (fun numbers => numbers) ty)
  | Type_rec_info ty => Type_rec_info (relabel_descr r (fun head => head) ty)
  | Type_region ty => Type_region (relabel_descr r (fun head => head) ty)
  end

with relabel_head_of_kind_value (r : static_renaming)
    (head : head_of_kind_value) {struct head} : head_of_kind_value :=
  match head with
  | Head_of_kind_value non_null is_null =>
    Head_of_kind_value
      (or_unknown_or_bottom_map (relabel_head_of_kind_value_non_null r)
         non_null)
      is_null
  end

with relabel_head_of_kind_value_non_null (r : static_renaming)
    (head : head_of_kind_value_non_null) {struct head}
    : head_of_kind_value_non_null :=
  match head with
  | Variant is_int immediates get_tag blocks extensions is_unique =>
    Variant is_int (or_unknown_map (relabel_type r) immediates) get_tag
      (or_unknown_map (relabel_row_like_for_blocks r) blocks)
      match extensions with
      | No_extensions => No_extensions
      | Ext when_immediate when_block =>
        Ext (relabel_env_extension r when_immediate)
          (relabel_env_extension r when_block)
      end
      is_unique
  | Mutable_block alloc_mode => Mutable_block alloc_mode
  | Boxed_number k contents alloc_mode =>
    Boxed_number k (relabel_type r contents) alloc_mode
  | Closures by_function_slot alloc_mode =>
    Closures (relabel_row_like_for_closures r by_function_slot) alloc_mode
  | String strs => String strs
  end

with relabel_row_like_for_blocks (r : static_renaming)
    (blocks : row_like_for_blocks) {struct blocks} : row_like_for_blocks :=
  match blocks with
  | Row_like_for_blocks known_tags other_tags alloc_mode =>
    Row_like_for_blocks
      (Keyed.map_values
         (or_unknown_map
            (relabel_block_case (relabel_type r) (relabel_env_extension r)))
         known_tags)
      (or_bottom_map
         (relabel_block_case (relabel_type r) (relabel_env_extension r))
         other_tags)
      alloc_mode
  end

with relabel_row_like_for_closures (r : static_renaming)
    (closures : row_like_for_closures) {struct closures}
    : row_like_for_closures :=
  match closures with
  | Row_like_for_closures known_closures =>
    Row_like_for_closures
      (map_values
         (relabel_closures_case (relabel_closures_entry r)
            (relabel_env_extension r))
         known_closures)
  end

with relabel_closures_entry (r : static_renaming) (entry : closures_entry)
    {struct entry} : closures_entry :=
  match entry with
  | Closures_entry function_types closure_types value_slot_types =>
    Closures_entry
      (map_values (or_unknown_map (relabel_function_type r)) function_types)
      (map_values (relabel_type r) closure_types)
      (map_values (relabel_type r) value_slot_types)
  end

with relabel_env_extension (r : static_renaming) (extension : env_extension)
    {struct extension} : env_extension :=
  match extension with
  | Env_extension equations =>
    Env_extension
      (map
         (fun equation =>
            (relabel_name r (fst equation), relabel_type r (snd equation)))
         equations)
  end.

(* ======================================================================== *)
(* The laws of an action                                                    *)
(* ======================================================================== *)

(* The renaming that moves nothing leaves a type, and an environment
   extension, as it is. *)
Definition relabel_type_identity_statement : Prop :=
  (∀ t : flambda_type, relabel_type identity_static_renaming t = t)
  ∧ (∀ extension : env_extension,
      relabel_env_extension identity_static_renaming extension = extension).

(* The action of a composition is the action of the first renaming,
   then that of the second. *)
Definition relabel_type_compose_statement : Prop :=
  (∀ (second first : static_renaming) (t : flambda_type),
    relabel_type (compose_static_renaming second first) t
    = relabel_type second (relabel_type first t))
  ∧ (∀ (second first : static_renaming) (extension : env_extension),
      relabel_env_extension (compose_static_renaming second first) extension
      = relabel_env_extension second (relabel_env_extension first extension)).

(* A renaming and its inverse cancel, in either order. *)
Definition relabel_type_inverse_statement : Prop :=
  (∀ (r : static_renaming) (t : flambda_type),
    relabel_type (inverse_static_renaming r) (relabel_type r t) = t
    ∧ relabel_type r (relabel_type (inverse_static_renaming r) t) = t)
  ∧ (∀ (r : static_renaming) (extension : env_extension),
      relabel_env_extension (inverse_static_renaming r)
        (relabel_env_extension r extension)
      = extension
      ∧ relabel_env_extension r
          (relabel_env_extension (inverse_static_renaming r) extension)
        = extension).

(* ======================================================================== *)
(* The action commutes with the renaming of variables                       *)
(* ======================================================================== *)

(* A renaming of variables and a renaming of symbols and code ids may
   be applied to a type, and to an environment extension, in either
   order. *)
Definition relabel_rename_type_statement : Prop :=
  (∀ (r : static_renaming) (rho : renaming) (t : flambda_type),
    relabel_type r (rename_type rho t) = rename_type rho (relabel_type r t))
  ∧ (∀ (r : static_renaming) (rho : renaming) (extension : env_extension),
      relabel_env_extension r (rename_env_extension rho extension)
      = rename_env_extension rho (relabel_env_extension r extension)).

(* ======================================================================== *)
(* What a type relabelled has                                               *)
(* ======================================================================== *)

(* Its free variables are those of the type. *)
Definition free_variables_relabel_type_statement : Prop :=
  (∀ (r : static_renaming) (t : flambda_type),
    free_variables (relabel_type r t) = free_variables t)
  ∧ (∀ (r : static_renaming) (extension : env_extension),
      free_variables_of_env_extension (relabel_env_extension r extension)
      = free_variables_of_env_extension extension).

(* Its free names, its aliases and the names of its equations are
   those of the type, relabelled, in the same order; an alias and the
   name of an equation keep their kinds. *)
Definition free_names_relabel_type_statement : Prop :=
  (∀ (r : static_renaming) (t : flambda_type),
    free_names (relabel_type r t) = map (relabel_name r) (free_names t))
  ∧ (∀ (r : static_renaming) (extension : env_extension),
      free_names_of_env_extension (relabel_env_extension r extension)
      = map (relabel_name r) (free_names_of_env_extension extension)).

Definition aliases_with_kinds_relabel_type_statement : Prop :=
  (∀ (r : static_renaming) (t : flambda_type),
    aliases_with_kinds (relabel_type r t)
    = map (fun alias => (relabel_simple r (fst alias), snd alias))
        (aliases_with_kinds t))
  ∧ (∀ (r : static_renaming) (extension : env_extension),
      aliases_of_env_extension (relabel_env_extension r extension)
      = map (fun alias => (relabel_simple r (fst alias), snd alias))
          (aliases_of_env_extension extension)).

Definition equation_names_relabel_type_statement : Prop :=
  (∀ (r : static_renaming) (t : flambda_type),
    equation_names_with_kinds (relabel_type r t)
    = map (fun equation => (relabel_name r (fst equation), snd equation))
        (equation_names_with_kinds t))
  ∧ (∀ (r : static_renaming) (extension : env_extension),
      equation_names_of_env_extension (relabel_env_extension r extension)
      = map (fun equation => (relabel_name r (fst equation), snd equation))
          (equation_names_of_env_extension extension)).

(* Its kind is that of the type. *)
Definition kind_relabel_type_statement : Prop :=
  ∀ (r : static_renaming) (t : flambda_type),
    kind (relabel_type r t) = kind t.

(* ======================================================================== *)
(* The meaning                                                              *)
(* ======================================================================== *)

(* One renaming is applied to the type, the value, the static
   environment and the values of the variables. The value relabelled
   has the type relabelled, under the static environment relabelled
   and the values relabelled, exactly when the value has the type
   under the static environment and the values. [relabel_env] keeps
   each variable and relabels its value. *)
Definition type_satisfied_relabel_statement : Prop :=
  ∀ (r : static_renaming) (statics : static_env) (vars : env) (v : value)
    (t : flambda_type),
    type_satisfied (relabel_static_env r statics) (relabel_env r vars)
      (relabel_value r v) (relabel_type r t)
    <-> type_satisfied statics vars v t.

(* The environment extension relabelled holds, under the static
   environment relabelled and the values of the variables relabelled,
   exactly when the extension holds under the static environment and
   the values of the variables. *)
Definition env_extension_satisfied_relabel_statement : Prop :=
  ∀ (r : static_renaming) (statics : static_env) (vars : env)
    (extension : env_extension),
    env_extension_satisfied (relabel_static_env r statics)
      (relabel_env r vars) (relabel_env_extension r extension)
    <-> env_extension_satisfied statics vars extension.

(* ======================================================================== *)
(* The tests of types                                                       *)
(* ======================================================================== *)

(* A type relabelled is well formed exactly when the type is. *)
Definition type_well_formed_relabel_statement : Prop :=
  (∀ (r : static_renaming) (t : flambda_type),
    type_well_formed (relabel_type r t) = type_well_formed t)
  ∧ (∀ (r : static_renaming) (extension : env_extension),
      env_extension_well_formed (relabel_env_extension r extension)
      = env_extension_well_formed extension).

(* Two types relabelled by one renaming are the same type for
   [type_eqb] exactly when the two types are. *)
Definition type_eqb_relabel_statement : Prop :=
  (∀ (r : static_renaming) (t t' : flambda_type),
    type_eqb (relabel_type r t) (relabel_type r t') = type_eqb t t')
  ∧ (∀ (r : static_renaming) (extension extension' : env_extension),
      env_extension_eqb (relabel_env_extension r extension)
        (relabel_env_extension r extension')
      = env_extension_eqb extension extension').

(* A type relabelled is written as bottom, or as unknown, exactly when
   the type is; and the same of a structure of blocks written as
   bottom. *)
Definition is_obviously_relabel_type_statement : Prop :=
  ∀ r : static_renaming,
    (∀ t : flambda_type,
      is_obviously_bottom (relabel_type r t) = is_obviously_bottom t)
    ∧ (∀ t : flambda_type,
        is_obviously_unknown (relabel_type r t) = is_obviously_unknown t)
    ∧ (∀ blocks : row_like_for_blocks,
        row_like_for_blocks_is_bottom (relabel_row_like_for_blocks r blocks)
        = row_like_for_blocks_is_bottom blocks).

(* ======================================================================== *)
(* An alias                                                                 *)
(* ======================================================================== *)

(* The alias type of a simple, relabelled, is the alias type of the
   simple relabelled, at the same kind. The alias that a type
   relabelled shows is the alias that the type shows, relabelled, and
   it shows none where the type shows none. *)
Definition relabel_type_alias_statement : Prop :=
  ∀ r : static_renaming,
    (∀ (k : flambda_kind) (s : simple),
      relabel_type r (alias_type_of k s) = alias_type_of k (relabel_simple r s))
    ∧ (∀ t : flambda_type,
        get_alias_opt (relabel_type r t)
        = option_map (relabel_simple r) (get_alias_opt t)).
