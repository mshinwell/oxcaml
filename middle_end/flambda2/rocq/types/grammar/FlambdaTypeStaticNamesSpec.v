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


(* The symbols and the code ids of a type.

   A renaming of symbols and code ids
   (FlambdaStaticNamesSpec.static_renaming) acts on a type by
   FlambdaTypeRelabelSpec.relabel_type. This file lists what the
   action moves in a type.
   - [symbols_of_type t]: the symbols among the free names of [t]
     (FlambdaTypeRenameSpec.free_names). Such a symbol is in an alias,
     among the names in the relations of a naked immediate, or is the
     name that an environment extension has an equation on.
   - [code_ids_of_type t]: the code id of each function type in [t].
     A function type holds no name, so the free names of a type do not
     give its code ids.
   Each list is in the order of the type. A symbol or a code id may be
   listed more than once, and those of a binding of a map that is
   shadowed are listed too. [symbols_of_env_extension] and
   [code_ids_of_env_extension] are the same lists of an environment
   extension.

   What is stated, in this order. Each statement is of a type and of
   an environment extension.
   - Two renamings that move each symbol and each code id of a type
     alike relabel the type alike. So a renaming that fixes each of
     them leaves the type as it is.
   - Two renamings that relabel a type alike move each symbol and each
     code id of the type alike.
   - The symbols and the code ids of a type relabelled are those of
     the type, relabelled, in the same order.
   - The action of a renaming of variables
     (FlambdaTypeRenameSpec.rename_type) leaves the two lists of a
     type as they are.
   The proofs are in FlambdaTypeStaticNamesProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaNominalSpec FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeRenameSpec FlambdaTypeRelabelSpec.
Import ListNotations.

(* ======================================================================== *)
(* The symbols                                                              *)
(* ======================================================================== *)

(* The symbol that a name is, where it is one. *)
Definition symbols_of_name (n : name) : list symbol :=
  match n with
  | Name_var _ => []
  | Name_symbol s => [s]
  end.

(* The symbol that a simple is, where it is one. *)
Definition symbols_of_simple (s : simple) : list symbol :=
  match s with
  | Symbol sym => [sym]
  | Var _ | Const _ => []
  end.

(* The symbols among the free names of a type, and of an environment
   extension, in the order of the free names. *)
Definition symbols_of_type (t : flambda_type) : list symbol :=
  flat_map symbols_of_name (free_names t).

Definition symbols_of_env_extension (extension : env_extension)
    : list symbol :=
  flat_map symbols_of_name (free_names_of_env_extension extension).

(* ======================================================================== *)
(* The code ids                                                             *)
(* ======================================================================== *)

(* The code id of each function type that is known, in a map from
   function slots to function types. *)
Definition code_ids_of_function_types
    (function_types : finite_map (Or_unknown.t function_type))
    : list code_id :=
  flat_map
    (fun binding =>
       match snd binding with
       | Or_unknown.Known code => [function_type_code_id code]
       | Or_unknown.Unknown => []
       end)
    function_types.

(* A case of blocks: the code ids of the types of its fields, in
   order, then those of its environment extension. The first two
   arguments stand for the functions being defined below. *)
Definition code_ids_of_block_case
    (code_ids_of_type : flambda_type -> list code_id)
    (code_ids_of_env_extension : env_extension -> list code_id)
    (case : row_like_block_case) : list code_id :=
  flat_map code_ids_of_type (case_maps_to case)
  ++ code_ids_of_env_extension (case_env_extension case).

(* The code ids of a type, with a function for each structure of the
   grammar that the recursion goes through. The recursion is that of
   FlambdaTypeRenameSpec.free_names. An alias, a naked immediate, a
   naked number, a [Rec_info] and a region hold no code id. A variant
   has the code ids of its immediates and of its blocks, where each is
   known, then those of its two extensions, where it has them. An
   entry of closures has the code ids of its function types, then
   those of its closure types and of the types of its value slots. An
   environment extension has the code ids of the type of each
   equation. *)
Fixpoint code_ids_of_type (t : flambda_type) : list code_id :=
  match t with
  | Type_value (Ok (No_alias head)) => code_ids_of_head_of_kind_value head
  | Type_value (Ok (Equals _)) | Type_value Unknown | Type_value Bottom => []
  | Type_naked_immediate _ | Type_naked_number _ _ | Type_rec_info _
  | Type_region _ => []
  end

with code_ids_of_head_of_kind_value (head : head_of_kind_value)
    : list code_id :=
  match head with
  | Head_of_kind_value non_null _ =>
    match non_null with
    | Ok head => code_ids_of_head_of_kind_value_non_null head
    | Unknown | Bottom => []
    end
  end

with code_ids_of_head_of_kind_value_non_null
    (head : head_of_kind_value_non_null) : list code_id :=
  match head with
  | Variant _ immediates _ blocks extensions _ =>
    match immediates with
    | Or_unknown.Known ty => code_ids_of_type ty
    | Or_unknown.Unknown => []
    end
    ++ match blocks with
       | Or_unknown.Known blocks => code_ids_of_row_like_for_blocks blocks
       | Or_unknown.Unknown => []
       end
    ++ match extensions with
       | No_extensions => []
       | Ext when_immediate when_block =>
         code_ids_of_env_extension when_immediate
         ++ code_ids_of_env_extension when_block
       end
  | Mutable_block _ | String _ => []
  | Boxed_number _ contents _ => code_ids_of_type contents
  | Closures by_function_slot _ =>
    code_ids_of_row_like_for_closures by_function_slot
  end

with code_ids_of_row_like_for_blocks (blocks : row_like_for_blocks)
    : list code_id :=
  match blocks with
  | Row_like_for_blocks known_tags other_tags _ =>
    flat_map
      (fun case =>
         match snd case with
         | Or_unknown.Known case =>
           code_ids_of_block_case code_ids_of_type code_ids_of_env_extension
             case
         | Or_unknown.Unknown => []
         end)
      known_tags
    ++ match other_tags with
       | Or_bottom.Ok case =>
         code_ids_of_block_case code_ids_of_type code_ids_of_env_extension
           case
       | Or_bottom.Bottom => []
       end
  end

with code_ids_of_row_like_for_closures (closures : row_like_for_closures)
    : list code_id :=
  match closures with
  | Row_like_for_closures known_closures =>
    flat_map
      (fun case =>
         code_ids_of_closures_entry (case_maps_to (snd case))
         ++ code_ids_of_env_extension (case_env_extension (snd case)))
      known_closures
  end

with code_ids_of_closures_entry (entry : closures_entry) : list code_id :=
  match entry with
  | Closures_entry function_types closure_types value_slot_types =>
    code_ids_of_function_types function_types
    ++ flat_map (fun binding => code_ids_of_type (snd binding)) closure_types
    ++ flat_map (fun binding => code_ids_of_type (snd binding))
         value_slot_types
  end

with code_ids_of_env_extension (extension : env_extension) : list code_id :=
  match extension with
  | Env_extension equations =>
    flat_map (fun binding => code_ids_of_type (snd binding)) equations
  end.

(* ======================================================================== *)
(* The symbols and the code ids of a type are a support                     *)
(* ======================================================================== *)

(* Two renamings that move each symbol and each code id of a type
   alike relabel the type alike. The same holds of an environment
   extension. *)
Definition relabel_type_extensional_statement : Prop :=
  (∀ (r r' : static_renaming) (t : flambda_type),
    (∀ s : symbol,
      s ∈ symbols_of_type t -> relabel_symbol r s = relabel_symbol r' s) ->
    (∀ id : code_id,
      id ∈ code_ids_of_type t -> relabel_code_id r id = relabel_code_id r' id)
    ->
    relabel_type r t = relabel_type r' t)
  ∧ (∀ (r r' : static_renaming) (extension : env_extension),
      (∀ s : symbol,
        s ∈ symbols_of_env_extension extension ->
        relabel_symbol r s = relabel_symbol r' s) ->
      (∀ id : code_id,
        id ∈ code_ids_of_env_extension extension ->
        relabel_code_id r id = relabel_code_id r' id) ->
      relabel_env_extension r extension = relabel_env_extension r' extension).

(* So a renaming that fixes each symbol and each code id of a type
   leaves the type as it is. The same holds of an environment
   extension. *)
Definition relabel_type_fixes_statement : Prop :=
  (∀ (r : static_renaming) (t : flambda_type),
    (∀ s : symbol, s ∈ symbols_of_type t -> relabel_symbol r s = s) ->
    (∀ id : code_id, id ∈ code_ids_of_type t -> relabel_code_id r id = id) ->
    relabel_type r t = t)
  ∧ (∀ (r : static_renaming) (extension : env_extension),
      (∀ s : symbol,
        s ∈ symbols_of_env_extension extension -> relabel_symbol r s = s) ->
      (∀ id : code_id,
        id ∈ code_ids_of_env_extension extension -> relabel_code_id r id = id)
      ->
      relabel_env_extension r extension = extension).

(* Two renamings that relabel a type alike move each symbol and each
   code id of the type alike. The same holds of an environment
   extension. *)
Definition relabel_type_alike_statement : Prop :=
  (∀ (r r' : static_renaming) (t : flambda_type),
    relabel_type r t = relabel_type r' t ->
    (∀ s : symbol,
      s ∈ symbols_of_type t -> relabel_symbol r s = relabel_symbol r' s)
    ∧ (∀ id : code_id,
        id ∈ code_ids_of_type t ->
        relabel_code_id r id = relabel_code_id r' id))
  ∧ (∀ (r r' : static_renaming) (extension : env_extension),
      relabel_env_extension r extension = relabel_env_extension r' extension
      ->
      (∀ s : symbol,
        s ∈ symbols_of_env_extension extension ->
        relabel_symbol r s = relabel_symbol r' s)
      ∧ (∀ id : code_id,
          id ∈ code_ids_of_env_extension extension ->
          relabel_code_id r id = relabel_code_id r' id)).

(* ======================================================================== *)
(* What the two actions do to the lists                                     *)
(* ======================================================================== *)

(* The symbols of a type relabelled are the symbols of the type,
   relabelled, in the same order. The same holds of an environment
   extension. *)
Definition symbols_of_relabel_type_statement : Prop :=
  (∀ (r : static_renaming) (t : flambda_type),
    symbols_of_type (relabel_type r t)
    = map (relabel_symbol r) (symbols_of_type t))
  ∧ (∀ (r : static_renaming) (extension : env_extension),
      symbols_of_env_extension (relabel_env_extension r extension)
      = map (relabel_symbol r) (symbols_of_env_extension extension)).

(* The code ids of a type relabelled are the code ids of the type,
   relabelled, in the same order. The same holds of an environment
   extension. *)
Definition code_ids_of_relabel_type_statement : Prop :=
  (∀ (r : static_renaming) (t : flambda_type),
    code_ids_of_type (relabel_type r t)
    = map (relabel_code_id r) (code_ids_of_type t))
  ∧ (∀ (r : static_renaming) (extension : env_extension),
      code_ids_of_env_extension (relabel_env_extension r extension)
      = map (relabel_code_id r) (code_ids_of_env_extension extension)).

(* The list of the symbols of a type renamed by a renaming of
   variables is the list of the symbols of the type. The same holds of
   an environment extension. *)
Definition symbols_of_rename_type_statement : Prop :=
  (∀ (rho : renaming) (t : flambda_type),
    symbols_of_type (rename_type rho t) = symbols_of_type t)
  ∧ (∀ (rho : renaming) (extension : env_extension),
      symbols_of_env_extension (rename_env_extension rho extension)
      = symbols_of_env_extension extension).

(* The list of the code ids of a type renamed by a renaming of
   variables is the list of the code ids of the type. The same holds
   of an environment extension. *)
Definition code_ids_of_rename_type_statement : Prop :=
  (∀ (rho : renaming) (t : flambda_type),
    code_ids_of_type (rename_type rho t) = code_ids_of_type t)
  ∧ (∀ (rho : renaming) (extension : env_extension),
      code_ids_of_env_extension (rename_env_extension rho extension)
      = code_ids_of_env_extension extension).
