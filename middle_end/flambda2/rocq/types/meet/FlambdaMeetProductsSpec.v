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


(* Statements of what the meets of products of FlambdaMeet.v keep.
   The products are maps, block fields, function types and closure entries.

   This file is to be reviewed: the definitions of what it is for each
   of these parts to fit an environment and to be true, and the
   statements, which are about functions of FlambdaMeet.v. They are in
   the form of FlambdaMeetStepsSpec.v ([part_meet_ok]), and are for
   the proof of the contract of the whole meet (FlambdaMeetSpec.v).
   The proofs are in FlambdaMeetProductsProofs.v, which needs no
   review.

   Five statements say that a meet is right, in the sense of
   [part_meet_ok], under their assumptions: [combine_results3], which puts
   three meets together, [map_meet], [meet_int_indexed_product] (the types
   of the fields of two blocks), [meet_function_type] and
   [meet_closures_entry]. Three more say, of any answer that [meet_answer]
   allows, that the map answered binds the keys of either input, the list
   of types answered is as long as the longer input, and the entry
   answered has types where either input has them.

   A product is true of a value here only if the value has every
   position that the product has a type for ([product_satisfied],
   [closures_entry_holds]), since a meet of products answers bottom if
   the meet at any position does. The index of a well-formed case gives
   these positions, but a closure type also needs its slot to be
   projectable: the half of [meet_call_ok] that says no value is lost
   assumes a valid static environment for this.

   The statements that [meet_int_indexed_product] and [meet_closures_entry]
   are right assume [meet_expanded_head_keeps] and
   [meet_expanded_head_sound] (FlambdaMeetSpec.v) of their argument [mh].
   The README.md of middle_end/flambda2/rocq/ explains the term valid
   static environment. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetStepsSpec FlambdaMeetEnvSpec.
Import ListNotations.

(* ======================================================================== *)
(* Three meets, one after the other                                         *)
(* ======================================================================== *)

(* [combine_results3] meets two things of three parts each by the meets
   of the parts, one after the other. The statement assumes that what
   [rebuild] makes fits if its parts do, and is true exactly when they are. *)
Definition combine_results3_ok_statement : Prop :=
  ∀ (A B C D : Type)
    (fits_a : Typing_env.t -> A -> Prop)
    (satisfied_a : static_env -> env -> A -> Prop)
    (fits_b : Typing_env.t -> B -> Prop)
    (satisfied_b : static_env -> env -> B -> Prop)
    (fits_c : Typing_env.t -> C -> Prop)
    (satisfied_c : static_env -> env -> C -> Prop)
    (fits_d : Typing_env.t -> D -> Prop)
    (satisfied_d : static_env -> env -> D -> Prop)
    (meet_a : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (meet_b : Meet_env.t -> B -> B -> option (Meet_result.t B))
    (meet_c : Meet_env.t -> C -> C -> option (Meet_result.t C))
    (rebuild : A -> B -> C -> D) (menv : Meet_env.t) (left_a right_a : A)
    (left_b right_b : B) (left_c right_c : C) (result : Meet_result.t D),
    let tenv := Meet_env.typing_env menv in
    part_stable fits_a satisfied_a ->
    part_stable fits_b satisfied_b ->
    part_stable fits_c satisfied_c ->
    part_meet_ok fits_a satisfied_a meet_a ->
    part_meet_ok fits_b satisfied_b meet_b ->
    part_meet_ok fits_c satisfied_c meet_c ->
    (∀ (tenv : Typing_env.t) (a : A) (b : B) (c : C),
       fits_a tenv a -> fits_b tenv b -> fits_c tenv c ->
       fits_d tenv (rebuild a b c)) ->
    (∀ (statics : static_env) (valuation : env) (a : A) (b : B) (c : C),
       satisfied_d statics valuation (rebuild a b c)
       <-> satisfied_a statics valuation a
           ∧ satisfied_b statics valuation b
           ∧ satisfied_c statics valuation c) ->
    typing_env_fits tenv ->
    fits_a tenv left_a ->
    fits_a tenv right_a ->
    fits_b tenv left_b ->
    fits_b tenv right_b ->
    fits_c tenv left_c ->
    fits_c tenv right_c ->
    combine_results3 menv meet_a meet_b meet_c left_a right_a left_b right_b
      left_c right_c rebuild
    = Some result ->
    meet_call_ok fits_d satisfied_d menv
      (rebuild left_a left_b left_c) (rebuild right_a right_b right_c) result.

(* ======================================================================== *)
(* What a meet answered                                                     *)
(* ======================================================================== *)

(* What a meet that answers [r] may be taken to have answered: the input
   that [r] names, either input if it names both, or the new thing. A
   meet of parts may answer its second input where a part answered both. *)
Definition meet_answer {A : Type} (r : meet_return_value A)
    (left right answer : A) : Prop :=
  match r with
  | Left_input => answer = left
  | Right_input => answer = right
  | Both_inputs => answer = left ∨ answer = right
  | New_result a => answer = a
  end.

Definition extract_value_answer_statement : Prop :=
  ∀ (A : Type) (r : meet_return_value A) (left right : A),
    meet_answer r left right (extract_value r left right).

(* ======================================================================== *)
(* Maps                                                                     *)
(* ======================================================================== *)

(* A map fits an environment when it binds each key at most once and
   what it binds fits. *)
Definition map_fits {K A : Type} (eqb : K -> K -> bool)
    (fits : Typing_env.t -> A -> Prop) (tenv : Typing_env.t)
    (bindings : Keyed.finite_map K A) : Prop :=
  Keyed.distinct eqb (keys bindings) = true
  ∧ ∀ (key : K) (a : A),
      Keyed.lookup eqb key bindings = Some a -> fits tenv a.

(* A map is true when what it binds each key to is true for that key. *)
Definition map_satisfied {K A : Type} (eqb : K -> K -> bool)
    (satisfied : K -> static_env -> env -> A -> Prop) (statics : static_env)
    (valuation : env) (bindings : Keyed.finite_map K A) : Prop :=
  ∀ (key : K) (a : A),
    Keyed.lookup eqb key bindings = Some a ->
    satisfied key statics valuation a.

(* The meet of two maps, [map_meet], is right, assuming that [eqb]
   decides equality and that, for every key, the meet of what the maps
   bind is right and [part_stable] holds. *)
Definition map_meet_ok_statement : Prop :=
  ∀ (K A : Type) (eqb : K -> K -> bool)
    (fits : Typing_env.t -> A -> Prop)
    (satisfied : K -> static_env -> env -> A -> Prop)
    (meet_data : Meet_env.t -> A -> A -> option (Meet_result.t A)),
    decides_equality eqb ->
    (∀ key : K, part_stable fits (satisfied key)) ->
    (∀ key : K, part_meet_ok fits (satisfied key) meet_data) ->
    part_meet_ok (map_fits eqb fits) (map_satisfied eqb satisfied)
      (map_meet eqb meet_data).

(* The map answered binds the keys that either input binds. *)
Definition map_meet_keys_statement : Prop :=
  ∀ (K A : Type) (eqb : K -> K -> bool)
    (meet_data : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (menv menv' : Meet_env.t) (left right answer : Keyed.finite_map K A)
    (r : meet_return_value (Keyed.finite_map K A)) (key : K),
    decides_equality eqb ->
    map_meet eqb meet_data menv left right = Some (Meet_result.Ok r menv') ->
    meet_answer r left right answer ->
    Keyed.is_bound eqb key answer
    = Keyed.is_bound eqb key left || Keyed.is_bound eqb key right.

(* ======================================================================== *)
(* The fields of a block                                                    *)
(* ======================================================================== *)

(* The types of the fields of a block fit an environment when each does. *)
Definition product_fits (tenv : Typing_env.t) (tys : list flambda_type)
    : Prop :=
  ∀ ty : flambda_type, ty ∈ tys -> type_fits tenv ty.

(* They are true of the fields of a block when the block has a field of
   each type at its position: [fields_satisfied], with no more types than
   fields ([product_satisfied_fields_statement]). *)
Definition product_satisfied (fields : list value) (statics : static_env)
    (valuation : env) (tys : list flambda_type) : Prop :=
  ∀ (i : nat) (ty : flambda_type),
    nth_error tys i = Some ty ->
    ∃ field : value,
      nth_error fields i = Some field
      ∧ type_satisfied statics valuation field ty.

Definition product_satisfied_fields_statement : Prop :=
  ∀ (fields : list value) (statics : static_env) (valuation : env)
    (tys : list flambda_type),
    product_satisfied fields statics valuation tys
    <-> length tys <= length fields
        ∧ fields_satisfied (type_satisfied statics valuation) tys fields.

(* [meet_int_indexed_product], the meet of the types of the fields of
   two blocks, is right for the fields of any block. *)
Definition meet_int_indexed_product_ok_statement : Prop :=
  ∀ (mh : meet_expanded_head) (fields : list value),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    part_meet_ok product_fits (product_satisfied fields)
      (meet_int_indexed_product mh).

(* It answers as many types as the longer input has. *)
Definition meet_int_indexed_product_length_statement : Prop :=
  ∀ (mh : meet_expanded_head) (menv menv' : Meet_env.t)
    (fields1 fields2 answer : list flambda_type)
    (r : meet_return_value (list flambda_type)),
    meet_int_indexed_product mh menv fields1 fields2
    = Some (Meet_result.Ok r menv') ->
    meet_answer r fields1 fields2 answer ->
    length answer = Nat.max (length fields1) (length fields2).

(* ======================================================================== *)
(* Function types                                                           *)
(* ======================================================================== *)

(* The type of the function at [slot] is true of a set of closures when
   the set has a function at the slot whose code is the one that the type
   names, if it names one. *)
(* CR mshinwell: the meaning of a function type here is the very code
   of the closure, with no newer version. [meet_code_id] is the
   compiler's: it asks the code age relation of the environment, and,
   where that relation is well formed, answers the newer of two codes
   of which one is a newer version of the other
   (FlambdaMeetCodeAgeSpec.v). For this meaning no closure
   has two function types that name two different codes. So the
   statement below says of such an answer what it says of every answer
   that is not bottom, and nothing of the closures of the newer code:
   that a closure of a newer version has the type that names the older
   code is for the meaning to say. Discrepancy T4-4. *)
Definition function_type_satisfied
    (functions : list (function_slot * code_id)) (slot : function_slot)
    (_ : static_env) (_ : env) (function_type : Or_unknown.t function_type)
    : Prop :=
  ∃ code : code_id,
    lookup slot functions = Some code
    ∧ match function_type with
      | Or_unknown.Known function_type =>
        code = function_type_code_id function_type
      | Or_unknown.Unknown => True
      end.

(* [meet_function_type] is right. Every function type fits. *)
Definition meet_function_type_ok_statement : Prop :=
  ∀ (functions : list (function_slot * code_id)) (slot : function_slot),
    part_meet_ok
      (fun (_ : Typing_env.t) (_ : Or_unknown.t function_type) => True)
      (function_type_satisfied functions slot) meet_function_type.

(* ======================================================================== *)
(* Entries of closures                                                      *)
(* ======================================================================== *)

(* An entry of closures fits an environment when it is well formed under
   some index, the environment knows its variables, and its aliases and
   the names of the equations of its extensions have their kinds there. *)
Definition closures_entry_fits (tenv : Typing_env.t) (entry : closures_entry)
    : Prop :=
  (∃ index : row_like_index set_of_closures_contents unit,
     closures_entry_well_formed index entry = true)
  ∧ (∀ x : variable,
      x ∈ free_variables_of_closures_entry entry ->
      Typing_env.mem None tenv (Name_var x) = true)
  ∧ (∀ (s : simple) (kind : flambda_kind),
      (s, kind) ∈ aliases_of_closures_entry entry ->
      simple_of_kind tenv s kind)
  ∧ ∀ (n : name) (kind : flambda_kind),
      (n, kind) ∈ equation_names_of_closures_entry entry ->
      simple_of_kind tenv (simple_of_name n) kind.

(* The closure [v], at [slot] of a set of closures with [functions] and
   [value_slots], has every slot that the entry has a type for. *)
Definition closures_entry_slots_present (statics : static_env) (v : value)
    (slot : function_slot) (functions : list (function_slot * code_id))
    (value_slots : list (value_slot * value)) (entry : closures_entry)
    : Prop :=
  match entry with
  | Closures_entry function_types closure_types value_slot_types =>
    (∀ g : function_slot,
       is_bound g function_types = true -> is_bound g functions = true)
    ∧ (∀ g : function_slot,
         is_bound g closure_types = true ->
         ∃ closure : value,
           project_function_slot statics slot g v = Some closure)
    ∧ ∀ w : value_slot,
        is_bound w value_slot_types = true -> is_bound w value_slots = true
  end.

(* An entry is true of the closure when [closures_entry_satisfied] holds
   and the closure has the slots of the entry. *)
Definition closures_entry_holds (v : value) (slot : function_slot)
    (functions : list (function_slot * code_id))
    (value_slots : list (value_slot * value)) (statics : static_env)
    (valuation : env) (entry : closures_entry) : Prop :=
  closures_entry_satisfied statics valuation v slot functions value_slots
    entry
  ∧ closures_entry_slots_present statics v slot functions value_slots entry.

(* [meet_closures_entry] is right, for any closure. *)
Definition meet_closures_entry_ok_statement : Prop :=
  ∀ (mh : meet_expanded_head) (v : value) (slot : function_slot)
    (functions : list (function_slot * code_id))
    (value_slots : list (value_slot * value)),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    part_meet_ok closures_entry_fits
      (closures_entry_holds v slot functions value_slots)
      (meet_closures_entry mh).

(* The entry answered has a type for a slot exactly when one of the
   inputs has. *)
Definition meet_closures_entry_slots_statement : Prop :=
  ∀ (mh : meet_expanded_head) (menv menv' : Meet_env.t)
    (entry1 entry2 answer : closures_entry)
    (r : meet_return_value closures_entry),
    meet_closures_entry mh menv entry1 entry2
    = Some (Meet_result.Ok r menv') ->
    meet_answer r entry1 entry2 answer ->
    match entry1, entry2, answer with
    | Closures_entry function_types1 closure_types1 value_slot_types1,
      Closures_entry function_types2 closure_types2 value_slot_types2,
      Closures_entry function_types closure_types value_slot_types =>
      (∀ g : function_slot,
         is_bound g function_types
         = is_bound g function_types1 || is_bound g function_types2)
      ∧ (∀ g : function_slot,
           is_bound g closure_types
           = is_bound g closure_types1 || is_bound g closure_types2)
      ∧ ∀ w : value_slot,
          is_bound w value_slot_types
          = is_bound w value_slot_types1 || is_bound w value_slot_types2
    end.
