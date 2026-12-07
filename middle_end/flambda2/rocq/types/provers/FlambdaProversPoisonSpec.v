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


(* Statements of the provers for a valuation in which names may hold poison.

   This file is to be reviewed: the two forms ([prover_sound_exempt],
   [meet_shortcut_sound_exempt]) and the statements.

   After the unboxing of the parameters of a continuation, a typing
   environment that Simplify builds is in general satisfied only in the
   sense of [typing_env_satisfied] (decision D26), which exempts the names
   that hold poison: a parameter for a field of another case of the variant
   holds poison but has the type of the field. The README.md of
   middle_end/flambda2/rocq/ explains the term satisfies.

   Each statement but the two of the section Tagging is the statement of the
   same name without [_exempt] in FlambdaProversSpec.v, which says what each
   answer means, with the two forms in place of [prover_sound] and
   [meet_shortcut_sound]. The forms assume [typing_env_satisfied] in place
   of strict satisfaction, and that the value is not poison. The last two
   statements, on [Is_int] and [Get_tag], which have no value on poison, do
   not assume that the value is not poison.

   The provers here are those that read no relation ([Is_int], [Get_tag],
   [Is_null]) of a type of naked immediates, and the provers of tagging
   where they answer a name. What the environment says of the name that such
   a relation is on can be wrong where that name holds poison (discrepancy
   T6-1).

   Nothing is trusted here. The proofs are in FlambdaProversPoisonProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaPrimitiveSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaExpandHead
  FlambdaProvers FlambdaProversSpec.
Import ListNotations.

(* ======================================================================== *)
(* The two forms                                                            *)
(* ======================================================================== *)

(* [prover_sound] of FlambdaProversSpec.v, for a valuation that
   satisfies the environment with the names that hold poison exempt,
   and of a value that is not poison. *)
Definition prover_sound_exempt {A : Type}
    (prover : Typing_env.t -> flambda_type -> option (Proof_of_property.t A))
    (input : Typing_env.t -> flambda_type -> Prop)
    (holds : static_env -> env -> A -> value -> Prop) : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t : flambda_type) (x : A) (v : value),
    typing_env_satisfied statics valuation tenv ->
    (* CR-someday mshinwell: this premise, which
       [meet_shortcut_sound_exempt] and
       [meet_project_value_slot_simple_known_exempt_statement] share, leaves
       out a value that is poison. A prover answers what the environment
       says of an exempt name, which may be wrong of poison (discrepancy
       T6-1), so a rewrite that follows an answer needs its own case for
       such a value. *)
    ~ is_poison v ->
    input tenv t ->
    type_satisfied statics valuation v t ->
    prover tenv t = Some (Proof_of_property.Proved x) ->
    holds statics valuation x v.

(* [meet_shortcut_sound], with the same two changes. *)
Definition meet_shortcut_sound_exempt {A : Type}
    (prover : Typing_env.t -> flambda_type -> option (Meet_shortcut.t A))
    (input : Typing_env.t -> flambda_type -> Prop)
    (domain : static_env -> value -> Prop)
    (holds : static_env -> env -> A -> value -> Prop) : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t : flambda_type) (v : value),
    typing_env_satisfied statics valuation tenv ->
    ~ is_poison v ->
    input tenv t ->
    type_satisfied statics valuation v t ->
    domain statics v ->
    match prover tenv t with
    | Some (Meet_shortcut.Known_result x) => holds statics valuation x v
    | Some Meet_shortcut.Invalid => False
    (* CR-someday mshinwell: for the answers [Need_meet] and [None] nothing
       is stated of the value. *)
    | Some Meet_shortcut.Need_meet | None => True
    end.

(* ======================================================================== *)
(* The scrutinee questions and the naked numbers                            *)
(* ======================================================================== *)

Definition prove_is_int_sound_exempt_statement : Prop :=
  prover_sound_exempt Provers.prove_is_int any_input (fun _ _ => is_int_is).

Definition meet_is_int_variant_only_sound_exempt_statement : Prop :=
  meet_shortcut_sound_exempt Provers.meet_is_int_variant_only any_input
    variants (fun _ _ => is_int_is).

Definition prove_is_not_a_pointer_sound_exempt_statement : Prop :=
  prover_sound_exempt Provers.prove_is_not_a_pointer any_input
    (fun _ _ => is_not_a_pointer_is).

Definition prove_get_tag_sound_exempt_statement : Prop :=
  prover_sound_exempt Provers.prove_get_tag any_input
    (fun statics _ => block_with_tag_among statics).

Definition meet_is_null_sound_exempt_statement : Prop :=
  meet_shortcut_sound_exempt Provers.meet_is_null any_input
    (values_of_kind Value) (fun _ _ => is_null_is).

(* At the eleven kinds other than that of the immediates, as in
   FlambdaProversSpec.v. *)
(* CR-someday mshinwell: Tagged-immediate equality, variant classification,
   physical equality and reification have no statement here for answers that
   depend on inverse relations. *)
Definition meet_naked_number_sound_exempt_statement : Prop :=
  ∀ kind : naked_number_kind,
    (* CR-someday mshinwell: this leaves out the kind of the immediates,
       whose prover is [meet_naked_immediates]; that prover reads relations
       and is not stated here. *)
    kind <> Kind_naked_immediate ->
    meet_shortcut_sound_exempt (Provers.meet_naked_number kind) any_input
      (values_of_kind (Naked_number kind))
      (fun _ _ numbers v => naked_numbers_satisfied kind v numbers).

(* ======================================================================== *)
(* Aliases, boxed numbers and strings                                       *)
(* ======================================================================== *)

Definition prove_equals_to_simple_of_kind_sound_exempt_statement : Prop :=
  ∀ kind : flambda_kind,
    prover_sound_exempt
      (fun tenv t => Provers.prove_equals_to_simple_of_kind tenv t kind)
      any_input
      (fun _ valuation s v => eval_simple valuation s = Some v).

Definition prove_is_a_boxed_or_tagged_number_sound_exempt_statement : Prop :=
  prover_sound_exempt Provers.prove_is_a_boxed_or_tagged_number any_input
    boxed_or_tagged_number_is.

Definition prove_is_a_tagged_immediate_sound_exempt_statement : Prop :=
  prover_sound_exempt Provers.prove_is_a_tagged_immediate any_input
    (fun _ _ _ v => is_immediate v).

Definition prove_is_a_boxed_number_sound_exempt_statement : Prop :=
  ∀ kind : boxable_number,
    prover_sound_exempt (Provers.prove_is_a_boxed_number kind) any_input
      (fun statics _ _ v => boxed_numbers kind statics v).

Definition prove_is_or_is_not_a_boxed_float_sound_exempt_statement : Prop :=
  prover_sound_exempt Provers.prove_is_or_is_not_a_boxed_float any_input
    (fun statics _ x v =>
       if x
       then boxed_numbers Boxable_naked_float statics v
       else ~ boxed_numbers Boxable_naked_float statics v).

Definition meet_boxed_number_containing_simple_sound_exempt_statement : Prop :=
  ∀ (kind : boxable_number) (min_name_mode : Name_mode.t),
    meet_shortcut_sound_exempt
      (fun tenv t =>
         Provers.meet_boxed_number_containing_simple kind tenv min_name_mode
           t)
      any_input (boxed_numbers kind)
      (fun statics valuation s v =>
         ∃ c : const,
           boxed_number_of statics v = Some c
           ∧ eval_simple valuation s = Some (Value_const c)).

Definition prove_strings_sound_exempt_statement : Prop :=
  prover_sound_exempt Provers.prove_strings any_input
    (fun statics _ => string_among statics).

Definition meet_strings_sound_exempt_statement : Prop :=
  meet_shortcut_sound_exempt Provers.meet_strings any_input strings
    (fun statics _ => string_among statics).

(* ======================================================================== *)
(* Tagging                                                                  *)
(* ======================================================================== *)

(* [Provers.prove_tagging_of_simple] where it answers a name, the canonical
   element of the alias that the immediates of the variant are ([tagging_of]
   of FlambdaProversSpec.v). The type need not be well formed. *)
Definition prove_tagging_of_simple_name_exempt_statement : Prop :=
  ∀ min_name_mode : Name_mode.t,
    prover_sound_exempt
      (fun tenv t => Provers.prove_tagging_of_simple tenv min_name_mode t)
      any_input
      (fun _ valuation s v =>
         (* CR-someday mshinwell: this guard, which
            [meet_tagging_of_simple_name_exempt_statement] shares, leaves
            out an answer that is a constant, and that statement leaves out
            the answer [Invalid]. Such answers may be computed from the
            numbers and the relations of the type of the immediates, and a
            relation can give a wrong number where the name that it is on
            holds poison (discrepancy T6-1). *)
         (∀ c : const, s <> Const c) -> tagging_of valuation s v).

(* The same of [Provers.meet_tagging_of_simple], for its answer
   [Known_result] and a value that is a tagged immediate. *)
Definition meet_tagging_of_simple_name_exempt_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (min_name_mode : Name_mode.t) (t : flambda_type) (s : simple)
    (v : value),
    typing_env_satisfied statics valuation tenv ->
    type_satisfied statics valuation v t ->
    is_immediate v ->
    Provers.meet_tagging_of_simple tenv min_name_mode t
    = Some (Meet_shortcut.Known_result s) ->
    (∀ c : const, s <> Const c) ->
    tagging_of valuation s v.

(* ======================================================================== *)
(* Blocks                                                                   *)
(* ======================================================================== *)

Definition prove_unique_tag_and_size_sound_exempt_statement : Prop :=
  prover_sound_exempt Provers.prove_unique_tag_and_size any_input
    (fun statics _ => block_of_tag_shape_and_size statics).

Definition prove_unique_immutable_heap_block_sound_exempt_statement : Prop :=
  prover_sound_exempt
    Provers.prove_unique_fully_constructed_immutable_heap_block any_input
    (fun statics valuation x v =>
       let '(tag, shape, size, simples) := x in
       ∃ fields : list value,
         block_of statics v = Some (tag, fields)
         ∧ length fields = size
         ∧ block_has_shape shape tag fields
         ∧ ∀ (i : nat) (s : simple) (field : value),
             nth_error simples i = Some s ->
             nth_error fields i = Some field ->
             eval_simple valuation s = Some field).

Definition prove_unique_immutable_heap_block_fields_exempt_statement : Prop :=
  prover_sound_exempt
    Provers.prove_unique_fully_constructed_immutable_heap_block
    well_formed_input
    (fun statics valuation x v =>
       let '(tag, shape, size, simples) := x in
       ∃ fields : list value,
         block_of statics v = Some (tag, fields)
         ∧ length fields = size
         ∧ block_has_shape shape tag fields
         ∧ length simples = size
         ∧ eval_simples valuation simples = Some fields).

Definition meet_block_field_simple_sound_exempt_statement : Prop :=
  ∀ (min_name_mode : Name_mode.t) (field_kind : flambda_kind)
    (field_index : nat),
    meet_shortcut_sound_exempt
      (fun tenv t =>
         Provers.meet_block_field_simple tenv min_name_mode field_kind t
           field_index)
      any_input (block_field_loads field_kind field_index)
      (fun statics valuation s v =>
         ∃ (tag : Z) (fields : list value) (field : value),
           block_of statics v = Some (tag, fields)
           ∧ nth_error fields field_index = Some field
           ∧ eval_simple valuation s = Some field).

(* ======================================================================== *)
(* Closures                                                                 *)
(* ======================================================================== *)

Definition prove_single_closures_entry_sound_exempt_statement : Prop :=
  prover_sound_exempt Provers.prove_single_closures_entry any_input
    single_closures_entry_holds.

Definition meet_single_closures_entry_sound_exempt_statement : Prop :=
  meet_shortcut_sound_exempt Provers.meet_single_closures_entry
    well_formed_input closures single_closures_entry_holds.

Definition prove_code_ids_sound_exempt_statement : Prop :=
  prover_sound_exempt Provers.prove_code_ids any_input
    (fun statics _ => closure_code_among statics).

Definition meet_code_ids_sound_exempt_statement : Prop :=
  meet_shortcut_sound_exempt Provers.meet_code_ids any_input closures
    (fun statics _ => closure_code_among statics).

Definition meet_project_function_slot_simple_sound_exempt_statement : Prop :=
  ∀ (min_name_mode : Name_mode.t) (move_to : function_slot),
    meet_shortcut_sound_exempt
      (fun tenv t =>
         Provers.meet_project_function_slot_simple tenv min_name_mode t
           move_to)
      any_input (function_slot_projects move_to)
      (fun statics valuation s v =>
         ∀ (move_from : function_slot) (closure : value),
           project_function_slot statics move_from move_to v = Some closure ->
           eval_simple valuation s = Some closure).

Definition meet_project_value_slot_simple_sound_exempt_statement : Prop :=
  ∀ (min_name_mode : Name_mode.t) (slot : value_slot)
    (value_slot_kind : flambda_kind),
    meet_shortcut_sound_exempt
      (fun tenv t =>
         Provers.meet_project_value_slot_simple tenv min_name_mode t slot
           value_slot_kind)
      any_input (value_slot_projects value_slot_kind slot)
      (fun statics valuation s v =>
         ∀ (project_from : function_slot) (contents : value),
           project_value_slot statics project_from slot v = Some contents ->
           eval_simple valuation s = Some contents).

(* [meet_project_value_slot_simple_known_statement] of
   FlambdaProversSpec.v, with the same two changes. *)
Definition meet_project_value_slot_simple_known_exempt_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (min_name_mode : Name_mode.t) (t : flambda_type) (slot : value_slot)
    (value_slot_kind : flambda_kind) (s : simple) (v : value),
    typing_env_satisfied statics valuation tenv ->
    ~ is_poison v ->
    type_satisfied statics valuation v t ->
    Provers.meet_project_value_slot_simple tenv min_name_mode t slot
      value_slot_kind
    = Some (Meet_shortcut.Known_result s) ->
    ∀ (project_from : function_slot) (contents : value),
      project_value_slot statics project_from slot v = Some contents ->
      eval_simple valuation s = Some contents.

(* ======================================================================== *)
(* What Simplify does with [Provers.prove_is_int]                           *)
(* ======================================================================== *)

(* [prove_is_int_is_int_statement] and [prove_is_int_get_tag_statement] of
   FlambdaProversSpec.v, with the names that hold poison exempt. The value
   may be poison: neither [Is_int] nor [Get_tag] has a value on poison. *)
Definition prove_is_int_is_int_exempt_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t : flambda_type) (b : bool) (v r : value),
    typing_env_satisfied statics valuation tenv ->
    type_satisfied statics valuation v t ->
    Provers.prove_is_int tenv t = Some (Proof_of_property.Proved b) ->
    eval_prim statics (Unary (Is_int false)) [v] = Some r ->
    r = naked_bool b.

Definition prove_is_int_get_tag_exempt_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t : flambda_type) (v : value),
    typing_env_satisfied statics valuation tenv ->
    type_satisfied statics valuation v t ->
    Provers.prove_is_int tenv t = Some (Proof_of_property.Proved true) ->
    eval_prim statics (Unary Get_tag) [v] = None.
