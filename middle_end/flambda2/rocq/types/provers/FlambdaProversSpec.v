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



(* What the answers of the provers mean.

   This file is to be reviewed: the two forms of statement
   ([prover_sound] and [meet_shortcut_sound]), what each answer is said
   to say of a value (the predicates of the section "What the answers
   say"), the domains, and the statements. The provers are
   FlambdaProvers.v, which is to be read against
   middle_end/flambda2/types/provers.ml; what a type means is
   FlambdaTypeMeaningSpec.v, and what satisfies a typing environment
   FlambdaTypingEnvSpec.v.

   The compiler has no such statements: an answer means what Simplify does
   with it. So the statements are to be read against the callers in
   simplify/simplify_unary_primitive.ml, simplify_binary_primitive.ml and
   the files that they call.

   [Proved x] of a proof (the functions prove_...) says [x] of every value
   of the type ([prover_sound]). For a meet shortcut (meet_...),
   [Known_result x] says [x] of every value of the type in its domain, and
   [Invalid] that there is none ([meet_shortcut_sound]). Applying this
   statement to a primitive requires its argument to be in the domain. For
   a value-slot projection, [Invalid] needs a premise on the kind of the
   contents; [Known_result] has a separate statement without it. The
   statements give the value of a [Simple] that a prover answers, not that
   the typing environment has it at the normal name mode, which terms need.

   Both forms assume a valuation that strictly satisfies the typing
   environment, and a condition on the type and the environment: none
   ([any_input]) or [well_formed_input]. The provers of naked immediates
   use conditions 2, 3 and 10 of FlambdaTypeWellFormedSpec.v; the
   statements on the fields of a block, on [meet_single_closures_entry]
   and on [prove_physical_equality] use 6, 8 and 7 respectively as well.

   What the types say of poison follows decision D26. Under
   [typing_env_satisfied], which exempts the names that hold poison,
   [meet_naked_immediates] can answer 1 for a naked immediate that is 0 by
   a relation [Is_null] to a name that holds poison (discrepancies T6-1
   and T1-9); the last section gives both forms where no name holds poison.

   The README.md of middle_end/flambda2/rocq/ explains the terms valuation
   and satisfies. The proofs, in FlambdaProversProofs.v, need no
   review. *)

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
  FlambdaProvers.
Import ListNotations.

(* ======================================================================== *)
(* The two forms of statement                                               *)
(* ======================================================================== *)

(* No condition on what a prover is asked. *)
Definition any_input (tenv : Typing_env.t) (t : flambda_type) : Prop := True.

(* The type asked about is well formed, and so is every type that the
   environment has for a name ([types_well_formed],
   FlambdaTypingEnvInvariantSpec.v). *)
(* CR mshinwell: this asks more of a type than the compiler checks:
   [type_well_formed] has conditions that only some of the creation
   functions establish (FlambdaTypeWellFormedSpec.v says which). The
   provers that take it here use conditions 2, 3 and 10, which exclude
   a type that the compiler's grammar has not, and three statements
   one more each (conditions 6, 7 and 8; the header says which); a
   statement that took those alone would hold of more types. Decision
   D32. *)
Definition well_formed_input (tenv : Typing_env.t) (t : flambda_type)
    : Prop :=
  types_well_formed tenv ∧ type_well_formed t = true.

(* A proof is sound: what it answers holds of every value of the
   type. *)
(* CR mshinwell: the provers are stated, here and in
   [meet_shortcut_sound], for a valuation that satisfies the
   environment strictly. After the unboxing of variants only
   [typing_env_satisfied] holds, which exempts the names that hold
   poison, and under it a prover is not sound of every value: it
   answers what the environment says of a name that it expands,
   whatever the name holds (discrepancy T6-1).
   FlambdaProversPoisonSpec.v says of which provers and of which
   values it is sound there. The compiler relies on no answer about
   such a name being used on a path that runs, and nothing checks
   that. Decision D26. *)
Definition prover_sound {A : Type}
    (prover : Typing_env.t -> flambda_type -> option (Proof_of_property.t A))
    (input : Typing_env.t -> flambda_type -> Prop)
    (holds : static_env -> env -> A -> value -> Prop) : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t : flambda_type) (x : A) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    input tenv t ->
    type_satisfied statics valuation v t ->
    prover tenv t = Some (Proof_of_property.Proved x) ->
    holds statics valuation x v.

(* A meet shortcut is sound: what it answers holds of every value of
   the type that is in the domain, and if it answers that the meet is
   invalid there is none. *)
Definition meet_shortcut_sound {A : Type}
    (prover : Typing_env.t -> flambda_type -> option (Meet_shortcut.t A))
    (input : Typing_env.t -> flambda_type -> Prop)
    (domain : static_env -> value -> Prop)
    (holds : static_env -> env -> A -> value -> Prop) : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t : flambda_type) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    input tenv t ->
    type_satisfied statics valuation v t ->
    domain statics v ->
    match prover tenv t with
    | Some (Meet_shortcut.Known_result x) => holds statics valuation x v
    | Some Meet_shortcut.Invalid => False
    (* CR-someday mshinwell: nothing is stated where a meet shortcut answers
       [Need_meet] or stops ([None]). That the provers of either form do
       not stop, and that they answer where the type decides the question,
       is not stated. *)
    | Some Meet_shortcut.Need_meet | None => True
    end.

(* On a type that has a value that is poison, a proof does not answer
   [Proved], and a meet shortcut does not answer [Known_result]. *)
Definition prover_silent_on_poison {A : Type}
    (prover : Typing_env.t -> flambda_type -> option (Proof_of_property.t A))
    : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t : flambda_type) (x : A) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    type_satisfied statics valuation v t ->
    is_poison v ->
    prover tenv t <> Some (Proof_of_property.Proved x).

Definition meet_shortcut_silent_on_poison {A : Type}
    (prover : Typing_env.t -> flambda_type -> option (Meet_shortcut.t A))
    : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t : flambda_type) (x : A) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    type_satisfied statics valuation v t ->
    is_poison v ->
    prover tenv t <> Some (Meet_shortcut.Known_result x).

(* ======================================================================== *)
(* What the answers say                                                     *)
(* ======================================================================== *)

(* Each is what an answer [x] says of a value [v]. A tagged immediate is
   any constant [Tagged_immediate], whatever its number, as in the meaning
   of types. *)

(* Whether the value is a tagged immediate. *)
Definition is_int_is (x : bool) (v : value) : Prop :=
  if x then is_immediate v else ~ is_immediate v.

(* Whether the value is not a pointer: a tagged immediate or null. *)
Definition is_not_a_pointer_is (x : bool) (v : value) : Prop :=
  if x
  then is_immediate v ∨ v = Value_const Null
  else ~ is_immediate v ∧ v <> Value_const Null.

(* Whether the value is null. *)
Definition is_null_is (x : bool) (v : value) : Prop :=
  if x then v = Value_const Null else v <> Value_const Null.

(* The value is a block whose tag is one of the tags. *)
Definition block_with_tag_among (statics : static_env) (tags : list Z)
    (v : value) : Prop :=
  ∃ (tag : Z) (fields : list value),
    block_of statics v = Some (tag, fields) ∧ tag ∈ tags.

(* The value is a naked immediate that is one of the numbers. *)
Definition naked_immediate_among (imms : list Z) (v : value) : Prop :=
  ∃ i : Z, v = Value_const (Naked_immediate i) ∧ i ∈ imms.

(* The value is a tagged immediate whose number is one of the
   numbers. *)
Definition tagged_immediate_among (imms : list Z) (v : value) : Prop :=
  ∃ i : Z, v = Value_const (Tagged_immediate i) ∧ i ∈ imms.

(* ======================================================================== *)
(* The domains                                                              *)
(* ======================================================================== *)

(* The values of a kind. *)
Definition values_of_kind (k : flambda_kind) (statics : static_env)
    (v : value) : Prop :=
  kind_of_value v = k.

(* The values that [Is_int] with [variant_only] is asked of: a tagged
   immediate or a block. *)
Definition variants (statics : static_env) (v : value) : Prop :=
  is_immediate v ∨ is_block statics v.

(* The tagged immediates. *)
Definition tagged_immediates (statics : static_env) (v : value) : Prop :=
  is_immediate v.

(* ======================================================================== *)
(* The scrutinee questions                                                  *)
(* ======================================================================== *)

(* [Provers.prove_is_int]. It is asked for [Is_int] without
   [variant_only] ([Obj.is_int]), so its answer is about every value of
   the type: a boxed number, a closure or a string is not a tagged
   immediate. *)
Definition prove_is_int_sound_statement : Prop :=
  prover_sound Provers.prove_is_int any_input (fun _ _ => is_int_is).

(* [Provers.meet_is_int_variant_only]: of the values of the type that
   are a tagged immediate or a block. On a type of boxed numbers, of
   closures or of strings it answers that there is none. *)
Definition meet_is_int_variant_only_sound_statement : Prop :=
  meet_shortcut_sound Provers.meet_is_int_variant_only any_input variants
    (fun _ _ => is_int_is).

(* [Provers.prove_is_not_a_pointer]. *)
Definition prove_is_not_a_pointer_sound_statement : Prop :=
  prover_sound Provers.prove_is_not_a_pointer any_input
    (fun _ _ => is_not_a_pointer_is).

(* [Provers.prove_get_tag]: every value of the type is a block, with
   one of the tags. *)
Definition prove_get_tag_sound_statement : Prop :=
  prover_sound Provers.prove_get_tag any_input
    (fun statics _ => block_with_tag_among statics).

(* [Provers.meet_is_null]: of the values of kind value. *)
Definition meet_is_null_sound_statement : Prop :=
  meet_shortcut_sound Provers.meet_is_null any_input (values_of_kind Value)
    (fun _ _ => is_null_is).

(* ======================================================================== *)
(* Numbers                                                                  *)
(* ======================================================================== *)

(* [Provers.meet_naked_immediates]: of the naked immediates. It uses each
   relation of the type through the type that the environment has for its
   name; unlike [reduce_inverse_relations] of the meet, it restricts the
   numbers by [Get_tag] only where that type excludes immediates
   (discrepancy T1-1). *)
(* CR-someday mshinwell: [Type_naked_number Kind_naked_immediate], which the
   compiler's grammar does not have, is left out by [well_formed_input]. On
   such a type [meet_naked_immediates] can answer [Invalid] even when the
   type contains a naked immediate. *)
Definition meet_naked_immediates_sound_statement : Prop :=
  meet_shortcut_sound Provers.meet_naked_immediates well_formed_input
    (values_of_kind (Naked_number Kind_naked_immediate))
    (fun _ _ => naked_immediate_among).

(* [Provers.prove_equals_tagged_immediates]: every value of the type is
   a tagged immediate, one of the numbers. *)
Definition prove_equals_tagged_immediates_sound_statement : Prop :=
  prover_sound Provers.prove_equals_tagged_immediates well_formed_input
    (fun _ _ => tagged_immediate_among).

(* [Provers.meet_equals_tagged_immediates]: of the values of the type
   that are tagged immediates. *)
Definition meet_equals_tagged_immediates_sound_statement : Prop :=
  meet_shortcut_sound Provers.meet_equals_tagged_immediates
    well_formed_input tagged_immediates
    (fun _ _ => tagged_immediate_among).

(* [Provers.meet_equals_single_tagged_immediate]: the one number. *)
Definition meet_equals_single_tagged_immediate_sound_statement : Prop :=
  meet_shortcut_sound Provers.meet_equals_single_tagged_immediate
    well_formed_input tagged_immediates
    (fun _ _ imm v => v = Value_const (Tagged_immediate imm)).

(* [Provers.meet_naked_number] at each kind other than that of the
   immediates ([meet_naked_float32s], ..., [meet_naked_masks]): its answer
   holds of the values of the type of that kind, by [naked_numbers_satisfied]
   (FlambdaTypeMeaningSpec.v). *)
Definition meet_naked_number_sound_statement : Prop :=
  ∀ kind : naked_number_kind,
    kind <> Kind_naked_immediate ->
    meet_shortcut_sound (Provers.meet_naked_number kind) any_input
      (values_of_kind (Naked_number kind))
      (fun _ _ numbers v => naked_numbers_satisfied kind v numbers).

(* ======================================================================== *)
(* Poison                                                                   *)
(* ======================================================================== *)

(* On a type that has a value that is poison, none of these answers
   [Proved] or [Known_result]. [meet_is_null] is not among them. *)
Definition provers_silent_on_poison_statement : Prop :=
  prover_silent_on_poison Provers.prove_is_int
  ∧ meet_shortcut_silent_on_poison Provers.meet_is_int_variant_only
  ∧ prover_silent_on_poison Provers.prove_is_not_a_pointer
  ∧ prover_silent_on_poison Provers.prove_get_tag
  ∧ meet_shortcut_silent_on_poison Provers.meet_naked_immediates
  ∧ prover_silent_on_poison Provers.prove_equals_tagged_immediates
  ∧ meet_shortcut_silent_on_poison Provers.meet_equals_tagged_immediates
  ∧ meet_shortcut_silent_on_poison
      Provers.meet_equals_single_tagged_immediate
  ∧ ∀ kind : naked_number_kind,
      meet_shortcut_silent_on_poison (Provers.meet_naked_number kind).

(* [meet_is_null] answers that a poison of kind value is not null where
   its type says so, and never that it is null. [Is_null] has no value on
   poison (FlambdaPrimitiveSpec.v). *)
Definition meet_is_null_poison_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t : flambda_type) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    type_satisfied statics valuation v t ->
    is_poison v ->
    Provers.meet_is_null tenv t
    <> Some (Meet_shortcut.Known_result true).

(* ======================================================================== *)
(* The answers against the primitives                                       *)
(* ======================================================================== *)

(* The first four statements are about the machine alone
   (FlambdaPrimitiveSpec.v): where a primitive of the scrutinee questions
   has a value, its argument is in the domain above, and its value is what
   the answer says. *)

(* [Is_int]: with [variant_only], only on a tagged immediate or a
   block. *)
Definition is_int_defined_statement : Prop :=
  ∀ (statics : static_env) (variant_only : bool) (v r : value),
    eval_prim statics (Unary (Is_int variant_only)) [v] = Some r ->
    (variant_only = true -> variants statics v)
    ∧ ∃ b : bool, r = naked_bool b ∧ is_int_is b v.

(* [Is_null]: only on a value of kind value. *)
Definition is_null_defined_statement : Prop :=
  ∀ (statics : static_env) (v r : value),
    eval_prim statics (Unary Is_null) [v] = Some r ->
    values_of_kind Value statics v
    ∧ ∃ b : bool, r = naked_bool b ∧ is_null_is b v.

(* [Get_tag]: only on a block, and it is its tag. *)
Definition get_tag_defined_statement : Prop :=
  ∀ (statics : static_env) (v r : value),
    eval_prim statics (Unary Get_tag) [v] = Some r ->
    ∃ (tag : Z) (fields : list value),
      block_of statics v = Some (tag, fields)
      ∧ r = Value_const (Naked_immediate tag).

(* [Untag_immediate]: only on a tagged immediate, and it is its number. *)
Definition untag_immediate_defined_statement : Prop :=
  ∀ (statics : static_env) (v r : value),
    eval_prim statics (Unary Untag_immediate) [v] = Some r ->
    ∃ i : Z,
      v = Value_const (Tagged_immediate i)
      ∧ r = Value_const (Naked_immediate i).

(* The two uses that Simplify makes of [Provers.prove_is_int]
   ([Simplify_unary_primitive.simplify_is_int] and [simplify_get_tag]).
   Where it proves [b], [Is_int] without [variant_only] gives [b] wherever
   it has a value on a value of the type, so the primitive may be replaced
   by the constant. *)
Definition prove_is_int_is_int_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t : flambda_type) (b : bool) (v r : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    type_satisfied statics valuation v t ->
    Provers.prove_is_int tenv t = Some (Proof_of_property.Proved b) ->
    eval_prim statics (Unary (Is_int false)) [v] = Some r ->
    r = naked_bool b.

(* And where it proves that every value of the type is a tagged
   immediate, [Get_tag] has no value on any: the primitive may be
   replaced by [Invalid]. *)
Definition prove_is_int_get_tag_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t : flambda_type) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    type_satisfied statics valuation v t ->
    Provers.prove_is_int tenv t = Some (Proof_of_property.Proved true) ->
    eval_prim statics (Unary Get_tag) [v] = None.

(* ======================================================================== *)
(* Aliases                                                                  *)
(* ======================================================================== *)

(* [Provers.prove_equals_to_simple_of_kind], at any kind: every value of
   the type is the value of the [Simple] answered. This holds of poison
   too, as the aliases are exact (FlambdaEnvAliasesSpec.v). *)
Definition prove_equals_to_simple_of_kind_sound_statement : Prop :=
  ∀ kind : flambda_kind,
    prover_sound
      (fun tenv t => Provers.prove_equals_to_simple_of_kind tenv t kind)
      any_input
      (fun _ valuation s v => eval_simple valuation s = Some v).

(* The value is the tagged immediate of the number that is the value
   of the [Simple]. *)
Definition tagging_of (valuation : env) (s : simple) (v : value) : Prop :=
  ∃ i : Z,
    v = Value_const (Tagged_immediate i)
    ∧ eval_simple valuation s = Some (Value_const (Naked_immediate i)).

(* [Provers.prove_tagging_of_simple], at any name mode. It looks at the
   numbers of the immediates of a variant, so the statement assumes that
   the type is well formed. *)
Definition prove_tagging_of_simple_sound_statement : Prop :=
  ∀ min_name_mode : Name_mode.t,
    prover_sound
      (fun tenv t => Provers.prove_tagging_of_simple tenv min_name_mode t)
      well_formed_input (fun _ => tagging_of).

(* [Provers.meet_tagging_of_simple]: of the values of the type that
   are tagged immediates. *)
Definition meet_tagging_of_simple_sound_statement : Prop :=
  ∀ min_name_mode : Name_mode.t,
    meet_shortcut_sound
      (fun tenv t => Provers.meet_tagging_of_simple tenv min_name_mode t)
      well_formed_input tagged_immediates (fun _ => tagging_of).

(* ======================================================================== *)
(* Boxed numbers                                                            *)
(* ======================================================================== *)

(* The boxed numbers of a kind. [Unbox_number] of the kind has a value
   only on one of them ([unbox_number_defined_statement]), and has none on
   one whose contents are poison (FlambdaPrimitiveSpec.v). *)
Definition boxed_numbers (kind : boxable_number) (statics : static_env)
    (v : value) : Prop :=
  ∃ c : const,
    boxed_number_of statics v = Some c
    ∧ kind_of_const c = unboxed_kind kind.

(* What [Provers.prove_is_a_boxed_or_tagged_number] answers: the value is
   a tagged immediate, or a boxed number of the kind answered whose
   contents have the type answered. The allocation mode is not used. *)
Definition boxed_or_tagged_number_is (statics : static_env)
    (valuation : env) (x : Boxed_or_tagged_number.t) (v : value) : Prop :=
  match x with
  | Boxed_or_tagged_number.Tagged_immediate => is_immediate v
  | Boxed_or_tagged_number.Boxed _ k contents =>
    ∃ c : const,
      boxed_number_of statics v = Some c
      ∧ kind_of_const c = unboxed_kind k
      ∧ type_satisfied statics valuation (Value_const c) contents
  end.

Definition prove_is_a_boxed_or_tagged_number_sound_statement : Prop :=
  prover_sound Provers.prove_is_a_boxed_or_tagged_number any_input
    boxed_or_tagged_number_is.

Definition prove_is_a_tagged_immediate_sound_statement : Prop :=
  prover_sound Provers.prove_is_a_tagged_immediate any_input
    (fun _ _ _ v => is_immediate v).

(* [Provers.prove_is_a_boxed_number] at each of the nine boxable numbers,
   which gives [Provers.prove_is_a_boxed_float32], ...,
   [prove_is_a_boxed_mask]. *)
Definition prove_is_a_boxed_number_sound_statement : Prop :=
  ∀ kind : boxable_number,
    prover_sound (Provers.prove_is_a_boxed_number kind) any_input
      (fun statics _ _ v => boxed_numbers kind statics v).

(* [Provers.prove_is_or_is_not_a_boxed_float]. It answers that a value is
   not a boxed float where the head of its type is a block, a closure, a
   string or a boxed number of another kind: the observations of the
   machine are disjoint (FlambdaValueSpec.v). *)
Definition prove_is_or_is_not_a_boxed_float_sound_statement : Prop :=
  prover_sound Provers.prove_is_or_is_not_a_boxed_float any_input
    (fun statics _ x v =>
       if x
       then boxed_numbers Boxable_naked_float statics v
       else ~ boxed_numbers Boxable_naked_float statics v).

(* [Provers.meet_boxed_number_containing_simple] at each boxable number
   ([meet_boxed_float32_containing_simple], ...): of the values of the type
   that are boxed numbers of the kind, the contents are the value of the
   [Simple] answered. *)
Definition meet_boxed_number_containing_simple_sound_statement : Prop :=
  ∀ (kind : boxable_number) (min_name_mode : Name_mode.t),
    meet_shortcut_sound
      (fun tenv t =>
         Provers.meet_boxed_number_containing_simple kind tenv min_name_mode
           t)
      any_input (boxed_numbers kind)
      (fun statics valuation s v =>
         ∃ c : const,
           boxed_number_of statics v = Some c
           ∧ eval_simple valuation s = Some (Value_const c)).

(* [Unbox_number] has a value only on a boxed number of its kind, and
   its value is the contents. *)
Definition unbox_number_defined_statement : Prop :=
  ∀ (statics : static_env) (kind : boxable_number) (v r : value),
    eval_prim statics (Unary (Unbox_number kind)) [v] = Some r ->
    boxed_numbers kind statics v
    ∧ ∃ c : const, boxed_number_of statics v = Some c ∧ r = Value_const c.

(* ======================================================================== *)
(* Strings                                                                  *)
(* ======================================================================== *)

(* The strings, and the strings that are one of a list. *)
Definition strings (statics : static_env) (v : value) : Prop :=
  ∃ bytes : list Z, string_of statics v = Some bytes.

Definition string_among (statics : static_env) (strs : list (list Z))
    (v : value) : Prop :=
  ∃ bytes : list Z, string_of statics v = Some bytes ∧ bytes ∈ strs.

Definition prove_strings_sound_statement : Prop :=
  prover_sound Provers.prove_strings any_input
    (fun statics _ => string_among statics).

Definition meet_strings_sound_statement : Prop :=
  meet_shortcut_sound Provers.meet_strings any_input strings
    (fun statics _ => string_among statics).

(* On a type that has a value that is poison, none of these answers
   [Proved] or [Known_result] either. [prove_equals_to_simple_of_kind] is
   not among them. *)
Definition more_provers_silent_on_poison_statement : Prop :=
  (∀ min_name_mode : Name_mode.t,
    prover_silent_on_poison
      (fun tenv t => Provers.prove_tagging_of_simple tenv min_name_mode t))
  ∧ (∀ min_name_mode : Name_mode.t,
      meet_shortcut_silent_on_poison
        (fun tenv t => Provers.meet_tagging_of_simple tenv min_name_mode t))
  ∧ prover_silent_on_poison Provers.prove_is_a_boxed_or_tagged_number
  ∧ prover_silent_on_poison Provers.prove_is_a_tagged_immediate
  ∧ (∀ kind : boxable_number,
      prover_silent_on_poison (Provers.prove_is_a_boxed_number kind))
  ∧ prover_silent_on_poison Provers.prove_is_or_is_not_a_boxed_float
  ∧ (∀ (kind : boxable_number) (min_name_mode : Name_mode.t),
      meet_shortcut_silent_on_poison
        (fun tenv t =>
           Provers.meet_boxed_number_containing_simple kind tenv
             min_name_mode t))
  ∧ prover_silent_on_poison Provers.prove_strings
  ∧ meet_shortcut_silent_on_poison Provers.meet_strings.

(* ======================================================================== *)
(* Blocks                                                                   *)
(* ======================================================================== *)

(* What [Provers.prove_variant_like] answers: the value is a tagged
   immediate, one of the constant constructors if they are known, or a
   block whose tag is one of those answered, with the size and the shape
   answered for that tag. *)
Definition variant_like (statics : static_env) (proof : variant_like_proof)
    (v : value) : Prop :=
  (∃ i : Z,
    v = Value_const (Tagged_immediate i)
    ∧ match const_ctors proof with
      | Or_unknown.Known imms => i ∈ imms
      | Or_unknown.Unknown => True
      end)
  ∨ (∃ (tag : Z) (fields : list value) (size : nat) (shape : block_shape),
      block_of statics v = Some (tag, fields)
      ∧ Keyed.lookup Z.eqb tag (non_const_ctors_with_sizes proof)
        = Some (size, shape)
      ∧ length fields = size
      ∧ block_has_shape shape tag fields).

(* [Provers.prove_variant_like]. It looks at the numbers of the
   immediates of the variant, so the statement assumes that the type is
   well formed. *)
Definition prove_variant_like_sound_statement : Prop :=
  prover_sound Provers.prove_variant_like well_formed_input
    (fun statics _ => variant_like statics).

(* [Provers.meet_variant_like]: of the values of the type that are a
   tagged immediate or a block. *)
Definition meet_variant_like_sound_statement : Prop :=
  meet_shortcut_sound Provers.meet_variant_like well_formed_input variants
    (fun statics _ => variant_like statics).

(* The value is a block of a tag, a shape and a size. *)
Definition block_of_tag_shape_and_size (statics : static_env)
    (x : Z * block_shape * nat) (v : value) : Prop :=
  let '(tag, shape, size) := x in
  ∃ fields : list value,
    block_of statics v = Some (tag, fields)
    ∧ length fields = size
    ∧ block_has_shape shape tag fields.

(* [Provers.prove_unique_tag_and_size]. *)
Definition prove_unique_tag_and_size_sound_statement : Prop :=
  prover_sound Provers.prove_unique_tag_and_size any_input
    (fun statics _ => block_of_tag_shape_and_size statics).

(* [Provers.prove_unique_fully_constructed_immutable_heap_block]: the
   value is a block of the tag, shape and size answered, and at each index
   that has both a [Simple] answered and a field, the [Simple] has the
   value of the field. For a well-formed type, the next statement says that
   there are as many [Simple]s as fields. *)
Definition prove_unique_immutable_heap_block_sound_statement : Prop :=
  prover_sound Provers.prove_unique_fully_constructed_immutable_heap_block
    any_input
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

(* For a well-formed type, there are as many [Simple]s as the size, and
   their values are all the fields in order ([eval_simples],
   FlambdaSemanticsStateSpec.v). This uses condition 6 of
   FlambdaTypeWellFormedSpec.v. *)
(* CR-someday mshinwell: [well_formed_input] excludes an exact block case
   with fewer field types than its size. If those types are aliases, the
   prover can return fewer [Simple]s than the size. *)
Definition prove_unique_immutable_heap_block_fields_statement : Prop :=
  prover_sound Provers.prove_unique_fully_constructed_immutable_heap_block
    well_formed_input
    (fun statics valuation x v =>
       let '(tag, shape, size, simples) := x in
       ∃ fields : list value,
         block_of statics v = Some (tag, fields)
         ∧ length fields = size
         ∧ block_has_shape shape tag fields
         ∧ length simples = size
         ∧ eval_simples valuation simples = Some fields).

(* A block that has a field at the index, and that field is of the
   kind. *)
Definition block_field_loads (field_kind : flambda_kind) (field_index : nat)
    (statics : static_env) (v : value) : Prop :=
  ∃ (tag : Z) (fields : list value) (field : value),
    block_of statics v = Some (tag, fields)
    ∧ nth_error fields field_index = Some field
    ∧ kind_of_value field = field_kind.

(* [Provers.meet_block_field_simple], at any name mode, kind and index:
   of the values of the type on which the load has a value, the field is
   the value of the [Simple] answered. The prover answers [Invalid] where
   the type of the field is of another kind than the one asked. *)
Definition meet_block_field_simple_sound_statement : Prop :=
  ∀ (min_name_mode : Name_mode.t) (field_kind : flambda_kind)
    (field_index : nat),
    meet_shortcut_sound
      (fun tenv t =>
         Provers.meet_block_field_simple tenv min_name_mode field_kind t
           field_index)
      any_input (block_field_loads field_kind field_index)
      (fun statics valuation s v =>
         ∃ (tag : Z) (fields : list value) (field : value),
           block_of statics v = Some (tag, fields)
           ∧ nth_error fields field_index = Some field
           ∧ eval_simple valuation s = Some field).

(* Where [Block_load] has a value, its argument is in that domain at the
   kind value, and its value is the field, whatever the load says of
   mutability. *)
Definition block_load_defined_statement : Prop :=
  ∀ (statics : static_env) (kind : block_access_kind) (mut : mutability)
    (field : Z) (v r : value),
    eval_prim statics (Unary (Block_load kind mut field)) [v] = Some r ->
    (0 <= field)%Z
    ∧ block_field_loads Value (Z.to_nat field) statics v
    ∧ ∃ (tag : Z) (fields : list value),
        block_of statics v = Some (tag, fields)
        ∧ nth_error fields (Z.to_nat field) = Some r.

(* On a type that has a value that is poison, none of these answers
   [Proved] or [Known_result] either. *)
Definition block_provers_silent_on_poison_statement : Prop :=
  prover_silent_on_poison Provers.prove_variant_like
  ∧ meet_shortcut_silent_on_poison Provers.meet_variant_like
  ∧ prover_silent_on_poison Provers.prove_unique_tag_and_size
  ∧ prover_silent_on_poison
      Provers.prove_unique_fully_constructed_immutable_heap_block
  ∧ ∀ (min_name_mode : Name_mode.t) (field_kind : flambda_kind)
      (field_index : nat),
      meet_shortcut_silent_on_poison
        (fun tenv t =>
           Provers.meet_block_field_simple tenv min_name_mode field_kind t
             field_index).

(* ======================================================================== *)
(* Closures                                                                 *)
(* ======================================================================== *)

(* The closures: the values that a call may have for its callee, and
   from which a function slot or a value slot may be projected. *)
Definition closures (statics : static_env) (v : value) : Prop :=
  ∃ (slot : function_slot) (functions : list (function_slot * code_id))
    (value_slots : list (value_slot * value)),
    closure_in_set statics v = Some (slot, functions, value_slots).

(* What [Provers.prove_single_closures_entry] answers: the value is the
   closure at the function slot answered of a set of closures, the entry
   answered holds of it, and the code of the function at that slot is the
   code of the function type answered. The allocation mode is not used. *)
(* CR mshinwell: the code is the very code of the closure, as in the
   meaning of a function type (FlambdaTypeMeaningSpec.v), which leaves
   the age of code out. In the compiler the code id of a function type
   stands for that code or a newer version of it
   ([Code_age_relation]), and Simplify makes a direct call to the code
   id answered. Until the meaning has code age, this says nothing of a
   closure made with a newer version of the code than its type names.
   No decision has a number. *)
Definition single_closures_entry_holds (statics : static_env)
    (valuation : env)
    (x : function_slot * Alloc_mode.t * closures_entry * function_type)
    (v : value) : Prop :=
  let '(slot, _, entry, function_type) := x in
  ∃ (functions : list (function_slot * code_id))
    (value_slots : list (value_slot * value)),
    closure_in_set statics v = Some (slot, functions, value_slots)
    ∧ closures_entry_satisfied statics valuation v slot functions value_slots
        entry
    ∧ lookup slot functions = Some (function_type_code_id function_type).

(* [Provers.prove_single_closures_entry]. *)
Definition prove_single_closures_entry_sound_statement : Prop :=
  prover_sound Provers.prove_single_closures_entry any_input
    single_closures_entry_holds.

(* [Provers.meet_single_closures_entry]: of the values of the type that
   are closures. Where the one case of the closures of a type is exact and
   has no function type for its own slot, the prover answers that the type
   has no closure, which the meaning of types does not say
   (FlambdaTypeAccessSpec.v, discrepancy T1-7). The statement assumes a
   well-formed type, which has no such case (condition 8). *)
Definition meet_single_closures_entry_sound_statement : Prop :=
  meet_shortcut_sound Provers.meet_single_closures_entry well_formed_input
    closures single_closures_entry_holds.

(* Then [closure_of], what a call takes from its callee, gives the code of
   the function type answered. *)
Definition single_closures_entry_code_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (slot : function_slot)
    (alloc_mode : Alloc_mode.t) (entry : closures_entry)
    (function_type : function_type) (v : value),
    single_closures_entry_holds statics valuation
      (slot, alloc_mode, entry, function_type) v ->
    ∃ value_slots : list (value_slot * value),
      closure_of statics v
      = Some (function_type_code_id function_type, value_slots).

(* The value is a closure whose code is one of the code ids: the code of
   the closure itself, as in [single_closures_entry_holds]. *)
Definition closure_code_among (statics : static_env)
    (code_ids : list code_id) (v : value) : Prop :=
  ∃ (code : code_id) (value_slots : list (value_slot * value)),
    closure_of statics v = Some (code, value_slots) ∧ code ∈ code_ids.

(* [Provers.prove_code_ids]. *)
Definition prove_code_ids_sound_statement : Prop :=
  prover_sound Provers.prove_code_ids any_input
    (fun statics _ => closure_code_among statics).

(* [Provers.meet_code_ids]: of the values of the type that are
   closures. *)
Definition meet_code_ids_sound_statement : Prop :=
  meet_shortcut_sound Provers.meet_code_ids any_input closures
    (fun statics _ => closure_code_among statics).

(* The values from which a function slot is projected
   ([project_function_slot], FlambdaValueSpec.v, the meaning of
   [Project_function_slot]): the closures of a set that has the slot, at
   whichever slot of it the projection names. *)
Definition function_slot_projects (move_to : function_slot)
    (statics : static_env) (v : value) : Prop :=
  ∃ (move_from : function_slot) (closure : value),
    project_function_slot statics move_from move_to v = Some closure.

(* [Provers.meet_project_function_slot_simple], at any name mode and
   function slot: of the values of the type from which the slot is
   projected, the closure projected is the value of the [Simple] answered.
   The prover is not told the slot that the projection starts from, and
   the answer holds for any. *)
Definition meet_project_function_slot_simple_sound_statement : Prop :=
  ∀ (min_name_mode : Name_mode.t) (move_to : function_slot),
    meet_shortcut_sound
      (fun tenv t =>
         Provers.meet_project_function_slot_simple tenv min_name_mode t
           move_to)
      any_input (function_slot_projects move_to)
      (fun statics valuation s v =>
         ∀ (move_from : function_slot) (closure : value),
           project_function_slot statics move_from move_to v = Some closure ->
           eval_simple valuation s = Some closure).

(* The projection of a function slot has a value only on a value of that
   domain. *)
Definition project_function_slot_in_domain_statement : Prop :=
  ∀ (statics : static_env) (move_from move_to : function_slot)
    (v closure : value),
    project_function_slot statics move_from move_to v = Some closure ->
    function_slot_projects move_to statics v.

(* The closures of a set that has a value slot whose contents are of a
   kind. This is narrower than where the projection of the slot has a
   value ([project_value_slot], FlambdaValueSpec.v, the meaning of
   [Project_value_slot_from]), which does not look at that kind. *)
(* CR mshinwell: a value slot of the model has no kind, and a set of
   closures may have contents of any kind in a value slot. The
   compiler's value slot has a kind ([Value_slot.kind]), and the
   prover answers that the type has no closure where the type of the
   slot is of another kind. So the kind is an argument here, and that
   the contents are of that kind is a premise of the statement, which
   nothing in the model gives: the projection of a slot whose contents
   are a naked number has that number for value, where the prover,
   asked at the kind value, answers [Invalid]
   (FlambdaProversExamplesSpec.v has the example). The statement does
   not justify that [Invalid] for the machine as it is. What would:
   value slots with kinds in the model, and either a projection that
   has no value on contents of another kind, or a condition on
   well-formed terms that the contents of a slot are of its kind;
   whether a condition on kinds may be asked of the compiler's terms
   is for the rulings on kinds (discrepancy T6-4; decisions D9, D10,
   D12 and D16). *)
Definition value_slot_projects (value_slot_kind : flambda_kind)
    (slot : value_slot) (statics : static_env) (v : value) : Prop :=
  ∃ (project_from : function_slot) (contents : value),
    project_value_slot statics project_from slot v = Some contents
    ∧ kind_of_value contents = value_slot_kind.

(* Where the projection of a value slot has a value, the closure is in
   that domain if the contents are of the kind. The statement assumes the
   kind, which the machine does not ensure. *)
Definition project_value_slot_in_domain_statement : Prop :=
  ∀ (statics : static_env) (project_from : function_slot)
    (slot : value_slot) (value_slot_kind : flambda_kind)
    (v contents : value),
    project_value_slot statics project_from slot v = Some contents ->
    kind_of_value contents = value_slot_kind ->
    value_slot_projects value_slot_kind slot statics v.

(* [Provers.meet_project_value_slot_simple], at any name mode, value slot
   and kind: of the values of the type from which the slot projects
   contents of that kind, the contents are the value of the [Simple]
   answered, and if the prover answers [Invalid] there is no such value. *)
Definition meet_project_value_slot_simple_sound_statement : Prop :=
  ∀ (min_name_mode : Name_mode.t) (slot : value_slot)
    (value_slot_kind : flambda_kind),
    meet_shortcut_sound
      (fun tenv t =>
         Provers.meet_project_value_slot_simple tenv min_name_mode t slot
           value_slot_kind)
      any_input (value_slot_projects value_slot_kind slot)
      (fun statics valuation s v =>
         ∀ (project_from : function_slot) (contents : value),
           project_value_slot statics project_from slot v = Some contents ->
           eval_simple valuation s = Some contents).

(* Where [Provers.meet_project_value_slot_simple] answers [Known_result],
   every projection of the slot that has a value, from a value of the type,
   gives the value of the [Simple] answered, whatever the kind of the
   contents. Only the answer [Invalid] needs the premise on the kind. *)
Definition meet_project_value_slot_simple_known_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (min_name_mode : Name_mode.t) (t : flambda_type) (slot : value_slot)
    (value_slot_kind : flambda_kind) (s : simple) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    type_satisfied statics valuation v t ->
    Provers.meet_project_value_slot_simple tenv min_name_mode t slot
      value_slot_kind
    = Some (Meet_shortcut.Known_result s) ->
    ∀ (project_from : function_slot) (contents : value),
      project_value_slot statics project_from slot v = Some contents ->
      eval_simple valuation s = Some contents.

(* On a type that has a value that is poison, none of these answers
   [Proved] or [Known_result] either. *)
Definition closure_provers_silent_on_poison_statement : Prop :=
  prover_silent_on_poison Provers.prove_single_closures_entry
  ∧ meet_shortcut_silent_on_poison Provers.meet_single_closures_entry
  ∧ prover_silent_on_poison Provers.prove_code_ids
  ∧ meet_shortcut_silent_on_poison Provers.meet_code_ids
  ∧ (∀ (min_name_mode : Name_mode.t) (move_to : function_slot),
      meet_shortcut_silent_on_poison
        (fun tenv t =>
           Provers.meet_project_function_slot_simple tenv min_name_mode t
             move_to))
  ∧ ∀ (min_name_mode : Name_mode.t) (slot : value_slot)
      (value_slot_kind : flambda_kind),
      meet_shortcut_silent_on_poison
        (fun tenv t =>
           Provers.meet_project_value_slot_simple tenv min_name_mode t slot
             value_slot_kind).

(* ======================================================================== *)
(* Physical equality                                                        *)
(* ======================================================================== *)

(* [Provers.prove_physical_equality], of a value of each of two types:
   [Proved true] says that they are the same value, and [Proved false]
   that they are not. The statement assumes well-formed types: the prover
   looks at the numbers of the immediates of two variants, and takes blocks
   whose shapes differ to be different blocks (conditions 2, 3, 7 and 10 of
   FlambdaTypeWellFormedSpec.v). *)
(* CR mshinwell: this is about values of the model, which are not
   addresses: two blocks, two boxed numbers or two closures with the
   same contents are one value here, and may be two allocations when
   the program runs. So [Proved false] says more here than that the
   two are not physically equal, and [Proved true] says less than
   that they are. The prover answers [Proved true] only of two types
   of null, of two variants that are one tagged immediate, and of two
   aliases of one constant, one symbol or one variable. Of two values
   of kind value that are not poison, being the same value is there
   being physically equal, whatever allocation is. The statement has
   no such premise, and of two aliases of a naked constant or of a
   poison constant it says that they are the same value and no more:
   [Phys_equal] is of values of kind value, and what the compiler and
   the backend make of the equality of two poison constants is
   discrepancy P1-1. What [Phys_equal] is of two allocated values is
   not in the model. Decision D19. *)
Definition prove_physical_equality_sound_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t1 t2 : flambda_type) (b : bool) (v1 v2 : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    well_formed_input tenv t1 ->
    well_formed_input tenv t2 ->
    type_satisfied statics valuation v1 t1 ->
    type_satisfied statics valuation v2 t2 ->
    Provers.prove_physical_equality tenv t1 t2
    = Some (Proof_of_property.Proved b) ->
    if b then v1 = v2 else v1 <> v2.

(* Where [Phys_equal] has a value on a value of each of the two types,
   that value is the constant that Simplify puts for the primitive
   ([Simplify_binary_primitive.simplify_phys_equal]): the answer of the
   prover for [Phys_eq], its negation for [Phys_neq]. The primitive has a
   value on two tagged immediates in range, and on one in range against an
   allocated value (FlambdaPrimitiveSpec.v). *)
Definition prove_physical_equality_phys_equal_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t1 t2 : flambda_type) (b : bool) (op : equality_comparison)
    (v1 v2 r : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    well_formed_input tenv t1 ->
    well_formed_input tenv t2 ->
    type_satisfied statics valuation v1 t1 ->
    type_satisfied statics valuation v2 t2 ->
    Provers.prove_physical_equality tenv t1 t2
    = Some (Proof_of_property.Proved b) ->
    eval_prim statics (Binary (Phys_equal op)) [v1; v2] = Some r ->
    r = naked_bool match op with Phys_eq => b | Phys_neq => negb b end.

(* ======================================================================== *)
(* Where no name holds poison                                               *)
(* ======================================================================== *)

(* The two forms of statement for [typing_env_satisfied]
   (FlambdaTypingEnvSpec.v), which exempts the names that hold poison, at
   a valuation in which no name holds poison. *)
Definition prover_sound_where_no_poison {A : Type}
    (prover : Typing_env.t -> flambda_type -> option (Proof_of_property.t A))
    (input : Typing_env.t -> flambda_type -> Prop)
    (holds : static_env -> env -> A -> value -> Prop) : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t : flambda_type) (x : A) (v : value),
    typing_env_satisfied statics valuation tenv ->
    (* CR-someday mshinwell: this premise leaves out every valuation in
       which some name holds poison. For a value that is not poison,
       FlambdaProversPoisonSpec.v states the provers that look at no
       relation of a naked immediate without it; for the others it would be
       enough that the names of those relations hold no poison, and that is
       not stated. *)
    (∀ n : name, ~ holds_poison valuation n) ->
    input tenv t ->
    type_satisfied statics valuation v t ->
    prover tenv t = Some (Proof_of_property.Proved x) ->
    holds statics valuation x v.

Definition meet_shortcut_sound_where_no_poison {A : Type}
    (prover : Typing_env.t -> flambda_type -> option (Meet_shortcut.t A))
    (input : Typing_env.t -> flambda_type -> Prop)
    (domain : static_env -> value -> Prop)
    (holds : static_env -> env -> A -> value -> Prop) : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t : flambda_type) (v : value),
    typing_env_satisfied statics valuation tenv ->
    (∀ n : name, ~ holds_poison valuation n) ->
    input tenv t ->
    type_satisfied statics valuation v t ->
    domain statics v ->
    match prover tenv t with
    | Some (Meet_shortcut.Known_result x) => holds statics valuation x v
    | Some Meet_shortcut.Invalid => False
    | Some Meet_shortcut.Need_meet | None => True
    end.

(* A prover that is sound is sound in that sense, as the two notions of
   satisfaction agree where no name holds poison. So each statement of
   this file of one of the two forms gives one for
   [typing_env_satisfied]. *)
Definition sound_where_no_poison_statement : Prop :=
  (∀ (A : Type)
     (prover :
       Typing_env.t -> flambda_type -> option (Proof_of_property.t A))
     (input : Typing_env.t -> flambda_type -> Prop)
     (holds : static_env -> env -> A -> value -> Prop),
    prover_sound prover input holds ->
    prover_sound_where_no_poison prover input holds)
  ∧ ∀ (A : Type)
      (prover : Typing_env.t -> flambda_type -> option (Meet_shortcut.t A))
      (input : Typing_env.t -> flambda_type -> Prop)
      (domain : static_env -> value -> Prop)
      (holds : static_env -> env -> A -> value -> Prop),
      meet_shortcut_sound prover input domain holds ->
      meet_shortcut_sound_where_no_poison prover input domain holds.
