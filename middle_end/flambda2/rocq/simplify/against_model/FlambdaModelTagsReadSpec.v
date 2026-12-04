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



(* The property of the tags, read as the meaning of types reads a
   type: a [Get_tag] relation is asked only where the value is in the
   part of the type that has the relation.

   THIS FILE NAMES THE MODEL, and FlambdaModelTagsSpec.v for
   [tags_of_blocks], in whose place this property is to stand. The
   proofs are in FlambdaModelTagsReadProofs.v.

   This file is to be reviewed: the definitions and the statements.

   TWO DEFINITIONS OF THIS FILE ARE STATED, NOT PROVED:
   [tags_read_kept_by_meet_not_proved] and
   [tags_read_kept_by_join_not_proved]. Their names do not end in
   [_statement], and no theorem has them. They are what the property
   is for. The end of this comment says what is known of them, and
   what a unit carries in their place.

   What is wrong with the two properties before it.
   - [tags_of_blocks] asks that no name under a [Get_tag] relation,
     at any depth of a type of the environment, holds an immediate.
     The join of environments puts "the variable of the tag is the
     tag of [x]" in the extension for blocks of the type of [x]
     where [x] may be an immediate, so the property is false of
     every valuation in which [x] is one
     (FlambdaModelTagsJoinInstanceSpec.v).
   - A first candidate asked the relations of that extension only
     where [x] holds no immediate, at the top of the type of [x]
     only. A meet copies the type of [x], with its extension, into
     the extension of a case of the type of another name, and there
     the candidate asks always (the third instance of
     FlambdaModelTagsReadInstancesSpec.v is that meet).

   What this property is ([tags_read]). It goes down a type WITH THE
   VALUE that the type is asked of, as [type_satisfied]
   (FlambdaTypeMeaningSpec.v) does, and by the same recursion:
   - of a variant and an immediate: the type of the immediates and
     the extension for immediates; of a variant and a block: the case
     of the tag of the block (or the case of the other tags), its
     fields with the values of the fields, the extension of the case,
     and the extension for blocks. The other alternative is not
     looked at;
   - of a boxed number, its contents; of a closure, the case of its
     slot, the closures and the value slots that the set has, and the
     extension of the case;
   - of an extension: each equation, with the value of its name, if
     the name has one;
   - of a type of naked immediates given by a head: each [Get_tag]
     relation of the head is on a name that holds no immediate, if
     it holds a value ([relations_of_blocks]). This is the one place
     where something is asked.
   An alias, an unknown type and a bottom type ask nothing. An
   environment has the property if each of its names that has a value
   has it of the type that the environment has for it.

   IN THE TERMS OF THE MODEL: [type_satisfied] reads a [Get_tag]
   relation at exactly these places, and there it accepts a name that
   holds an immediate, with any number ([relation_holds]). So, of a
   valuation that satisfies an environment, [tags_read] says: the
   environment is satisfied also if [Get_tag] is read as "the value
   is a block and the number is its tag". It is that reading of the
   relation, as a property beside satisfaction and not in it. (This
   paragraph is a reading. No statement of this file says it: the
   model has no definition of that other reading to say it with.)

   What is stated, each with its theorem.
   - [type_tags_give_tags_read_statement], of a type: the old
     property of a type gives this one of the type and of every
     value. [tags_give_tags_read_statement]: the old property of an
     environment gives it. THAT SERVES ONLY WHERE THE OLD PROPERTY IS
     KNOWN, as at the top of a unit: a join need not keep it (one
     join of the model does not: FlambdaModelTagsJoinInstanceSpec.v).
   - [type_tags_read_agreeing_statement] and
     [tags_read_agreeing_statement]: the property depends on the
     valuation only through the variables that the type mentions,
     and, of an environment that is well formed, only through the
     variables that the environment knows.
   - [tags_read_blocks_statement]: it gives what the Switch on a tag
     takes; [tags_blocks_statement] of FlambdaModelExitsSpec.v with
     this property.
   - The steps of the environment keep it: the environment that
     knows nothing, a variable defined, the parameters of a handler,
     a name given a type, two [Simple]s made equal. They are the
     statements of FlambdaModelExitsSpec.v with this property; the
     one of a name given a type asks the new type of the value of
     the name.

   STATED, NOT PROVED.
   - [tags_read_kept_by_meet_not_proved]: the model's meet keeps the
     property, where the type added has it of the value of the name.
   - [tags_read_kept_by_join_not_proved]: the model's join keeps it,
     where the valuation of the use has it at the use and at the
     source. IT IS OF THE MODEL'S JOIN ONLY ([model_join],
     FlambdaJoinMeet.v, the model's counterpart of the compiler's
     n-way join): a premise says that the target is what that
     function answers. The contract of a join of environments
     ([join_guarantees], FlambdaJoinSpec.v) is not seen to give the
     property: it asks that the valuation of the target satisfies
     the target, and a [Get_tag] relation on a name that holds an
     immediate is satisfied with any number. (No target that has the
     contract and not the property is built here.) So nothing is
     said of a join that is not that function, and of the compiler's
     binary join nothing at all.
   What is known of the two.
   - One closed instance of the premises of each, with its
     conclusion, is proved (FlambdaModelTagsReadInstancesSpec.v).
   - A test of the property (FlambdaModelTagsReadTestSpec.v, proved
     to decide it) on joins and meets that the model's functions
     compute, for the valuations of a small set of values, found no
     failure. It is a test outside this tree, and it is not a proof.
   - One place was looked at apart: a meet of two types of blocks
     that keeps several cases joins the extensions of the cases, and
     a valuation that satisfies the result need not satisfy any one
     case. The test has meets of that kind, and found no failure
     there.
   - Why they are not proved: each is about what the model's meet or
     join does on values, through all of FlambdaMeet.v and
     FlambdaJoinEnv.v, and the model has not shown that its meet is
     right on values ([model_join_admits_use_statement],
     FlambdaJoinMeetSpec.v, takes [meet_expanded_head_sound] of the
     model's own meet as a premise). The model shows more of its own
     text of the compiler's meet (the compiler's choices, join depth 5,
     fuel 20 of each kind): it does not have that contract
     ([model_meet_not_sound_in_range_statement],
     FlambdaJoinMeetCarriedSpec.v 373 to 375), so at that meet that
     premise of [model_join_admits_use_statement] is false. That does
     not show the two definitions false. It is not shown that a compiler
     term can give the meet the counterexample's inputs and valuation.
   WHAT A UNIT CARRIES IN THEIR PLACE: [tags_read], of the static
   environment, of the valuation and of the environment after the
   join or the meet, as a premise of its own.
   WHAT THAT PREMISE LEAVES OUT, as far as is known. The model's file
   of the meaning of types says, in its head at [Get_tag]
   (FlambdaTypeMeaningSpec.v), that the compiler's unboxing records
   the relation of a parameter that may be an immediate, and passes
   the tag 0 on the paths where it is one. On such a path the
   variable of the tag has the type "the tag of [x]", and [x] holds
   an immediate: [tags_read] is false there by its definition
   ([relations_of_blocks]), as [tags_of_blocks] is. So a unit that
   carries [tags_read] says nothing of those paths. What else the
   premise leaves out is not known.

   Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaWellFormedSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaJoinMeet.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The relations that the meaning reads                                     *)
(* ======================================================================== *)

(* THE ONE THING ASKED: each [Get_tag] relation of the head of a type
   of naked immediates is on a name that holds no immediate, if it
   holds a value. *)
Definition relations_of_blocks (vars : env)
    (head : head_of_kind_naked_immediate) : Prop :=
  ∀ (n : name) (w : value),
    (Relation.Get_tag, n) ∈ inverse_relations head ->
    value_of_name vars n = Some w ->
    ~ is_immediate w.

(* A type given by a head is asked what its head is asked. An alias,
   an unknown type and a bottom type are asked nothing. *)
Definition descr_tags_read {head : Type} (head_tags_read : head -> Prop)
    (ty : type_descr head) : Prop :=
  match ty with
  | Ok (No_alias head) => head_tags_read head
  | Ok (Equals _) | Unknown | Bottom => True
  end.

(* The fields of a block, position by position, as far as both go: as
   [fields_satisfied]. *)
Definition fields_tags_read (type_tags_read : value -> flambda_type -> Prop)
    : list flambda_type -> list value -> Prop :=
  fix fields_tags_read (tys : list flambda_type) (fields : list value)
      : Prop :=
    match tys, fields with
    | ty :: tys, field :: fields =>
      type_tags_read field ty ∧ fields_tags_read tys fields
    | _, _ => True
    end.

(* A case of blocks: its fields and its extension. The two arguments
   stand for the functions being defined below. *)
Definition block_case_tags_read
    (type_tags_read : value -> flambda_type -> Prop)
    (env_extension_tags_read : env_extension -> Prop) (fields : list value)
    (case : row_like_block_case) : Prop :=
  fields_tags_read type_tags_read (case_maps_to case) fields
  ∧ env_extension_tags_read (case_env_extension case).

(* A case of closures: its entry and its extension. *)
Definition closures_case_tags_read
    (closures_entry_tags_read : closures_entry -> Prop)
    (env_extension_tags_read : env_extension -> Prop)
    (case : row_like_closures_case) : Prop :=
  closures_entry_tags_read (case_maps_to case)
  ∧ env_extension_tags_read (case_env_extension case).

(* The recursion of [type_satisfied], with the value. The static
   environment and the valuation are the same at every call. *)
Fixpoint type_tags_read (statics : static_env) (vars : env) (v : value)
    (t : flambda_type) {struct t} : Prop :=
  match t with
  | Type_value ty =>
    descr_tags_read (head_of_kind_value_tags_read statics vars v) ty
  | Type_naked_immediate ty => descr_tags_read (relations_of_blocks vars) ty
  | Type_naked_number _ _ | Type_rec_info _ | Type_region _ => True
  end

with head_of_kind_value_tags_read (statics : static_env) (vars : env)
    (v : value) (head : head_of_kind_value) {struct head} : Prop :=
  match head with
  | Head_of_kind_value non_null _ =>
    match non_null with
    | Ok head => head_of_kind_value_non_null_tags_read statics vars v head
    | Unknown | Bottom => True
    end
  end

(* Of a variant, the alternative that the value is in. *)
with head_of_kind_value_non_null_tags_read (statics : static_env)
    (vars : env) (v : value) (head : head_of_kind_value_non_null)
    {struct head} : Prop :=
  match head with
  | Variant _ immediates _ blocks extensions _ =>
    (∀ i : Z,
      v = Value_const (Tagged_immediate i) ->
      match immediates with
      | Or_unknown.Unknown => True
      | Or_unknown.Known ty =>
        type_tags_read statics vars (Value_const (Naked_immediate i)) ty
      end
      ∧ match extensions with
        | No_extensions => True
        | Ext when_immediate _ =>
          env_extension_tags_read statics vars when_immediate
        end)
    ∧ (∀ (tag : Z) (fields : list value),
        block_of statics v = Some (tag, fields) ->
        match blocks with
        | Or_unknown.Unknown => True
        | Or_unknown.Known blocks =>
          row_like_for_blocks_tags_read statics vars tag fields blocks
        end
        ∧ match extensions with
          | No_extensions => True
          | Ext _ when_block =>
            env_extension_tags_read statics vars when_block
          end)
  | Mutable_block _ | String _ => True
  | Boxed_number _ contents _ =>
    ∀ c : const,
      boxed_number_of statics v = Some c ->
      type_tags_read statics vars (Value_const c) contents
  | Closures by_function_slot _ =>
    ∀ (slot : function_slot) (functions : list (function_slot * code_id))
      (value_slots : list (value_slot * value)),
      closure_in_set statics v = Some (slot, functions, value_slots) ->
      row_like_for_closures_tags_read statics vars v slot value_slots
        by_function_slot
  end

(* The case of the tag of the block, or the case of the other tags. *)
with row_like_for_blocks_tags_read (statics : static_env) (vars : env)
    (tag : Z) (fields : list value) (blocks : row_like_for_blocks)
    {struct blocks} : Prop :=
  match blocks with
  | Row_like_for_blocks known_tags other_tags _ =>
    Keyed.at_binding Z.eqb
      (fun case =>
         match case with
         | Or_unknown.Unknown => True
         | Or_unknown.Known case =>
           block_case_tags_read (type_tags_read statics vars)
             (env_extension_tags_read statics vars) fields case
         end)
      tag known_tags
    ∧ (Keyed.lookup Z.eqb tag known_tags = None ->
       match other_tags with
       | Or_bottom.Bottom => True
       | Or_bottom.Ok case =>
         block_case_tags_read (type_tags_read statics vars)
           (env_extension_tags_read statics vars) fields case
       end)
  end

(* The case of the function slot of the closure. *)
with row_like_for_closures_tags_read (statics : static_env) (vars : env)
    (v : value) (slot : function_slot)
    (value_slots : list (value_slot * value))
    (closures : row_like_for_closures) {struct closures} : Prop :=
  match closures with
  | Row_like_for_closures known_closures =>
    at_binding
      (closures_case_tags_read
         (closures_entry_tags_read statics vars v slot value_slots)
         (env_extension_tags_read statics vars))
      slot known_closures
  end

(* The closures of the set and the value slots that the set has. *)
with closures_entry_tags_read (statics : static_env) (vars : env)
    (v : value) (slot : function_slot)
    (value_slots : list (value_slot * value)) (entry : closures_entry)
    {struct entry} : Prop :=
  match entry with
  | Closures_entry _ closure_types value_slot_types =>
    for_all_bindings
      (fun g ty =>
         ∀ closure : value,
           project_function_slot statics slot g v = Some closure ->
           type_tags_read statics vars closure ty)
      closure_types
    ∧ for_all_bindings
        (fun w ty =>
           ∀ contents : value,
             lookup w value_slots = Some contents ->
             type_tags_read statics vars contents ty)
        value_slot_types
  end

(* Each equation, with the value of its name, if the name has one. *)
with env_extension_tags_read (statics : static_env) (vars : env)
    (extension : env_extension) {struct extension} : Prop :=
  match extension with
  | Env_extension equations =>
    Keyed.for_all_bindings name_eqb
      (fun n ty =>
         ∀ v : value,
           value_of_name vars n = Some v -> type_tags_read statics vars v ty)
      equations
  end.

(* ======================================================================== *)
(* The property of an environment                                           *)
(* ======================================================================== *)

(* THE PROPERTY, in the place of [tags_of_blocks]: each name that has
   a value has it of the type that the environment has for it. *)
Definition tags_read (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) : Prop :=
  ∀ (n : name) (ty : flambda_type) (mode : Binding_time.With_name_mode.t)
    (v : value),
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (ty, mode) ->
    value_of_name valuation n = Some v ->
    type_tags_read statics valuation v ty.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* The old property of a type gives this one, of every value. *)
Definition type_tags_give_tags_read_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (v : value) (ty : flambda_type),
    type_tags_of_blocks valuation ty ->
    type_tags_read statics valuation v ty.

(* The old property of an environment gives this one. *)
Definition tags_give_tags_read_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t),
    tags_of_blocks valuation tenv -> tags_read statics valuation tenv.

(* THE PROPERTY DEPENDS ON THE VALUATION ONLY THROUGH THE VARIABLES
   THAT THE TYPE MENTIONS ([free_variables], FlambdaTypeGrammar.v):
   those under a relation and those that an extension has an equation
   on are among them. A symbol has the same value in every
   valuation. *)
Definition type_tags_read_agreeing_statement : Prop :=
  ∀ (statics : static_env) (valuation valuation' : env) (v : value)
    (ty : flambda_type),
    (∀ x : variable,
       x ∈ free_variables ty -> lookup x valuation' = lookup x valuation) ->
    type_tags_read statics valuation v ty ->
    type_tags_read statics valuation' v ty.

(* Of an environment that is well formed: only through the variables
   that the environment knows ([agrees_on_known], FlambdaJoinSpec.v).
   So a valuation that grows by variables that the environment does
   not know, or one that extends it, keeps the property. *)
Definition tags_read_agreeing_statement : Prop :=
  ∀ (statics : static_env) (valuation valuation' : env)
    (tenv : Typing_env.t),
    typing_env_well_formed tenv = true ->
    agrees_on_known tenv valuation valuation' ->
    tags_read statics valuation tenv ->
    tags_read statics valuation' tenv.

(* What the Switch on a tag takes: [tags_blocks_statement] of
   FlambdaModelExitsSpec.v, with this property. *)
Definition tags_read_blocks_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (n m : name) (mode : Binding_time.With_name_mode.t) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    tags_read statics valuation tenv ->
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (get_tag_for_block m, mode) ->
    value_of_name valuation n = Some v ->
    ∃ (i : Z) (w : value) (fields : list value),
      v = Value_const (Naked_immediate i)
      ∧ value_of_name valuation m = Some w
      ∧ block_of statics w = Some (i, fields)
      ∧ FlambdaTypeMeaningSpec.is_tag i.

(* THE STEPS OF THE ENVIRONMENT: the statements of
   FlambdaModelExitsSpec.v, with this property. *)
Definition tags_read_create_statement : Prop :=
  ∀ (statics : static_env) (valuation : env),
    tags_read statics valuation Typing_env.create.

Definition tags_read_defined_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (x : variable) (kind : flambda_kind) (mode : Name_mode.t) (v : value),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    tags_read statics valuation tenv ->
    tags_read statics ((x, v) :: valuation)
      (Typing_env.add_variable_definition tenv x kind mode).

Definition tags_read_params_statement : Prop :=
  ∀ (statics : static_env) (valuation valuation' : env)
    (tenv : Typing_env.t) (params : list (variable * flambda_kind))
    (vs : list value),
    typing_env_invariant tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    bind_params (map fst params) vs valuation = Some valuation' ->
    tags_read statics valuation tenv ->
    tags_read statics valuation'
      (Typing_env.add_definitions_of_params tenv params).

(* A name given a type keeps it, if the type has the property of the
   value of the name. *)
Definition tags_read_typed_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (n : name) (ty : flambda_type),
    tags_read statics valuation tenv ->
    (∀ v : value,
       value_of_name valuation n = Some v ->
       type_tags_read statics valuation v ty) ->
    tags_read statics valuation (Typing_env.replace_equation tenv n ty).

Definition tags_read_aliased_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result),
    Typing_env.add_alias tenv canonical_element1 canonical_element2
    = Some (Ok result) ->
    tags_read statics valuation tenv ->
    tags_read statics valuation (Typing_env.add_alias_result_t result).

(* ======================================================================== *)
(* STATED, NOT PROVED                                                       *)
(* ======================================================================== *)

(* STATED, NOT PROVED: no theorem has this definition; the head says
   what is known of it. THE MEET KEEPS THE PROPERTY: an equation
   added by the model's meet, to an environment in which a meet may
   be made; the valuation satisfies what the meet answers, has the
   property before, and the type added has it of the value of the
   name. *)
Definition tags_read_kept_by_meet_not_proved : Prop :=
  ∀ (join_choices : Join_env.choices) (meet_choices : meet_choices)
    (join_depth : nat) (fuel : fuels) (tenv tenv' : Typing_env.t) (n : name)
    (ty : flambda_type) (statics : static_env) (valuation : env),
    typing_env_fits tenv ->
    model_add_equation join_choices meet_choices join_depth fuel tenv n ty
    = Some tenv' ->
    typing_env_satisfied_strictly statics valuation tenv' ->
    tags_read statics valuation tenv ->
    (∀ v : value,
       value_of_name valuation n = Some v ->
       type_tags_read statics valuation v ty) ->
    tags_read statics valuation tenv'.

(* STATED, NOT PROVED: no theorem has this definition; the head says
   what is known of it. THE MODEL'S JOIN KEEPS THE PROPERTY
   ([model_join], and no other join: the head says why); the
   valuation of a use satisfies the use and the source and has the
   property at both; the valuation of the target has what the
   contract of the join says. *)
Definition tags_read_kept_by_join_not_proved : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices)
    (meet_choices : meet_choices) (join_depth : nat) (fuel : fuels)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (statics : static_env) (valuation valuation' : env),
    typing_env_fits (source inputs) ->
    model_join join_choices meet_choices join_depth fuel avoid inputs
    = Some (target, analysis) ->
    use_at inputs index use ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    tags_read statics valuation use ->
    tags_read statics valuation (source inputs) ->
    typing_env_satisfied_strictly statics valuation' target ->
    agrees_on_known use valuation valuation' ->
    agrees_on_known (source inputs) valuation valuation' ->
    definitions_hold (Analysis.definitions_in_joined_envs analysis) index
      valuation valuation' ->
    definitions_hold (Analysis.canonical_definitions_at_normal_mode analysis)
      index valuation valuation' ->
    tags_read statics valuation' target.
