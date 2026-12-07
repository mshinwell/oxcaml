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

(* The join on instances where a variable brought in can have no value.
   The model of Simplify's join brings [x] from the first use into the
   target. The README.md of middle_end/flambda2/rocq/ explains the terms
   valuation, satisfies and contract.

   The last phase of the join adds equations whose names may have no
   value in the valuation of the target. The file shows a run of a use at
   which the conclusion of the contract of the join ([join_admits_use],
   FlambdaJoinSpec.v) has a witness, but such names cannot be given
   values of their own types ([unvalued_assigned],
   FlambdaJoinLastPhaseAssignedSpec.v).

   The source, the second use, the meet and the run are those of
   [Brought_in] (FlambdaJoinRepairSpec.v). The first use, [first_with ty],
   defines [x] for types only, with type [ty], and makes [p] a block whose
   one field is [x]. With [Brought_in.type_of_x], [g] records whether [x]
   is null: the type has a value at the first use but none at the run of
   the second, where [g] is 7. With [bottom_field], the first use is not
   bottom, but no valuation that binds [x] satisfies it strictly. The
   third type is [bottom Value], at which a premise on the inputs of the
   join fails. At the first two types, the conclusion of [join_admits_use]
   holds at the run of the second use and no [assign] has
   [unvalued_assigned] there. Each statement about the join holds with
   both tests for recovering relations, the compiler's and the repaired
   one. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinEnvSpec FlambdaJoinStateSpec FlambdaJoinDefineSpec
  FlambdaJoinAddsSpec FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetSpec
  FlambdaJoinMeetFitsSpec FlambdaJoinInTermsSpec FlambdaJoinRepairSpec.
From OxCamlFlambda2Types Require Import
  FlambdaJoinLastPhaseAssignedSpec.
Import ListNotations.

(* ======================================================================== *)
(* The instances                                                            *)
(* ======================================================================== *)

Module Brought_in_empty.

  Import Brought_in.

  (* A block of tag 0 whose one field has the type bottom. *)
  Definition bottom_field : flambda_type :=
    immutable_block false 0 (Scannable Value_only) Alloc_mode.Heap
      [bottom Value].

  (* The first use: the source one scope further, where [x] is defined
     for types only, with type [ty], and [p] is a block of tag 0 whose one
     field is [x]. [Brought_in.first_env] is this at [Brought_in.type_of_x]. *)
  Definition first_with (ty : flambda_type) : Typing_env.t :=
    Typing_env.replace_equation
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition
            (Typing_env.increment_scope initial_tenv) x Value
            Name_mode.in_types)
         (Name_var x) ty)
      (Name_var p)
      (immutable_block false 0 (Scannable Value_only) Alloc_mode.Heap
         [alias_type_of Value (Var x)]).

  Definition inputs (ty : flambda_type) : join_inputs unit :=
    {| source := initial_tenv;
       cut_after := Typing_env.current_scope initial_tenv;
       uses := [(tt, first_with ty); (tt, second_env)] |}.

  Definition avoid : list variable := [p; g; x].

  (* The join that Simplify calls, with a test for recovering
     relations, the compiler's depth, and the meet of [Brought_in]. *)
  Definition join (choices : Join_env.choices) (ty : flambda_type)
      : option (Typing_env.t * Analysis.t unit) :=
    model_join_with choices 5 fuel meet_head avoid (inputs ty).

  (* A run of the first use at [Brought_in.type_of_x]: [p] is a block of
     tag 0 whose field, [x], is the tagged immediate 0, and [g] is 0. *)
  Definition first_valuation : env :=
    [(p, Value_block 0 [Value_const (Tagged_immediate 0)]);
     (g, Value_const (Naked_immediate 0));
     (x, Value_const (Tagged_immediate 0))].

End Brought_in_empty.

(* The two choices of the test for recovering relations. *)
Definition either_test (choices : Join_env.choices) : Prop :=
  choices = Join_env.compiler_choices ∨ choices = Join_env.repaired_choices.

(* The two types of [x] at which the inputs have the premises. *)
Definition either_type (ty : flambda_type) : Prop :=
  ty = Brought_in.type_of_x ∨ ty = Brought_in_empty.bottom_field.

(* ======================================================================== *)
(* The inputs and the runs                                                  *)
(* ======================================================================== *)

(* At the first two types, the inputs have the premises on inputs of
   [model_join_with_guarantees_on_statement], with [uses_know_the_source]
   weakened to: each use knows every variable that the source knows. *)
Definition brought_in_empty_inputs_statement : Prop :=
  ∀ ty : flambda_type,
    either_type ty ->
    let inputs := Brought_in_empty.inputs ty in
    join_inputs_well_formed typing_env_invariant Brought_in_empty.avoid
      inputs
    ∧ uses_kinded inputs
    ∧ uses_agree_with_source_on_kinds inputs
    ∧ typing_env_fits (source inputs)
    ∧ uses_fit_otherwise inputs
    ∧ ∀ (index : Index.t) (use : Typing_env.t) (x : variable),
        use_at inputs index use -> knows (source inputs) x -> knows use x.

(* The two named valuations satisfy their uses and the source strictly and
   have [run_with_values] at those uses. No valuation that binds [x]
   satisfies the first use with [bottom_field] strictly. *)
Definition brought_in_empty_runs_statement : Prop :=
  (typing_env_satisfied_strictly empty_static_env Brought_in.valuation
     Brought_in.second_env
   ∧ typing_env_satisfied_strictly empty_static_env Brought_in.valuation
       Brought_in.initial_tenv
   ∧ run_with_values Brought_in.second_env empty_static_env
       Brought_in.valuation)
  ∧ (typing_env_satisfied_strictly empty_static_env
       Brought_in_empty.first_valuation
       (Brought_in_empty.first_with Brought_in.type_of_x)
     ∧ typing_env_satisfied_strictly empty_static_env
         Brought_in_empty.first_valuation Brought_in.initial_tenv
     ∧ run_with_values (Brought_in_empty.first_with Brought_in.type_of_x)
         empty_static_env Brought_in_empty.first_valuation)
  ∧ ∀ (statics : static_env) (valuation : env) (v : value),
      lookup Brought_in.x valuation = Some v ->
      ~ typing_env_satisfied_strictly statics valuation
          (Brought_in_empty.first_with Brought_in_empty.bottom_field).

(* ======================================================================== *)
(* At the run of the second use                                             *)
(* ======================================================================== *)

(* The join answers a target that is not bottom. At the run of the second
   use (index 1), [Brought_in.valuation_of_result], which binds the variable
   that the join makes but not [x], witnesses the conclusion of
   [join_admits_use]. *)
Definition brought_in_empty_admitted_statement : Prop :=
  ∀ (choices : Join_env.choices) (ty : flambda_type),
    either_test choices ->
    either_type ty ->
    ∃ (target : Typing_env.t) (analysis : Analysis.t unit),
      Brought_in_empty.join choices ty = Some (target, analysis)
      ∧ Typing_env.is_bottom target = false
      ∧ lookup Brought_in.x Brought_in.valuation_of_result = None
      ∧ ∀ statics : static_env,
          typing_env_satisfied_strictly statics
            Brought_in.valuation_of_result target
          ∧ agrees_on_known Brought_in.second_env Brought_in.valuation
              Brought_in.valuation_of_result
          ∧ agrees_on_known Brought_in.initial_tenv Brought_in.valuation
              Brought_in.valuation_of_result
          ∧ definitions_hold (Analysis.definitions_in_joined_envs analysis)
              1 Brought_in.valuation Brought_in.valuation_of_result
          ∧ definitions_hold
              (Analysis.canonical_definitions_at_normal_mode analysis) 1
              Brought_in.valuation Brought_in.valuation_of_result.

(* In a run of the join ([model_join_run], FlambdaJoinMeetSpec.v), at the
   run of the second use, the relations kept pass
   [relation_scrutinees_have_values] and no [assign] has [unvalued_assigned]. *)
Definition brought_in_empty_not_assignable_statement : Prop :=
  ∀ (choices : Join_env.choices) (ty : flambda_type),
    either_test choices ->
    either_type ty ->
    ∃ (envs : Joined_envs.t) (s3 : Join_env.t)
      (relations3 : Join_env.inverse_relations)
      (kept : list (variable * flambda_kind))
      (equations relation_equations : list (name * flambda_type))
      (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)),
      model_join_run choices 5 Brought_in.fuel Brought_in_empty.avoid
        (Brought_in_empty.inputs ty) envs s3 relations3 kept equations
        relation_equations definitions
      ∧ relation_scrutinees_have_values s3 relations3 1
          Brought_in.second_env Brought_in.valuation
      ∧ ∀ statics : static_env,
          ~ ∃ assign : env,
              unvalued_assigned statics s3 Brought_in.second_env
                (Bindings_in_target_env.imported_variables_in_order
                   (Join_env.bindings s3)
                 ++ kept)
                (equations ++ relation_equations)
                (target_valuation s3 1 Brought_in.second_env
                   Brought_in.valuation)
                assign.

(* ======================================================================== *)
(* The type bottom itself                                                   *)
(* ======================================================================== *)

(* With [bottom Value] for [x], the first use is not bottom, no valuation
   satisfies strictly the target that the join answers, and the inputs fail
   [environments_without_bottom_types], a part of [join_inputs_well_formed]. *)
Definition brought_in_bottom_refused_statement : Prop :=
  ∀ choices : Join_env.choices,
    either_test choices ->
    Typing_env.is_bottom (Brought_in_empty.first_with (bottom Value)) = false
    ∧ (∃ (target : Typing_env.t) (analysis : Analysis.t unit),
         Brought_in_empty.join choices (bottom Value) = Some (target, analysis)
         ∧ ∀ (statics : static_env) (valuation : env),
             ~ typing_env_satisfied_strictly statics valuation target)
    ∧ ~ environments_without_bottom_types
          (Brought_in_empty.inputs (bottom Value)).
