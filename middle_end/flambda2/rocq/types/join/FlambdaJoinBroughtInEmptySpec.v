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

(* A VARIABLE BROUGHT IN WHOSE TYPE HAS NO VALUE AT ANOTHER USE: THE
   JOIN THAT SIMPLIFY CALLS, ON THREE INSTANCES. The proofs are in
   FlambdaJoinBroughtInEmptyProofs.v.

   THE CODE OF THIS FILE NAMES THE MODEL ONLY. Its comments name two
   statements of the folder of the Simplify proofs
   (simplify/against_model/), which are not of the model:
   [model_join_with_guarantees_on_statement]
   (FlambdaModelJoinOnRunsSpec.v), the contract of the model's join on
   the runs of the compiler's uses, and [join_relations_valued]
   (FlambdaModelJoinValuedRunsSpec.v). They speak, without naming it,
   of a statement of that folder that is not in the tree: THE
   CONTRACT ON RUNS WITH ASSIGNED NAMES, that contract with a premise
   more, that at each use the names below can be given values.

   WHAT IT IS FOR. The contract on runs with assigned names asks, at
   each use, values for the names of the equations that the last phase
   adds that have none in the valuation of the target, each of its own
   types ([unvalued_assigned], FlambdaJoinLastPhaseAssignedSpec.v).
   This file asks, by computing the join of the model on instances,
   whether that premise can fail at a run of a use at which the
   conclusion of the contract ([join_admits_use], FlambdaJoinSpec.v)
   has a witness, and whether
   the contract fails where the type of such a name has no value. It
   is not a counterexample to the theorem of that file.

   THE INSTANCES. The source, the second use, the meet and the run are
   those of [Brought_in] (FlambdaJoinRepairSpec.v). The source knows
   [p], a value, and [g], a naked immediate, and says nothing of them.
   The second use is the source one scope further, where [p] is the
   tagged immediate 3 or 4. The first use ([first_with ty]) is the
   source one scope further, where [x] is defined for types only with
   the type [ty] and [p] is a block of tag 0 whose one field is [x].
   The join brings [x] into the target with the type [ty]: the type
   joined for [p] has a case for the block, whose field is [x]. Three
   types for [x]:
   - [Brought_in.type_of_x]: a value that may be null, of which [g]
     holds whether it is. The first use has a run with values
     ([first_valuation]); at the run of the second ([g] is 7) no value
     has that type.
   - [bottom_field]: a block of tag 0 whose one field has the type
     bottom. No value has it, at any valuation; so the first use has
     no run with values ([run_with_values] asks a value for [x]),
     though it is not bottom and the inputs' premises hold.
   - [bottom Value]: the type bottom itself.
   The meet is one that has the two contracts
   ([brought_in_inputs_statement], FlambdaJoinRepairSpec.v, from
   [meet_with_forgetful_join_has_contracts_statement]).

   WHAT IS STATED. For the compiler's test for recovering relations
   and the repaired one:
   - The inputs at the first two types have the premises on the inputs
     of the contract on runs with assigned names, and one direction of
     [uses_know_the_source], written out
     ([brought_in_empty_inputs_statement]).
   - The runs ([brought_in_empty_runs_statement]): the run of
     [Brought_in] satisfies the second use and the source strictly and
     has [run_with_values] there; [first_valuation] does so at the
     first use with [Brought_in.type_of_x]; no valuation that gives
     [x] a value satisfies the first use with [bottom_field].
   - THE CONCLUSION OF THE CONTRACT HOLDS AT THE NAMED RUN OF THE
     SECOND USE, at the first two types
     ([brought_in_empty_admitted_statement]): the join answers a target
     that is not bottom, and the run with a value for the variable that
     the join makes and none for [x]
     ([Brought_in.valuation_of_result]) has the conclusion of
     [join_admits_use] there. The model's satisfaction of an
     environment asks a type only of a name that has a value.
   - THE PREMISE FAILS THERE ([brought_in_empty_not_assignable_statement]):
     at the run of the join, at the second use and its run, there is
     no [assign] with [unvalued_assigned]; and the relations kept have
     [relation_scrutinees_have_values] there.
   - WITH THE TYPE BOTTOM ITSELF ([brought_in_bottom_refused_statement]):
     the first use is not bottom; the join answers a target that no
     valuation satisfies; and the inputs do not satisfy the premise
     [environments_without_bottom_types] (a part of
     [join_inputs_well_formed], FlambdaJoinSpec.v), which refuses the
     instance.

   WHAT IT DOES NOT SAY. The contract at the second use is shown at one
   valuation, not at every one; nothing is said of the first use with
   [Brought_in.type_of_x] beyond its run. The premise
   [join_relations_valued], and the premise of the contract on runs
   with assigned names that the names can be given values, are of
   every run and every use: only the second use at its run is stated
   here. Nothing of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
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

  (* The first use: the source, one scope further, where [x] is
     defined for types only with the type given, and [p] is a block of
     tag 0 whose one field is [x]. ([Brought_in.first_env] is this at
     [Brought_in.type_of_x].) *)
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

  (* A run of the first use at [Brought_in.type_of_x]: [p] is a block
     of tag 0 whose field is the immediate 0, which [x] is, and [g]
     is 0. *)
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

(* The premises on the inputs of the contract on runs with assigned
   names: those of [model_join_with_guarantees_on_statement] on the
   inputs, and each use knows every variable that the source knows. *)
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

(* The run of [Brought_in] satisfies the second use and the source
   strictly and has [run_with_values] there; [first_valuation] does
   so at the first use with [Brought_in.type_of_x]; and no valuation
   that gives [x] a value satisfies the first use with [bottom_field]
   strictly. *)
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
(* Admission at one run of the second use; assignment fails there           *)
(* ======================================================================== *)

(* The join answers a target that is not bottom, and the run of the
   second use (index 1), with a value for the variable that the join
   makes and none for [x], has there the conclusion of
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

(* There is a run of the join ([model_join_run], FlambdaJoinMeetSpec.v)
   at which, at the second use and its run, the relations kept have
   [relation_scrutinees_have_values], and no [assign] has
   [unvalued_assigned] of the valuation of the target, of the variables
   that the last phase defines and of the equations that it adds. *)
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

(* With the type bottom for [x], the first use is not bottom, the join
   answers a target that no valuation satisfies, and the inputs have
   not [environments_without_bottom_types]. *)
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
