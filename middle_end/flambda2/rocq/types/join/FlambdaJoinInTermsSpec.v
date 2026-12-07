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


(* Statements of the join that Simplify calls, on runs with values.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaJoinInTermsProofs.v, which needs no review.

   The README.md of middle_end/flambda2/rocq/ explains the terms valuation,
   satisfies and contract.

   The statements give the parts of [join_guarantees] (FlambdaJoinSpec.v),
   which a caller such as [let_cont_handler_joined_statement] assumes of the
   join, under premises about the meet, the inputs (the source and the use
   environments), the answer and the run only. The join is [model_join_with]
   (FlambdaJoinMeetSpec.v): the transcribed join with a given meet of
   expanded types, which the statements assume to have one or both contracts
   of a meet, and with any test for recovering relations ([Join_env.choices]).
   A meet that has both contracts exists
   ([meet_with_forgetful_join_has_contracts_statement], same file).
   - [model_join_with_guarantees_on_inputs_statement]: the first five parts.
   - [model_join_with_admits_use_valued_statement]: the sixth part,
     [join_admits_use], at runs that give a value to every variable that the
     use knows; [model_join_with_admits_use_on_statement] and
     [model_join_with_in_machine_statement]: the same in two other forms.
   - [kept_defined_at_uses_b_sound_statement]: a test of the answer.
   - [known_in_terms_have_values_statement]: where [known_have_values] holds.
   - [counterexamples_excluded_statement]: which premises fail in [Witness],
     [In_terms] and [Brought_in].
   - [Arms] and the statements after it: the join on the arms of a [Switch].
   Nothing is assumed beyond the premises of each statement. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinEnvSpec FlambdaJoinTypesExamplesSpec FlambdaMeetGrammar
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetExamplesSpec
  FlambdaJoinMeet FlambdaJoinMeetSpec FlambdaJoinMeetExamplesSpec
  FlambdaJoinMeetFitsSpec FlambdaJoinRepairSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* Five parts, with the meet given                                          *)
(* ======================================================================== *)

(* The first five parts of [join_guarantees]:
   [model_join_guarantees_on_inputs_statement] (FlambdaJoinMeetFitsSpec.v)
   with the meet given, assumed to have [meet_expanded_head_keeps]. *)
Definition model_join_with_guarantees_on_inputs_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    meet_expanded_head_keeps mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    typing_env_fits target
    ∧ join_keeps_source (source inputs) target
    ∧ join_introduces avoid inputs target
    ∧ analysis_describes_uses inputs target analysis.

(* ======================================================================== *)
(* The shape of the inputs, the test on the answer, and the run             *)
(* ======================================================================== *)

(* A use knows the variables that the source knows, and no other. *)
(* CR-someday mshinwell: The statements that assume [uses_know_the_source]
   leave out joins in which a use and the source do not know the same
   variables. *)
Definition uses_know_the_source {A : Type} (inputs : join_inputs A) : Prop :=
  ∀ (index : Index.t) (use : Typing_env.t) (x : variable),
    use_at inputs index use -> (knows use x <-> knows (source inputs) x).

(* A variable that the analysis has a definition for, and that the
   source does not know, has a [Simple] at the use of index [index]. *)
(* CR-someday mshinwell: The statements that assume [kept_defined_at] leave
   out uses at which the definition of a variable that the join has kept has
   no [Simple], as in [arms_shared_field_statement] below. *)
Definition kept_defined_at {A : Type} (inputs : join_inputs A)
    (analysis : Analysis.t A) (index : Index.t) : Prop :=
  ∀ (x : variable) (simples : Simples_in_joined_envs.t)
    (kind : flambda_kind),
    lookup x (Analysis.definitions_in_joined_envs analysis)
    = Some (simples, kind) ->
    ~ knows (source inputs) x ->
    ∃ simple : simple, Simples_in_joined_envs.find index simples = Some simple.

(* The same as a function, at every use that is not bottom. *)
Definition kept_defined_at_uses_b {A : Type} (inputs : join_inputs A)
    (analysis : Analysis.t A) : bool :=
  forallb
    (fun definition : variable * (Simples_in_joined_envs.t * flambda_kind) =>
       Typing_env.mem None (source inputs) (Name_var (fst definition))
       || forallb
            (fun use : Index.t * (A * Typing_env.t) =>
               Typing_env.is_bottom (snd (snd use))
               || is_some
                    (Simples_in_joined_envs.find (fst use)
                       (fst (snd definition))))
            (Index.number (uses inputs)))
    (Analysis.definitions_in_joined_envs analysis).

Definition kept_defined_at_uses_b_sound_statement : Prop :=
  ∀ (A : Type) (inputs : join_inputs A) (analysis : Analysis.t A)
    (index : Index.t) (use : Typing_env.t),
    kept_defined_at_uses_b inputs analysis = true ->
    use_at inputs index use ->
    (* CR-someday mshinwell: The test skips bottom uses, so this statement
       leaves out the uses at their indices. *)
    Typing_env.is_bottom use = false ->
    kept_defined_at inputs analysis index.

(* A valuation gives a value to every variable that an environment
   knows. *)
Definition known_have_values (tenv : Typing_env.t) (valuation : env) : Prop :=
  ∀ x : variable, knows tenv x -> ∃ v : value, lookup x valuation = Some v.

(* The run, at a use: the static environment is valid, every variable that
   the use knows has a value, and every block that a [Simple] over those
   variables or a symbol stands for has a tag from 0 to 255 ([is_tag],
   [blocks_have_tags], FlambdaJoinSpec.v; decision D23). *)
Definition run_with_values (use : Typing_env.t) (statics : static_env)
    (valuation : env) : Prop :=
  (* CR-someday mshinwell: The statements that assume [run_with_values]
     leave out runs whose static environment is not valid. *)
  statics_valid statics
  (* CR-someday mshinwell: The statements that assume [run_with_values]
     leave out runs in which a variable that the use knows has no value,
     such as one that has gone out of scope or that exists only in types.
     The join adds its equations through the meet's environment, whose
     statement assumes that every name of an equation has a value
     ([meet_env_add_env_extension_sound_statement], FlambdaMeetEnvSpec.v).
  *)
  ∧ known_have_values use valuation
  (* CR-someday mshinwell: The statements that assume [run_with_values]
     leave out runs in which one of these blocks has a tag that [is_tag]
     rejects. *)
  ∧ blocks_have_tags (knows use) statics valuation.

(* Every variable that an environment knows may occur in terms
   there. *)
Definition known_in_terms (tenv : Typing_env.t) : Prop :=
  ∀ x : variable, knows tenv x -> in_scope_in_terms tenv x.

(* This is where [known_have_values] comes from at a use all of whose
   variables may occur in terms: a state that satisfies the use binds them
   ([bound_in_terms], [env_satisfies_strictly], FlambdaTypingEnvSpec.v). *)
Definition known_in_terms_have_values_statement : Prop :=
  ∀ (tenv : Typing_env.t) (valuation : env),
    known_in_terms tenv ->
    bound_in_terms tenv valuation ->
    known_have_values tenv valuation.

(* ======================================================================== *)
(* The sixth part                                                           *)
(* ======================================================================== *)

(* The sixth part, [join_admits_use], at a use that is not bottom, with
   [uses_know_the_source], [kept_defined_at] and [run_with_values]. The
   valuation of the target also gives a value to every variable that the
   source knows or that the analysis defines. *)
Definition model_join_with_admits_use_valued_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (statics : static_env) (valuation : env),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    uses_know_the_source inputs ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    kept_defined_at inputs analysis index ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    run_with_values use statics valuation ->
    ∃ valuation' : env,
      typing_env_satisfied_strictly statics valuation' target
      ∧ agrees_on_known use valuation valuation'
      ∧ agrees_on_known (source inputs) valuation valuation'
      ∧ definitions_hold (Analysis.definitions_in_joined_envs analysis) index
          valuation valuation'
      ∧ definitions_hold
          (Analysis.canonical_definitions_at_normal_mode analysis) index
          valuation valuation'
      ∧ ∀ x : variable,
          knows (source inputs) x
          ∨ is_bound x (Analysis.definitions_in_joined_envs analysis) = true
          ->
          ∃ v : value, lookup x valuation' = Some v.

(* The sixth part as [join_admits_use_on] (FlambdaJoinSpec.v) at the runs
   [run_with_values], without the last conjunct of the statement before. *)
Definition model_join_with_admits_use_on_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    uses_know_the_source inputs ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    kept_defined_at inputs analysis index ->
    join_admits_use_on (run_with_values use) (source inputs) use target
      (Analysis.definitions_in_joined_envs analysis)
      (Analysis.canonical_definitions_at_normal_mode analysis) index.

(* The sixth part in the machine, assuming also [terms_in_scope_at_uses]
   (FlambdaJoinSpec.v). The premises on [vars] and [valuation] are
   [use_and_source_satisfied] with the valuation named, together with
   [run_with_values]. The first three conjuncts of the conclusion are
   [env_satisfies_strictly] of the target with the valuation named. *)
Definition model_join_with_in_machine_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (statics : static_env) (vars valuation : env),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    uses_know_the_source inputs ->
    terms_in_scope_at_uses inputs ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    kept_defined_at inputs analysis index ->
    bound_in_terms use vars ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    agrees_in_terms use valuation vars ->
    run_with_values use statics valuation ->
    bound_in_terms target vars
    ∧ ∃ valuation' : env,
        typing_env_satisfied_strictly statics valuation' target
        ∧ agrees_in_terms target valuation' vars
        ∧ agrees_on_known use valuation valuation'
        ∧ ∀ x : variable,
            knows (source inputs) x
            ∨ is_bound x (Analysis.definitions_in_joined_envs analysis)
              = true
            ->
            ∃ v : value, lookup x valuation' = Some v.

(* ======================================================================== *)
(* The instances that refute the contracts                                  *)
(* ======================================================================== *)

(* What excludes each: in [Witness] and in [In_terms] the use knows [x]
   and the valuation gives it no value; in [Brought_in] a joined environment
   knows a variable that [Brought_in.initial_tenv] does not. *)
Definition counterexamples_excluded_statement : Prop :=
  ~ known_have_values Witness.use_env Witness.valuation
  ∧ ~ known_have_values In_terms.use_env Witness.valuation
  ∧ (knows Brought_in.first_env Brought_in.x
     ∧ ~ knows Brought_in.initial_tenv Brought_in.x).

(* ======================================================================== *)
(* What the join computes on the arms of a [Switch]                         *)
(* ======================================================================== *)

Module Arms.

  (* The scrutinee, the fields, four blocks and two parameters. *)
  Definition s : variable := 1%positive.
  Definition a1 : variable := 2%positive.
  Definition a2 : variable := 3%positive.
  Definition y1 : variable := 4%positive.
  Definition y2 : variable := 5%positive.
  Definition z1 : variable := 6%positive.
  Definition z2 : variable := 7%positive.
  Definition p : variable := 8%positive.
  Definition q : variable := 9%positive.

  Definition define (tenv : Typing_env.t) (x : variable)
      (kind : flambda_kind) : Typing_env.t :=
    Typing_env.add_variable_definition tenv x kind Name_mode.normal.

  (* A variable that is a block of tag 0 whose one field is [field]. *)
  Definition define_block (tenv : Typing_env.t) (x field : variable)
      : Typing_env.t :=
    Typing_env.replace_equation (define tenv x Value) (Name_var x)
      (example_join_block 0 [alias_type_of Value (Var field)]).

  (* The environment at the [Switch]: [y1] and [z1] are blocks whose
     field is [a1], [y2] and [z2] blocks whose field is [a2]. *)
  Definition at_switch : Typing_env.t :=
    define_block
      (define_block
         (define_block
            (define_block
               (define
                  (define
                     (define Typing_env.create s
                        (Naked_number Kind_naked_immediate))
                     a1 Value)
                  a2 Value)
               y1 a1)
            y2 a2)
         z1 a1)
      z2 a2.

  (* The source: the two parameters are defined. *)
  Definition source_env : Typing_env.t :=
    define (define at_switch p Value) q Value.

  (* A variable made equal to a [Simple] by [Typing_env.add_alias] alone,
     or also with the equation of the name that is no longer canonical, as
     the meet's environment adds it ([Meet_env.replace_concrete_equation]).
  *)
  Definition alias (with_equation : bool) (kind : flambda_kind)
      (tenv : Typing_env.t) (x : variable) (simple : simple)
      : option Typing_env.t :=
    let* result := Typing_env.add_alias tenv (Var x) simple in
    match result with
    | Ok result =>
      let tenv := Typing_env.add_alias_result_t result in
      Some
        (if with_equation
         then
           Typing_env.replace_equation tenv (Typing_env.demoted_name result)
             (alias_type_of kind (Typing_env.canonical_element result))
         else tenv)
    | Unknown | Bottom => None
    end.

  (* The use of an arm: the source one scope further, where the
     scrutinee is the constant of the arm and the parameters are
     their arguments. *)
  Definition use (with_equations : bool) (discriminant : Z)
      (argument_of_p argument_of_q : simple) : option Typing_env.t :=
    let* tenv :=
      alias with_equations (Naked_number Kind_naked_immediate)
        (Typing_env.increment_scope source_env) s
        (Const (Naked_immediate discriminant))
    in
    let* tenv := alias with_equations Value tenv p argument_of_p in
    alias with_equations Value tenv q argument_of_q.

  Definition fuel : fuels :=
    {| fuel_of_env := 20; fuel_of_types := 20; fuel_of_meet := 20 |}.

  (* A meet of expanded types that has the two contracts. *)
  Definition meet_head : meet_expanded_head :=
    Meet.meet_expanded_head forgetful_join repaired_choices 20.

  (* What is shown of an answer: the types of the parameters and of
     the scrutinee, the definitions, the test on the answer, and
     whether the source knows every variable that the target knows. *)
  Record answer : Type := Answer {
    type_of_p : option flambda_type;
    type_of_q : option flambda_type;
    type_of_s : option flambda_type;
    definitions : finite_map (Simples_in_joined_envs.t * flambda_kind);
    kept_defined : bool;
    source_knows_all : bool
  }.

  (* The join of uses, with a test for recovering relations. *)
  Definition join (choices : Join_env.choices)
      (uses : list (option Typing_env.t)) : option answer :=
    let* uses := example_all uses in
    let inputs :=
      {| source := source_env;
         cut_after := Typing_env.current_scope source_env;
         uses := map (fun use => (tt, use)) uses |}
    in
    let* '(target, analysis) :=
      model_join_with choices 5 fuel meet_head
        [s; a1; a2; y1; y2; z1; z2; p; q] inputs
    in
    Some
      {| type_of_p := Typing_env.find target (Name_var p) None;
         type_of_q := Typing_env.find target (Name_var q) None;
         type_of_s := Typing_env.find target (Name_var s) None;
         definitions := Analysis.definitions_in_joined_envs analysis;
         kept_defined := kept_defined_at_uses_b inputs analysis;
         source_knows_all :=
           forallb
             (fun x => Typing_env.mem None source_env (Name_var x))
             (Join_env.variables_of_env target) |}.

  (* The two variables that the join makes in
     [arms_shared_field_statement], for the result of [Is_int] and for the
     field. *)
  Definition made_for_is_int : variable := 13%positive.
  Definition made_for_field : variable := 14%positive.

  (* The two tests. *)
  Definition tests : list Join_env.choices :=
    [Join_env.compiler_choices; Join_env.repaired_choices].

End Arms.

(* [Typing_env.add_alias] gives the name that is no longer canonical no
   equation, and the join reads the equations of the levels cut from the
   uses. So, for uses made by it alone, the target knows nothing of the
   parameters or of the scrutinee, and the analysis defines nothing. *)
Definition arms_without_equations_statement : Prop :=
  ∀ choices : Join_env.choices,
    choices ∈ Arms.tests ->
    Arms.join choices
      [Arms.use false 0 (Var Arms.y1) (Var Arms.z1);
       Arms.use false 1 (Const (Tagged_immediate 0)) (Var Arms.z1)]
    = Some
        {| Arms.type_of_p := Some (unknown Value);
           Arms.type_of_q := Some (unknown Value);
           Arms.type_of_s :=
             Some (unknown (Naked_number Kind_naked_immediate));
           Arms.definitions := [];
           Arms.kept_defined := true;
           Arms.source_knows_all := true |}.

(* [p] is the block [y1] in the arm of 0 and the immediate 0 in the arm of
   1, and [q] is [z1] in both. In the target [p] is a variant whose variable
   for the result of [Is_int] is the scrutinee, [q] is [z1], and the
   scrutinee is 0 or 1 with the relation [Is_int] on [p]. No variable is
   kept, and the test on the answer passes. *)
Definition arms_block_and_immediate_statement : Prop :=
  ∀ choices : Join_env.choices,
    choices ∈ Arms.tests ->
    Arms.join choices
      [Arms.use true 0 (Var Arms.y1) (Var Arms.z1);
       Arms.use true 1 (Const (Tagged_immediate 0)) (Var Arms.z1)]
    = Some
        {| Arms.type_of_p :=
             Some
               (example_join_variant (Some Arms.s) (this_naked_immediate 0)
                  None
                  [(0, [alias_type_of Value (Var Arms.a1)])]);
           Arms.type_of_q := Some (alias_type_of Value (Var Arms.z1));
           Arms.type_of_s :=
             Some
               (Type_naked_immediate
                  (Ok
                     (No_alias
                        (Head_of_kind_naked_immediate
                           (Or_unknown.Known [0; 1])
                           [(Relation.Is_int, Name_var Arms.p)]))));
           Arms.definitions :=
             [(Arms.s,
               ([(0%nat, Const (Naked_immediate 0));
                 (1%nat, Const (Naked_immediate 1))],
                Naked_number Kind_naked_immediate));
              (Arms.p,
               ([(0%nat, Var Arms.y1); (1%nat, Const (Tagged_immediate 0))],
                Value))];
           Arms.kept_defined := true;
           Arms.source_knows_all := true |}.

(* Three arms: [p] is [y1], [y2] and the immediate 0, and [q] is [z1], [z2]
   and the immediate 0. The join keeps a variable for the field of the
   blocks, which the types of [p] and [q] both mention, and its definition
   has a [Simple] at the first two uses only, so the test on the answer
   fails. *)
Definition arms_shared_field_statement : Prop :=
  ∀ choices : Join_env.choices,
    choices ∈ Arms.tests ->
    ∃ answer : Arms.answer,
      Arms.join choices
        [Arms.use true 0 (Var Arms.y1) (Var Arms.z1);
         Arms.use true 1 (Var Arms.y2) (Var Arms.z2);
         Arms.use true 2 (Const (Tagged_immediate 0))
           (Const (Tagged_immediate 0))]
      = Some answer
      ∧ Arms.type_of_p answer
        = Some
            (example_join_variant (Some Arms.made_for_is_int)
               (this_naked_immediate 0) None
               [(0, [alias_type_of Value (Var Arms.made_for_field)])])
      ∧ Arms.type_of_q answer = Arms.type_of_p answer
      ∧ lookup Arms.made_for_field (Arms.definitions answer)
        = Some ([(1%nat, Var Arms.a2); (0%nat, Var Arms.a1)], Value)
      ∧ lookup Arms.made_for_is_int (Arms.definitions answer)
        = Some
            ([(2%nat, Const (Naked_immediate 1));
              (0%nat, Const (Naked_immediate 0));
              (1%nat, Const (Naked_immediate 0))],
             Naked_number Kind_naked_immediate)
      ∧ Arms.kept_defined answer = false
      ∧ Arms.source_knows_all answer = false.
