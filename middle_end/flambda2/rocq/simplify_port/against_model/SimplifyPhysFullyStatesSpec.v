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


(* PHYSICAL EQUALITY WITH ITS RESULT BOUND, IN THE FORM THAT A [Let]
   TAKES, AT THE STATES OF RECORD: THE STATEMENTS. NOTHING IS PROVED
   HERE; the proofs are in SimplifyPhysFullyStatesPremiseProofs.v and
   SimplifyPhysFullyStatesProofs.v.

   WHAT IS STATED AGAIN. The landed theorem [phys_equal_binds_fully]
   (SimplifyBinaryBindsFullySpec.v), which is about the function of
   Simplify's Rocq text that simplifies the physical equality of two
   values ([simplify_phys_equal], Simplify_binary_primitive.v). The
   landed theorem stays as it is. Here it is stated at the states of
   record, in the form of SimplifyPhysBoundStatesSpec.v, whose theorem
   ([phys_equal_bound]) concludes less.

   THE STATEMENTS OF THIS FILE.
   - [phys_equal_bound_fully_statement]: THE THEOREM. Of the result
     that the function returns and of the state after it
     ([result_binds_fully_text], SimplifyFullyPremisesStatesSpec.v):
      - the result is not rewritten;
      - if it is Invalid, the physical equality never runs under the
        environment of the [Let] (the function makes no such result);
      - if not: its term reads, at the state after, as a defining
        expression that the physical equality runs as, AND THE FREE
        NAMES THAT THE RESULT KEEPS FOR ITS TERM READ, at the state
        after, AS THE FREE VARIABLES OF THAT EXPRESSION; WHAT THE CALLER
        KEEPS ([kept]) HOLDS from the accumulator given at the state
        of the call to the accumulator of the result at the state
        after; and the typing environment of the text of the
        accumulator of the result reads, at the state after, as ONE
        environment that KEEPS THE ENVIRONMENT GIVEN
        ([typing_env_kept], whose first part is that it fits), under
        which what may occur in terms under the one given may occur
        in terms ([terms_kept]), under which the variable is in scope
        in terms, as which that accumulator reads at every later
        state of record, and that follows the [Let] at the two
        properties with any list of outer places kept
        ([let_starts_all]);
      - it does not ask for reification ([does_not_reify]).
   - [phys_equal_binds_fully_states_statement]: the same premises;
     the conclusion is the landed [result_binds_fully]
     (SimplifyBindsFullySpec.v), the definition used as it is, read
     at the state after. A COROLLARY: it concludes less
     ([result_binds_fully_text_gives_landed_statement]). IT IS THE
     LANDED STATEMENT AT THE STATES OF RECORD.
   - [phys_fully_machine_statement]: the theorem with ONE PREMISE, the
     instance at the machine of the text of the conjunction
     [gphys_fully_premise] (SimplifyPhysFullyMachineSpec.v). It is
     the theorem ([phys_fully_machine_statement_iff_statement]).

   WHAT A CALLER MUST GIVE THAT THE THEOREM OF THE RESULT BOUND DID NOT
   ASK. THREE THINGS, AND NO LAW. Each is a definition of
   SimplifyFullyPremisesStatesSpec.v, used as it is there; that file
   says each in full, with what gives it.
   1. THE FREE NAMES OF THE TERM THAT A RESULT KEEPS
      ([result_names_ok]): one claim on [SPR.create], with a reading
      of sets of names of each state ([Us]). IT IS ASKED FROM EVERY
      STATE OF RECORD WITH [ok] THAT HOLDS THE THREE INPUTS OF THAT
      CALL. It is NOT anchored at the state of the call of the
      function.
   2. WHAT THE CALLER KEEPS ([kept_by_binding_after]): ANCHORED AT THE
      STATE OF THE CALL. Asked of [DA.add_variable], at the
      accumulator and the variable of the call and every type, from
      the states of record after the state of the call.
   3. THE NEST OF THE BINDING, FOR THE TYPES THAT THE FUNCTION MAY GIVE
      THE VARIABLE ([binding_keeps_given] at
      [naked_immediates_of_a_list], SimplifyResultBindsSpec.v):
      ANCHORED AT THE STATE OF THE CALL too. Asked at the states of
      record after the state of the call where the type reads as
      the type of the naked immediates of a list. The function gives
      the variable the type of one boolean, where the prover has an
      answer, or the type of the two booleans; each reads so. It
      makes the type before it adds the variable, so a caller cannot
      name the type or the state of that call.
   SO: THE CLAIM ON THE NAMES IS ASKED AT EVERY STATE OF RECORD WITH
   [ok] THAT HOLDS ITS INPUTS; ONLY THE OTHER TWO ARE ANCHORED.
   NOTHING ELSE IS ADDED: the other premises are those of
   [phys_equal_bound_statement], word for word. The two laws of
   texts that the theorem of the binding takes for the record of the
   uses are NOT asked: what is kept is the caller's relation.

   WHAT THE PREMISE OF THE RESULT BOUND STILL ASKS. It is the first
   part of this premise, and SimplifyPhysBoundStatesSpec.v says it in
   full. Against the landed theorems it asks less in five places.
   THAT IS NOT: EVERY PREMISE OF THE LANDED THEOREMS IS REMOVED.
    - The claim on [DA.add_variable] of the theorem of physical
      equality is not taken: the binding is walked, UNDER ITS
      PREMISES (the claims of text, of the name and the kind, of the
      definition and of the equation). A theorem under premises is
      in the place of the claim.
    - That the variable has no type in the accumulator at the start
      is not asked. THAT THE VARIABLE IS NOT IN THE MODEL'S ENVIRONMENT
      IS STILL ASKED (a part of [binds_premises_states]). They are
      two conditions, and the proof does not take one for the other.
    - That the environment is not bottom is not asked. That it is
      well formed and fits is still asked.
    - The landed [accumulator_reads] is not asked at the start. IT IS
      DERIVED there from the reading through the text and the claims
      of text of a value, and it is still the condition of the first
      of the eight claims. Its use is not removed.
    - Of the fifteen laws of the states five are asked; the proof of
      the result bound uses three of the five.
   THE LANDED NEST [binding_keeps] WAS NOT ASKED THERE AND NOT SHOWN
   THERE. HERE THE NEST IS ASKED: it is the third of the three above.
   It is a premise here too, and no theorem of these files shows it.

   WHAT IS ASKED AT EVERY STATE, in the whole premise.
    - Each of the eight claims on the calls of the walk, and the
      claim on [SPR.create] for the names: from every state of record
      with [ok] that holds the inputs of its call. The first of the
      eight has the landed [accumulator_reads] as the condition of
      what it says: a reading of runs of two declared calls from
      every state and at every fuel.
    - The first four of the five laws ([readings_follow]): each is of
      a state, a state that stays after it, and a value held at the
      first. They have no [ok]. The fifth is of ONE state with [ok]
      that holds an accumulator and a variable: a type that the
      reading answers there is held there.
    - The two laws that the text of a value held is held: each is of
      one state with [ok] that holds the value.
    - The claims of text, of a value and of the adding of a variable:
      at the reading of expressions of every state.
    - The claims of the binding (the name and the kind, the
      definition, the equation): as SimplifyBindingStatesSpec.v says
      them.
   OF THE STATE OF THE CALL ALONE ([phys_fully_start]): the inputs
   read; the bound variable reads, from the states after; WHAT THE
   CALLER KEEPS and THE NEST, each asked from the states after it.

   WHAT THE STATEMENTS DO NOT SAY, as landed: which environment of
   the model the accumulator of the result reads as; that the
   function returns; of an Invalid result, anything of its
   accumulator or of [kept]. And: that the term of the result or its
   names read at a later state as they read at the state after.

   NO EXAMPLE IS GIVEN WITH THESE STATEMENTS: nothing is shown here of
   a machine that makes identifiers. REACH: reach not shown. No count
   of the premises of these on a run of the compiler exists. NOTHING
   HERE IS PROVED OF THE COMPILER: the laws and the groups are
   premises, and each claim of a group is assumed.

   This file follows no file of the compiler: it names the functions
   of the Rocq text of Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Int_ids Name Name_mode Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From OxCamlFlambda2Types Require FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPassSpec.
From SimplifyPortAgainstModel Require Export FlambdaModelPrimitiveRunsSpec
  SimplifyResultBindsSpec SimplifyBindsFullySpec SimplifyUnaryContractsSpec
  SimplifyPhysEqualStatesSpec SimplifyPhysEqualMachineSpec
  SimplifyDefinitionsStatesSpec SimplifyBindingStatesSpec
  SimplifyBindingFullyStatesSpec SimplifyFullyPremisesStatesSpec
  SimplifyPhysBoundMachineSpec SimplifyPhysBoundStatesSpec
  SimplifyPhysFullyMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The statements                                                        *)
(* ======================================================================== *)

(* WHAT THE THEOREM ASKS OF THE STATE FROM WHICH THE FUNCTION RUNS: what
   the theorem of the result bound asks ([phys_bound_start]), what
   the caller keeps, and the nest for the types of the naked
   immediates of a list. *)
Definition phys_fully_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (arg1_m : simple)
    (ty1_m : flambda_type) (arg2_m : simple) (ty2_m : flambda_type)
    (x_m : variable) (s : ocaml_state) : Prop :=
  phys_bound_start St Rs Xs Vs op dacc term arg1 arg1_ty arg2 arg2_ty x tenv
    arg1_m ty1_m arg2_m ty2_m x_m s
  /\ kept_by_binding_after St kept dacc x s
  /\ binding_keeps_given St Rs Xs naked_immediates_of_a_list dacc x s.

(* THE THEOREM. [term] is the term that Simplify is given, [x] the
   variable of the result; [tenv] is the environment of the [Let],
   [x_m] its variable; its defining expression is the model's
   physical equality [op] of the two arguments, its kind that of the
   naked immediates. [kept] is what the caller keeps of the
   accumulator. The state from which the function runs holds the
   accumulator, the term, the two types and the variable. *)
Definition phys_equal_bound_fully_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    phys_bound_premise (record_states starts) Rs Xs tnm nmr Vs kind_of ->
    result_names_ok (record_states starts) Rs Us ->
    forall (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      binds_premises_states good good' tenv x_m (phys_equal op arg1_m arg2_m)
        (Naked_number Kind_naked_immediate) ->
      if_returns_okp (record_states starts)
        (phys_fully_start (record_states starts) Rs Xs Vs kept op dacc term
           arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m)
        (dacc, term, arg1_ty, arg2_ty, x)
        (SimplifyPort.Simplify_binary_primitive.simplify_phys_equal op dacc
           term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun s r s' =>
           result_binds_fully_text kept good good' (record_states starts) Rs
             Xs Us x_m (Naked_number Kind_naked_immediate) tenv
             (phys_equal op arg1_m arg2_m) dacc s r s'
           /\ does_not_reify r).

(* THE STATEMENT WITH THE LANDED [result_binds_fully]: the same
   premises; the result is read by the landed readings, at the state
   after. A COROLLARY OF THE THEOREM: it concludes less. IT IS THE
   LANDED STATEMENT [phys_equal_binds_fully_statement]
   (SimplifyBinaryBindsFullySpec.v) AT THE STATES OF RECORD. *)
Definition phys_equal_binds_fully_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    phys_bound_premise (record_states starts) Rs Xs tnm nmr Vs kind_of ->
    result_names_ok (record_states starts) Rs Us ->
    forall (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      binds_premises_states good good' tenv x_m (phys_equal op arg1_m arg2_m)
        (Naked_number Kind_naked_immediate) ->
      if_returns_okp (record_states starts)
        (phys_fully_start (record_states starts) Rs Xs Vs kept op dacc term
           arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m)
        (dacc, term, arg1_ty, arg2_ty, x)
        (SimplifyPort.Simplify_binary_primitive.simplify_phys_equal op dacc
           term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun s r s' =>
           result_binds_fully (result_term_reads (Rs s')) (Us s')
             (fun da da' => kept s da s' da') good good' (Rs s') x_m
             (Naked_number Kind_naked_immediate) tenv
             (phys_equal op arg1_m arg2_m) dacc r
           /\ does_not_reify r).

(* ======================================================================== *)
(* 2. The statement over a machine                                          *)
(* ======================================================================== *)

(* THE WHOLE PREMISE OF THE THEOREM AT THE MACHINE OF THE TEXT: the
   instance of the one conjunction over a machine
   ([gphys_fully_premise], SimplifyPhysFullyMachineSpec.v) at what
   [port_phys_bound_premise] (SimplifyPhysBoundStatesSpec.v) takes,
   the caller's relation, the types of the naked immediates of a
   list, and what a result says of its names at the readings of a
   state. Its first conjunct is [port_phys_bound_premise]. *)
Definition port_phys_fully_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings)
    {Dn : Type} (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (arg1_m : simple)
    (ty1_m : flambda_type) (arg2_m : simple) (ty2_m : flambda_type)
    (x_m : variable) (s : ocaml_state) : Prop :=
  gphys_fully_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Target_ocaml_int.Set_.t)
    (dcode_of SimplifyPort.decl.Target_ocaml_int.t)
    (dcode_of (T.proof_of_property bool)) (dcode_of Named.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Bound_name.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.env.Downwards_acc.t)
    (dcode_of SimplifyPort.env.Downwards_env.t)
    Dn SPR.t SimplifyPort.decl.Name_mode.t (fun st => port_readings (Rs st))
    tnm nmr Vs kind_of
    SimplifyPort.decl.Name_mode.normal (fun st => da_text (Xs st))
    (fun st => de_text (Xs st)) SimplifyPort.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv) (@T.Proved bool)
    SimplifyPort.decl.Flambda.Simple port_result_is result_flag_is
    (port_prim_args op) SimplifyPort.decl.Downwards_acc.denv
    SimplifyPort.decl.Downwards_env.typing_env
    SimplifyPort.decl.Downwards_acc.add_variable
    SimplifyPort.env.Downwards_acc.add_variable
    SimplifyPort.decl.Downwards_env.add_variable
    SimplifyPort.env.Downwards_env.add_variable DA.typing_env
    T.prove_physical_equality Simple.untagged_const_bool
    SimplifyPort.decl.Target_ocaml_int.all_bools T.these_naked_immediates
    SimplifyPort.decl.Target_ocaml_int.bool_ T.this_naked_immediate
    Named.create_simple SPR.create SimplifyPort.decl.Name.var T.kind
    SimplifyPort.decl.Bound_var.var SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation kept naked_immediates_of_a_list
    (fun st r => result_names_fit (Rs st) (Us st) r) good good' dacc term
    arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m
    (phys_equal op arg1_m arg2_m) s.

(* THE STATEMENT WITH THAT CONJUNCTION AS ITS ONE PREMISE: no premise
   of it is in a form over [M]. *)
Definition phys_fully_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
    (arg2_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (arg1_m : simple) (ty1_m : flambda_type) (arg2_m : simple)
    (ty2_m : flambda_type) (x_m : variable) (n : nat) (s : ocaml_state),
    port_phys_fully_premise (record_states starts) Rs Xs Us tnm nmr Vs
      kind_of kept good good' op dacc term arg1 arg1_ty arg2 arg2_ty x tenv
      arg1_m ty1_m arg2_m ty2_m x_m s ->
    wp
      (SimplifyPort.Simplify_binary_primitive.simplify_phys_equal op dacc
         term dbg arg1 arg1_ty arg2 arg2_ty x)
      (fun r s' =>
         result_binds_fully_text kept good good' (record_states starts) Rs Xs
           Us x_m (Naked_number Kind_naked_immediate) tenv
           (phys_equal op arg1_m arg2_m) dacc s r s'
         /\ does_not_reify r)
      any_exn n s.

(* The statement over a machine and the theorem are one. *)
Definition phys_fully_machine_statement_iff_statement : Prop :=
  phys_fully_machine_statement <-> phys_equal_bound_fully_statement.
