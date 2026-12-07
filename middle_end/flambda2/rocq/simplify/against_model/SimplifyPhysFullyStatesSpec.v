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


(* The theorems here are about [simplify_phys_equal]
   (Simplify_binary_primitive.v), which simplifies the physical equality [op]
   of two arguments. They state [phys_equal_binds_fully_statement]
   (SimplifyBinaryBindsFullySpec.v) at the states of record, in the form of
   SimplifyPhysBoundStatesSpec.v. The proofs are in
   SimplifyPhysFullyStatesProofs.v. README.md explains the terms reading,
   contract, Rocq text of Simplify, states of record, the form of the states,
   anchored and nest of premises on calls.

   - [phys_equal_bound_fully_statement], the theorem: if the function returns
     a result, [does_not_reify] and [result_binds_fully_text], what the result
     gives the [Let] that binds it, hold of it and of the state after.
   - [phys_equal_binds_fully_states_statement]: a corollary that concludes
     [result_binds_fully] (SimplifyBindsFullySpec.v) and [does_not_reify].
   - [phys_fully_machine_statement]: the theorem with one premise, at the
     machine of the text; [phys_fully_machine_statement_iff_statement] says
     that it is equivalent to the theorem.

   The theorem takes the premises of [phys_equal_bound_statement]
   (SimplifyPhysBoundStatesSpec.v) and three more, defined in
   SimplifyFullyPremisesStatesSpec.v. The claim [result_names_ok] on
   [SPR.create] is asked from every state of record with [ok] that holds the
   inputs of that call. Two premises are anchored at the state from which
   [simplify_phys_equal] runs: [kept_by_binding_after], on what the caller
   keeps across [DA.add_variable], and the nest [binding_keeps_given]. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_name Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Int_ids Name Name_mode Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From OxCamlFlambda2Types Require FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPassSpec.
From SimplifyAgainstModel Require Export FlambdaModelPrimitiveRunsSpec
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

(* What the theorem asks of the state [s] from which the function runs:
   [phys_bound_start] and the two premises anchored at [s], with the nest
   asked for the types that [naked_immediates_of_a_list] selects. *)
Definition phys_fully_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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

(* [term] is the term given to Simplify and [x] the result variable, with the
   reading [x_m]. [kept] is the caller's relation between accumulators at two
   states, and [Us] gives a reading of sets of names at each state. *)
Definition phys_equal_bound_fully_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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
      (* CR-someday mshinwell: This premise leaves out two arguments whose
         types are both the alias type of the poison constant of one kind
         ([two_poisons_of_one_kind], SimplifyPhysEqualContractsSpec.v). *)
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      binds_premises_states good good' tenv x_m (phys_equal op arg1_m arg2_m)
        (Naked_number Kind_naked_immediate) ->
      if_returns_okp (record_states starts)
        (phys_fully_start (record_states starts) Rs Xs Vs kept op dacc term
           arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m)
        (dacc, term, arg1_ty, arg2_ty, x)
        (Simplify.Simplify_binary_primitive.simplify_phys_equal op dacc
           term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun s r s' =>
           result_binds_fully_text kept good good' (record_states starts) Rs
             Xs Us x_m (Naked_number Kind_naked_immediate) tenv
             (phys_equal op arg1_m arg2_m) dacc s r s'
           /\ does_not_reify r).

(* Under the same premises, [result_binds_fully] holds at the readings of the
   state after: this is [phys_equal_binds_fully_statement] at the states of
   record. It is a corollary of the theorem. *)
Definition phys_equal_binds_fully_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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
        (Simplify.Simplify_binary_primitive.simplify_phys_equal op dacc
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

(* The whole premise of the theorem at the machine of the text: the instance
   of [gphys_fully_premise] (SimplifyPhysFullyMachineSpec.v). Its first
   conjunct is [port_phys_bound_premise] (SimplifyPhysBoundStatesSpec.v). *)
Definition port_phys_fully_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings)
    {Dn : Type} (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Target_ocaml_int.Set_.t)
    (dcode_of Simplify.decl.Target_ocaml_int.t)
    (dcode_of (T.proof_of_property bool)) (dcode_of Named.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Bound_name.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.env.Downwards_acc.t)
    (dcode_of Simplify.env.Downwards_env.t)
    Dn SPR.t Simplify.decl.Name_mode.t (fun st => port_readings (Rs st))
    tnm nmr Vs kind_of
    Simplify.decl.Name_mode.normal (fun st => da_text (Xs st))
    (fun st => de_text (Xs st)) Simplify.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv) (@T.Proved bool)
    Simplify.decl.Flambda.Simple port_result_is result_flag_is
    (port_prim_args op) Simplify.decl.Downwards_acc.denv
    Simplify.decl.Downwards_env.typing_env
    Simplify.decl.Downwards_acc.add_variable
    Simplify.env.Downwards_acc.add_variable
    Simplify.decl.Downwards_env.add_variable
    Simplify.env.Downwards_env.add_variable DA.typing_env
    T.prove_physical_equality Simple.untagged_const_bool
    Simplify.decl.Target_ocaml_int.all_bools T.these_naked_immediates
    Simplify.decl.Target_ocaml_int.bool_ T.this_naked_immediate
    Named.create_simple SPR.create Simplify.decl.Name.var T.kind
    Simplify.decl.Bound_var.var Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation kept naked_immediates_of_a_list
    (fun st r => result_names_fit (Rs st) (Us st) r) good good' dacc term
    arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m
    (phys_equal op arg1_m arg2_m) s.

(* The theorem with one premise, [port_phys_fully_premise] at the state [s]
   of the call: at every fuel [n], if the function returns, the conclusion of
   the theorem holds. *)
(* CR-someday mshinwell: [phys_fully_machine_statement] has no example here
   on a machine that creates identifiers. *)
Definition phys_fully_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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
      (Simplify.Simplify_binary_primitive.simplify_phys_equal op dacc
         term dbg arg1 arg1_ty arg2 arg2_ty x)
      (fun r s' =>
         result_binds_fully_text kept good good' (record_states starts) Rs Xs
           Us x_m (Naked_number Kind_naked_immediate) tenv
           (phys_equal op arg1_m arg2_m) dacc s r s'
         /\ does_not_reify r)
      any_exn n s.

(* The statement over a machine is equivalent to the theorem. *)
Definition phys_fully_machine_statement_iff_statement : Prop :=
  phys_fully_machine_statement <-> phys_equal_bound_fully_statement.
