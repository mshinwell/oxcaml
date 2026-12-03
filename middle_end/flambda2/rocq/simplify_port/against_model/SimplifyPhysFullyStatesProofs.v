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


(* THE PROOF OF THE THEOREM OF SimplifyPhysFullyStatesSpec.v
   ([phys_equal_bound_fully]): physical equality with its result
   bound, in the form that a [Let] takes, at the states of record; of
   the statement with the landed [result_binds_fully]
   ([phys_equal_binds_fully_states]), A COROLLARY; and of the
   statement over a machine ([phys_fully_machine]).

   BY THE WALK OF THE FUNCTION, call by call, as the theorem of the
   result bound is proved (SimplifyPhysBoundStatesProofs.v): the
   twelve calls, each in the list of record (the lemmas [k_...] of
   SimplifyPhysEqualStatesProofs.v, used as they are). THE WALK IS
   TAKEN AGAIN, because more is shown at each of its two ends.

   WHAT IS NEW AT THE TWO ENDS. Each begins with [DA.add_variable],
   from a state [s] after the start that holds the accumulator, the
   variable and the type, where the type reads as the type of the
   naked immediates of a list. THREE FACTS OF THAT ONE CALL
   ([variable_starts_st]):
    - the call keeps the states (it is in the list of record), so the
      state after holds the accumulator answered;
    - WHAT THE CALLER KEEPS: the premise anchored at the start
      ([kept_by_binding_after]) gives [kept] from the accumulator
      given at the start to the accumulator answered, at every state
      after the one where the call ended;
    - THE ENVIRONMENT: the walk of the binding ([keeps_terms_walk],
      SimplifyBindingFullyStatesProofs.v) gives one environment that
      the accumulator answered reads as at the state after, that
      keeps the environment given, under which the terms are kept
      and the variable is in scope, and that follows the [Let]. It
      takes the nest of the binding at [s]: the premise
      [binding_keeps_given] gives it, because the type reads at [s]
      as the type of the naked immediates of a list. THE NEST IS USED
      AS A PREMISE; it is not shown. The reading at the later states
      is carried ([text_env_carried]).
   The premises on the model's type are shown as in the proof of the
   result bound: it fits; it has no variable and no name under a
   tag; the physical equality runs to a value of it (the landed
   lemmas [constant_typed] and [bool_runs] of
   SimplifyPhysEqualBindsProofs.v).
   The result is then made with that accumulator ([SPR.create], after
   [Simple.untagged_const_bool] and [Named.create_simple] where the
   prover has an answer). THREE FACTS OF THAT CALL ([created_st]): the
   result is made of the term and the accumulator given; its flag is
   the flag given; and THE CLAIM ON THE FREE NAMES
   ([result_names_ok]), read at the state after. The term kept reads
   there by the reading that the claim is of ([binary_result_reads]):
   where the term given stays, it is the physical equality of two
   simples that read as the two arguments; where the prover has an
   answer, it is a simple that reads as the constant of the boolean.
   [kept] is taken at the state after the result is made: that state
   comes after the one where the binding ended.

   OF THE FIVE LAWS THAT THE READINGS FOLLOW THE STATES the proof uses
   three: of a simple, of a type, of an environment. NO LAW THAT A
   TEXT FOLLOWS THE STATES IS USED.

   NOTHING HERE IS PROVED OF THE COMPILER: the groups and the laws are
   premises.

   This file follows no file of the compiler. *)

(* THE FIRST PART OF THIS FILE, FROM HERE TO THE LINE OF EQUALS SIGNS
   AFTER THE PROOF OF [phys_fully_machine_iff], WAS WRITTEN AS A FILE OF
   ITS OWN: it has its head comment, the files that it requires, and its
   text. Where its head comment says "this file", it speaks of this
   part. *)

(* THE PROOFS OF THE STATEMENTS OF SimplifyPhysFullyStatesSpec.v THAT DO
   NOT NEED THE WALK:
   - the whole premise of the theorem of the result bound, at the
     machine of the text, is its premises in the form of the states
     ([port_phys_bound_premise_iff], a lemma of this file): group by
     group, by the equivalence of each with its instance, as in the
     proof of [phys_bound_machine_iff]
     (the first part of SimplifyPhysBoundStatesProofs.v);
   - THE STATEMENT OVER A MACHINE AND THE THEOREM ARE ONE
     ([phys_fully_machine_iff]): premise by premise; the
     three premises that are added, by [port_fully_premises_iff]
     (SimplifyFullyPremisesStatesProofs.v).
   NOTHING HERE IS PROVED OF THE COMPILER: each theorem carries a claim
   from one way of writing it to another. NO THEOREM HERE SAYS WHAT THE
   FUNCTION RETURNS: that is for SimplifyPhysFullyStatesProofs.v.

   This file follows no file of the compiler. *)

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
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From OxCamlFlambda2Types Require FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPassSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyUnaryContractsSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStatesProofs SimplifyStateLawsSpec
  SimplifyMachineSpec SimplifyStateLawsMachineSpec
  SimplifyStateLawsMachineProofs SimplifyValueTextsStatesSpec
  SimplifyValueTextsStatesProofs SimplifyNameKindStatesSpec
  SimplifyNameKindStatesProofs SimplifyDefinitionsStatesSpec
  SimplifyDefinitionsStatesProofs SimplifyEquationClaimsPortSpec
  SimplifyEquationClaimsPortProofs SimplifyBindingStatesSpec
  SimplifyBindingStatesProofs SimplifyPhysEqualStatesSpec
  SimplifyPhysEqualMachineSpec SimplifyPhysEqualMachineProofs
  SimplifyPhysBoundMachineSpec SimplifyPhysBoundStatesSpec
  SimplifyPhysBoundStatesProofs SimplifyFullyPremisesMachineSpec
  SimplifyFullyPremisesStatesSpec SimplifyFullyPremisesStatesProofs
  SimplifyPhysFullyMachineSpec SimplifyPhysFullyStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premise of the theorem of the result bound, in two forms          *)
(* ======================================================================== *)

(* THE WHOLE PREMISE OF THE THEOREM OF THE RESULT BOUND, AT THE MACHINE
   OF THE TEXT ([port_phys_bound_premise]), is its premises in the
   form of the states: the groups, what is asked of the model's
   values, that the state is of the record and holds the five inputs,
   and the start. *)
Lemma port_phys_bound_premise_iff :
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (arg1_m : simple)
    (ty1_m : flambda_type) (arg2_m : simple) (ty2_m : flambda_type)
    (x_m : variable) (s : ocaml_state),
    port_phys_bound_premise St Rs Xs tnm nmr Vs kind_of good good' op dacc
      term arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m s
    <-> phys_bound_premise St Rs Xs tnm nmr Vs kind_of
        /\ phys_bound_model_premises good good' tenv arg1_m ty1_m arg2_m
             ty2_m x_m (phys_equal op arg1_m arg2_m)
        /\ ok St s
        /\ held St s (dacc, term, arg1_ty, arg2_ty, x)
        /\ phys_bound_start St Rs Xs Vs op dacc term arg1 arg1_ty arg2
             arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m s.
Proof.
  intros St Rs Xs Dn tnm nmr Vs kind_of good good' op dacc term arg1 arg1_ty
    arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m s.
  unfold port_phys_bound_premise, gphys_bound_premise, phys_bound_premise,
    phys_bound_start.
  split.
  - intros
      (Laws & HHa & HHe & HV & HB & HC & HNK & HD & HE & Hm & Hok & Hheld
       & Hin & Hx).
    split.
    { split; [exact (proj2 (readings_follow_iff _ Rs) Laws) | ].
      split; [exact HHa | ].
      split; [exact HHe | ].
      split; [exact (proj1 (port_value_text_claims_iff Xs) HV) | ].
      split; [exact (proj1 (port_binding_text_claims_iff Xs) HB) | ].
      split; [exact (proj1 (port_phys_bound_claims_iff _ Rs) HC) | ].
      split.
      { exact
          (proj1 (port_name_kind_claims_iff _ Rs Dn tnm nmr Vs kind_of)
             HNK). }
      split;
        [exact (proj1 (port_definition_joined_iff _ Rs Vs kind_of) HD) | ].
      exact (proj1 (port_equation_claims_iff _ Rs Dn tnm nmr) HE). }
    split; [exact Hm | ].
    split; [exact Hok | ].
    split; [exact Hheld | ].
    split; [exact Hin | ].
    exact (proj1 (var_reads_after_iff _ Vs s x x_m) Hx).
  - intros
      ((Laws & HHa & HHe & HV & HB & HC & HNK & HD & HE) & Hm & Hok & Hheld
       & Hin & Hx).
    split; [exact (proj1 (readings_follow_iff _ Rs) Laws) | ].
    split; [exact HHa | ].
    split; [exact HHe | ].
    split; [exact (proj2 (port_value_text_claims_iff Xs) HV) | ].
    split; [exact (proj2 (port_binding_text_claims_iff Xs) HB) | ].
    split; [exact (proj2 (port_phys_bound_claims_iff _ Rs) HC) | ].
    split.
    { exact
        (proj2 (port_name_kind_claims_iff _ Rs Dn tnm nmr Vs kind_of) HNK). }
    split; [exact (proj2 (port_definition_joined_iff _ Rs Vs kind_of) HD) | ].
    split; [exact (proj2 (port_equation_claims_iff _ Rs Dn tnm nmr) HE) | ].
    split; [exact Hm | ].
    split; [exact Hok | ].
    split; [exact Hheld | ].
    split; [exact Hin | ].
    exact (proj2 (var_reads_after_iff _ Vs s x x_m) Hx).
Qed.

(* ======================================================================== *)
(* 2. The statement with the whole premise over a machine                   *)
(* ======================================================================== *)

Theorem phys_fully_machine_iff : phys_fully_machine_statement_iff_statement.
Proof.
  destruct port_fully_premises_iff as (Inames & Ikept & Inest).
  split.
  - intros H starts Rs Xs Us Dn tnm nmr Vs kind_of Hprem Hnames kept good
      good' op dacc term dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m
      arg2_m ty2_m x_m Hty1 Hty2 Hwf1 Hwf2 Hpoison
      (Hfresh & Hwf & Hfitting & Hvalid & Hgood) n s Hok
      (Hstart & Hkept & Hnest) Hheld.
    apply
      (H starts Rs Xs Us Dn tnm nmr Vs kind_of kept good good' op dacc term
         dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m n
         s).
    unfold port_phys_fully_premise, gphys_fully_premise.
    split.
    { apply
        (proj2
           (port_phys_bound_premise_iff (record_states starts) Rs Xs Dn tnm
              nmr Vs kind_of good good' op dacc term arg1 arg1_ty arg2
              arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m s)).
      split; [exact Hprem | ].
      split.
      { unfold phys_bound_model_premises.
        repeat (split; [assumption | ]). assumption. }
      split; [exact Hok | ].
      split; [exact Hheld | exact Hstart]. }
    split; [exact (proj2 (Inames _ Rs Us) Hnames) | ].
    split; [exact (proj2 (Ikept _ kept dacc x s) Hkept) | ].
    exact (proj2 (Inest _ Rs Xs _ dacc x s) Hnest).
  - intros H starts Rs Xs Us Dn tnm nmr Vs kind_of kept good good' op dacc
      term dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m
      n s Hprem.
    unfold port_phys_fully_premise, gphys_fully_premise in Hprem.
    destruct Hprem as (Hb & Hnames & Hkept & Hnest).
    destruct
      (proj1
         (port_phys_bound_premise_iff (record_states starts) Rs Xs Dn tnm nmr
            Vs kind_of good good' op dacc term arg1 arg1_ty arg2 arg2_ty x
            tenv arg1_m ty1_m arg2_m ty2_m x_m s)
         Hb)
      as (Hprem & Hm & Hok & Hheld & Hstart).
    destruct Hm
      as (Hty1 & Hty2 & Hwf1 & Hwf2 & Hpoison & Hfresh & Hwf & Hfitting
          & Hvalid & Hgood).
    exact
      (H starts Rs Xs Us Dn tnm nmr Vs kind_of Hprem
         (proj1 (Inames _ Rs Us) Hnames) kept good good' op dacc term dbg
         arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m Hty1
         Hty2 Hwf1 Hwf2 Hpoison
         (conj Hfresh (conj Hwf (conj Hfitting (conj Hvalid Hgood)))) n s Hok
         (conj Hstart
            (conj (proj1 (Ikept _ kept dacc x s) Hkept)
               (proj1 (Inest _ Rs Xs _ dacc x s) Hnest)))
         Hheld).
Qed.

(* ====================================================================== *)
(* THE PART FROM HERE TO THE END IS THIS FILE AS IT WAS BEFORE THE PART
   ABOVE WAS PUT IN IT. *)

From Stdlib Require Import ZArith Bool List Lia.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Int_ids Name Name_mode Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From OxCamlFlambda2Types Require FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPassSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaModelPrimitiveRunsSpec FlambdaModelPrimitiveRunsProofs
  FlambdaModelResultTypesFitProofs FlambdaModelTagsSpec
  SimplifyBindsFullySpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStatesProofs SimplifyReachedSpec
  SimplifyReachedProofs SimplifyDeclCallsSpec SimplifyTextValuesSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs SimplifyStateLawsSpec SimplifyValueTextsStatesSpec
  SimplifyValueTextsStatesProofs SimplifyDefinitionsStatesSpec
  SimplifyBindingStatesSpec SimplifyBindingStatesProofs
  SimplifyBindingFullyStatesSpec SimplifyBindingFullyStatesProofs
  SimplifyPhysEqualStatesSpec SimplifyPhysEqualStatesProofs
  SimplifyPhysEqualMachineSpec SimplifyPhysBoundStatesSpec
 SimplifyFullyPremisesStatesSpec
  SimplifyFullyPremisesStatesProofs SimplifyPhysFullyStatesSpec.
From SimplifyPortAgainstModel Require SimplifyPhysEqualBindsProofs
  SimplifyPhysBoundStatesProofs.
Import ListNotations.

Local Open Scope Z_scope.

(* The lemmas of the proof of the result bound that are used as they
   are: the kind of the type of the naked immediates of a list, and
   that it has no variable and no name under a tag. *)
Module PB := SimplifyPhysBoundStatesProofs.

(* ======================================================================== *)
(* 1. The walk                                                              *)
(* ======================================================================== *)

Section The_bound_in_full.

  Context (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind).

  Local Abbreviation St := (record_states starts).

  Context (F : readings_follow St Rs)
    (HHa : reading_held St (fun s => da_text (Xs s)))
    (HHe : reading_held St (fun s => de_text (Xs s)))
    (HV : forall s : ocaml_state, value_text_claims (Xs s))
    (HB : forall s : ocaml_state, binding_text_claims (Xs s))
    (HC : phys_bound_claims St Rs)
    (HNK : name_kind_claims St Rs tnm nmr Vs kind_of)
    (HD : definition_joined St Rs Vs kind_of definition_holds)
    (HE : equation_claims St Rs tnm nmr)
    (HNm : result_names_ok St Rs Us).
  Context (kept : ocaml_state -> DA.t -> ocaml_state -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
    (arg2_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (arg1_m : simple) (ty1_m : flambda_type) (arg2_m : simple)
    (ty2_m : flambda_type) (x_m : variable) (s0 : ocaml_state).
  Context (Hok0 : ok St s0)
    (Hheld0 : held St s0 (dacc, term, arg1_ty, arg2_ty, x))
    (Hint :
       phys_equal_inputs_read_text (Rs s0) (Xs s0) dacc term op arg1 arg1_ty
         arg2 arg2_ty tenv arg1_m ty1_m arg2_m ty2_m)
    (Hx : bound_variable_reads_after St Vs s0 x x_m)
    (Hkept : kept_by_binding_after St kept dacc x s0)
    (Hnest :
       binding_keeps_given St Rs Xs naked_immediates_of_a_list dacc x s0).
  Context (Hty1 : argument_typed tenv arg1_m ty1_m)
    (Hty2 : argument_typed tenv arg2_m ty2_m)
    (Hwf1 : FlambdaProversSpec.well_formed_input tenv ty1_m)
    (Hwf2 : FlambdaProversSpec.well_formed_input tenv ty2_m)
    (Hpoison : ~ two_poisons_of_one_kind ty1_m ty2_m).
  Context (Hfresh : Typing_env.mem None tenv (Name_var x_m) = false)
    (Hwf : typing_env_well_formed tenv = true)
    (Hfitting : typing_env_fits tenv) (Hvalid : good_valid good)
    (Hgood :
       good_kept_by_binding good good' tenv x_m
         (Naked_number Kind_naked_immediate) (phys_equal op arg1_m arg2_m)).

  Local Abbreviation d := (phys_equal op arg1_m arg2_m).
  Local Abbreviation the_kind := (Naked_number Kind_naked_immediate).
  Local Abbreviation bound :=
    (fun (r : SPR.t) (s' : ocaml_state) =>
       result_binds_fully_text kept good good' St Rs Xs Us x_m the_kind tenv
         d dacc s0 r s'
       /\ does_not_reify r).

  (* ---------------------------------------------------------------- *)
  (* What a state after the start has                                 *)
  (* ---------------------------------------------------------------- *)

  Lemma Lk : stays_laws St.
  Proof. exact (Lb starts). Qed.

  (* What the start holds, one by one. *)
  Lemma held_at_start :
    held St s0 dacc /\ held St s0 term /\ held St s0 arg1_ty
    /\ held St s0 arg2_ty /\ held St s0 x.
  Proof.
    pose proof Hheld0 as Hh. held_split Lk.
    repeat split; assumption.
  Qed.

  (* The inputs read by the landed reading. *)
  Lemma inputs_read :
    phys_equal_inputs_read (Rs s0) dacc term op arg1 arg1_ty arg2 arg2_ty
      tenv arg1_m ty1_m arg2_m ty2_m.
  Proof.
    exact
      (phys_inputs_read_of_text (Rs s0) (Xs s0) dacc term op arg1
         arg1_ty arg2 arg2_ty tenv arg1_m ty1_m arg2_m ty2_m (HV s0) Hint).
  Qed.

  (* The typing environment of the text of the accumulator, read at
     a state after the start, reads as the environment of the
     [Let]. *)
  Lemma env_at (s : ocaml_state) :
    stays St s0 s ->
    env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv.
  Proof.
    intro Hst. destruct held_at_start as (Hd0 & _).
    pose proof Hint as (Henv & _).
    exact
      (text_env_carried starts Rs Xs (readings_follow_type_env St Rs F) HHa
         HHe HV dacc tenv s0 s Hok0 Hd0 Hst Henv).
  Qed.

  (* The bound variable reads from the states after it. *)
  Lemma variable_reads_at (s : ocaml_state) :
    stays St s0 s -> bound_variable_reads_after St Vs s x x_m.
  Proof.
    intro Hst. destruct Hx as [Hv Hm].
    pose (c_x := dcode_of Bound_var.t).
    split.
    - exact (later_ok_later St s0 s c_x _ x _ _ Lk Hst Hv).
    - exact (later_ok_later St s0 s c_x _ x _ _ Lk Hst Hm).
  Qed.

  (* THE TWO SIMPLES OF A TERM HELD ARE HELD: the term of a binary
     primitive taken apart, by two entries of the list of record. *)
  Lemma held_term_simples (prim : P.binary_primitive) (a1 a2 : Simple.t)
      (dbg' : Debuginfo.t) (s : ocaml_state) :
    ok St s ->
    held St s (SimplifyPort.decl.Flambda.Prim (P.Binary prim a1 a2) dbg') ->
    held St s a1 /\ held St s a2.
  Proof.
    intros Hok Ht.
    pose (c_t := dcode_of Named.t).
    pose (c_pd := dcode_of (P.t * Debuginfo.t)).
    pose (c_p := dcode_of P.t).
    pose (c_b := dcode_of (P.binary_primitive * Simple.t * Simple.t)).
    pose proof
      (held_of_inverse list_of_record (simplify_start starts)
         (simplify_seed starts) c_t c_pd
         (fun r : SimplifyPort.decl.Flambda.named =>
            match r with
            | SimplifyPort.decl.Flambda.Prim x1 x2 => Some (x1, x2)
            | _ => None
            end)
         (SimplifyPort.decl.Flambda.Prim (P.Binary prim a1 a2) dbg')
         (P.Binary prim a1 a2, dbg') s ltac:(in_values values_Flambda) Hok
         Ht eq_refl)
      as Hp.
    change (held St s (P.Binary prim a1 a2, dbg')) in Hp.
    held_split Lk.
    pose proof
      (held_of_inverse list_of_record (simplify_start starts)
         (simplify_seed starts) c_p c_b
         (fun r : P.t =>
            match r with
            | P.Binary x1 x2 x3 => Some (x1, x2, x3)
            | _ => None
            end)
         (P.Binary prim a1 a2) (prim, a1, a2) s
         ltac:(in_values values_Flambda_primitive) Hok ltac:(assumption)
         eq_refl)
      as Hb.
    change (held St s (prim, a1, a2)) in Hb.
    held_split Lk. split; assumption.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The binding, and the result made                                 *)
  (* ---------------------------------------------------------------- *)

  (* THE VARIABLE OF THE RESULT GETS A TYPE that reads, at a state
     after the start, as the type of the naked immediates of a list
     of which the physical equality runs to a value. Of the
     accumulator answered: [kept] holds from the accumulator given at
     the start to it, at every state after the one where the call
     ended; and it reads, at every such state, as one environment
     that keeps the environment given, under which the terms are
     kept and the variable is in scope, and that follows the
     [Let]. *)
  Lemma variable_starts_st (ty : T.t) (l : list Z) (n : nat)
      (s : ocaml_state) :
    ok St s -> stays St s0 s -> held St s (dacc, x, ty) ->
    type_reads (Rs s) ty (these_naked_immediates l) ->
    runs_typed tenv d (these_naked_immediates l) ->
    wp (DA.add_variable dacc x ty)
      (fun dacc' s' =>
         (forall s1 : ocaml_state, stays St s' s1 -> kept s0 dacc s1 dacc')
         /\ exists tenv' : Typing_env.t,
              typing_env_kept tenv tenv'
              /\ terms_kept tenv tenv'
              /\ in_scope_in_terms tenv' x_m
              /\ (forall s1 : ocaml_state,
                    stays St s' s1 ->
                    env_reads (Rs s1) (accumulator_typing_env (Xs s1) dacc')
                      tenv')
              /\ let_starts_all good good' tenv x_m the_kind d tenv')
      any_exn n s.
  Proof.
    intros Hok Hst Hheld Hty Hruns.
    pose proof (k_add_variable starts dacc x ty n s Hok Hheld) as Hc.
    pose proof (Hkept ty n s Hok Hst Hheld) as Hk.
    assert
      (Hw :
         wp (DA.add_variable dacc x ty)
           (fun dacc' s' =>
              exists tenv' : Typing_env.t,
                env_reads (Rs s') (accumulator_typing_env (Xs s') dacc')
                  tenv'
                /\ typing_env_kept tenv tenv'
                /\ terms_kept tenv tenv'
                /\ in_scope_in_terms tenv' x_m
                /\ let_starts_all good good' tenv x_m the_kind d tenv')
           any_exn n s).
    { rewrite <- (PB.naked_list_kind l).
      apply
        (keeps_terms_walk starts Rs Xs Dn tnm nmr Vs kind_of
           (readings_follow_type_env St Rs F) HHa HHe HV HB HNK HD HE good
           good' dacc x ty tenv x_m (these_naked_immediates l) d Hwf Hfresh
           Hfitting).
      - exact (proj1 (proj2 (result_types_fit tenv l))).
      - intros y Hy. rewrite PB.naked_list_no_variable in Hy. destruct Hy.
      - exact Hruns.
      - exact Hvalid.
      - intros statics hp hp' rd rd' vars valuation v _ _ _ nm w Hn.
        rewrite PB.naked_list_no_tag in Hn. destruct Hn.
      - rewrite (PB.naked_list_kind l). exact Hgood.
      - exact Hok.
      - split; [exact (env_at s Hst) | ].
        split; [exact Hty | ].
        split; [exact (variable_reads_at s Hst) | ].
        exact
          (Hnest s ty (these_naked_immediates l) Hok Hst Hheld Hty
             (ex_intro _ l eq_refl)).
      - exact Hheld. }
    unfold wp, Kit_laws.ends.
    destruct (Port_monad.run (DA.add_variable dacc x ty) n s)
      as [dacc' s' | e s' | ] eqn:E; [ | exact I | exact I].
    cbv beta iota.
    destruct (wp_returned _ _ _ n s dacc' s' Hc E)
      as (Hok' & Hheld' & _ & Hst').
    destruct (wp_returned _ _ _ n s dacc' s' Hw E)
      as (tenv' & Hreads & Hkp & Hterms & Hscope & Hstarts).
    pose proof (wp_returned _ _ _ n s dacc' s' Hk E) as Hk'.
    cbv beta in Hk'.
    split; [exact Hk' | ].
    exists tenv'.
    split; [exact Hkp | ].
    split; [exact Hterms | ].
    split; [exact Hscope | ].
    split; [ | exact Hstarts].
    intros s1 Hst1.
    exact
      (text_env_carried starts Rs Xs (readings_follow_type_env St Rs F) HHa
         HHe HV dacc' tenv' s' s1 Hok' Hheld' Hst1 Hreads).
  Qed.

  (* The result made of a term, its flag, and its names at the state
     after. *)
  Lemma created_st (named : Named.t) (dacc' : DA.t) :
    if_returns_ok St (named, false, dacc') (SPR.create named false dacc')
      (fun _ r s' =>
         port_result_is r named dacc'
         /\ result_flag_is r false
         /\ result_names_fit (Rs s') (Us s') r).
  Proof.
    intros n s Hok Hh. apply wp_and; [ | apply wp_and].
    - exact (bound_result_of_term_ok St Rs HC named false dacc' n s Hok Hh).
    - exact (bound_flag_of_result_ok St Rs HC named false dacc' n s Hok Hh).
    - exact (HNm named false dacc' n s Hok Hh).
  Qed.

  (* A result made of the term of a simple that reads, at the state of
     the end, as a simple that the physical equality runs as, with an
     accumulator that [kept] holds to there and that reads there and
     later as an environment with the four parts. *)
  Lemma created_simple_fully (r : SPR.t) (dacc' : DA.t) (v : Simple.t)
      (s_m : simple) (tenv' : Typing_env.t) (s' : ocaml_state) :
    port_result_is r (SimplifyPort.decl.Flambda.Simple v) dacc'
    /\ result_flag_is r false /\ result_names_fit (Rs s') (Us s') r ->
    simple_reads (Rs s') v s_m ->
    runs_as tenv d (FlambdaModel.Simple s_m) ->
    kept s0 dacc s' dacc' ->
    typing_env_kept tenv tenv' ->
    terms_kept tenv tenv' ->
    in_scope_in_terms tenv' x_m ->
    (forall s1 : ocaml_state,
       stays St s' s1 ->
       env_reads (Rs s1) (accumulator_typing_env (Xs s1) dacc') tenv') ->
    let_starts_all good good' tenv x_m the_kind d tenv' ->
    bound r s'.
  Proof.
    intros (Hr & Hflag & Hnames) Hreads Hruns Hk Hkp Hterms Hscope Hlater
      Hstarts.
    unfold port_result_is in Hr.
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [Hdacc Hnamed].
    unfold result_names_fit in Hnames. cbv beta iota in Hnames.
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | contradiction].
    cbn [is_the_term] in Hnamed. cbv beta iota in Hnames.
    rewrite Hnamed in Hnames.
    assert
      (Hterm_reads :
         exists s_m0 : simple,
           simple_reads (Rs s') v s_m0
           /\ FlambdaModel.Simple s_m = FlambdaModel.Simple s_m0).
    { exists s_m. split; [exact Hreads | reflexivity]. }
    split.
    - unfold result_binds_fully_text. rewrite Hsn. cbv beta iota.
      rewrite Hnamed, Hdacc.
      split; [ | split; [exact Hk | ]].
      + exists (FlambdaModel.Simple s_m).
        split; [exact Hterm_reads | ].
        split; [exact Hruns | exact (Hnames _ Hterm_reads)].
      + exists tenv'.
        split; [exact (Hlater s' (stays_refl St Lk s')) | ].
        split; [exact Hkp | ].
        split; [exact Hterms | ].
        split; [exact Hscope | ].
        split; [exact Hlater | exact Hstarts].
    - unfold does_not_reify. rewrite Hsn. exact Hflag.
  Qed.

  (* A result made of the term given, whose two simples read, at the
     state of the end, as the two arguments. *)
  Lemma created_term_fully (r : SPR.t) (dacc' : DA.t) (a1 a2 : Simple.t)
      (dbg0 : Debuginfo.t) (tenv' : Typing_env.t) (s' : ocaml_state) :
    port_result_is r
      (SimplifyPort.decl.Flambda.Prim (P.Binary (P.Phys_equal op) a1 a2)
         dbg0)
      dacc'
    /\ result_flag_is r false /\ result_names_fit (Rs s') (Us s') r ->
    simple_reads (Rs s') a1 arg1_m ->
    simple_reads (Rs s') a2 arg2_m ->
    kept s0 dacc s' dacc' ->
    typing_env_kept tenv tenv' ->
    terms_kept tenv tenv' ->
    in_scope_in_terms tenv' x_m ->
    (forall s1 : ocaml_state,
       stays St s' s1 ->
       env_reads (Rs s1) (accumulator_typing_env (Xs s1) dacc') tenv') ->
    let_starts_all good good' tenv x_m the_kind d tenv' ->
    bound r s'.
  Proof.
    intros (Hr & Hflag & Hnames) Ha1 Ha2 Hk Hkp Hterms Hscope Hlater Hstarts.
    unfold port_result_is in Hr.
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [Hdacc Hnamed].
    unfold result_names_fit in Hnames. cbv beta iota in Hnames.
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | contradiction].
    cbn [is_the_term] in Hnamed. cbv beta iota in Hnames.
    rewrite Hnamed in Hnames.
    split.
    - unfold result_binds_fully_text. rewrite Hsn. cbv beta iota.
      rewrite Hnamed, Hdacc.
      split; [ | split; [exact Hk | ]].
      + exists d.
        split; [ | split].
        * cbn [result_term_reads]. right. left.
          exists (P.Phys_equal op), a1, a2,
            (FlambdaPrimitiveModel.Phys_equal (equality_of_compiler op)),
            arg1_m, arg2_m.
          split; [reflexivity | ].
          split; [reflexivity | ].
          split; [exact Ha1 | split; [exact Ha2 | reflexivity]].
        * intros statics hp hp' rd rd' vars v _ Hrun. exact Hrun.
        * apply Hnames. cbn [binary_result_reads]. right.
          exists (P.Phys_equal op), a1, a2,
            (FlambdaPrimitiveModel.Phys_equal (equality_of_compiler op)),
            arg1_m, arg2_m.
          split; [reflexivity | ].
          split; [reflexivity | ].
          split; [exact Ha1 | split; [exact Ha2 | reflexivity]].
      + exists tenv'.
        split; [exact (Hlater s' (stays_refl St Lk s')) | ].
        split; [exact Hkp | ].
        split; [exact Hterms | ].
        split; [exact Hscope | ].
        split; [exact Hlater | exact Hstarts].
    - unfold does_not_reify. rewrite Hsn. exact Hflag.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The whole function                                               *)
  (* ---------------------------------------------------------------- *)

  Lemma simplify_fully_st (n : nat) :
    wp
      (SimplifyPort.Simplify_binary_primitive.simplify_phys_equal op dacc
         term dbg arg1 arg1_ty arg2 arg2_ty x)
      bound any_exn n s0.
  Proof.
    pose proof Lk as L.
    destruct held_at_start as (Hd0 & Ht0 & Hb1 & Hb2 & Hx0).
    pose proof inputs_read as Hin.
    pose proof Hin
      as (Hacc & _ & Ht1 & _ & Ht2 & a1 & a2 & dbg0 & Hterm & Ha1 & Ha2).
    pose proof Hok0 as Hok0'.
    unfold SimplifyPort.Simplify_binary_primitive.simplify_phys_equal.
    walk L (k_typing_env starts dacc)
      with (bound_typing_env_ok St Rs HC dacc tenv) as te s1 Hte.
    specialize (Hte Hacc).
    walk L (k_denv starts dacc) as denv s2.
    walk L (k_machine_width starts denv) as mw s3.
    walk L (k_prover starts te arg1_ty arg2_ty)
      with (bound_prover_ok St Rs HC te arg1_ty arg2_ty tenv ty1_m ty2_m)
      as answer s4 Hans.
    specialize
      (Hans ltac:(carry F L Hte) ltac:(carry F L Ht1) ltac:(carry F L Ht2)
         Hwf1 Hwf2 Hpoison).
    destruct answer as [b | ].
    - (* Proved: the term becomes the constant of the answer. *)
      cbv zeta.
      set (result := match op with P.Eq_ => b | P.Neq_ => negb b end).
      pose proof
        (SimplifyPhysEqualBindsProofs.proved_runs (Rs s0) good good' op dacc
           term arg1 arg1_ty arg2 arg2_ty tenv arg1_m ty1_m arg2_m ty2_m x_m
           Hin Hty1 Hty2 Hwf1 Hwf2 Hgood b (Hans b eq_refl))
        as Hruns.
      fold result in Hruns.
      walk L (k_bool starts mw result)
        with (bound_type_this_bool_ok St Rs HC mw result) as i s5 Hi.
      walk L (k_this_naked_immediate starts i) with Hi as ty s6 Hty.
      walk_assoc.
      eapply (wp_step _ _ _ _ _ _ _ _ (k_add_variable starts dacc x ty));
        [ walk_side L | walk_side L
        | exact
            (variable_starts_st ty [if result then 1 else 0] n s6
               ltac:(assumption) ltac:(stays_chain L) ltac:(held_solve L) Hty
               (SimplifyPhysEqualBindsProofs.constant_typed op tenv arg1_m
                  arg2_m _ Hruns))
        | ].
      intros dacc' s7 (Hk & tenv' & Hkp & Hterms & Hscope & Hlater & Hstarts)
        Hok7 Hdacc7 Hg7 Hst7.
      walk L (k_untagged_const_bool starts mw result)
        with (bound_bool_constant_ok St Rs HC mw result) as v s8 Hv.
      walk L (k_create_simple starts v)
        with (bound_term_of_simple_ok St Rs HC v) as named s9 Hnamed.
      subst named.
      walk_end L (k_create_result starts _ _ _)
        with (created_st _ dacc') as r s10 Hr.
      apply
        (created_simple_fully r dacc' v
           (FlambdaSimplifyPassSpec.naked_bool_const result) tenv' s10 Hr);
        [ carry F L Hv | exact Hruns | apply Hk; stays_chain L | exact Hkp
        | exact Hterms | exact Hscope | | exact Hstarts ].
      intros s11 Hst11. apply Hlater. stays_chain L.
    - (* Unknown: the term stays, with the type of the two booleans. *)
      walk L (k_all_bools starts mw)
        with (bound_all_bools_ok St Rs HC mw) as bools s5 Hb.
      walk L (k_these_naked_immediates starts bools) with Hb as ty s6 Hty.
      walk_assoc.
      eapply (wp_step _ _ _ _ _ _ _ _ (k_add_variable starts dacc x ty));
        [ walk_side L | walk_side L
        | exact
            (variable_starts_st ty all_bools n s6 ltac:(assumption)
               ltac:(stays_chain L) ltac:(held_solve L) Hty
               (SimplifyPhysEqualBindsProofs.bool_runs (Rs s0) good good' op
                  dacc term arg1 arg1_ty arg2 arg2_ty tenv arg1_m ty1_m
                  arg2_m ty2_m x_m Hin Hgood))
        | ].
      intros dacc' s7 (Hk & tenv' & Hkp & Hterms & Hscope & Hlater & Hstarts)
        Hok7 Hdacc7 Hg7 Hst7.
      walk_end L (k_create_result starts term false dacc')
        with (created_st term dacc') as r s8 Hr.
      rewrite Hterm in Hr.
      assert (Hparts : held St s0 a1 /\ held St s0 a2).
      { apply (held_term_simples (P.Phys_equal op) a1 a2 dbg0 s0 Hok0).
        rewrite <- Hterm. exact Ht0. }
      destruct Hparts as [Hha1 Hha2].
      apply (created_term_fully r dacc' a1 a2 dbg0 tenv' s8 Hr);
        [ carry F L Ha1 | carry F L Ha2 | apply Hk; stays_chain L | exact Hkp
        | exact Hterms | exact Hscope | | exact Hstarts ].
      intros s9 Hst9. apply Hlater. stays_chain L.
  Qed.
End The_bound_in_full.

(* ======================================================================== *)
(* 2. The theorem, the corollary, and the statement over a machine          *)
(* ======================================================================== *)

Theorem phys_equal_bound_fully : phys_equal_bound_fully_statement.
Proof.
  intros starts Rs Xs Us Dn tnm nmr Vs kind_of
    (F & HHa & HHe & HV & HB & HC & HNK & HD & HE)
    HNm kept good good' op dacc term dbg arg1 arg1_ty arg2 arg2_ty x tenv
    arg1_m ty1_m arg2_m ty2_m x_m Hty1 Hty2 Hwf1 Hwf2 Hpoison
    (Hfresh & Hwf & Hfitting & Hvalid & Hgood) n s0 Hok0
    ([Hint Hx] & Hkept & Hnest) Hheld0.
  exact
    (simplify_fully_st starts Rs Xs Us Dn tnm nmr Vs kind_of F HHa HHe HV HB
       HC HNK HD HE HNm kept good good' op dacc term dbg arg1 arg1_ty arg2
       arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m s0 Hok0 Hheld0 Hint Hx
       Hkept Hnest Hty1 Hty2 Hwf1 Hwf2 Hpoison Hfresh Hwf Hfitting Hvalid
       Hgood n).
Qed.

(* THE STATEMENT WITH THE LANDED [result_binds_fully]: a corollary.
   What the result gives, read through the text, gives the landed
   form, under the two claims of text of a value at the state
   after. *)
Theorem phys_equal_binds_fully_states : phys_equal_binds_fully_states_statement.
Proof.
  intros starts Rs Xs Us Dn tnm nmr Vs kind_of Hprem HNm kept good good' op
    dacc term dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m
    x_m Hty1 Hty2 Hwf1 Hwf2 Hpoison Hb n s0 Hok0 Hstart Hheld0.
  eapply wp_weaken;
    [ exact
        (phys_equal_bound_fully starts Rs Xs Us Dn tnm nmr Vs kind_of Hprem
           HNm kept good good' op dacc term dbg arg1 arg1_ty arg2 arg2_ty x
           tenv arg1_m ty1_m arg2_m ty2_m x_m Hty1 Hty2 Hwf1 Hwf2 Hpoison Hb
           n s0 Hok0 Hstart Hheld0)
    | | intros e s' He; exact He ].
  intros r s' [Hr Hflag]. split; [ | exact Hflag].
  destruct Hprem as (_ & _ & _ & HV & _).
  exact
    (fully_gives_landed kept good good' _ Rs Xs Us x_m _
       tenv _ dacc s0 r s' (HV s') Hr).
Qed.

(* THE STATEMENT OVER A MACHINE: by the equivalence. *)
Theorem phys_fully_machine : phys_fully_machine_statement.
Proof.
  exact (proj2 phys_fully_machine_iff phys_equal_bound_fully).
Qed.
