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

(* CR mshinwell: one lemma of this file writes two calls of the
   compiler's text in their order: [keeps_const_of] is of
   [bind (NI.Num.to_const i) Simple.const], the two calls by which
   [these] of [Int_ops_for_binary_arith] makes the simple of the one
   number of a set (middle_end/flambda2/simplify/
   simplify_binary_primitive.ml, line 317). It is a lemma of these
   proofs, not a transcription of that text as a function (PROVENANCE.md
   has the row). This file has the MIT header of an original file: are
   more credits owed? *)

(* THE CALLS THAT THE ARITHMETIC OF THE MODULE [naked_immediate] MAKES KEEP THE
   STATES OF RECORD: each is a call of the list of record, at its place
   in its module (SimplifyListEntriesLemmas.v). Nothing here needs
   review: no statement of a unit is here. *)

From Stdlib Require Import ZArith Bool List Lia.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Or_invalid Reg_width_const Simple Simplified_named
  Simplify_primitive_result Target_system Scalar.
From SimplifyPort.contracts Require List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaPrimitiveSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaMeetSpec FlambdaProvers FlambdaProversSpec FlambdaTypingEnvSpec
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaSimplifyArithSpec FlambdaSimplifyArithProofs.
From SimplifyPortAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  FlambdaModelPrimitiveRunsProofs FlambdaModelIntArithOtherPrimitiveSpec
  FlambdaModelIntArithOtherPrimitiveProofs FlambdaModelArgumentFitsSpec
  FlambdaModelArgumentFitsProofs FlambdaModelArgumentInTermsSpec
  FlambdaModelArgumentInTermsProofs FlambdaModelIntArithKindsSpec
  FlambdaModelIntArithKindsProofs SimplifyMachineSpec SimplifyMachineProofs
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyTextCallsSpec SimplifyListTactics
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs SimplifyHeldLawsRecordSpec
  SimplifyHeldLawsRecordProofs SimplifyApplyContProofs
  SimplifyExprContractsSpec
  SimplifyValueTextsStatesSpec SimplifyValueTextsStatesProofs
  FlambdaPortIntArithTableSpec FlambdaPortIntArithTableProofs
  FlambdaPortIntArithTableKindsSpec FlambdaPortIntArithTableKindsProofs
  FlambdaPortIntArithInvalidSpec FlambdaPortIntArithInvalidProofs
  FlambdaPortIntArithInvalidTermProofs
  SimplifyBinaryIntArithKindsCorrectSpec SimplifyListEntriesLemmas
    SimplifyWalkStepsLemmas.
Import ListNotations.

Local Open Scope Z_scope.

Module DAt := SimplifyPort.env.Downwards_acc.
Module DEt := SimplifyPort.env.Downwards_env.
Module BA := SBP.Binary_int_arith_naked_immediate.
Module PR := BA.Possible_result.
Module IO := SBP.Int_ops_for_binary_arith_naked_immediate.
Module NI := NAI.For_naked_immediates.

(* ======================================================================== *)
(* 1. The calls of the walk keep the states                                 *)
(* ======================================================================== *)

Section Keeps.

  Context (starts : run_start -> Prop).

  #[local] Abbreviation St := (record_states starts).

  Lemma keeps_denv (dacc : DA.t) : call_keeps St dacc (DA.denv dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => DA.denv p)) dacc
      using
        (in_list_at calls_Downwards_acc
           entries_calls_Downwards_acc_some 2%nat).
  Qed.

  Lemma keeps_typing_env (denv : DE.t) :
    call_keeps St denv (DE.typing_env denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DE.typing_env p)) denv
      using
        (in_list_at calls_Downwards_env
           entries_calls_Downwards_env_some 16%nat).
  Qed.

  Lemma keeps_machine_width (denv : DE.t) :
    call_keeps St denv (DE.machine_width denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DE.machine_width p)) denv
      using
        (in_list_at calls_Downwards_env
           entries_calls_Downwards_env_some 2%nat).
  Qed.

  Lemma keeps_add_variable (dacc : DA.t) (x : Bound_var.t) (ty : T.t) :
    call_keeps St (dacc, x, ty) (DA.add_variable dacc x ty).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => DA.add_variable (F (F p)) (S (F p)) (S p)))
      (dacc, x, ty) using
        (in_list_at calls_Downwards_acc
           entries_calls_Downwards_acc_some 19%nat).
  Qed.

  Lemma keeps_const (c : SimplifyPort.decl.Reg_width_const.t) :
    call_keeps St c (Simple.const c).
  Proof.
    keeps_by (mk_call _ _ (fun p => Simple.const p)) c
      using
        (in_list_at calls_Simple
           entries_calls_Simple_some 26%nat).
  Qed.

  Lemma keeps_const_int_of_kind (mw : TS.Machine_width.t) (kd : K.t) :
    call_keeps St (mw, kd, 0) (Simple.const_int_of_kind mw kd 0).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => Simple.const_int_of_kind (F (F p)) (S (F p)) (S p)))
      (mw, kd, 0) using
        (in_list_at calls_Simple
           entries_calls_Simple_some 41%nat).
  Qed.

  Lemma keeps_to_kind (sk : K.Standard_int.t) :
    call_keeps St sk (K.Standard_int.to_kind sk).
  Proof.
    keeps_by (mk_call _ _ (fun p => K.Standard_int.to_kind p)) sk
      using
        (in_list_at calls_Flambda_kind
           entries_calls_Flambda_kind_some 11%nat).
  Qed.

  Lemma keeps_alias_type_of (kd : K.t) (v : Simple.t) :
    call_keeps St (kd, v) (T.alias_type_of kd v).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.alias_type_of (F p) (S p))) (kd, v)
      using
        (in_list_at calls_Flambda2_types
           entries_calls_Flambda2_types_some 131%nat).
  Qed.

  (* The type of every number of the kind is held at every state with
     [ok]. *)
  Lemma any_held (s : ocaml_state) : ok St s -> held St s T.any_naked_immediate.
  Proof.
    intros Hok.
    exact (held_of_constant list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of T.t) T.any_naked_immediate s
             ltac:(in_values_at values_Flambda2_types
                     entries_values_Flambda2_types_some 16%nat) Hok).
  Qed.

  (* THE CALLS OF THE MODULE OF THE NUMBERS. *)
  Lemma keeps_prover (te : T.Typing_env.t) (ty : T.t) :
    call_keeps St (te, ty) (NI.unboxed_prover te ty).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => NAI.For_naked_immediates.unboxed_prover (F p) (S
        p)))
      (te, ty) using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 448%nat).
  Qed.

  Lemma keeps_is_empty (s : NI.Num.Set_.t) :
    call_keeps St s (NI.Num.Set_.is_empty s).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.Set_.is_empty
      p)) s
      using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 234%nat).
  Qed.

  Lemma keeps_cardinal (s : NI.Num.Set_.t) :
    call_keeps St s (NI.Num.Set_.cardinal s).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.Set_.cardinal
      p)) s
      using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 250%nat).
  Qed.

  Lemma keeps_cross_product (s1 s2 : NI.Num.Set_.t) :
    call_keeps St (s1, s2) (NI.Num.cross_product s1 s2).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.cross_product (F p)
        (S p)))
      (s1, s2) using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 418%nat).
  Qed.

  Lemma keeps_of_list (l : list NI.Num.t) :
    call_keeps St l (NI.Num.Set_.of_list l).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.Set_.of_list
      p)) l
      using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 260%nat).
  Qed.

  Lemma keeps_get_singleton (s : NI.Num.Set_.t) :
    call_keeps St s (NI.Num.Set_.get_singleton s).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.Set_.get_singleton
        p)) s
      using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 264%nat).
  Qed.

  Lemma keeps_these (s : NI.Num.Set_.t) :
    call_keeps St s (NI.these_unboxed s).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.these_unboxed p)) s
      using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 450%nat).
  Qed.

  Lemma keeps_term (i : NI.Num.t) : call_keeps St i (NI.term_unboxed i).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.term_unboxed p)) i
      using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 451%nat).
  Qed.

  Lemma keeps_to_const (i : NI.Num.t) : call_keeps St i (NI.Num.to_const i).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.to_const p)) i
      using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 427%nat).
  Qed.

  Lemma keeps_add (a b : NI.Num.t) : call_keeps St (a, b) (NI.Num.add a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.add (F p) (S
      p)))
      (a, b) using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 422%nat).
  Qed.

  Lemma keeps_sub (a b : NI.Num.t) : call_keeps St (a, b) (NI.Num.sub a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.sub (F p) (S
      p)))
      (a, b) using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 423%nat).
  Qed.

  Lemma keeps_mul (a b : NI.Num.t) : call_keeps St (a, b) (NI.Num.mul a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.mul (F p) (S
      p)))
      (a, b) using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 424%nat).
  Qed.

  Lemma keeps_and (a b : NI.Num.t) : call_keeps St (a, b) (NI.Num.and_ a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.and_ (F p) (S
      p)))
      (a, b) using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 436%nat).
  Qed.

  Lemma keeps_or (a b : NI.Num.t) : call_keeps St (a, b) (NI.Num.or_ a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.or_ (F p) (S
      p)))
      (a, b) using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 437%nat).
  Qed.

  Lemma keeps_xor (a b : NI.Num.t) : call_keeps St (a, b) (NI.Num.xor a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.xor (F p) (S
      p)))
      (a, b) using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 438%nat).
  Qed.

  Lemma keeps_div (a b : NI.Num.t) : call_keeps St (a, b) (NI.Num.div a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.div (F p) (S
      p)))
      (a, b) using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 425%nat).
  Qed.

  Lemma keeps_mod (a b : NI.Num.t) : call_keeps St (a, b) (NI.Num.mod_ a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.mod_ (F p) (S
      p)))
      (a, b) using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 426%nat).
  Qed.

  Lemma keeps_udiv (a b : NI.Num.t) :
    call_keeps St (a, b) (NI.Num.unsigned_div a b).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.unsigned_div (F p)
        (S p)))
      (a, b) using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 440%nat).
  Qed.

  Lemma keeps_umod (a b : NI.Num.t) :
    call_keeps St (a, b) (NI.Num.unsigned_mod a b).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.unsigned_mod (F p)
        (S p)))
      (a, b) using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 441%nat).
  Qed.

  Lemma keeps_zero (mw : TS.Machine_width.t) :
    call_keeps St mw (NI.Num.zero mw).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.zero p)) mw
      using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 419%nat).
  Qed.

  Lemma keeps_one (mw : TS.Machine_width.t) :
    call_keeps St mw (NI.Num.one mw).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.one p)) mw
      using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 420%nat).
  Qed.

  Lemma keeps_minus_one (mw : TS.Machine_width.t) :
    call_keeps St mw (NI.Num.minus_one mw).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.minus_one p))
      mw
      using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 421%nat).
  Qed.

  Lemma keeps_equal (a b : NI.Num.t) :
    call_keeps St (a, b) (NI.Num.equal a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.equal (F p)
      (S p)))
      (a, b) using
        (in_list_at calls_Number_adjuncts
           entries_calls_Number_adjuncts_some 230%nat).
  Qed.

  (* The constant of a number, then its simple. *)
  Lemma keeps_const_of (i : NI.Num.t) :
    call_keeps St i (bind (NI.Num.to_const i) Simple.const).
  Proof.
    pose proof
      (reached_stays_laws list_of_record (simplify_start starts)
         (simplify_seed starts)) as L.
    intros n s Hok Hi. apply wp_bind.
    eapply wp_weaken; [ exact (keeps_to_const i n s Hok Hi) | | ].
    - intros c s' (Hok' & Hc & Hg & Hst).
      eapply wp_weaken; [ exact (keeps_const c n s' Hok' Hc) | | ].
      + intros v s'' (Hok'' & Hv & Hg' & Hst').
        exact (conj Hok'' (conj Hv (conj (grows_trans St s s' s'' Hg Hg')
                                       (stays_trans St L s s' s'' Hst Hst')))).
      + intros e s'' (Hok'' & He & Hg' & Hst').
        exact (conj Hok'' (conj He (conj (grows_trans St s s' s'' Hg Hg')
                                       (stays_trans St L s s' s'' Hst Hst')))).
    - intros e s' H. exact H.
  Qed.

  (* The kind of the integers of 64 bits is held at every state with
     [ok]. *)
  Lemma naked_immediate_kind_held (s : ocaml_state) :
    ok St s -> held St s K.Standard_int.Naked_immediate.
  Proof.
    intros Hok.
    exact (held_of_constant list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of K.Standard_int.t)
             K.Standard_int.Naked_immediate s
             ltac:(in_values_at values_Flambda_kind
                     entries_values_Flambda_kind_some 39%nat) Hok).
  Qed.

End Keeps.

