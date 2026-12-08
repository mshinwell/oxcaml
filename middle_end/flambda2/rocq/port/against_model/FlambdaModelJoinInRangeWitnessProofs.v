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

(* The proofs of the three statements of
   FlambdaModelJoinInRangeWitnessSpec.v. Nothing here needs review
   but that each theorem has the statement of its name. Nothing is
   assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinProofs FlambdaJoinInTermsSpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelExitsProofs FlambdaModelJoinOnRunsSpec
  FlambdaModelJoinOnRunsProofs FlambdaModelJoinExitsSpec
  FlambdaModelJoinExitsProofs FlambdaModelJoinTargetRangeSpec
  FlambdaModelJoinInRangeSpec FlambdaModelJoinInRangeProofs
  FlambdaModelJoinInRangeWitnessSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The environment that knows nothing                                    *)
(* ======================================================================== *)

(* It knows no variable. *)
Lemma create_knows_none (x : variable) : ~ knows Typing_env.create x.
Proof. unfold knows. cbn. discriminate. Qed.

(* The empty static environment is valid and in range. *)
Lemma no_statics_valid : statics_valid empty_static_env.
Proof. apply Forall_nil. Qed.

Lemma no_statics_in_range : statics_in_range empty_static_env.
Proof. split; intros a b H; destruct H. Qed.

(* No parameter is bound to no value, and to no other list. *)
Lemma bind_no_params (vs : list value) (vars vars' : env) :
  bind_params [] vs vars = Some vars' -> vs = [] /\ vars' = vars.
Proof.
  destruct vs as [ | v vs]; cbn; intro H; [ | discriminate H].
  injection H as <-. split; reflexivity.
Qed.

(* ======================================================================== *)
(* 2. The statements                                                        *)
(* ======================================================================== *)

Theorem joined_in_range_witnessed : joined_in_range_witnessed_statement.
Proof.
  unfold joined_in_range_witnessed_statement.
  split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split]]]]]].
  - (* The property gives a valid static environment and the range. *)
    intros use statics valuation (Hvalid & Hrange & _).
    split; [exact Hvalid | exact Hrange].
  - (* The exits of the term are shown of its application. *)
    intro vars.
    exact
      (apply_cont_exits_shown
         (within in_range_witness_good Typing_env.create vars)
         Typing_env.create (Apply_cont_expr in_range_witness_k [] None)
         in_range_witness_metadata).
  - (* The source is shown. *)
    intros statics vars valuation vs handler_vars valuation' Hbound Hsat
      Hagrees Hkinds Hsub Hbind Hbind'.
    destruct (bind_no_params vs vars handler_vars Hbind) as [_ ->].
    destruct (bind_no_params vs valuation valuation' Hbind') as [_ ->].
    split; [exact Hsat | split; [exact Hbound | exact Hagrees]].
  - (* The source mentions no variable. *)
    intros application x _ Hmentions. exfalso.
    destruct Hmentions as [(ty & bm & H) | [(n & ty & bm & H & _) | H]].
    + cbn in H. discriminate H.
    + cbn in H. discriminate H.
    + destruct H as [(c & H) | [(n' & H) | [(c & H) | (n' & H)]]].
      * cbv in H. discriminate H.
      * cbv in H. discriminate H.
      * destruct c; cbv in H; discriminate H.
      * cbv in H. discriminate H.
  - (* The one use is shown of the one application. *)
    intros index application Hnth.
    destruct index as [ | index]; [ | destruct index; discriminate Hnth].
    injection Hnth as <-.
    exists Typing_env.create. split; [exists tt; reflexivity | ].
    intros statics vars_use valuation vs valuation' Hstarts Heval Hkinds Hsub
      Hrange Hbind.
    destruct (bind_no_params vs valuation valuation' Hbind) as [_ ->].
    destruct Hstarts as (_ & Hsat & _ & Hgood).
    exists valuation.
    split; [intros x _; reflexivity | split; [exact Hsat | exact Hgood]].
  - (* The source, taken as the target, with the empty analysis, has
       the contract of a join. *)
    apply
      (join_guarantees_on_fewer_runs (fun _ _ _ _ => True)
         (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
         typing_env_invariant unit [] in_range_witness_inputs
         Typing_env.create Analysis.empty);
      [intros; exact I | ].
    apply
      (proj2
         (join_guarantees_on_all_runs typing_env_invariant unit []
            in_range_witness_inputs Typing_env.create Analysis.empty)).
    split; [exact create_invariant | ].
    split; [intros _ n ty bm H; cbn in H; discriminate H | ].
    split.
    { split; [intros n ty bm H; cbn in H; discriminate H | ].
      split; [intro s; reflexivity | ].
      split; [reflexivity | split; reflexivity]. }
    split; [intros x Hx; contradiction (create_knows_none x Hx) | ].
    split.
    { split; [intros index id H; cbn in H; discriminate H | ].
      split; intros x simples kind index simple H; cbn in H; discriminate H. }
    intros index use Huse statics valuation Hsat _.
    destruct Huse as [id Hnth].
    destruct index as [ | index]; [ | destruct index; discriminate Hnth].
    injection Hnth as _ <-.
    exists valuation.
    split; [exact Hsat | ].
    split; [intros x _; reflexivity | ].
    split; [intros x _; reflexivity | ].
    split; intros x simples kind simple v H; cbn in H; discriminate H.
  - (* The range of the answer. *)
    split; [intros index use _ x Hx; contradiction (create_knows_none x Hx) | ].
    split; [intros x Hx; left; exact Hx | ].
    split.
    { split; [intros index id H; cbn in H; discriminate H | ].
      split; intros x simples kind index simple H; cbn in H; discriminate H. }
    intros index use _.
    split.
    + intros x simples kind H. cbn in H. discriminate H.
    + intros x simples kind c H. cbn in H. discriminate H.
  - (* What the contract gives has the property that every valuation
       has. *)
    exact
      (target_good_always unit in_range_witness_good in_range_witness_good []
         in_range_witness_applications in_range_witness_inputs
         Typing_env.create Analysis.empty).
Qed.

Theorem joined_in_range_run : joined_in_range_run_statement.
Proof.
  destruct
    (proj2 (starts_always Typing_env.create empty_static_env [])
       (create_satisfied _ _))
    as [valuation (Hbound & Hsat & Hagrees & _)].
  exists valuation.
  exists
    (Exit_world in_range_witness_k [] empty_static_env empty_heap no_reads).
  split.
  { (* The start. *)
    split; [exact Hbound | split; [exact Hsat | split; [exact Hagrees | ]]].
    split; [exact no_statics_valid | split; [ | exact I]].
    split; [exact no_statics_in_range | ].
    intros x Hx. contradiction (create_knows_none x Hx). }
  split; [unfold static_code_closed; simpl; constructor | ].
  split.
  { (* The start is in range. *)
    split; [reflexivity | ].
    split; [intros x v H; destruct H | ].
    split; [exact no_statics_in_range | intros l c H; destruct H]. }
  split.
  { (* The term leaves at once. *)
    exact
      (proj2
         (apply_cont_alone (Apply_cont_expr in_range_witness_k [] None) []
            empty_static_env empty_heap no_reads
            (Leaves
               (Exit_world in_range_witness_k [] empty_static_env empty_heap
                  no_reads)))
         eq_refl). }
  split; [reflexivity | split; [reflexivity | split; reflexivity]].
Qed.

Theorem in_range_witness_admits : in_range_witness_admits_statement.
Proof.
  destruct joined_in_range_witnessed
    as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  exact
    (joined_in_range_exits_admit in_range_witness_good in_range_witness_good
       good_always unit [] Typing_env.create in_range_witness_k []
       in_range_witness_metadata in_range_witness_body
       in_range_witness_applications in_range_witness_inputs
       Typing_env.create Analysis.empty H1 H2 H3 H4 H5 H6 H7 H8).
Qed.
