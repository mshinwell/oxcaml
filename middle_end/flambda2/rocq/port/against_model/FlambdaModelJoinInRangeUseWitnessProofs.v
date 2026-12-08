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

(* The proofs of the four statements of
   FlambdaModelJoinInRangeUseWitnessSpec.v. Nothing here needs review
   but that each theorem has the statement of its name. Nothing is
   assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvKindedProofs FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinInTermsSpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelExitsProofs FlambdaModelJoinOnRunsSpec
  FlambdaModelJoinOnRunsProofs FlambdaModelJoinExitsSpec
  FlambdaModelJoinExitsProofs FlambdaModelJoinTargetRangeSpec
  FlambdaModelJoinInRangeSpec FlambdaModelJoinInRangeWitnessSpec
  FlambdaModelJoinInRangeWitnessProofs FlambdaModelJoinInRangeUseSpec
  FlambdaModelJoinInRangeUseProofs FlambdaModelJoinInRangeUseWitnessSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The use                                                               *)
(* ======================================================================== *)

(* The environment that knows nothing mentions no variable. *)
Lemma create_mentions_none (x : variable) :
  ~ typing_env_mentions Typing_env.create x.
Proof.
  intros [(ty & bm & H) | [(n & ty & bm & H & _) | H]].
  - cbn in H. discriminate H.
  - cbn in H. discriminate H.
  - destruct H as [(c & H) | [(n' & H) | [(c & H) | (n' & H)]]].
    + cbv in H. discriminate H.
    + cbv in H. discriminate H.
    + destruct c; cbv in H; discriminate H.
    + cbv in H. discriminate H.
Qed.

(* The use knows its variable, and no other. *)
Lemma use_knows_x : knows use_witness_use use_witness_x.
Proof. vm_compute. reflexivity. Qed.

Lemma use_knows_only_x (x : variable) :
  knows use_witness_use x -> x = use_witness_x.
Proof.
  unfold knows. intro H.
  destruct x; [vm_compute in H; discriminate H .. | reflexivity].
Qed.

(* No variable may occur in terms there. *)
Lemma use_none_in_terms (x : variable) : ~ in_scope_in_terms use_witness_use x.
Proof. unfold in_scope_in_terms. destruct x; vm_compute; discriminate. Qed.

(* The one use of the inputs. *)
Lemma use_witness_only_use (index : Index.t) (use : Typing_env.t) :
  use_at use_witness_inputs index use -> use = use_witness_use.
Proof.
  intros [id Hnth].
  destruct index as [ | index]; [ | destruct index; discriminate Hnth].
  injection Hnth as _ <-. reflexivity.
Qed.

(* The empty analysis describes any uses. *)
Lemma empty_describes_uses (target : Typing_env.t) :
  analysis_describes_uses use_witness_inputs target Analysis.empty.
Proof.
  split; [intros index id H; cbn in H; discriminate H | ].
  split; intros x simples kind index simple H; cbn in H; discriminate H.
Qed.

(* The use has the invariant of an environment, and no bottom type. *)
Lemma use_invariant : typing_env_invariant use_witness_use.
Proof.
  exact
    (add_variable_definition_invariant Typing_env.create use_witness_x Value
       Name_mode.in_types create_invariant eq_refl).
Qed.

Lemma use_no_bottom_types : no_bottom_types use_witness_use.
Proof.
  intros _ n ty bm H. cbn in H.
  destruct (name_eqb n (Name_var use_witness_x)); [ | discriminate H].
  injection H as <- _. reflexivity.
Qed.

(* ======================================================================== *)
(* 2. The four theorems                                                     *)
(* ======================================================================== *)

Theorem in_range_use_witnessed : in_range_use_witnessed_statement.
Proof.
  unfold in_range_use_witnessed_statement.
  destruct joined_in_range_witnessed as (H1 & H2 & H3 & H4 & _).
  split; [exact H1 | split; [exact H2 | split; [exact H3 | ]]].
  split; [exact H4 | split; [ | split; [ | split]]].
  - (* The one use is shown of the one application: the valuation of
       the application with the variable bound to a tagged
       immediate. *)
    intros index application Hnth.
    destruct index as [ | index]; [ | destruct index; discriminate Hnth].
    injection Hnth as <-.
    exists use_witness_use. split; [exists tt; reflexivity | ].
    intros statics vars_use valuation vs valuation' Hstarts Heval Hkinds Hsub
      Hrange Hbind.
    destruct (bind_no_params vs valuation valuation' Hbind) as [_ ->].
    destruct Hstarts as (_ & Hsat & _ & Hvalid & Hin & _).
    destruct (proj1 (known_in_range_parts _ _ _) Hin) as [Hstatics _].
    exists ((use_witness_x, Value_const (Tagged_immediate 0)) :: valuation).
    split.
    { intros x [Hx | Hx];
        [contradiction (create_knows_none x Hx) | discriminate Hx]. }
    split.
    { exact
        (add_variable_definition_satisfied_bind (fun _ => False) statics
           valuation Typing_env.create use_witness_x Value Name_mode.in_types
           (Value_const (Tagged_immediate 0)) Hsat
           (create_mentions_none use_witness_x) eq_refl). }
    split; [exact Hvalid | split; [ | exact I]].
    apply (proj2 (known_in_range_parts _ _ _)).
    split; [exact Hstatics | ].
    intros x Hx. rewrite (use_knows_only_x x Hx).
    exists (Value_const (Tagged_immediate 0)). split; reflexivity.
  - (* The use, taken as the target, with the empty analysis, has the
       contract of a join. *)
    apply
      (join_guarantees_on_fewer_runs (fun _ _ _ _ => True)
         (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
         typing_env_invariant unit [use_witness_x] use_witness_inputs
         use_witness_use Analysis.empty);
      [intros; exact I | ].
    apply
      (proj2
         (join_guarantees_on_all_runs typing_env_invariant unit
            [use_witness_x] use_witness_inputs use_witness_use
            Analysis.empty)).
    split; [exact use_invariant | split; [exact use_no_bottom_types | ]].
    split.
    { split; [intros n ty bm H; cbn in H; discriminate H | ].
      split; [intro s; reflexivity | ].
      split; [reflexivity | split; reflexivity]. }
    split.
    { intros x Hx _. split; [exact (use_none_in_terms x) | ].
      left. exists 0%nat, use_witness_use.
      split; [exists tt; reflexivity | split; [reflexivity | exact Hx]]. }
    split; [exact (empty_describes_uses use_witness_use) | ].
    intros index use Huse statics valuation Hsat _.
    rewrite (use_witness_only_use index use Huse) in *.
    exists valuation.
    split; [exact Hsat | ].
    split; [intros x _; reflexivity | ].
    split; [intros x _; reflexivity | ].
    split; intros x simples kind simple v H; cbn in H; discriminate H.
  - (* What is supposed of the answer, at the one use. *)
    split; [exact (empty_describes_uses use_witness_use) | ].
    intros index use Huse _.
    rewrite (use_witness_only_use index use Huse).
    split; [intros x Hx; contradiction (create_knows_none x Hx) | ].
    split; [intros x Hx; right; left; exact Hx | ].
    split.
    + intros x simples kind H. cbn in H. discriminate H.
    + intros x simples kind c H. cbn in H. discriminate H.
  - (* What the contract gives has the property that every valuation
       has. *)
    exact
      (target_good_always unit in_range_witness_good in_range_witness_good []
         in_range_witness_applications use_witness_inputs use_witness_use
         Analysis.empty).
Qed.

Theorem use_witness_inputs_fit : use_witness_inputs_fit_statement.
Proof.
  split; [split; [ | split; [ | split; [ | split]]] | ].
  - (* The environments have the invariant. *)
    split; [exact create_invariant | ].
    intros index use Huse.
    rewrite (use_witness_only_use index use Huse). exact use_invariant.
  - (* No bottom type. *)
    split; [intros _ n ty bm H; cbn in H; discriminate H | ].
    intros index use Huse.
    rewrite (use_witness_only_use index use Huse). exact use_no_bottom_types.
  - (* The use can be cut after the scope of the source. *)
    intros index use Huse _.
    rewrite (use_witness_only_use index use Huse).
    exists Typing_env_level.empty. reflexivity.
  - (* The use defines no symbol. *)
    intros index use s Huse H.
    rewrite (use_witness_only_use index use Huse) in H. exact H.
  - (* The variable of the use is to be avoided. *)
    split; [intros x Hx; contradiction (create_knows_none x Hx) | ].
    intros index use x Huse Hx.
    rewrite (use_witness_only_use index use Huse) in Hx.
    rewrite (use_knows_only_x x Hx). reflexivity.
  - (* The use is kinded. *)
    intros index use Huse.
    rewrite (use_witness_only_use index use Huse).
    exact
      (add_variable_definition_kinded Typing_env.create use_witness_x Value
         Name_mode.in_types eq_refl eq_refl create_kinded).
Qed.

Theorem use_witness_not_in_range : use_witness_not_in_range_statement.
Proof.
  intros (_ & Htarget_knows & _).
  destruct (Htarget_knows use_witness_x use_knows_x) as [Hs | Hd].
  - exact (create_knows_none use_witness_x Hs).
  - cbn in Hd. discriminate Hd.
Qed.

Theorem in_range_use_witness_admits : in_range_use_witness_admits_statement.
Proof.
  destruct in_range_use_witnessed as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  exact
    (joined_in_range_use_admit in_range_witness_good in_range_witness_good
       good_always unit [use_witness_x] Typing_env.create in_range_witness_k []
       in_range_witness_metadata in_range_witness_body
       in_range_witness_applications use_witness_inputs use_witness_use
       Analysis.empty H1 H2 H3 H4 H5 H6 H7 H8).
Qed.
