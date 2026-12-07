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

(* THE ORIGIN OF THIS FILE. The proofs of
   FlambdaModelLetContExtraAliasSpec.v, written for its statements
   after no proof. They apply by name lemmas of the model:
   [add_variable_definition_satisfied_inv] and [add_alias_frame] of
   FlambdaTypingEnvOperationsProofs.v, [add_respected_before] of
   FlambdaEnvAliasesProofs.v, [typing_env_well_formed_iff] of
   FlambdaTypingEnvInvariantProofs.v, and
   [add_variable_definition_in_scope] and [add_alias_in_scope] of
   FlambdaTypingEnvRefinementProofs.v. No file of the compiler was
   read for this file. *)

(* The proofs of FlambdaModelLetContExtraAliasSpec.v. This file
   needs no review but that every theorem is of its statement and
   ends in Qed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvProofs
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvOperationsSpec FlambdaTypingEnvOperationsProofs
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelLetContExtraAliasSpec.
Import ListNotations.

Theorem simple_as_turned : simple_as_turned_statement.
Proof.
  intros good tenv s s' Has statics vars valuation Hstart. symmetry.
  exact (Has statics vars valuation Hstart).
Qed.

Theorem simple_as_both : simple_as_both_statement.
Proof.
  intros good tenv s s' c Hs Hs' statics vars valuation Hstart.
  rewrite <- (Hs statics vars valuation Hstart). symmetry.
  exact (Hs' statics vars valuation Hstart).
Qed.

Theorem starts_before_definition : starts_before_definition_statement.
Proof.
  intros good good' tenv statics vars valuation x kind Hwf Hfresh Hgood Hstart.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart)
    as (Hbound & Hsatisfied & Hagrees & Hgood').
  assert
    (Hscope :
      ∀ y : variable,
        in_scope_in_terms tenv y ->
        in_scope_in_terms
          (Typing_env.add_variable_definition tenv x kind Name_mode.normal) y).
  { intros y Hy.
    apply (add_variable_definition_in_scope tenv x kind y Hwf).
    destruct (Pos.eq_dec y x) as [Heq | Hne];
      [ left; exact Heq | right; split; [ exact Hne | exact Hy ] ]. }
  apply (proj2 (starts_parts _ _ _ _ _)).
  split; [ | split; [ | split; [ | exact (Hgood Hgood') ] ] ].
  - intros y Hy. exact (Hbound y (Hscope y Hy)).
  - exact
      (add_variable_definition_satisfied_inv (fun _ => False) statics
         valuation tenv x kind Name_mode.normal Hfresh Hsatisfied).
  - intros y Hy. exact (Hagrees y (Hscope y Hy)).
Qed.

Theorem starts_before_alias : starts_before_alias_statement.
Proof.
  intros good good' tenv statics vars valuation c1 c2 result Hwf Hc1 Hc2 Hadd
    Hgood Hstart.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart)
    as (Hbound & Hsatisfied & Hagrees & Hgood').
  pose proof (add_alias_frame tenv c1 c2 result Hadd) as Hframe.
  cbv zeta in Hframe.
  destruct Hframe
    as ((added & Hadded & Haliases & _) & _ & _ & _ & Hnames & _ & _
        & Hbottom).
  destruct (proj1 (typing_env_well_formed_iff tenv) Hwf)
    as (_ & _ & Hconsistent & _).
  apply (proj2 (starts_parts _ _ _ _ _)).
  split; [ | split; [ | split; [ | exact (Hgood Hgood') ] ] ].
  - intros y Hy.
    exact (Hbound y (proj2 (add_alias_in_scope tenv c1 c2 result y Hadd) Hy)).
  - destruct Hsatisfied as (Hnot_bottom & Htypes & Hrespected).
    split; [ rewrite <- Hbottom; exact Hnot_bottom | ].
    split.
    + intros n ty binding_time_and_mode v Hlookup Hvalue.
      rewrite <- Hnames in Hlookup.
      exact (Htypes n ty binding_time_and_mode v Hlookup Hvalue).
    + rewrite Haliases in Hrespected.
      exact
        (add_respected_before _ _ _ _ c1 c2 added valuation Hconsistent Hc1
           Hc2 Hadded Hrespected).
  - intros y Hy.
    exact (Hagrees y (proj2 (add_alias_in_scope tenv c1 c2 result y Hadd) Hy)).
Qed.

Theorem rebuilt_under_from_starts : rebuilt_under_from_starts_statement.
Proof.
  intros good good' tenv tenv' after e e' Hstarts Hrebuilt vars statics hp rd
    valuation Hstart Hstatics Hrange.
  destruct (Hstarts statics vars valuation Hstart) as [valuation0 Hstart0].
  exact (Hrebuilt vars statics hp rd valuation0 Hstart0 Hstatics Hrange).
Qed.

Theorem rebuilt_under_defined : rebuilt_under_defined_statement.
Proof.
  intros good good' tenv after x kind e e' Hwf Hfresh Hgood.
  apply rebuilt_under_from_starts.
  intros statics vars valuation Hstart. exists valuation.
  exact
    (starts_before_definition good good' tenv statics vars valuation x kind
       Hwf Hfresh (Hgood statics valuation) Hstart).
Qed.

Theorem rebuilt_under_alias : rebuilt_under_alias_statement.
Proof.
  intros good good' tenv after c1 c2 result e e' Hwf Hc1 Hc2 Hadd Hgood.
  apply rebuilt_under_from_starts.
  intros statics vars valuation Hstart. exists valuation.
  exact
    (starts_before_alias good good' tenv statics vars valuation c1 c2 result
       Hwf Hc1 Hc2 Hadd (Hgood statics valuation) Hstart).
Qed.
