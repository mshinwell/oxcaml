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

(* Proof of the statement of FlambdaModelJoinTargetRangeUseSpec.v.
   Nothing here needs review but that the theorem has the statement
   of its name. This file names the model only, and it moves to the
   model with its Spec file. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvKindedSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinEnvProofs FlambdaJoinInTermsSpec.
From SimplifyAgainstModel Require Import
  FlambdaModelJoinTargetRangeSpec FlambdaModelJoinTargetRangeUseSpec.
Import ListNotations.

(* A variable of the target that the use knows has the value that the
   use gives it. Any other is not known to the source, so it has a
   definition, and so a [Simple] at the use: a variable that the use
   knows, a symbol or a constant. *)
Theorem target_valued_in_range_at_use : target_valued_in_range_at_use_statement.
Proof.
  intros A inputs target analysis index use valuation valuation'
    [id Huse] Hsub Hsentence Hdescribes Hkept Hconsts Hrange Hagree Hhold
    x Hx.
  destruct (Typing_env.mem None use (Name_var x)) eqn:Hknown_use.
  - destruct (Hrange x Hknown_use) as [v [Hv Hin]].
    exists v. split; [ | exact Hin ].
    rewrite (Hagree x Hknown_use). exact Hv.
  - assert (Hnot : ~ knows (source inputs) x).
    { intros Hsource. pose proof (Hsub x Hsource) as Hknown.
      unfold knows in Hknown. rewrite Hknown_use in Hknown.
      discriminate Hknown. }
    destruct (Hsentence x Hx) as [Hknown | [Hknown | Hbound]].
    + exfalso. exact (Hnot Hknown).
    + unfold knows in Hknown. rewrite Hknown_use in Hknown.
      discriminate Hknown.
    + apply is_bound_lookup in Hbound.
      destruct Hbound as [[simples kind] Hlookup].
      destruct (Hkept x simples kind Hlookup Hnot) as [simple Hfind].
      destruct Hdescribes as [_ [Hdefs _]].
      destruct (Hdefs x simples kind index simple Hlookup Hfind)
        as [_ [id' [use' [Huse' [_ Hkind]]]]].
      rewrite Huse in Huse'. injection Huse' as _ Heq. subst use'.
      destruct simple as [y | s | c].
      * apply simple_of_kind_var_known in Hkind.
        destruct (Hrange y Hkind) as [v [Hv Hin]].
        exists v. split; [ | exact Hin ].
        exact (Hhold x simples kind (Var y) v Hlookup Hfind Hv).
      * exists (Value_symbol s). split; [ | reflexivity ].
        exact (Hhold x simples kind (Symbol s) (Value_symbol s) Hlookup
                 Hfind eq_refl).
      * exists (Value_const c). split.
        -- exact (Hhold x simples kind (Const c) (Value_const c) Hlookup
                    Hfind eq_refl).
        -- exact (Hconsts x simples kind c Hlookup Hfind).
Qed.
