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

(* THE ORIGIN OF THIS FILE. The proof of [let_added_rebuilt] applies
   lemmas of FlambdaModelExitsProofs.v, a file of this folder
   ([let_alone], [agree_ends], [rebuilt_here_target]). The proof of
   [var_bound_of_kind_typed] applies by name two theorems of the
   model, [in_scope_in_terms_bound] and
   [env_satisfies_strictly_env_satisfies] of
   types/env/FlambdaTypingEnvProofs.v, a file of this project; they
   are not followed. No file of the compiler was read for this
   file. *)

(* The proofs of the statements of FlambdaModelLetAddedSpec.v.
   Nothing here needs review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaSemanticsLawsProofs FlambdaExitWorldSpec FlambdaRunUnderSpec
  FlambdaNominalSpec FlambdaWellFormedSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvProofs.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelLetAddedSpec.
Import ListNotations.

(* ======================================================================== *)
(* A variable that every start binds                                        *)
(* ======================================================================== *)

Theorem var_bound_of_kind_typed : var_bound_of_kind_typed_statement.
Proof.
  intros good tenv x ty Hscope Hfind statics vars valuation Hstart.
  apply (in_scope_in_terms_bound tenv statics vars x ty);
    [ | exact Hscope | exact Hfind ].
  apply env_satisfies_strictly_env_satisfies.
  exact (starts_satisfies good tenv statics vars valuation Hstart).
Qed.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* A [Let] that binds a variable again to the value that it has, run
   alone, ends as its body does. *)
Lemma let_added_alone (x : variable) (kind : flambda_kind) (s : simple)
    (body : expr) (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (v : value) (o : ending) :
  lookup x vars = Some v ->
  kind_of_value v = kind ->
  eval_simple vars s = Some v ->
  ends (alone (Let x kind (Simple s) body) vars statics hp rd) o
  <-> ends (alone body vars statics hp rd) o.
Proof.
  intros Hx Hkind Hs.
  rewrite (let_alone x kind (Simple s) body vars statics hp rd o).
  simpl. rewrite Hs. simpl. rewrite Hkind, kind_eqb_refl.
  apply agree_ends. intros y _. simpl.
  destruct (Pos.eqb_spec y x) as [-> | _]; [ symmetry; exact Hx | ].
  reflexivity.
Qed.

Theorem let_added_rebuilt : let_added_rebuilt_statement.
Proof.
  intros good tenv after x kind s e e' Hbound Has Hrebuilt vars statics hp rd
    valuation Hstart Hstatics Hrange.
  destruct (Hbound statics vars valuation Hstart) as (v & Hx & Hkind).
  pose proof (Has statics vars valuation Hstart) as Hs.
  simpl in Hs. rewrite Hx in Hs.
  apply (rebuilt_here_target after e (Let x kind (Simple s) e') e').
  - intros o. exact (let_added_alone x kind s e' vars statics hp rd v o Hx
                       Hkind Hs).
  - exact (Hrebuilt vars statics hp rd valuation Hstart Hstatics Hrange).
Qed.

Theorem let_added_not_free : let_added_not_free_statement.
Proof.
  intros x kind s e' Hs [Hfree | [Hne _]].
  - destruct s as [y | sym | c]; simpl in Hfree; try contradiction.
    apply Hs. rewrite Hfree. reflexivity.
  - apply Hne. reflexivity.
Qed.
