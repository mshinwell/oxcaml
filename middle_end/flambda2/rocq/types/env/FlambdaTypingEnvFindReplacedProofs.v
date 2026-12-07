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



(* Proofs of the statements of FlambdaTypingEnvFindReplacedSpec.v.
   Nothing here needs review.

   [Typing_env.find] is unfolded: after the replacement the map from
   names to types has an entry for the name with the type given, the
   kind asked for is that of the type, and the bottom flag is that of
   the environment before. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvFindReplacedSpec.
Import ListNotations.

Lemma find_replaced_kind_eqb_refl (k : flambda_kind) : kind_eqb k k = true.
Proof.
  unfold kind_eqb. destruct (kind_eq_dec k k); [ reflexivity | contradiction ].
Qed.

Theorem find_after_replace_equation : find_after_replace_equation_statement.
Proof.
  intros tenv n ty Hbottom Hentry.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  destruct n as [x | sym].
  - specialize (Hentry x eq_refl).
    destruct (Keyed.lookup name_eqb (Name_var x)
                (Typing_env.names_to_types tenv))
      as [[ty0 binding] | ] eqn:Hlookup; [ | contradiction ].
    unfold Typing_env.replace_equation,
      Cached_level.replace_variable_binding, Typing_env.names_to_types in *.
    cbn. rewrite Hlookup. cbn. rewrite Pos.eqb_refl.
    unfold Typing_env.check_optional_kind_matches.
    rewrite find_replaced_kind_eqb_refl. cbn. rewrite Hbottom. reflexivity.
  - unfold Typing_env.replace_equation. cbn. rewrite Pos.eqb_refl.
    unfold Typing_env.check_optional_kind_matches.
    rewrite find_replaced_kind_eqb_refl. cbn. rewrite Hbottom. reflexivity.
Qed.

Theorem find_after_equation_of_new_variable :
  find_after_equation_of_new_variable_statement.
Proof.
  intros tenv x k name_mode ty defined Hbottom.
  apply find_after_replace_equation; [ exact Hbottom | ].
  intros x' [= <-]. unfold defined. cbn. rewrite Pos.eqb_refl.
  discriminate.
Qed.
