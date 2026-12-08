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


(* The proofs of the statements of FlambdaModelAliasesOfSimpleSpec.v.
   Nothing here needs review but that each theorem has the statement
   of its name. This file names the model only, and it is in this
   folder with its Spec file. Nothing is assumed.

   Where the proofs come from. The third statement is the model's
   FlambdaEnvAliasesProofs.respected_aliases, taken from a valuation
   to the variables of the machine by the model's
   FlambdaTypingEnvRefinementProofs.agrees_eval_simple. The unfolding
   of [Typing_env.binding_time_and_mode] in the second follows the
   model's proofs of
   FlambdaTypingEnvInvariantProofs.get_canonical_simple_bound and of
   FlambdaSimplifyProjectionsProofs.canonical_simple_in_terms (its
   first case). [passes_at_normal] is [at_least_normal] of
   FlambdaSimplifyProjectionsProofs.v, for the test of
   [alias_name_mode_at_least] in place of the relation
   [name_mode_at_least]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaEnvAliasesSetSpec FlambdaEnvAliasesSetProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvProofs
  FlambdaTypingEnvRefinementProofs.
From SimplifyAgainstModel Require Import FlambdaModelAliasesOfSimpleSpec.
Import ListNotations.

Local Open Scope Z_scope.

Theorem aliases_of_simple_has : aliases_of_simple_has_statement.
Proof.
  intros tenv min_name_mode s a set. unfold aliases_of_simple. cbv zeta.
  destruct (forallb _ _); [ | discriminate ]. intros [= <-].
  match goal with
  | |- alias_set_has (Aliases.Alias_set.filter ?aliases ?f) a <-> _ =>
    pose proof (filter_has aliases f a) as Hfilter
  end.
  cbv beta in Hfilter. split.
  - intros Hin. destruct (proj1 Hfilter Hin) as [Hclass Htest].
    split; [ exact Hclass | ].
    destruct (alias_name_mode_at_least tenv min_name_mode a) as [[ | ] | ];
      [ reflexivity | discriminate Htest | discriminate Htest ].
  - intros [Hclass Htest]. apply (proj2 Hfilter).
    split; [ exact Hclass | ]. rewrite Htest. reflexivity.
Qed.

(* A name mode that passes the test at the normal one is the normal
   one. *)
Lemma passes_at_normal (name_mode : Name_mode.t) :
  match Name_mode.compare_partial_order name_mode Name_mode.normal with
  | None => false
  | Some c => 0 <=? c
  end
  = true ->
  name_mode = Name_mode.Normal.
Proof.
  destruct name_mode; cbn; intros H; [ reflexivity | | ]; discriminate.
Qed.

Theorem aliases_of_simple_in_scope : aliases_of_simple_in_scope_statement.
Proof.
  intros tenv s set x Hset Hin.
  destruct (proj1 (aliases_of_simple_has tenv Name_mode.normal s (Var x) set
                     Hset) Hin) as [_ Htest].
  unfold alias_name_mode_at_least in Htest.
  destruct (Typing_env.binding_time_and_mode_of_simple tenv (Var x))
    as [binding_time_and_mode | ] eqn:Hbtm; [ | discriminate Htest ].
  injection Htest as Htest. apply passes_at_normal in Htest.
  apply in_scope_in_terms_lookup.
  unfold Typing_env.binding_time_and_mode_of_simple,
    Typing_env.binding_time_and_mode,
    Typing_env.find_with_binding_time_and_mode,
    Typing_env.find_with_binding_time_and_mode' in Hbtm.
  destruct (Keyed.lookup name_eqb (Name_var x)
              (Typing_env.names_to_types tenv))
    as [[ty btm] | ] eqn:Hlookup; [ | discriminate Hbtm ].
  exists ty, btm. split; [ reflexivity | ].
  cbn in Hbtm.
  destruct (Typing_env.is_bottom tenv); cbn in Hbtm;
    injection Hbtm as <-; exact Htest.
Qed.

Theorem aliases_of_simple_same_value : aliases_of_simple_same_value_statement.
Proof.
  intros tenv s a set Hs Hset Hin statics vars
    [_ [valuation [Hsatisfied Hagrees]]].
  destruct (proj1 (aliases_of_simple_has tenv Name_mode.normal s a set Hset)
              Hin) as [Hclass _].
  destruct Hsatisfied as [_ [_ Hrespected]].
  rewrite <- (agrees_eval_simple tenv valuation vars s Hagrees Hs).
  rewrite <- (agrees_eval_simple tenv valuation vars a Hagrees).
  - exact (respected_aliases (Typing_env.aliases tenv) valuation s a
             Hrespected Hclass).
  - intros x ->.
    exact (aliases_of_simple_in_scope tenv s set x Hset Hin).
Qed.
