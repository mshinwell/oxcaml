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


(* Proofs of the statements of FlambdaTypingEnvFitsRenameSpec.v. Nothing
   here needs review.

   Each statement is proved from left to right of the environment
   renamed: a renaming keeps the condition. The converse is the same
   fact of the inverse renaming, which takes the renamed environment and
   the renamed type back (FlambdaEnvRenameSpec.v and
   FlambdaTypeRenameSpec.v). A type, a [Simple] or a name of the renamed
   side is read through the inverse renaming. *)

From Stdlib Require Import ZArith List Bool Setoid.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaNominalSpec FlambdaAlphaSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeRenameSpec FlambdaTypeRenameProofs FlambdaBindingTime
  FlambdaEnvAliasesRenamingProofs FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec
  FlambdaEnvRenameSpec FlambdaEnvRenameProofs FlambdaMeetSpec
  FlambdaMeetKeepsSpec FlambdaTypingEnvFitsRenameSpec.
Import ListNotations.

(* A renaming keeps [no_bottom_types]: the renamed environment is bottom
   when the environment is, and each of its types is a renamed type,
   which is obviously bottom when the type is. *)
Lemma no_bottom_types_renamed (r : renaming) (tenv : Typing_env.t) :
  no_bottom_types tenv -> no_bottom_types (rename_typing_env r tenv).
Proof.
  intros Hbottom Hnot_bottom n ty binding_time_and_mode Hlookup.
  apply lookup_in_renamed in Hlookup as (ty0 & -> & Hlookup).
  rewrite is_obviously_bottom_renamed.
  exact (Hbottom Hnot_bottom _ _ _ Hlookup).
Qed.

Theorem no_bottom_types_rename : no_bottom_types_rename_statement.
Proof.
  intros r tenv. split; [ | apply no_bottom_types_renamed ].
  intros Hbottom.
  apply (no_bottom_types_renamed (inverse_renaming r)) in Hbottom.
  rewrite rename_typing_env_inverse in Hbottom. exact Hbottom.
Qed.

Theorem typing_env_fits_rename : typing_env_fits_rename_statement.
Proof.
  intros r tenv. unfold typing_env_fits.
  rewrite (typing_env_invariant_rename r tenv),
    (types_well_formed_rename r tenv), (typing_env_kinded_rename r tenv),
    (types_equations_kinded_rename r tenv), (no_bottom_types_rename r tenv).
  reflexivity.
Qed.

(* A renaming keeps [type_fits], of the type and the environment both
   renamed. *)
Lemma type_fits_renamed (r : renaming) (tenv : Typing_env.t)
    (ty : flambda_type) :
  type_fits tenv ty -> type_fits (rename_typing_env r tenv) (rename_type r ty).
Proof.
  intros (Hwf & Hclosed & Hkinded & Hequations).
  split; [ rewrite (proj1 type_well_formed_rename); exact Hwf | ].
  split.
  { intros x Hin. rewrite (proj1 free_variables_rename_type) in Hin.
    apply in_map_iff in Hin as (y & <- & Hin).
    change (Name_var (rename_variable r y)) with (rename_name r (Name_var y)).
    rewrite mem_equivariant. exact (Hclosed y Hin). }
  split.
  { intros s kind Hin. rewrite (proj1 aliases_with_kinds_rename_type) in Hin.
    apply in_map_iff in Hin as ([s0 kind0] & Heq & Hin). simpl in Heq.
    injection Heq as <- <-.
    exact (simple_of_kind_renamed r tenv _ _ (Hkinded _ _ Hin)). }
  exact (type_equations_kinded_renamed r tenv ty Hequations).
Qed.

Theorem type_fits_rename : type_fits_rename_statement.
Proof.
  intros r tenv ty. split; [ | apply type_fits_renamed ].
  intros Hfits.
  apply (type_fits_renamed (inverse_renaming r)) in Hfits.
  rewrite rename_typing_env_inverse, (proj1 rename_type_inverse) in Hfits.
  exact Hfits.
Qed.

(* A renaming keeps [typing_env_kept]. A type, a [Simple] or a name of
   the renamed side is the renaming of its image under the inverse
   renaming. *)
Lemma typing_env_kept_renamed (r : renaming) (tenv tenv' : Typing_env.t) :
  typing_env_kept tenv tenv' ->
  typing_env_kept (rename_typing_env r tenv) (rename_typing_env r tenv').
Proof.
  intros (Hfits & Htypes & Hkinds & Hmem).
  split; [ apply typing_env_fits_rename; exact Hfits | ].
  split.
  { intros ty Hty.
    apply (proj2 (type_fits_rename (inverse_renaming r)
                    (rename_typing_env r tenv) ty)) in Hty.
    apply (proj1 (type_fits_rename (inverse_renaming r)
                    (rename_typing_env r tenv') ty)).
    rewrite rename_typing_env_inverse in Hty |- *. exact (Htypes _ Hty). }
  split.
  { intros s kind Hs.
    rewrite <- (rename_simple_inverse_r r s) in Hs |- *.
    apply simple_of_kind_rename in Hs. apply simple_of_kind_rename.
    exact (Hkinds _ _ Hs). }
  intros n Hn.
  rewrite <- (FlambdaTypeRenameProofs.rename_name_inverse_r r n) in Hn |- *.
  rewrite mem_equivariant in Hn |- *. exact (Hmem _ Hn).
Qed.

Theorem typing_env_kept_rename : typing_env_kept_rename_statement.
Proof.
  intros r tenv tenv'. split; [ | apply typing_env_kept_renamed ].
  intros Hkept.
  apply (typing_env_kept_renamed (inverse_renaming r)) in Hkept.
  rewrite !rename_typing_env_inverse in Hkept. exact Hkept.
Qed.
