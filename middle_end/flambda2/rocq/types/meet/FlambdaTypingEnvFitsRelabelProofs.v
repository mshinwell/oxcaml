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


(* Proofs of the statements of FlambdaTypingEnvFitsRelabelSpec.v.
   Nothing here needs review.

   Each statement is proved from left to right of the environment
   relabelled: a renaming of symbols and code ids keeps the condition.
   The converse is the same fact of the inverse renaming, which takes
   the relabelled environment and the relabelled type back
   (FlambdaEnvRelabelSpec.v and FlambdaTypeRelabelSpec.v). A type, a
   [Simple] or a name of the relabelled side is read through the inverse
   renaming. *)

From Stdlib Require Import ZArith List Bool Setoid.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaTypeRelabelSpec
  FlambdaTypeRelabelProofs FlambdaTypeRelabelMeaningProofs
  FlambdaEnvAliasesRelabelProofs FlambdaEnvRelabelSpec
  FlambdaEnvRelabelProofs FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaTypingEnvFitsRelabelSpec.
Import ListNotations.

(* A renaming keeps [no_bottom_types]: the relabelled environment is
   bottom when the environment is, and each of its types is a relabelled
   type, which is obviously bottom when the type is. *)
Lemma no_bottom_types_relabelled (r : static_renaming)
    (tenv : Typing_env.t) :
  no_bottom_types tenv -> no_bottom_types (relabel_typing_env r tenv).
Proof.
  intros Hbottom Hnot_bottom n ty binding_time_and_mode Hlookup.
  apply lookup_in_relabelled in Hlookup as (ty0 & -> & Hlookup).
  rewrite (proj1 (is_obviously_relabel_type r)).
  exact (Hbottom Hnot_bottom _ _ _ Hlookup).
Qed.

Theorem no_bottom_types_relabel : no_bottom_types_relabel_statement.
Proof.
  intros r tenv. split; [ | apply no_bottom_types_relabelled ].
  intros Hbottom.
  apply (no_bottom_types_relabelled (inverse_static_renaming r)) in Hbottom.
  rewrite (proj1 (relabel_typing_env_inverse r tenv)) in Hbottom.
  exact Hbottom.
Qed.

Theorem typing_env_fits_relabel : typing_env_fits_relabel_statement.
Proof.
  intros r tenv. unfold typing_env_fits.
  rewrite (typing_env_invariant_relabel r tenv),
    (types_well_formed_relabel r tenv), (typing_env_kinded_relabel r tenv),
    (types_equations_kinded_relabel r tenv),
    (no_bottom_types_relabel r tenv).
  reflexivity.
Qed.

(* A renaming keeps [type_kinded], of the type and the environment both
   relabelled. *)
Lemma type_kinded_relabelled (r : static_renaming) (tenv : Typing_env.t)
    (ty : flambda_type) :
  type_kinded tenv ty ->
  type_kinded (relabel_typing_env r tenv) (relabel_type r ty).
Proof.
  intros Hkinded s kind Hin.
  rewrite (proj1 aliases_with_kinds_relabel_type) in Hin.
  apply in_map_iff in Hin as ([s0 kind0] & Hsame & Hin).
  cbn [fst snd] in Hsame. injection Hsame as <- <-.
  exact (simple_of_kind_relabelled r tenv _ _ (Hkinded _ _ Hin)).
Qed.

(* A renaming keeps [type_fits], of the type and the environment both
   relabelled. A variable is not moved. *)
Lemma type_fits_relabelled (r : static_renaming) (tenv : Typing_env.t)
    (ty : flambda_type) :
  type_fits tenv ty ->
  type_fits (relabel_typing_env r tenv) (relabel_type r ty).
Proof.
  intros (Hwf & Hclosed & Hkinded & Hequations).
  split; [ rewrite (proj1 type_well_formed_relabel); exact Hwf | ].
  split.
  { intros x Hin. rewrite (proj1 free_variables_relabel_type) in Hin.
    change (Name_var x) with (relabel_name r (Name_var x)).
    rewrite mem_relabel. exact (Hclosed x Hin). }
  split; [ exact (type_kinded_relabelled r tenv ty Hkinded) | ].
  exact (type_equations_kinded_relabelled r tenv ty Hequations).
Qed.

Theorem type_fits_relabel : type_fits_relabel_statement.
Proof.
  intros r tenv ty. split; [ | apply type_fits_relabelled ].
  intros Hfits.
  apply (type_fits_relabelled (inverse_static_renaming r)) in Hfits.
  rewrite (proj1 (relabel_typing_env_inverse r tenv)),
    (proj1 (proj1 relabel_type_inverse r ty))
    in Hfits.
  exact Hfits.
Qed.

(* A renaming keeps [typing_env_kept]. A type, a [Simple] or a name of
   the relabelled side is the image by the renaming of its image under
   the inverse renaming. *)
Lemma typing_env_kept_relabelled (r : static_renaming)
    (tenv tenv' : Typing_env.t) :
  typing_env_kept tenv tenv' ->
  typing_env_kept (relabel_typing_env r tenv) (relabel_typing_env r tenv').
Proof.
  intros (Hfits & Htypes & Hkinds & Hmem).
  split; [ apply typing_env_fits_relabel; exact Hfits | ].
  split.
  { intros ty Hty.
    apply (proj2 (type_fits_relabel (inverse_static_renaming r)
                    (relabel_typing_env r tenv) ty)) in Hty.
    apply (proj1 (type_fits_relabel (inverse_static_renaming r)
                    (relabel_typing_env r tenv') ty)).
    rewrite (proj1 (relabel_typing_env_inverse r tenv)) in Hty.
    rewrite (proj1 (relabel_typing_env_inverse r tenv')).
    exact (Htypes _ Hty). }
  split.
  { intros s kind Hs.
    rewrite <- (proj2 (relabel_simple_inverse r s)) in Hs |- *.
    apply simple_of_kind_relabel in Hs. apply simple_of_kind_relabel.
    exact (Hkinds _ _ Hs). }
  intros n Hn.
  rewrite <- (proj2 (FlambdaTypeRelabelMeaningProofs.relabel_name_inverse r n))
    in Hn |- *.
  rewrite mem_relabel in Hn |- *. exact (Hmem _ Hn).
Qed.

Theorem typing_env_kept_relabel : typing_env_kept_relabel_statement.
Proof.
  intros r tenv tenv'. split; [ | apply typing_env_kept_relabelled ].
  intros Hkept.
  apply (typing_env_kept_relabelled (inverse_static_renaming r)) in Hkept.
  rewrite (proj1 (relabel_typing_env_inverse r tenv)),
    (proj1 (relabel_typing_env_inverse r tenv')) in Hkept.
  exact Hkept.
Qed.
