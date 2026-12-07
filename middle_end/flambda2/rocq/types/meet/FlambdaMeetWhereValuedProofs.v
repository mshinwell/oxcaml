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

(* The proofs of the two statements of FlambdaMeetWhereValuedSpec.v:
   [where_valued_not_from_contracts] and [empty_block_join_bottom]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaTypeMeaningBoolSpec FlambdaTypeMeaningBoolProofs FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvProofs
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvKindedProofs FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinStateSpec
  FlambdaJoinDefineSpec FlambdaJoinAddsSpec FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetEnvSpec FlambdaMeetExamplesProofs FlambdaSimplifySwitchProofs
  FlambdaJoinMeet FlambdaJoinMeetSpec FlambdaJoinMeetProofs
  FlambdaJoinMeetFitsSpec FlambdaJoinInTermsSpec FlambdaJoinRepairSpec
  FlambdaJoinRepairProofs FlambdaSimplifyPruningProofs.
From OxCamlFlambda2Types Require Import FlambdaJoinBroughtInEmptySpec
  FlambdaJoinBroughtInEmptyProofs FlambdaMeetWhereValuedSpec.
Import ListNotations.

(* ======================================================================== *)
(* The meet: its two contracts                                              *)
(* ======================================================================== *)

(* No value has a type that [Empty_block.empty_block_b] accepts: it is
   no immediate, and a block of its one case has one field, of the
   type bottom. *)
Lemma empty_block_empty (statics : static_env) (vars : env) (v : value)
    (t : flambda_type) :
  Empty_block.empty_block_b t = true -> ~ type_satisfied statics vars v t.
Proof.
  intros Hempty. unfold Empty_block.empty_block_b in Hempty.
  repeat match type of Hempty with
         | match ?x with _ => _ end = true =>
           destruct x; try discriminate Hempty
         end.
  intros H. apply non_null_value_satisfied in H.
  cbn [head_of_kind_value_non_null_satisfied] in H.
  destruct H
    as [[i [_ [_ [Himmediate _]]]] | [tag [fields [_ [_ [_ [Hrow _]]]]]]].
  - exact (bottom_satisfied _ _ _ (Naked_number Kind_naked_immediate)
             Himmediate).
  - apply row_like_for_blocks_find_iff in Hrow.
    cbn [Keyed.lookup] in Hrow.
    match type of Hrow with
    | context [ Z.eqb ?a ?b ] => destruct (Z.eqb a b)
    end; [ | exact Hrow ].
    destruct Hrow as [[Hlength _] [Hfields _]].
    cbn [index_domain length] in Hlength.
    destruct fields as [ | field [ | ]]; try discriminate Hlength.
    destruct Hfields as [Hfield _]. exact Hfield.
Qed.

Lemma empty_block_keeps : meet_expanded_head_keeps Empty_block.meet_head.
Proof.
  destruct (meet_with_forgetful_join_has_contracts 20) as [Hkeeps _].
  intros menv menv' expanded1 expanded2 r tenv answered Hinputs Hmeet.
  unfold Empty_block.meet_head in Hmeet.
  destruct (Empty_block.empty_block_b (Expanded_type.to_type expanded1)
            || Empty_block.empty_block_b (Expanded_type.to_type expanded2));
    [ discriminate Hmeet | ].
  exact (Hkeeps menv menv' expanded1 expanded2 r Hinputs Hmeet).
Qed.

Lemma empty_block_sound : meet_expanded_head_sound Empty_block.meet_head.
Proof.
  destruct (meet_with_forgetful_join_has_contracts 20) as [_ Hsound].
  intros statics valuation menv expanded1 expanded2 v result tenv Hinputs
    Hstatics Hsatisfied H1 H2 Hmeet.
  unfold Empty_block.meet_head in Hmeet.
  destruct (Empty_block.empty_block_b (Expanded_type.to_type expanded1))
    eqn:Hempty1;
    [ exfalso; exact (empty_block_empty _ _ _ _ Hempty1 H1) | ].
  destruct (Empty_block.empty_block_b (Expanded_type.to_type expanded2))
    eqn:Hempty2;
    [ exfalso; exact (empty_block_empty _ _ _ _ Hempty2 H2) | ].
  exact (Hsound statics valuation menv expanded1 expanded2 v result Hinputs
           Hstatics Hsatisfied H1 H2 Hmeet).
Qed.

(* ======================================================================== *)
(* It does not have the new contract                                        *)
(* ======================================================================== *)

(* The environment of the instance: the source of [Brought_in], where
   [x] is defined for types only and has the unknown type. *)
Definition tenv_with_x : Typing_env.t :=
  Typing_env.add_variable_definition Brought_in.initial_tenv Brought_in.x
    Value Name_mode.in_types.

Definition equation_of_x : list (name * flambda_type) :=
  [(Name_var Brought_in.x, Brought_in_empty.bottom_field)].

Lemma tenv_with_x_invariant : typing_env_invariant tenv_with_x.
Proof.
  apply add_variable_definition_invariant; [ exact initial_invariant | ].
  vm_compute. reflexivity.
Qed.

Lemma tenv_with_x_fits : typing_env_fits tenv_with_x.
Proof.
  apply types_fit_b_fits; [ exact tenv_with_x_invariant | | ].
  - apply add_variable_definition_aliases_kinded;
      [ vm_compute; reflexivity | reflexivity | ].
    exact initial_aliases_kinded.
  - vm_compute. reflexivity.
Qed.

(* The one equation, in a goal over a lookup in the extension or a
   membership of it. *)
Ltac equation_of_x_tac H :=
  first [ apply (keyed_lookup_in name_eqb name_eqb_eq) in H | idtac ];
  vm_compute in H; destruct H as [H | []]; inversion H; subst; clear H.

Theorem where_valued_not_from_contracts :
  where_valued_not_from_contracts_statement.
Proof.
  split; [ exact empty_block_keeps | ]. split; [ exact empty_block_sound | ].
  intros Hcontract.
  assert (Hadd :
            ∃ menv' : Meet_env.t,
              Meet_env.add_env_extension (Meet_env.create tenv_with_x)
                (Env_extension equation_of_x) Empty_block.meet_head
              = Some menv'
              ∧ Typing_env.is_bottom (Meet_env.typing_env menv') = true).
  { eexists. split; vm_compute; reflexivity. }
  destruct Hadd as [menv' [Hadd Hbottom]].
  destruct (Hcontract empty_static_env Brought_in.valuation
              (Meet_env.create tenv_with_x) menv' equation_of_x)
    as [valuation' [_ [Hnot_bottom _]]].
  - exact tenv_with_x_fits.
  - intros n ty Hlookup. equation_of_x_tac Hlookup.
    split; [ vm_compute; reflexivity | ].
    split; [ vm_compute; reflexivity | ].
    split; [ intros y Hy; vm_compute in Hy; destruct Hy | ].
    split; intros m k Hin; listed_of_kind Hin.
  - intros n ty Hlookup. equation_of_x_tac Hlookup.
    eexists. vm_compute. reflexivity.
  - exact no_statics_valid.
  - apply strictly_of_entries; vm_compute; reflexivity.
  - intros n ty v Hin Hvalue. equation_of_x_tac Hin.
    vm_compute in Hvalue. discriminate Hvalue.
  - intros n ty Hin _. equation_of_x_tac Hin.
    eexists. split; vm_compute; reflexivity.
  - exact Hadd.
  - rewrite Hbottom in Hnot_bottom. discriminate Hnot_bottom.
Qed.

(* ======================================================================== *)
(* The join at that meet                                                    *)
(* ======================================================================== *)

Theorem empty_block_join_bottom : empty_block_join_bottom_statement.
Proof.
  intros choices [-> | ->];
    (eexists; eexists; split; [ vm_compute; reflexivity | ]);
    (split; [ vm_compute; reflexivity | ]);
    intros statics valuation [Hbottom _]; vm_compute in Hbottom;
    discriminate Hbottom.
Qed.
