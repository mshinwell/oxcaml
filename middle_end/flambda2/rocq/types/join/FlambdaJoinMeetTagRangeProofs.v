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


(* Proofs of the statements of FlambdaJoinMeetTagRangeSpec.v. Nothing
   here needs review. *)

From Stdlib Require Import ZArith List Bool Lia.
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
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetExamplesProofs FlambdaSimplifySwitchProofs
  FlambdaJoinMeet FlambdaJoinMeetExamplesSpec FlambdaJoinMeetTagRangeSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The input                                                                *)
(* ======================================================================== *)

Lemma range_env_fits : typing_env_fits range_env.
Proof.
  apply plain_types_fits; [ | | vm_compute; reflexivity ].
  - split; [ vm_compute; reflexivity | ].
    intros n ty Hlookup. vm_compute in Hlookup. discriminate Hlookup.
  - repeat (apply add_variable_definition_aliases_kinded;
            [ vm_compute; reflexivity | reflexivity | ]).
    apply create_aliases_kinded.
Qed.

(* A type that is given in full fits the environment: its variables,
   its aliases and the names of its equations are listed and looked
   up. *)
Ltac listed_type_fits :=
  split; [ vm_compute; reflexivity | ];
  split;
  [ intros x Hin; vm_compute in Hin;
    repeat (destruct Hin as [ <- | Hin ]; [ reflexivity | ]); destruct Hin
  | ];
  split;
  [ intros s k Hin; vm_compute in Hin;
    repeat (destruct Hin as [ [= <- <-] | Hin ];
            [ eexists; vm_compute; reflexivity | ]);
    destruct Hin
  | intros n k Hin; vm_compute in Hin;
    repeat (destruct Hin as [ [= <- <-] | Hin ];
            [ eexists; vm_compute; reflexivity | ]);
    destruct Hin ].

Theorem range_inputs : range_inputs_statement.
Proof.
  split.
  { split; [ exact range_env_fits | ].
    split; [ listed_type_fits | ].
    split; [ listed_type_fits | reflexivity ]. }
  split; [ exact (Forall_nil _) | ].
  split.
  { split; [ reflexivity | ]. split; [ | apply empty_respected ].
    intros n ty btm v Hlookup Hvalue.
    apply (keyed_lookup_in name_eqb name_eqb_eq) in Hlookup.
    vm_compute in Hlookup.
    repeat (destruct Hlookup as [Hlookup | Hlookup];
            [ injection Hlookup as <- <- <- | ]); [ .. | contradiction ].
    all: cbv in Hvalue; injection Hvalue as <-; right; open_type.
    all: reflexivity. }
  split; apply type_satisfied_b_iff; vm_compute; reflexivity.
Qed.

(* ======================================================================== *)
(* What the meet answers                                                    *)
(* ======================================================================== *)

(* An environment in which [p] is "a block, and the variable [x] holds
   its tag" and [x] is "[Get_tag] of [p]" is satisfied by no valuation
   in which [p] holds the block of tag 300. *)
Lemma range_not_satisfied (tenv' : Typing_env.t) (x : variable)
    (btm btm' : Binding_time.With_name_mode.t) (valuation' : env) :
  Keyed.lookup name_eqb (Name_var range_p) (Typing_env.names_to_types tenv')
  = Some
      (non_null_value
         (Variant None range_no_immediates (Some x) Or_unknown.Unknown
            No_extensions false),
       btm) ->
  Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv')
  = Some (get_tag_for_block (Name_var range_p), btm') ->
  lookup range_p valuation' = Some range_block ->
  ~ typing_env_satisfied_strictly empty_static_env valuation' tenv'.
Proof.
  intros Hp_type Hx_type Hp [_ [Hnames _]].
  destruct (Hnames (Name_var range_p) _ _ _ Hp_type Hp)
    as [[[] _] | Hsatisfied].
  revert Hsatisfied. open_type.
  intros [[Hnull _] | [_ [[[i [Hi _]] | Hblock] _]]];
    [ discriminate Hnull | discriminate Hi | ].
  destruct Hblock as [tag [fields [Hblock [_ [Htag _]]]]].
  injection Hblock as <- _. cbn in Htag.
  destruct (Hnames (Name_var x) _ _ _ Hx_type Htag)
    as [[[] _] | Hsatisfied].
  apply get_tag_for_block_satisfied in Hsatisfied.
  destruct Hsatisfied as [i [w [Hi [Hw Hrelation]]]].
  injection Hi as <-. cbn in Hw. rewrite Hp in Hw. injection Hw as <-.
  destruct (relation_get_tag empty_static_env [] _ _ [] Alloc_mode.Heap
              Hrelation)
    as [[j Hj] | [Hrange _]]; [ discriminate Hj | ].
  unfold FlambdaTypeMeaningSpec.is_tag in Hrange. lia.
Qed.

Lemma range_meet_fails_of (meet_head : meet_expanded_head)
    (r : meet_return_value Expanded_type.t) (menv' : Meet_env.t)
    (x : variable) (btm btm' : Binding_time.With_name_mode.t) :
  meet_head (Meet_env.create range_env) range_left range_right
  = Some (Meet_result.Ok r menv') ->
  Keyed.lookup name_eqb (Name_var range_p)
    (Typing_env.names_to_types (Meet_env.typing_env menv'))
  = Some
      (non_null_value
         (Variant None range_no_immediates (Some x) Or_unknown.Unknown
            No_extensions false),
       btm) ->
  Keyed.lookup name_eqb (Name_var x)
    (Typing_env.names_to_types (Meet_env.typing_env menv'))
  = Some (get_tag_for_block (Name_var range_p), btm') ->
  range_meet_fails meet_head.
Proof.
  intros Hmeet Hp_type Hx_type. exists r, menv'. split; [ exact Hmeet | ].
  intros valuation' Hextended.
  apply (range_not_satisfied _ x btm btm' _ Hp_type Hx_type).
  rewrite (Hextended range_p eq_refl). reflexivity.
Qed.

Theorem range_meet : range_meet_statement.
Proof.
  split.
  - eapply (range_meet_fails_of _ _ _ 3%positive);
      vm_compute; reflexivity.
  - eapply (range_meet_fails_of _ _ _ 3%positive);
      vm_compute; reflexivity.
Qed.

Lemma range_not_sound (meet_head : meet_expanded_head) :
  range_meet_fails meet_head -> ~ meet_expanded_head_sound meet_head.
Proof.
  intros [r [menv' [Hmeet Hnot]]] Hsound.
  destruct range_inputs as [Hinputs [Hstatics [Henv [Hleft Hright]]]].
  destruct (Hsound empty_static_env range_valuation (Meet_env.create range_env)
              range_left range_right range_value _ Hinputs Hstatics Henv
              Hleft Hright Hmeet)
    as [r0 [menv0 [valuation' [Hresult [Hextended [Hsatisfied _]]]]]].
  injection Hresult as <- <-. exact (Hnot valuation' Hextended Hsatisfied).
Qed.

Theorem model_meet_not_sound : model_meet_not_sound_statement.
Proof.
  destruct range_meet as [Hrepaired Hcompiler].
  split; apply range_not_sound; assumption.
Qed.
