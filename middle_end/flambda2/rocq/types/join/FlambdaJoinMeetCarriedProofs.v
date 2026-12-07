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

(* Proofs of the statements of FlambdaJoinMeetCarriedSpec.v. Nothing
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
  FlambdaJoinSpec FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaMeetExamplesProofs
  FlambdaSimplifySwitchProofs FlambdaJoinMeet FlambdaJoinMeetExamplesSpec
  FlambdaJoinMeetCarriedSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The input                                                                *)
(* ======================================================================== *)

Lemma carried_env_fits : typing_env_fits Carried.tenv.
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

Ltac carried_inputs_hold :=
  split;
  [ split; [ exact carried_env_fits | ];
    split; [ listed_type_fits | ];
    split; [ listed_type_fits | reflexivity ]
  | ];
  split; [ exact (Forall_nil _) | ];
  split;
  [ split; [ reflexivity | ]; split; [ | apply empty_respected ];
    intros n ty btm v Hlookup Hvalue;
    apply (keyed_lookup_in name_eqb name_eqb_eq) in Hlookup;
    vm_compute in Hlookup;
    repeat (destruct Hlookup as [Hlookup | Hlookup];
            [ injection Hlookup as <- <- <- | ]); [ .. | contradiction ];
    cbv in Hvalue; injection Hvalue as <-; right; open_type; reflexivity
  | split; apply type_satisfied_b_iff; vm_compute; reflexivity ].

Theorem carried_inputs : carried_inputs_statement.
Proof. split; carried_inputs_hold. Qed.

(* A variable that the environment knows is one of the five. *)
Lemma carried_known (x : variable) :
  Typing_env.mem None Carried.tenv (Name_var x) = true ->
  x ∈ [Carried.y; Carried.a; Carried.b; Carried.t; Carried.z].
Proof.
  unfold Typing_env.mem.
  destruct (Keyed.lookup name_eqb (Name_var x)
              (Typing_env.names_to_types Carried.tenv))
    as [[ty btm] | ] eqn:Hlookup; [ intros _ | discriminate ].
  apply (keyed_lookup_in name_eqb name_eqb_eq) in Hlookup.
  vm_compute in Hlookup.
  repeat (destruct Hlookup as [Hlookup | Hlookup];
          [ injection Hlookup as <- _ _; vm_compute; tauto | ]).
  destruct Hlookup.
Qed.

Theorem carried_run : carried_run_statement.
Proof.
  intros n.
  assert (Hvalued :
            ∀ x : variable,
              Typing_env.mem None Carried.tenv (Name_var x) = true ->
              ∃ v : value, lookup x (Carried.valuation n) = Some v).
  { intros x Hmem. apply carried_known in Hmem. vm_compute in Hmem.
    repeat (destruct Hmem as [<- | Hmem]; [ eexists; reflexivity | ]).
    destruct Hmem. }
  split; [ exact Hvalued | ]. split.
  - intros x Hscope. apply Hvalued. unfold in_scope_in_terms in Hscope.
    unfold Typing_env.mem in *.
    destruct (Keyed.lookup name_eqb (Name_var x)
                (Typing_env.names_to_types Carried.tenv))
      as [[ty btm] | ];
      [ reflexivity | discriminate Hscope ].
  - intros simple v tag fields _ Heval Hblock.
    destruct simple; cbn in Heval;
      try (injection Heval as <-; vm_compute in Hblock;
           discriminate Hblock).
    unfold Carried.valuation in Heval. cbn in Heval.
    repeat (match type of Heval with
            | (if ?c then _ else _) = _ =>
              destruct c;
              [ injection Heval as <-; discriminate Hblock | ]
            end).
    discriminate Heval.
Qed.

(* ======================================================================== *)
(* What the meet answers                                                    *)
(* ======================================================================== *)

(* A value that is a block and has a type of blocks has the extension
   of the case of its tag. *)
Lemma carried_blocks_extension (statics : static_env) (vars : env)
    (v : value) (tag : Z) (fields : list value)
    (cases : list (Z * Or_unknown.t row_like_block_case))
    (case : row_like_block_case) :
  block_of statics v = Some (tag, fields) ->
  Keyed.lookup Z.eqb tag cases = Some (Or_unknown.Known case) ->
  type_satisfied statics vars v (Carried.blocks cases) ->
  env_extension_satisfied statics vars (case_env_extension case).
Proof.
  intros Hblock Hcase Hsat. unfold Carried.blocks, Carried.head in Hsat.
  revert Hsat. open_type.
  intros [[_ []]
         | [_ [[[i [Hi _]]
               | [tag' [fields' [Hblock' [_ [_ [Hrow _]]]]]]] _]]].
  - subst v. discriminate Hblock.
  - rewrite Hblock in Hblock'. injection Hblock' as <- <-.
    apply row_like_for_blocks_find in Hrow. rewrite Hcase in Hrow.
    destruct Hrow as [_ [_ Hext]]. exact Hext.
Qed.

(* An extension in which a variable has the type [Carried.flagged] is
   not true where [t] holds 7: the type says that [t] holds whether
   the variable is an immediate, which is 0 or 1. *)
Lemma carried_flagged_not_satisfied (vars : env) (x : variable)
    (equations : Keyed.finite_map name flambda_type) :
  Keyed.lookup name_eqb (Name_var x) equations = Some Carried.flagged ->
  lookup Carried.t vars = Some (Value_const (Naked_immediate 7)) ->
  ~ env_extension_satisfied empty_static_env vars (Env_extension equations).
Proof.
  intros Hx Ht Hext.
  destruct (proj1 (env_extension_lookup _ _ _) Hext _ _ Hx) as [v [_ Hv]].
  apply non_null_value_satisfied in Hv.
  destruct (is_int_coherent _ _ _ _ _ _ _ _ _ Hv) as [n [Hn Hrelation]].
  rewrite Ht in Hn. injection Hn as <-.
  destruct (relation_is_int empty_static_env vars v 7 Hrelation)
    as [[H _] | [H _]]; discriminate H.
Qed.

(* An extension in which a variable has the type [Carried.tagged] is
   not true where [t] holds 2: the type says that the variable is a
   block of tag 0 or 1 and that [t] holds its tag. *)
Lemma carried_tagged_not_satisfied (vars : env) (x : variable)
    (equations : Keyed.finite_map name flambda_type) :
  Keyed.lookup name_eqb (Name_var x) equations = Some Carried.tagged ->
  lookup Carried.t vars = Some (Value_const (Naked_immediate 2)) ->
  ~ env_extension_satisfied empty_static_env vars (Env_extension equations).
Proof.
  intros Hx Ht Hext.
  destruct (proj1 (env_extension_lookup _ _ _) Hext _ _ Hx) as [v [_ Hv]].
  apply non_null_value_satisfied in Hv.
  cbn [head_of_kind_value_non_null_satisfied Carried.no_immediates] in Hv.
  destruct Hv
    as [[i [_ [_ [Himmediate _]]]]
       | [tag [fields [_ [_ [Htag [Hrow _]]]]]]].
  - exact (bottom_satisfied _ _ _ _ Himmediate).
  - cbn in Htag. rewrite Ht in Htag. injection Htag as <-.
    apply row_like_for_blocks_find in Hrow. exact Hrow.
Qed.

Ltac carried_meet_fails_by lemma :=
  eexists; eexists; split; [ vm_compute; reflexivity | ];
  intros valuation' Hextended Hsat;
  eapply carried_blocks_extension in Hsat; [ | reflexivity | reflexivity ];
  refine (lemma valuation' 6%positive _ _ _ Hsat);
  [ vm_compute; reflexivity
  | rewrite (Hextended Carried.t eq_refl); reflexivity ].

Theorem carried_meet : carried_meet_statement.
Proof.
  split; [ carried_meet_fails_by carried_flagged_not_satisfied | ].
  split; [ carried_meet_fails_by carried_flagged_not_satisfied | ].
  split; carried_meet_fails_by carried_tagged_not_satisfied.
Qed.

Lemma carried_not_sound (ty : flambda_type) (n : Z)
    (meet_head : meet_expanded_head) :
  carried_premises ty n ->
  carried_meet_fails ty n meet_head ->
  ~ meet_expanded_head_sound meet_head.
Proof.
  intros [Hinputs [Hstatics [Henv [Hleft Hright]]]] [r [menv' [Hmeet Hnot]]]
    Hsound.
  destruct (Hsound empty_static_env (Carried.valuation n)
              (Meet_env.create Carried.tenv) Carried.left (Carried.right ty)
              Carried.value _ Hinputs Hstatics Henv Hleft Hright Hmeet)
    as [r0 [menv0 [valuation' [Hresult [Hextended [_ [Htype _]]]]]]].
  injection Hresult as <- <-. exact (Hnot valuation' Hextended Htype).
Qed.

Theorem model_meet_not_sound_in_range
  : model_meet_not_sound_in_range_statement.
Proof.
  destruct carried_inputs as [_ Hinputs].
  destruct carried_meet as [_ [_ [Hrepaired Hcompiler]]].
  split.
  - exact (carried_not_sound _ _ _ Hinputs Hrepaired).
  - exact (carried_not_sound _ _ _ Hinputs Hcompiler).
Qed.
