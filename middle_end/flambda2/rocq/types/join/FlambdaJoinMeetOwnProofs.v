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


(* Proofs of the statements of FlambdaJoinMeetOwnSpec.v. Nothing here
   needs review.

   The section [Step_with_two_joins] is the section [Step] of
   FlambdaMeetTerminationProofs.v with two joins in the place of one:
   the first side of each statement has the join that answers less,
   the second the other. The tactics and the lemmas about the
   functions of [Meet_env] and about the functions that are given a
   meet for their parts are those of that file. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetExamplesSpec FlambdaMeetTerminationSpec
  FlambdaMeetTerminationProofs FlambdaMeetRunsSpec FlambdaJoinEnv
  FlambdaJoinMeet FlambdaJoinMeetChecked FlambdaJoinMeetCheckedSpec
  FlambdaJoinMeetCheckedProofs FlambdaJoinMeetOwnSpec.
Import ListNotations.

(* ======================================================================== *)
(* The model's join and a meet that answers more                            *)
(* ======================================================================== *)

(* The function of [Meet_env] that the join is given for adding an
   extension. *)
Lemma join_add_env_extension_le (mh mh' : meet_expanded_head)
    (env : Meet_env.t) (extension : env_extension) :
  meet_head_le mh mh' ->
  option_le
    (Join_env.add_env_extension meet_env_functions env extension mh)
    (Join_env.add_env_extension meet_env_functions env extension mh').
Proof.
  intros Hle. exact (add_env_extension_mono mh mh' Hle env extension).
Qed.

Theorem model_join_monotone : model_join_monotone_statement.
Proof.
  intros join_choices join_depth fuel mh mh' cut_after initial_env result
    initial_tenv scoped_envs Hle.
  revert result.
  change
    (option_le
       (model_join_scoped_envs join_choices join_depth fuel mh cut_after
          initial_env initial_tenv scoped_envs)
       (model_join_scoped_envs join_choices join_depth fuel mh' cut_after
          initial_env initial_tenv scoped_envs)).
  unfold model_join_scoped_envs, Join_env.cut_and_n_way_join,
    Join_env.cut_and_n_way_join0,
    Join_env.define_or_eliminate_variables_and_add_equations.
  cbv zeta.
  pose proof
    (fun (env : Meet_env.t) (extension : env_extension) =>
       join_add_env_extension_le mh mh' env extension Hle)
    as Hadd.
  repeat first [ mono_step | solve [ apply Hadd ] ].
Qed.

(* ======================================================================== *)
(* A join that answers less                                                 *)
(* ======================================================================== *)

Theorem join_le_same : join_le_same_statement.
Proof. intros join. split; intros H; exact H. Qed.

Section Step_with_two_joins.

Variable join join' : join_scoped_envs.
Variable choices : meet_choices.
Variable mh mh' : meet_expanded_head.
Hypothesis Hjoin : join_le join join'.
Hypothesis Hle : meet_head_le mh mh'.

Lemma join_call_le (cut_after : Scope.t) (initial_env : Meet_env.t)
    (initial_tenv : Typing_env.t) (scoped_envs : list Typing_env.t) :
  option_le (join mh cut_after initial_env initial_tenv scoped_envs)
    (join' mh' cut_after initial_env initial_tenv scoped_envs).
Proof.
  intros result.
  exact (Hjoin mh mh' cut_after initial_env result initial_tenv scoped_envs
           Hle).
Qed.

Lemma meet_le (env : Meet_env.t) (t1 t2 : flambda_type) :
  option_le (FlambdaMeet.meet mh env t1 t2) (FlambdaMeet.meet mh' env t1 t2).
Proof. apply meet_type_mono, Hle. Qed.

Lemma env_extension_strict_le (env : Meet_env.t)
    (extension : env_extension) :
  option_le (Meet_env.add_env_extension_strict env extension mh)
    (Meet_env.add_env_extension_strict env extension mh').
Proof. apply add_env_extension_strict_mono, Hle. Qed.

Lemma equation_strict_le (env : Meet_env.t) (n : name)
    (ty : flambda_type) :
  option_le (Meet_env.add_equation_strict env n ty mh)
    (Meet_env.add_equation_strict env n ty mh').
Proof. apply add_equation_strict_mono, Hle. Qed.

Hint Resolve join_call_le meet_le env_extension_strict_le
  equation_strict_le : mono.

Lemma meet_disjunction_le {A B : Type}
    (meet_a meet_a' : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (meet_b meet_b' : Meet_env.t -> B -> B -> option (Meet_result.t B))
    (bottom_a : unit -> A) (bottom_b : unit -> B) (initial_env : Meet_env.t)
    (val_a1 : A) (val_b1 : B) (extensions1 : variant_extensions)
    (val_a2 : A) (val_b2 : B) (extensions2 : variant_extensions) :
  (∀ (env : Meet_env.t) (a a' : A),
    option_le (meet_a env a a') (meet_a' env a a')) ->
  (∀ (env : Meet_env.t) (b b' : B),
    option_le (meet_b env b b') (meet_b' env b b')) ->
  option_le
    (meet_disjunction join choices mh meet_a meet_b bottom_a bottom_b
       initial_env val_a1 val_b1 extensions1 val_a2 val_b2 extensions2)
    (meet_disjunction join' choices mh' meet_a' meet_b' bottom_a bottom_b
       initial_env val_a1 val_b1 extensions1 val_a2 val_b2 extensions2).
Proof.
  intros Ha Hb. unfold meet_disjunction. cbv zeta. mono.
Qed.

Lemma meet_row_like_le {lattice shape maps_to row_tag known : Type}
    (meet_maps_to meet_maps_to' :
      Meet_env.t -> maps_to -> maps_to -> option (Meet_result.t maps_to))
    (equal_index subset_index : lattice -> lattice -> bool)
    (union_index : lattice -> lattice -> lattice)
    (meet_shape : shape -> shape -> Or_bottom.t shape)
    (is_empty_map_known : known -> bool)
    (get_singleton_map_known :
      known ->
      option (row_tag * row_like_case lattice shape maps_to env_extension))
    (merge_map_known :
      (row_tag ->
       option
         (Or_unknown.t (row_like_case lattice shape maps_to env_extension)) ->
       option
         (Or_unknown.t (row_like_case lattice shape maps_to env_extension)) ->
       row_like_state ->
       option
         (option
            (Or_unknown.t
               (row_like_case lattice shape maps_to env_extension))
          * row_like_state)) ->
      known -> known -> row_like_state -> option (known * row_like_state))
    (initial_env : Meet_env.t) (known1 known2 : known)
    (other1 other2 :
      Or_bottom.t (row_like_case lattice shape maps_to env_extension)) :
  (∀ (env : Meet_env.t) (a b : maps_to),
    option_le (meet_maps_to env a b) (meet_maps_to' env a b)) ->
  merge_monotone merge_map_known ->
  option_le
    (meet_row_like join choices mh meet_maps_to equal_index subset_index
       union_index meet_shape is_empty_map_known get_singleton_map_known
       merge_map_known initial_env known1 known2 other1 other2)
    (meet_row_like join' choices mh' meet_maps_to' equal_index subset_index
       union_index meet_shape is_empty_map_known get_singleton_map_known
       merge_map_known initial_env known1 known2 other1 other2).
Proof.
  intros Hmaps Hmerge. unfold meet_row_like. cbv zeta.
  destruct (Meet_env.enter_scope initial_env)
    as [[common_scope initial_tenv] base_env].
  apply option_le_bind.
  - apply Hmerge. intros tag case1 case2 state. mono.
  - intros [merged state]. mono.
Qed.

Lemma alias_le (env : Meet_env.t) (s1 s2 : simple) :
  option_le (Meet_env.add_alias env s1 s2 mh)
    (Meet_env.add_alias env s1 s2 mh').
Proof. apply add_alias_mono, Hle. Qed.

Hint Resolve alias_le : mono.

Lemma meet_relation_le (env : Meet_env.t) (var1 var2 : option variable) :
  option_le (meet_relation mh env var1 var2)
    (meet_relation mh' env var1 var2).
Proof. unfold meet_relation. mono. Qed.

Lemma meet_array_of_types_le (env : Meet_env.t)
    (fields1 fields2 : list flambda_type) (length : nat) :
  option_le (meet_array_of_types mh env fields1 fields2 length)
    (meet_array_of_types mh' env fields1 fields2 length).
Proof.
  unfold meet_array_of_types. cbv zeta.
  apply meet_mapping_mono; [ intros; apply meet_le | ].
  intros step step' left right init Hnone Hstep.
  apply fold_left_option_le.
  - intros k. apply Hnone.
  - intros s k. apply Hstep.
Qed.

Lemma meet_int_indexed_product_le (env : Meet_env.t)
    (fields1 fields2 : list flambda_type) :
  option_le (meet_int_indexed_product mh env fields1 fields2)
    (meet_int_indexed_product mh' env fields1 fields2).
Proof.
  unfold meet_int_indexed_product. apply meet_array_of_types_le.
Qed.

Lemma meet_product_function_slot_indexed_le (env : Meet_env.t)
    (components1 components2 : finite_map flambda_type) :
  option_le
    (meet_product_function_slot_indexed mh env components1 components2)
    (meet_product_function_slot_indexed mh' env components1 components2).
Proof.
  unfold meet_product_function_slot_indexed. apply map_meet_mono.
  intros. apply meet_le.
Qed.

Lemma meet_product_value_slot_indexed_le (env : Meet_env.t)
    (components1 components2 : finite_map flambda_type) :
  option_le (meet_product_value_slot_indexed mh env components1 components2)
    (meet_product_value_slot_indexed mh' env components1 components2).
Proof.
  unfold meet_product_value_slot_indexed. apply map_meet_mono.
  intros. apply meet_le.
Qed.

Hint Resolve meet_relation_le meet_int_indexed_product_le
  meet_product_function_slot_indexed_le
  meet_product_value_slot_indexed_le : mono.

Ltac mono' :=
  repeat first [ mono_step | mono_parts | solve [ eauto with mono ] ].

Lemma meet_closures_entry_le (env : Meet_env.t)
    (entry1 entry2 : closures_entry) :
  option_le (meet_closures_entry mh env entry1 entry2)
    (meet_closures_entry mh' env entry1 entry2).
Proof. unfold meet_closures_entry. mono'. Qed.

Hint Resolve meet_closures_entry_le : mono.

Lemma meet_row_like_for_blocks_le (env : Meet_env.t)
    (blocks1 blocks2 : row_like_for_blocks) :
  option_le (meet_row_like_for_blocks join choices mh env blocks1 blocks2)
    (meet_row_like_for_blocks join' choices mh' env blocks1 blocks2).
Proof.
  unfold meet_row_like_for_blocks.
  destruct blocks1 as [known1 other1 alloc_mode1].
  destruct blocks2 as [known2 other2 alloc_mode2]. cbv zeta.
  apply combine_results2_mono; [ | intros; apply option_le_refl ].
  intros env' left right. apply meet_row_like_le.
  - intros. apply meet_int_indexed_product_le.
  - intros f f' k1 k2 state Hf. apply merge_fold_failing_mono. exact Hf.
Qed.

Lemma meet_row_like_for_closures_le (env : Meet_env.t)
    (closures1 closures2 : row_like_for_closures) :
  option_le
    (meet_row_like_for_closures join choices mh env closures1 closures2)
    (meet_row_like_for_closures join' choices mh' env closures1 closures2).
Proof.
  unfold meet_row_like_for_closures.
  destruct closures1 as [known1]. destruct closures2 as [known2]. cbv zeta.
  apply option_le_bind; [ | intros result; apply option_le_refl ].
  apply meet_row_like_le.
  - intros. apply meet_closures_entry_le.
  - intros f f' k1 k2 state Hf. apply merge_fold_failing_mono.
    intros k a b s. mono.
Qed.

Lemma reduce_inverse_relations_le (env : Meet_env.t)
    (naked_immediates : Or_unknown.t (list Z))
    (inverse_relations : list (Relation.t * name)) :
  option_le
    (reduce_inverse_relations choices mh env naked_immediates
       inverse_relations)
    (reduce_inverse_relations choices mh' env naked_immediates
       inverse_relations).
Proof.
  unfold reduce_inverse_relations.
  destruct naked_immediates as [imms | ]; [ | apply option_le_refl ].
  cbv zeta. apply fold_left_option_le.
  - intros k. reflexivity.
  - intros [[env' | ] | ] inverse; mono.
Qed.

Hint Resolve reduce_inverse_relations_le : mono.

Lemma meet_head_of_kind_naked_immediate_le (env : Meet_env.t)
    (t1 t2 : head_of_kind_naked_immediate) :
  option_le (meet_head_of_kind_naked_immediate choices mh env t1 t2)
    (meet_head_of_kind_naked_immediate choices mh' env t1 t2).
Proof. unfold meet_head_of_kind_naked_immediate. cbv zeta. mono. Qed.

Hint Resolve meet_row_like_for_blocks_le meet_row_like_for_closures_le
  meet_head_of_kind_naked_immediate_le : mono.

Lemma meet_variant_le (env : Meet_env.t)
    (is_int1 get_tag1 : option variable)
    (blocks1 : Or_unknown.t row_like_for_blocks)
    (imms1 : Or_unknown.t flambda_type) (is_int2 get_tag2 : option variable)
    (blocks2 : Or_unknown.t row_like_for_blocks)
    (imms2 : Or_unknown.t flambda_type)
    (extensions1 extensions2 : variant_extensions) :
  option_le
    (meet_variant join choices mh env is_int1 get_tag1 blocks1 imms1 is_int2
       get_tag2 blocks2 imms2 extensions1 extensions2)
    (meet_variant join' choices mh' env is_int1 get_tag1 blocks1 imms1 is_int2
       get_tag2 blocks2 imms2 extensions1 extensions2).
Proof.
  unfold meet_variant. cbv zeta.
  apply combine_results2_mono; [ intros; apply meet_relation_le | ].
  intros env' [[[g1 b1] i1] e1] [[[g2 b2] i2] e2].
  apply option_le_map, meet_disjunction_le; intros; mono'.
Qed.

Hint Resolve meet_variant_le : mono.

Lemma meet_head_of_kind_value_non_null_le (env : Meet_env.t)
    (head1 head2 : head_of_kind_value_non_null) :
  option_le (meet_head_of_kind_value_non_null join choices mh env head1 head2)
    (meet_head_of_kind_value_non_null join' choices mh' env head1 head2).
Proof.
  unfold meet_head_of_kind_value_non_null. destruct head1, head2; mono'.
Qed.

Hint Resolve meet_head_of_kind_value_non_null_le : mono.

Lemma meet_head_of_kind_value_le (env : Meet_env.t)
    (head1 head2 : head_of_kind_value) :
  option_le (meet_head_of_kind_value join choices mh env head1 head2)
    (meet_head_of_kind_value join' choices mh' env head1 head2).
Proof.
  unfold meet_head_of_kind_value.
  destruct head1 as [non_null1 is_null1].
  destruct head2 as [non_null2 is_null2].
  cbv zeta. apply option_le_map, meet_disjunction_le; intros; mono'.
Qed.

Hint Resolve meet_head_of_kind_value_le : mono.

Lemma meet_expanded_head0_le (env : Meet_env.t)
    (descr1 descr2 : Expanded_type.head) :
  option_le (meet_expanded_head0 join choices mh env descr1 descr2)
    (meet_expanded_head0 join' choices mh' env descr1 descr2).
Proof. unfold meet_expanded_head0. destruct descr1, descr2; mono'. Qed.

Lemma meet_expanded_head_step_le :
  meet_head_le (meet_expanded_head_step join choices mh)
    (meet_expanded_head_step join' choices mh').
Proof.
  intros env e1 e2. unfold meet_expanded_head_step.
  apply meet_or_unknown_or_bottom_mono. intros.
  apply meet_expanded_head0_le.
Qed.

End Step_with_two_joins.

Theorem meet_step_join_le : meet_step_join_le_statement.
Proof.
  intros join join' choices mh mh' Hjoin Hle.
  exact (meet_expanded_head_step_le join join' choices mh mh' Hjoin Hle).
Qed.

Theorem meet_join_le : meet_join_le_statement.
Proof.
  intros join join' choices fuel Hjoin. induction fuel as [ | fuel IH].
  - intros env e1 e2 result Hresult. discriminate.
  - exact (meet_expanded_head_step_le join join' choices _ _ Hjoin IH).
Qed.

(* ======================================================================== *)
(* The join that checks and the model's join                                *)
(* ======================================================================== *)

Theorem checked_join_le_model : checked_join_le_model_statement.
Proof.
  intros join_choices join_depth fuel mh mh' cut_after initial_env result
    initial_tenv scoped_envs Hle Hchecked.
  apply (model_join_monotone join_choices join_depth fuel mh mh' cut_after
           initial_env result initial_tenv scoped_envs Hle).
  exact (checked_join_answers_as_model join_choices join_depth fuel mh
           cut_after initial_env result initial_tenv scoped_envs Hchecked).
Qed.

(* ======================================================================== *)
(* The two meets                                                            *)
(* ======================================================================== *)

Theorem own_meet_answers_as_checked : own_meet_answers_as_checked_statement.
Proof.
  intros join_choices meet_choices join_depth fuel meet_fuel.
  apply meet_join_le, checked_join_le_model.
Qed.

Theorem own_meet_is_model_meet : own_meet_is_model_meet_statement.
Proof. intros join_choices meet_choices join_depth fuel. reflexivity. Qed.

(* Where the first meet answers less than the second, the second,
   asked only where the first answers, is the first. *)
Lemma where_answers_guard (guard mh : meet_expanded_head) :
  meet_head_le guard mh ->
  ∀ (menv : Meet_env.t) (expanded1 expanded2 : Expanded_type.t),
    where_answers guard mh menv expanded1 expanded2
    = guard menv expanded1 expanded2.
Proof.
  intros Hle menv expanded1 expanded2. unfold where_answers.
  destruct (guard menv expanded1 expanded2) as [result | ] eqn:Hguard;
    [ | reflexivity ].
  exact (Hle menv expanded1 expanded2 result Hguard).
Qed.

(* The two halves of the contract say of a meet only what it answers. *)
Lemma keeps_of_same_answers (mh mh' : meet_expanded_head) :
  (∀ (menv : Meet_env.t) (expanded1 expanded2 : Expanded_type.t),
     mh' menv expanded1 expanded2 = mh menv expanded1 expanded2) ->
  meet_expanded_head_keeps mh ->
  meet_expanded_head_keeps mh'.
Proof.
  intros Hsame Hkeeps menv menv' expanded1 expanded2 r tenv answered Hwf
    Hresult.
  rewrite Hsame in Hresult.
  exact (Hkeeps menv menv' expanded1 expanded2 r Hwf Hresult).
Qed.

Lemma sound_under_of_same_answers (satisfied : run_predicate)
    (mh mh' : meet_expanded_head) :
  (∀ (menv : Meet_env.t) (expanded1 expanded2 : Expanded_type.t),
     mh' menv expanded1 expanded2 = mh menv expanded1 expanded2) ->
  meet_expanded_head_sound_under satisfied mh ->
  meet_expanded_head_sound_under satisfied mh'.
Proof.
  intros Hsame Hsound statics valuation menv expanded1 expanded2 v result
    tenv Hwf Hstatics Hsatisfied Hv1 Hv2 Hresult.
  rewrite Hsame in Hresult.
  exact (Hsound statics valuation menv expanded1 expanded2 v result Hwf
           Hstatics Hsatisfied Hv1 Hv2 Hresult).
Qed.

Theorem own_meet_sound_where_checked_answers
  : own_meet_sound_where_checked_answers_statement.
Proof.
  intros join_depth fuel meet_fuel checked own.
  assert (Hsame :
            ∀ (menv : Meet_env.t) (expanded1 expanded2 : Expanded_type.t),
              where_answers checked own menv expanded1 expanded2
              = checked menv expanded1 expanded2).
  { apply where_answers_guard.
    exact (own_meet_answers_as_checked Join_env.repaired_choices
             repaired_choices join_depth fuel meet_fuel). }
  pose proof (meet_with_checked_join_sound_on join_depth fuel meet_fuel)
    as Hchecked.
  cbv zeta in Hchecked. destruct Hchecked as [Hkeeps Hsound].
  split.
  - exact (keeps_of_same_answers checked (where_answers checked own) Hsame
             Hkeeps).
  - exact (sound_under_of_same_answers (satisfied_on run_admitted) checked
             (where_answers checked own) Hsame Hsound).
Qed.
