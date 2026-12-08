(* THE LAWS OF THE SECOND CLASS OF DRAFT 32, OF THE MODEL WITH THE N-WAY
   JOIN INSIDE THE MEET, at the choices [only_get_tag_of_blocks]: 99
   of the 104 laws, each with no premise.

   The record [second_class_slice] of TypesContractDraft32Spec.v has
   the 66 laws of [first_class_slice] and 38 laws more. The functions
   are [nway_functions] and the meaning is [nway_meaning]
   (NwayFirstClass.v), for every type of identifiers of uses, test for
   recovering relations, depth and fuel of the join, and width.

   - The 66 laws of the first class:
     [nway_model_has_the_first_class_with_no_premise]
     (NwayFirstClassNoPremise.v).
   - 20 laws: the Model file proves each for every join inside the
     meet.
   - 7 laws: the Model file proves each for a meet of expanded types
     that has [meet_expanded_head_keeps], and the n-way meet has it
     ([nway_keeps], NwayFirstClass.v).
   - 6 laws are proved here. Four say that a call answers the
     environment unchanged, and one part of that is of what is plain,
     where the meaning is not that of the Model file:
     [nway_increment_scope], [nway_bump_current_level_scope],
     [nway_with_code_age_relation], [nway_add_env_extension_empty].
     [nway_untyped_alone]: the model has no variable from the start.
     [nway_add_env_extension]: the domain of the law is the extension
     with no equation.

   FIVE LAWS ARE NOT PROVED HERE (JoinOneUseProved.v proves the last
   three): [law_alias_made], [law_call_keeps_equal],
   [law_join], [law_join_one_use_variables] and
   [law_join_one_use_plain]. [nway_model_has_the_second_class_under_five]
   is the record with those five as its premises. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv
  FlambdaJoinEnv FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetChoicesSpec FlambdaJoinMeet FlambdaJoinMeetSpec
  TypesContractDraft32Spec TypesContractDraft32Model Domain
  NwayFirstClass NwayFirstClassNoPremise.
Import ListNotations.

Section Nway.

(* The parameters of the n-way model, as in NwayFirstClass.v. *)
Variable A : Type.
Variable join_choices : Join_env.choices.
Variable join_depth : nat.
Variable fuel : fuels.
Variable target_width : Contract.width.

Local Abbreviation F :=
  (nway_functions A join_choices join_depth fuel target_width).
Local Abbreviation M :=
  (nway_meaning A join_choices join_depth fuel target_width).
Local Abbreviation F_model :=
  (n_way_functions A join_choices only_get_tag_of_blocks join_depth fuel
     target_width).
Local Abbreviation M_model :=
  (n_way_meaning A join_choices only_get_tag_of_blocks join_depth fuel
     target_width).


(* The model's law, for the n-way join inside the meet. *)
Ltac of_model law :=
  exact (law (nway_join join_choices join_depth fuel) only_get_tag_of_blocks
           (fuel_of_meet fuel) A join_choices join_depth fuel target_width).

(* The same, for a law that the Model file proves of a meet that has
   [meet_expanded_head_keeps]. *)
Ltac of_model_keeps law :=
  exact (law (nway_join join_choices join_depth fuel) only_get_tag_of_blocks
           (fuel_of_meet fuel) A join_choices join_depth fuel target_width
           (nway_keeps join_choices join_depth fuel)).

(* ======================================================================== *)
(* The laws that the Model file proves for every join                       *)
(* ======================================================================== *)

Theorem nway_admits_extended : Contract.law_admits_extended F M.
Proof. of_model model_admits_extended. Qed.

Theorem nway_stored_known : Contract.law_stored_known F M.
Proof. of_model model_stored_known. Qed.

Theorem nway_create_no_variable : Contract.law_create_no_variable F M.
Proof. of_model model_create_no_variable. Qed.

Theorem nway_add_variable_stores : Contract.law_add_variable_stores F M.
Proof. of_model model_add_variable_stores. Qed.

Theorem nway_add_symbol_definition_stores
    : Contract.law_add_symbol_definition_stores F M.
Proof. of_model model_add_symbol_definition_stores. Qed.

Theorem nway_this_naked_immediate : Contract.law_this_naked_immediate F.
Proof. of_model model_this_naked_immediate. Qed.

Theorem nway_add_variable_names : Contract.law_add_variable_names F M.
Proof. of_model model_add_variable_names. Qed.

Theorem nway_add_definitions_of_params
    : Contract.law_add_definitions_of_params F.
Proof. of_model model_add_definitions_of_params. Qed.

Theorem nway_find_params : Contract.law_find_params F.
Proof. of_model model_find_params. Qed.

Theorem nway_get_canonical_simple : Contract.law_get_canonical_simple F M.
Proof. of_model model_get_canonical_simple. Qed.

Theorem nway_get_canonical_simple_in_terms
    : Contract.law_get_canonical_simple_in_terms F M.
Proof. of_model model_get_canonical_simple_in_terms. Qed.

Theorem nway_unknown_returns : Contract.law_unknown_returns F.
Proof. of_model model_unknown_returns. Qed.

Theorem nway_unknown : Contract.law_unknown F M.
Proof. of_model model_unknown. Qed.

Theorem nway_meet_of_alias : Contract.law_meet_of_alias F M.
Proof. of_model model_meet_of_alias. Qed.

Theorem nway_meet_with_alias : Contract.law_meet_with_alias F M.
Proof. of_model model_meet_with_alias. Qed.

Theorem nway_equal_forces : Contract.law_equal_forces F M.
Proof. of_model model_equal_forces. Qed.

Theorem nway_join_answers_analysis : Contract.law_join_answers_analysis F.
Proof. of_model model_join_answers_analysis. Qed.

Theorem nway_joinable : Contract.law_joinable F M.
Proof. of_model model_joinable_holds. Qed.

Theorem nway_kept_defined_at_one_use
    : Contract.law_kept_defined_at_one_use F M.
Proof. of_model model_kept_defined_at_one_use. Qed.

Theorem nway_one_use_reports_nothing : Contract.law_one_use_reports_nothing F.
Proof. of_model model_one_use_reports_nothing. Qed.

(* ======================================================================== *)
(* The laws that the Model file proves of a meet that keeps                 *)
(* ======================================================================== *)

Theorem nway_add_equation_symbols : Contract.law_add_equation_symbols F M.
Proof. of_model_keeps model_add_equation_symbols. Qed.

Theorem nway_meet_names : Contract.law_meet_names F M.
Proof. of_model_keeps model_meet_names. Qed.

Theorem nway_add_env_extension_keeps
    : Contract.law_add_env_extension_keeps F M.
Proof. of_model_keeps model_add_env_extension_keeps. Qed.

Theorem nway_join_keeps : Contract.law_join_keeps F M.
Proof. of_model_keeps model_join_keeps. Qed.

Theorem nway_created_defined_at_uses
    : Contract.law_created_defined_at_uses F M.
Proof. of_model_keeps model_created_defined_at_uses. Qed.

Theorem nway_created_in_terms_at_uses
    : Contract.law_created_in_terms_at_uses F M.
Proof. of_model_keeps model_created_in_terms_at_uses. Qed.

Theorem nway_join_names : Contract.law_join_names F M.
Proof. of_model_keeps model_join_names. Qed.

(* ======================================================================== *)
(* The calls that answer the environment unchanged                          *)
(* ======================================================================== *)

(* The meaning of the Model file, for the same functions. *)
Local Abbreviation M_of_model :=
  (model_meaning (nway_join join_choices join_depth fuel)
     only_get_tag_of_blocks (fuel_of_meet fuel) A join_choices join_depth fuel
     target_width).

(* The two meanings differ in what is plain and what is mild. Of the
   parts of [unchanged], one reads such a field: that the environment
   answered is plain exactly where the environment given is. *)
Lemma unchanged_of_the_model (te te' : Typing_env.t) :
  Contract.unchanged F M_of_model te te' ->
  (plain_env te' = true <-> plain_env te = true) ->
  Contract.unchanged F M te te'.
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _ & H10) Hplain.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 _))))).
  exact (conj H6 (conj H7 (conj H8 (conj Hplain H10)))).
Qed.

(* A new scope has a new level with no equation, and the types of the
   names are those of the environment given. *)
Lemma increment_scope_plain (te : Typing_env.t) :
  plain_env (Typing_env.increment_scope te) = plain_env te.
Proof. reflexivity. Qed.

(* The current level with its scope raised has the equations that it
   had. *)
Lemma bump_current_level_scope_plain (te : Typing_env.t) :
  plain_env (Typing_env.bump_current_level_scope te) = plain_env te.
Proof.
  destruct te as [symbols ages prev current after next min bottom].
  destruct current as [scope level]. reflexivity.
Qed.

Lemma with_code_age_relation_plain (te : Typing_env.t)
    (ages : FlambdaCodeAgeRelation.Code_age_relation.t) :
  plain_env (Typing_env.with_code_age_relation te ages) = plain_env te.
Proof. reflexivity. Qed.

Theorem nway_increment_scope : Contract.law_increment_scope F M.
Proof.
  intros te te' Hfits Hcall.
  pose proof (model_increment_scope (nway_join join_choices join_depth fuel)
                only_get_tag_of_blocks (fuel_of_meet fuel) A join_choices
                join_depth fuel target_width te te' Hfits Hcall) as Hmodel.
  cbn in Hcall. injection Hcall as <-.
  apply (unchanged_of_the_model _ _ Hmodel).
  rewrite increment_scope_plain. reflexivity.
Qed.

Theorem nway_bump_current_level_scope
    : Contract.law_bump_current_level_scope F M.
Proof.
  intros te te' Hfits Hcall.
  pose proof (model_bump_current_level_scope
                (nway_join join_choices join_depth fuel)
                only_get_tag_of_blocks (fuel_of_meet fuel) A join_choices
                join_depth fuel target_width te te' Hfits Hcall) as Hmodel.
  cbn in Hcall. injection Hcall as <-.
  apply (unchanged_of_the_model _ _ Hmodel).
  rewrite bump_current_level_scope_plain. reflexivity.
Qed.

Theorem nway_with_code_age_relation
    : Contract.law_with_code_age_relation F M.
Proof.
  intros te te' ages Hfits Hcall.
  pose proof (model_with_code_age_relation
                (nway_join join_choices join_depth fuel)
                only_get_tag_of_blocks (fuel_of_meet fuel) A join_choices
                join_depth fuel target_width te te' ages Hfits Hcall)
    as Hmodel.
  cbn in Hcall. injection Hcall as <-.
  apply (unchanged_of_the_model _ _ Hmodel).
  rewrite with_code_age_relation_plain. reflexivity.
Qed.

(* The extension with no equation answers the environment that it is
   given. *)
Theorem nway_add_env_extension_empty
    : Contract.law_add_env_extension_empty F M.
Proof.
  intros te te' Hfits Hcall.
  pose proof (model_add_env_extension_empty
                (nway_join join_choices join_depth fuel)
                only_get_tag_of_blocks (fuel_of_meet fuel) A join_choices
                join_depth fuel target_width te te' Hfits Hcall) as Hmodel.
  cbn in Hcall. injection Hcall as <-.
  apply (unchanged_of_the_model _ _ Hmodel). reflexivity.
Qed.

(* ======================================================================== *)
(* Two laws more                                                            *)
(* ======================================================================== *)

(* The model has no variable from the start, so no simple is held
   equal to one. *)
Theorem nway_untyped_alone : Contract.law_untyped_alone F M.
Proof.
  intros te x k _. left. intros y Himported. exact (False_ind _ Himported).
Qed.

(* The domain of the law has the extension with no equation only; its
   answer is the environment given, and the valuation given is
   admitted. *)
Theorem nway_add_env_extension : Contract.law_add_env_extension F M.
Proof.
  intros te te' equations statics valuation Hfits Hdomain _ _ Hadmits Hcall.
  unfold Contract.extension_in_domain in Hdomain. subst equations.
  cbn in Hcall. injection Hcall as <-.
  exists valuation.
  split; [ intros x _; reflexivity | ].
  split; [ exact Hadmits | intros Hvalued; exact Hvalued ].
Qed.

(* ======================================================================== *)
(* The record, under the five laws that are not proved                      *)
(* ======================================================================== *)

Theorem nway_model_has_the_second_class_under_five :
  Contract.law_alias_made F M ->
  Contract.law_call_keeps_equal F M ->
  Contract.law_join F M ->
  Contract.law_join_one_use_variables F M ->
  Contract.law_join_one_use_plain F M ->
  Contract.second_class_slice F M.
Proof.
  intros Halias_made Hkeeps_equal Hjoin Hone_use_variables Hone_use_plain.
  pose proof (nway_model_has_the_first_class_with_no_premise A join_choices
                join_depth fuel target_width) as Hfirst.
  constructor.
  - exact Hfirst.
  - exact nway_admits_extended.
  - exact nway_stored_known.
  - exact nway_create_no_variable.
  - exact nway_add_variable_stores.
  - exact nway_add_symbol_definition_stores.
  - exact nway_add_env_extension_empty.
  - exact (Contract.class_type_simple_in_term_alias _ _ Hfirst).
  - exact nway_this_naked_immediate.
  - exact nway_add_variable_names.
  - exact nway_add_equation_symbols.
  - exact nway_meet_names.
  - exact nway_increment_scope.
  - exact nway_bump_current_level_scope.
  - exact nway_with_code_age_relation.
  - exact nway_add_definitions_of_params.
  - exact nway_find_params.
  - exact nway_add_env_extension.
  - exact nway_add_env_extension_keeps.
  - exact nway_get_canonical_simple.
  - exact nway_get_canonical_simple_in_terms.
  - exact nway_join_answers_analysis.
  - exact Hjoin.
  - exact nway_join_keeps.
  - exact nway_created_defined_at_uses.
  - exact nway_created_in_terms_at_uses.
  - exact nway_join_names.
  - exact nway_joinable.
  - exact nway_kept_defined_at_one_use.
  - exact (Contract.class_in_terms_stored _ _ Hfirst).
  - exact nway_unknown_returns.
  - exact nway_unknown.
  - exact nway_one_use_reports_nothing.
  - exact nway_meet_of_alias.
  - exact nway_meet_with_alias.
  - exact nway_equal_forces.
  - exact Halias_made.
  - exact Hkeeps_equal.
  - exact Hone_use_variables.
  - exact Hone_use_plain.
  - exact nway_untyped_alone.
Qed.

End Nway.
