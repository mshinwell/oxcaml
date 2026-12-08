(* THE LAWS OF THE FIRST CLASS, OF THE MODEL WITH THE N-WAY JOIN INSIDE
   THE MEET. A file in scratch. Nothing here is in the tree.

   This copy is B2S's file (overnight-8dec/stream-b/b2/nway-first-class)
   for draft 32: the witness beside takes its laws from the Model file
   of draft 32, and the laws that the record has since draft 18 are
   added, the ten of draft 30 among them. The file is compiled against
   the model in which a [Get_tag] relation holds only of a block, with
   one premise more in the contract of the join inside the meet (the
   tree tmp/B6/e1/tree), against TypesContractDraft32Spec.v and
   TypesContractDraft32Model.v of b6/witness32-strict, and against the
   files of the domain of overnight-8dec/stream-b/b2/
   nway-first-class-wide-29. THE TWO LAWS "the shape is plain" AND
   "[tag_immediate] of an alias type is plain" NEED THAT Domain.v: its
   [flat] has the clause for the immediates that are an alias type.

   THE IMPLEMENTATION ([nway_implementation]) is the model's functions
   with these parameters. Inside the meet: the model's n-way join
   ([model_join_scoped_envs]) and the choices [only_get_tag_of_blocks]
   (the type [blocks_with_these_tags] at [Get_tag], a known variable
   is not defined again, the variables of a single case are lifted).
   At a join point: the model's n-way join. The choices of the join,
   its depth, the fuels, the identifiers of the uses and the machine
   width are any.

   THE MEANING ([nway_meaning]) is [model_meaning] of
   TypesContractDraft32Model.v but for three fields: a type is plain
   if it is [flat], a type is mild if it is [mild], and an environment
   is plain if it is [plain_env] (Domain.v).

   THE WITNESS BESIDE ([beside_functions], [beside_meaning]) has the
   same parameters but for the join inside the meet, which is the join
   that forgets. It has every law, with no domain ([beside_laws]).

   WHAT IS PROVED, with no premise: 59 of the 66 laws of
   [first_class_slice], each under its name here; and the three laws
   [law_add_equation], [law_meet] and [law_meet_bottom] in the part of
   their domain where the environment is plain and the types are plain
   and mild ([nway_add_equation_where_plain], [nway_meet_where_plain],
   [nway_meet_bottom_where_plain]).

   WHAT IS PROVED UNDER PREMISES. [nway_model_has_the_first_class] has
   three premises, and they are what is not proved:
   - [binder_meet_agrees]: where one type is of a binder that states
     nothing, the n-way meet answers what the meet beside answers;
   - [untyped_equation_agrees]: on a variable that the environment has
     given no type, an equation with the n-way meet answers what it
     answers with the meet beside;
   - [law_call_keeps_passed_over] of the n-way model.
   Seven laws rest on them: [law_add_equation], [law_untyped_equation]
   and [law_new_variable_equation] on the second; [law_meet],
   [law_meet_bottom] and [law_meet_binder_states_nothing] on the
   first; [law_call_keeps_passed_over] is the third. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaTypeWellFormedSpec
  FlambdaTypeWellFormedProofs FlambdaTypeAliasKindsSpec
  FlambdaTypeAliasKindsProofs FlambdaTypeCreatorsSpec
  FlambdaTypeCreatorsProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvKindedProofs FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaTypingEnvRefinementSpec
  FlambdaTypingEnvRefinementProofs FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetStepsSpec
  FlambdaMeetStepsProofs FlambdaMeetEnvSpec FlambdaMeetEnvProofs
  FlambdaMeetImmediateProofs FlambdaMeetFuelSpec FlambdaMeetFuelProofs
  FlambdaTypingEnvFitsSpec FlambdaTypingEnvFitsProofs
  FlambdaTypingEnvKeptSpec FlambdaTypingEnvKeptProofs FlambdaProvers
  FlambdaProversSpec FlambdaProversProofs FlambdaMeetKeepsSpec
  FlambdaMeetKeepsProofs FlambdaMeetExamplesSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinEnvProofs
  FlambdaJoinStateSpec FlambdaJoinDefineSpec FlambdaJoinDefineProofs
  FlambdaJoinFitsSpec FlambdaJoinKindsSpec FlambdaJoinMeet
  FlambdaJoinMeetSpec FlambdaJoinMeetProofs FlambdaJoinMeetFitsSpec
  FlambdaJoinMeetFitsProofs FlambdaJoinProofs FlambdaJoinInTermsSpec
  FlambdaJoinInTermsProofs FlambdaJoinStateProofs FlambdaJoinFitsProofs
  FlambdaJoinAddsSpec FlambdaJoinAddsProofs FlambdaJoinKindsProofs
  FlambdaJoinNamesSpec FlambdaJoinNamesProofs FlambdaJoinTypes
  FlambdaJoinTypesSpec FlambdaJoinWellFormedSpec FlambdaJoinWellFormedProofs
  FlambdaJoinEquationNamesSpec FlambdaJoinEquationNamesProofs
  FlambdaJoinRepairSpec FlambdaJoinRepairProofs FlambdaJoinBroughtInSpec
  FlambdaJoinBroughtInProofs FlambdaCodeAgeRelation
  FlambdaTypingEnvCodeAgeSpec FlambdaTypingEnvCodeAgeProofs
  FlambdaMeetScopesProofs FlambdaMeetSatisfiedLaws FlambdaMeetChoicesSpec
  FlambdaMeetChoicesProofs TypesContractDraft32Spec
  TypesContractDraft32Model.
From OxCamlFlambda2Types Require ChecksPassOneUse MeetSteadyInterface1
  MeetEnvSteady MeetStepSteady ChecksPassAccounted HoldsAliased
  HoldsAliasedMeet HoldsAliasedJoin PassedOver MeetStepOnce PassedOverMeet
  PassedOverJoin.
From OxCamlFlambda2Types Require Import
  Domain DomainSim DomainTheorem.
Import ListNotations.

Section Nway.

Variable A : Type.
Variable join_choices : Join_env.choices.
Variable join_depth : nat.
Variable fuel : fuels.
Variable target_width : Contract.width.

(* ======================================================================== *)
(* The implementation, the meaning, and the witness beside                  *)
(* ======================================================================== *)

(* The join inside the meet: the model's n-way join. *)
Definition nway_join : join_scoped_envs :=
  model_join_scoped_envs join_choices join_depth fuel.

Definition nway_implementation : Contract.implementation model_calls :=
  model_implementation nway_join only_get_tag_of_blocks (fuel_of_meet fuel)
    A join_choices join_depth fuel target_width.

Definition nway_functions : Contract.functions :=
  model_functions nway_join only_get_tag_of_blocks (fuel_of_meet fuel) A
    join_choices join_depth fuel target_width.

(* [model_meaning], but for what is plain and what is mild. *)
Definition nway_meaning : Contract.meaning nway_functions :=
  Contract.Build_meaning nway_functions
    type_satisfied
    model_admits
    (fun _ _ _ => True)
    (fun statics _ => statics_valid statics)
    (fun _ => False)
    (fun _ => True)
    typing_env_fits
    type_fits
    (fun te n => Typing_env.mem None te n = true)
    (fun te n k => simple_of_kind te (simple_of_name n) k)
    in_scope_in_terms
    (fun te x => Typing_env.mem None te (Name_var x) = true)
    HoldsAliased.holds_aliased
    PassedOver.passed_over
    (fun te => plain_env te = true)
    (fun t => flat t = true)
    (fun t => mild t = true)
    True
    model_joinable
    target_width.

(* The same functions with the join that forgets inside the meet, and
   the meaning of TypesContractDraft32Model.v. *)
Definition beside_functions : Contract.functions :=
  model_functions forgetful_join only_get_tag_of_blocks (fuel_of_meet fuel)
    A join_choices join_depth fuel target_width.

Definition beside_meaning : Contract.meaning beside_functions :=
  model_meaning forgetful_join only_get_tag_of_blocks (fuel_of_meet fuel) A
    join_choices join_depth fuel target_width.

Theorem beside_laws
    : Contract.first_slice beside_functions beside_meaning
      /\ Contract.join_slice beside_functions beside_meaning
      /\ Contract.unrestricted_slice beside_functions beside_meaning.
Proof.
  destruct (proj2 (only_get_tag_with_forgetful_join (fuel_of_meet fuel)))
    as (Hk & Hs).
  exact (model_laws_under_contracts forgetful_join only_get_tag_of_blocks
           (fuel_of_meet fuel) A join_choices join_depth fuel target_width
           Hk Hs
           (meet_expanded_head_is_steady forgetful_join
              only_get_tag_of_blocks (fuel_of_meet fuel)
              forgetful_join_answers_its_env)
           (HoldsAliasedMeet.answering_join_keeps_aliased forgetful_join
              only_get_tag_of_blocks forgetful_join_answers_its_env)
           (PassedOverMeet.answering_join_keeps_passed forgetful_join
              only_get_tag_of_blocks eq_refl forgetful_join_answers_its_env)
           eq_refl).
Qed.

(* The meet of expanded types of the witness beside brings no variable
   in. *)
Lemma beside_steady :
  MeetSteadyInterface1.meet_steady
    (Meet.meet_expanded_head forgetful_join only_get_tag_of_blocks
       (fuel_of_meet fuel)).
Proof.
  exact (meet_expanded_head_is_steady forgetful_join only_get_tag_of_blocks
           (fuel_of_meet fuel) forgetful_join_answers_its_env).
Qed.

(* The n-way meet of expanded types keeps what its contract
   [meet_expanded_head_keeps] says. *)
Lemma nway_keeps :
  meet_expanded_head_keeps
    (Meet.meet_expanded_head nway_join only_get_tag_of_blocks
       (fuel_of_meet fuel)).
Proof.
  exact (model_meet_expanded_head_keeps join_choices only_get_tag_of_blocks
           join_depth fuel only_get_tag_choice_sound eq_refl eq_refl).
Qed.

(* ======================================================================== *)
(* Where the n-way model answers what the witness beside answers            *)
(* ======================================================================== *)

(* In a plain environment, a meet of a plain type and a mild type. *)
Lemma nway_meet_agrees (te : Typing_env.t) (t1 t2 : flambda_type)
    (answer : Contract.or_bottom (flambda_type * Typing_env.t)) :
  plain_env te = true ->
  (flat t1 = true /\ mild t2 = true) \/ (mild t1 = true /\ flat t2 = true) ->
  Contract.meet nway_functions te t1 t2 answer ->
  Contract.meet beside_functions te t1 t2 answer.
Proof.
  intros Hplain Hdomain Hanswer.
  destruct (meet_call nway_join only_get_tag_of_blocks (fuel_of_meet fuel) A
              join_choices join_depth fuel target_width te t1 t2 answer
              Hanswer) as (r & Hmeet & <-).
  pose proof (model_meet_in_domain join_choices only_get_tag_of_blocks
                join_depth fuel te t1 t2 r Hplain Hdomain Hmeet) as Hbeside.
  cbn. rewrite Hbeside. reflexivity.
Qed.

(* In a plain environment, an equation of a mild type. *)
Lemma nway_add_equation_agrees (te te' : Typing_env.t) (n : name)
    (t : flambda_type) :
  plain_env te = true ->
  mild t = true ->
  Contract.add_equation nway_functions te n t te' ->
  Contract.add_equation beside_functions te n t te'.
Proof.
  intros Hplain Hmild Hadd.
  exact (model_add_equation_in_domain join_choices only_get_tag_of_blocks
           join_depth fuel te te' n t Hplain Hmild Hadd).
Qed.

(* An equation, and a meet, of the witness beside bring no variable
   in. *)
Lemma beside_equation_no_new_variable (te te' : Typing_env.t) (n : name)
    (t : flambda_type) :
  typing_env_fits te ->
  Contract.add_equation beside_functions te n t te' ->
  Contract.no_new_variable nway_functions nway_meaning te te'.
Proof.
  intros Hfits Hadd.
  exact (no_new_variable_holds nway_join only_get_tag_of_blocks
           (fuel_of_meet fuel) A join_choices join_depth fuel target_width
           te te'
           (steady_no_new_variable te te' Hfits
              (MeetEnvSteady.add_equation_steady forgetful_join
                 only_get_tag_of_blocks (fuel_of_meet fuel) beside_steady te
                 te' n t Hadd))).
Qed.

Lemma beside_meet_no_new_variable (te te' : Typing_env.t)
    (t1 t2 t : flambda_type) :
  typing_env_fits te ->
  Contract.meet beside_functions te t1 t2 (Contract.Ok (t, te')) ->
  Contract.no_new_variable nway_functions nway_meaning te te'.
Proof.
  intros Hfits Hanswer.
  destruct (meet_call forgetful_join only_get_tag_of_blocks
              (fuel_of_meet fuel) A join_choices join_depth fuel target_width
              te t1 t2 _ Hanswer) as (r & Hmeet & Hr).
  destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
  injection Hr as <- <-.
  exact (no_new_variable_holds nway_join only_get_tag_of_blocks
           (fuel_of_meet fuel) A join_choices join_depth fuel target_width
           te te''
           (steady_no_new_variable te te'' Hfits
              (MeetEnvSteady.meet_steady_of_types forgetful_join
                 only_get_tag_of_blocks (fuel_of_meet fuel) beside_steady te
                 te'' t1 t2 t' Hmeet))).
Qed.

(* ======================================================================== *)
(* The laws that do not speak of what is plain, for every join              *)
(* ======================================================================== *)

(* The law of TypesContractDraft32Model.v, at the parameters of the
   n-way model. *)
Ltac of_model law :=
  exact (law nway_join only_get_tag_of_blocks (fuel_of_meet fuel) A
           join_choices join_depth fuel target_width).

Theorem nway_start : Contract.law_start nway_functions nway_meaning.
Proof. of_model model_start. Qed.

Theorem nway_create_returns : Contract.law_create_returns nway_functions.
Proof. of_model model_create_returns. Qed.

Theorem nway_create : Contract.law_create nway_functions nway_meaning.
Proof. of_model model_create. Qed.

Theorem nway_bottom : Contract.law_bottom nway_functions nway_meaning.
Proof. of_model model_bottom. Qed.

Theorem nway_alias_type_of
    : Contract.law_alias_type_of nway_functions nway_meaning.
Proof. of_model model_alias_type_of. Qed.

Theorem nway_these_tagged_immediates
    : Contract.law_these_tagged_immediates nway_functions nway_meaning.
Proof. of_model model_these_tagged_immediates. Qed.

Theorem nway_any_tagged_immediate
    : Contract.law_any_tagged_immediate nway_functions nway_meaning.
Proof. of_model model_any_tagged_immediate. Qed.

Theorem nway_these_naked_immediates
    : Contract.law_these_naked_immediates nway_functions nway_meaning.
Proof. of_model model_these_naked_immediates. Qed.

Theorem nway_unknown_with_subkind
    : Contract.law_unknown_with_subkind nway_functions nway_meaning.
Proof. of_model model_unknown_with_subkind. Qed.

Theorem nway_creators_usable
    : Contract.law_creators_usable nway_functions nway_meaning.
Proof. of_model model_creators_usable. Qed.

Theorem nway_more_creators_usable
    : Contract.law_more_creators_usable nway_functions nway_meaning.
Proof. of_model model_more_creators_usable. Qed.

Theorem nway_kind : Contract.law_kind nway_functions nway_meaning.
Proof. of_model model_kind. Qed.

Theorem nway_kind_determined : Contract.law_kind_determined nway_functions.
Proof. of_model model_kind_determined. Qed.

Theorem nway_creators_kind : Contract.law_creators_kind nway_functions.
Proof. of_model model_creators_kind. Qed.

Theorem nway_more_creators_kind
    : Contract.law_more_creators_kind nway_functions.
Proof. of_model model_more_creators_kind. Qed.

Theorem nway_arity_of_list : Contract.law_arity_of_list nway_functions.
Proof. of_model model_arity_of_list. Qed.

Theorem nway_add_variable
    : Contract.law_add_variable nway_functions nway_meaning.
Proof. of_model model_add_variable. Qed.

Theorem nway_add_symbol_definition
    : Contract.law_add_symbol_definition nway_functions nway_meaning.
Proof. of_model model_add_symbol_definition. Qed.

Theorem nway_machine_width
    : Contract.law_machine_width nway_functions nway_meaning.
Proof. of_model model_machine_width. Qed.

Theorem nway_find_kind : Contract.law_find_kind nway_functions nway_meaning.
Proof. of_model model_find_kind. Qed.

Theorem nway_find_kind_stored
    : Contract.law_find_kind_stored nway_functions nway_meaning.
Proof. of_model model_find_kind_stored. Qed.

Theorem nway_in_terms_stored
    : Contract.law_in_terms_stored nway_functions nway_meaning.
Proof. of_model model_in_terms_stored. Qed.

Theorem nway_meet_shape : Contract.law_meet_shape nway_functions.
Proof. of_model model_meet_shape. Qed.

Theorem nway_tagged_immediate_alias_to
    : Contract.law_tagged_immediate_alias_to nway_functions nway_meaning.
Proof. of_model model_tagged_immediate_alias_to. Qed.

Theorem nway_tagged_immediate_alias_to_kind
    : Contract.law_tagged_immediate_alias_to_kind nway_functions.
Proof. of_model model_tagged_immediate_alias_to_kind. Qed.

Theorem nway_tagged_immediate_alias_to_usable
    : Contract.law_tagged_immediate_alias_to_usable nway_functions
        nway_meaning.
Proof. of_model model_tagged_immediate_alias_to_usable. Qed.

Theorem nway_tag_immediate
    : Contract.law_tag_immediate nway_functions nway_meaning.
Proof. of_model model_tag_immediate. Qed.

Theorem nway_tag_immediate_kind
    : Contract.law_tag_immediate_kind nway_functions.
Proof. of_model model_tag_immediate_kind. Qed.

Theorem nway_tag_immediate_usable
    : Contract.law_tag_immediate_usable nway_functions nway_meaning.
Proof. of_model model_tag_immediate_usable. Qed.

(* For this meaning every static environment agrees, as for the
   meaning of the Model file: the model has no other unit. So the
   witness is no evidence for this law. *)
Theorem nway_agree_quiet
    : Contract.law_agree_quiet nway_functions nway_meaning.
Proof. intros _ statics. exact I. Qed.

Theorem nway_type_simple_in_term
    : Contract.law_type_simple_in_term nway_functions nway_meaning.
Proof. of_model model_type_simple_in_term. Qed.

Theorem nway_meet_equals_tagged_immediates
    : Contract.law_meet_equals_tagged_immediates nway_functions nway_meaning.
Proof. of_model model_meet_equals_tagged_immediates. Qed.

Theorem nway_admits_valid_statics
    : Contract.law_admits_valid_statics nway_functions nway_meaning.
Proof. of_model model_admits_valid_statics. Qed.

Theorem nway_in_terms_known
    : Contract.law_in_terms_known nway_functions nway_meaning.
Proof. of_model model_in_terms_known. Qed.

Theorem nway_create_in_terms
    : Contract.law_create_in_terms nway_functions nway_meaning.
Proof. of_model model_create_in_terms. Qed.

Theorem nway_add_variable_in_terms
    : Contract.law_add_variable_in_terms nway_functions nway_meaning.
Proof. of_model model_add_variable_in_terms. Qed.

Theorem nway_add_symbol_definition_in_terms
    : Contract.law_add_symbol_definition_in_terms nway_functions
        nway_meaning.
Proof. of_model model_add_symbol_definition_in_terms. Qed.

Theorem nway_type_simple_in_term_in_terms
    : Contract.law_type_simple_in_term_in_terms nway_functions nway_meaning.
Proof. of_model model_type_simple_in_term_in_terms. Qed.

Theorem nway_passed_over_made
    : Contract.law_passed_over_made nway_functions nway_meaning.
Proof. of_model model_passed_over_made. Qed.

Theorem nway_passed_over_not_answered
    : Contract.law_passed_over_not_answered nway_functions nway_meaning.
Proof. of_model model_passed_over_not_answered. Qed.

Theorem nway_meet_one_kind
    : Contract.law_meet_one_kind nway_functions nway_meaning.
Proof. of_model model_meet_one_kind. Qed.

Theorem nway_meet_ok_one_kind
    : Contract.law_meet_ok_one_kind nway_functions.
Proof. of_model model_meet_ok_one_kind. Qed.

Theorem nway_type_simple_in_term_alias
    : Contract.law_type_simple_in_term_alias nway_functions nway_meaning.
Proof. of_model model_type_simple_in_term_alias. Qed.

Theorem nway_kind_returns : Contract.law_kind_returns nway_functions.
Proof. of_model model_kind_returns. Qed.

Theorem nway_machine_width_returns
    : Contract.law_machine_width_returns nway_functions.
Proof. of_model model_machine_width_returns. Qed.

Theorem nway_create_at
    : Contract.law_create_at nway_functions nway_meaning.
Proof. of_model model_create_at. Qed.

Theorem nway_create_at_width : Contract.law_create_at_width nway_functions.
Proof. of_model model_create_at_width. Qed.

(* ======================================================================== *)
(* The laws of what is kept, from the contract that the n-way meet has      *)
(* ======================================================================== *)

Theorem nway_add_equation_keeps
    : Contract.law_add_equation_keeps nway_functions nway_meaning.
Proof.
  exact (model_add_equation_keeps nway_join only_get_tag_of_blocks
           (fuel_of_meet fuel) A join_choices join_depth fuel target_width
           nway_keeps).
Qed.

Theorem nway_add_equation_in_terms
    : Contract.law_add_equation_in_terms nway_functions nway_meaning.
Proof.
  exact (model_add_equation_in_terms nway_join only_get_tag_of_blocks
           (fuel_of_meet fuel) A join_choices join_depth fuel target_width
           nway_keeps).
Qed.

Theorem nway_meet_in_terms
    : Contract.law_meet_in_terms nway_functions nway_meaning.
Proof.
  exact (model_meet_in_terms nway_join only_get_tag_of_blocks
           (fuel_of_meet fuel) A join_choices join_depth fuel target_width
           nway_keeps).
Qed.

(* The witness beside has this law from the two contracts of its meet.
   Here it is from the model's theorem on what the n-way meet keeps
   ([meet_of_types_keeps], FlambdaMeetKeepsProofs.v). *)
Theorem nway_meet_keeps : Contract.law_meet_keeps nway_functions nway_meaning.
Proof.
  intros te te' t1 t2 t k Hfits Hfits1 Hfits2 Hk1 Hk2 Hanswer.
  cbn in Hk1, Hk2. injection Hk1 as Hk1. injection Hk2 as Hk2.
  destruct (meet_call nway_join only_get_tag_of_blocks (fuel_of_meet fuel) A
              join_choices join_depth fuel target_width te t1 t2 _ Hanswer)
    as (r & Hmeet & Hr).
  destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
  injection Hr as <- <-.
  destruct (meet_of_types_keeps nway_join only_get_tag_of_blocks
              (fuel_of_meet fuel)
              (model_join_scoped_envs_keeps_outright join_choices join_depth
                 fuel)
              only_get_tag_choice_sound eq_refl eq_refl te te'' t1 t2 t'
              (conj Hfits
                 (conj Hfits1 (conj Hfits2 (eq_trans Hk1 (eq_sym Hk2)))))
              Hmeet)
    as (Hfits' & Htype_fits' & Hkind & Hnames).
  split; [ exact Hfits' | ]. split; [ exact Htype_fits' | ].
  split; [ cbn; f_equal; rewrite Hkind; exact Hk1 | exact Hnames ].
Qed.

(* ======================================================================== *)
(* What is plain                                                            *)
(* ======================================================================== *)

Theorem nway_plain_mild : Contract.law_plain_mild nway_functions nway_meaning.
Proof. intros t Hflat. exact (flat_is_mild t Hflat). Qed.

Theorem nway_plain_creators
    : Contract.law_plain_creators nway_functions nway_meaning.
Proof.
  destruct creators_are_flat
    as (Halias & Htagged & Hnaked & Htaggeds & Hnakeds & Hany & Hunknown
        & Hsubkind & Hbottom).
  split; [ intros k s t H; cbn in H; injection H as <-; exact (Halias k s) | ].
  split; [ intros i t H; cbn in H; injection H as <-; exact (Htagged i) | ].
  split; [ intros i t H; cbn in H; injection H as <-; exact (Hnaked i) | ].
  split;
    [ intros imms t H; cbn in H; injection H as <-; exact (Htaggeds imms) | ].
  split;
    [ intros imms t H; cbn in H; injection H as <-; exact (Hnakeds imms) | ].
  split; [ intros t H; cbn in H; injection H as <-; exact Hany | ].
  split; [ intros k t H; cbn in H; injection H as <-; exact (Hunknown k) | ].
  split;
    [ intros w k ps t _ H; cbn in H; injection H as <-; exact (Hsubkind k)
    | ].
  intros k t H. cbn in H. injection H as <-. exact (Hbottom k).
Qed.

(* The shape of a tagged immediate is flat: a variant with no block
   whose immediates are an alias type (the clause of [flat] of the
   Domain.v of this folder). *)
Theorem nway_tagged_immediate_alias_to_plain
    : Contract.law_tagged_immediate_alias_to_plain nway_functions
        nway_meaning.
Proof. intros u t Ht. cbn in Ht. injection Ht as <-. reflexivity. Qed.

(* [tag_immediate] answers for a type of the kind of the naked
   immediates only; of the alias type of a simple of that kind it makes
   a variant with no block whose immediates are that alias type. *)
Theorem nway_tag_immediate_plain
    : Contract.law_tag_immediate_plain nway_functions nway_meaning.
Proof.
  intros k s t tagged Ht Htagged. cbn in Ht. injection Ht as <-.
  destruct (tag_immediate_call nway_join only_get_tag_of_blocks
              (fuel_of_meet fuel) A join_choices join_depth fuel target_width
              _ tagged Htagged)
    as [Hkind ->].
  destruct k as [ | [ ] | | ]; cbn in Hkind; try discriminate Hkind.
  destruct s; reflexivity.
Qed.

Theorem nway_create_plain
    : Contract.law_create_plain nway_functions nway_meaning.
Proof.
  intros _ te H. cbn in H. injection H as <-. exact create_is_plain.
Qed.

Theorem nway_plain_env_kept
    : Contract.law_plain_env_kept nway_functions nway_meaning.
Proof.
  split.
  - intros te te' x k H Hplain. cbn in H. injection H as <-.
    exact (add_variable_definition_keeps_plain te x k Name_mode.normal
             Hplain).
  - intros te te' sym H Hplain. cbn in H. injection H as <-.
    exact (eq_trans (add_symbol_definition_keeps_plain te sym) Hplain).
Qed.

Theorem nway_add_equation_plain
    : Contract.law_add_equation_plain nway_functions nway_meaning.
Proof.
  intros te te' n t k Hfits Hplain _ Hmild _ _ Hadd. split.
  - exact (beside_equation_no_new_variable te te' n t Hfits
             (nway_add_equation_agrees te te' n t Hplain Hmild Hadd)).
  - intros Hflat.
    exact (model_add_equation_keeps_plain join_choices
             only_get_tag_of_blocks join_depth fuel te te' n t Hplain Hflat
             Hadd).
Qed.

Theorem nway_meet_plain : Contract.law_meet_plain nway_functions nway_meaning.
Proof.
  intros te te' t1 t2 t k Hfits Hplain _ _ Hdomain _ _ Hanswer. split.
  - exact (beside_meet_no_new_variable te te' t1 t2 t Hfits
             (nway_meet_agrees te t1 t2 _ Hplain Hdomain Hanswer)).
  - intros Hflat1 Hflat2.
    destruct (meet_call nway_join only_get_tag_of_blocks (fuel_of_meet fuel)
                A join_choices join_depth fuel target_width te t1 t2 _
                Hanswer) as (r & Hmeet & Hr).
    destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
    injection Hr as <- <-.
    exact (model_meet_keeps_plain join_choices only_get_tag_of_blocks
             join_depth fuel te te'' t1 t2 t' Hplain Hflat1 Hflat2 Hmeet).
Qed.

(* ======================================================================== *)
(* The notions that the two meanings share                                  *)
(* ======================================================================== *)

(* The meaning of the n-way model and the meaning beside differ in what
   is plain and what is mild, and in nothing else. Each lemma here says
   that one notion of the contract is the same for both. A proof that
   passes a law of the witness beside to the n-way model rewrites with
   them first ([to_beside]). Without that, each notion of the one
   meaning is set against the same notion of the other, and Rocq
   compares the two records of functions before it unfolds the notion:
   the comparison fails, and it is slow. *)

(* The types of the two records of functions are the model's. *)
Ltac plain_types :=
  change (Contract.ty nway_functions) with flambda_type;
  change (Contract.tenv nway_functions) with Typing_env.t;
  change (Contract.ty beside_functions) with flambda_type;
  change (Contract.tenv beside_functions) with Typing_env.t.

(* Both sides are the field [v] of the meaning. *)
Ltac same_field v :=
  match goal with
  | |- @eq _ ?l ?r => change l with v; change r with v; reflexivity
  end.

Lemma nway_has_type_is_beside :
  @eq (static_env -> env -> value -> flambda_type -> Prop)
    (@Contract.has_type nway_functions nway_meaning)
    (@Contract.has_type beside_functions beside_meaning).
Proof. same_field type_satisfied. Qed.

Lemma nway_admits_is_beside :
  @eq (static_env -> env -> Typing_env.t -> Prop)
    (@Contract.admits nway_functions nway_meaning)
    (@Contract.admits beside_functions beside_meaning).
Proof. same_field model_admits. Qed.

Lemma nway_respected_is_beside :
  @eq (static_env -> env -> flambda_type -> Prop)
    (@Contract.respected nway_functions nway_meaning)
    (@Contract.respected beside_functions beside_meaning).
Proof.
  same_field (fun (_ : static_env) (_ : env) (_ : flambda_type) => True).
Qed.

Lemma nway_fits_is_beside :
  @eq (Typing_env.t -> Prop) (@Contract.fits nway_functions nway_meaning)
    (@Contract.fits beside_functions beside_meaning).
Proof. same_field typing_env_fits. Qed.

Lemma nway_type_fits_is_beside :
  @eq (Typing_env.t -> flambda_type -> Prop)
    (@Contract.type_fits nway_functions nway_meaning)
    (@Contract.type_fits beside_functions beside_meaning).
Proof. same_field type_fits. Qed.

Lemma nway_knows_is_beside :
  @eq (Typing_env.t -> name -> Prop)
    (@Contract.knows nway_functions nway_meaning)
    (@Contract.knows beside_functions beside_meaning).
Proof.
  same_field
    (fun (te : Typing_env.t) (n : name) => Typing_env.mem None te n = true).
Qed.

Lemma nway_stores_is_beside :
  @eq (Typing_env.t -> variable -> Prop)
    (@Contract.stores nway_functions nway_meaning)
    (@Contract.stores beside_functions beside_meaning).
Proof.
  same_field
    (fun (te : Typing_env.t) (x : variable) =>
       Typing_env.mem None te (Name_var x) = true).
Qed.

(* Three notions that the contract defines from those fields. *)
Lemma nway_usable_is_beside :
  @eq (static_env -> env -> Typing_env.t -> flambda_type -> Prop)
    (@Contract.usable nway_functions nway_meaning)
    (@Contract.usable beside_functions beside_meaning).
Proof.
  unfold Contract.usable. plain_types.
  rewrite nway_type_fits_is_beside, nway_respected_is_beside. reflexivity.
Qed.

Lemma nway_extended_is_beside :
  @eq (Typing_env.t -> env -> env -> Prop)
    (@Contract.extended nway_functions nway_meaning)
    (@Contract.extended beside_functions beside_meaning).
Proof.
  unfold Contract.extended. plain_types.
  rewrite nway_knows_is_beside. reflexivity.
Qed.

Lemma nway_valued_is_beside :
  @eq (static_env -> env -> Typing_env.t -> Prop)
    (Contract.valued nway_functions nway_meaning)
    (Contract.valued beside_functions beside_meaning).
Proof.
  unfold Contract.valued. plain_types.
  rewrite nway_stores_is_beside. reflexivity.
Qed.

(* The hypotheses and the goal of a law of the n-way model, said with
   the meaning beside. Each lemma is tried once. The variables of the
   law must have the model's types by then ([plain_types], before they
   are brought in): a variable whose type is a type of the n-way
   record, given to a law of the record beside, makes Rocq compare the
   two records too. *)
Ltac to_beside :=
  try rewrite nway_fits_is_beside in *;
  try rewrite nway_has_type_is_beside in *;
  try rewrite nway_admits_is_beside in *;
  try rewrite nway_respected_is_beside in *;
  try rewrite nway_usable_is_beside in *;
  try rewrite nway_extended_is_beside in *;
  try rewrite nway_valued_is_beside in *.

(* ======================================================================== *)
(* An equation and a meet, where the environment is plain                   *)
(* ======================================================================== *)

(* [law_add_equation], for the second part of its domain only. *)
Theorem nway_add_equation_where_plain :
  forall (te te' : Typing_env.t) (n : name) (t : flambda_type)
    (statics : static_env) (valuation : env) (v : value),
    Contract.fits nway_meaning te ->
    Contract.plain_env nway_meaning te ->
    Contract.mild nway_meaning t ->
    Contract.usable nway_meaning statics valuation te t ->
    statics_valid statics ->
    Contract.admits nway_meaning statics valuation te ->
    Contract.value_of valuation n = Some v ->
    Contract.has_type nway_meaning statics valuation v t ->
    Contract.add_equation nway_functions te n t te' ->
    exists valuation' : env,
      Contract.extended nway_meaning te valuation valuation'
      /\ Contract.admits nway_meaning statics valuation' te'
      /\ (Contract.valued nway_functions nway_meaning statics valuation te ->
          Contract.valued nway_functions nway_meaning statics valuation' te').
Proof.
  intros te te' n t statics valuation v Hfits Hplain Hmild Husable Hvalid
    Hadmits Hvalue Hv Hadd.
  to_beside.
  destruct beside_laws as (_ & _ & [Hequation _ _ _ _ _ _]).
  exact (Hequation te te' n t statics valuation v Hfits Husable Hvalid
           Hadmits Hvalue Hv
           (nway_add_equation_agrees te te' n t Hplain Hmild Hadd)).
Qed.

(* [law_meet], for the first part of its domain only. *)
Theorem nway_meet_where_plain :
  forall (te : Typing_env.t) (t1 t2 : flambda_type)
    (answer : Contract.or_bottom (flambda_type * Typing_env.t))
    (statics : static_env) (valuation : env) (v : value),
    Contract.fits nway_meaning te ->
    Contract.plain_env nway_meaning te ->
    (Contract.plain nway_meaning t1 /\ Contract.mild nway_meaning t2)
    \/ (Contract.mild nway_meaning t1 /\ Contract.plain nway_meaning t2) ->
    Contract.usable nway_meaning statics valuation te t1 ->
    Contract.usable nway_meaning statics valuation te t2 ->
    statics_valid statics ->
    Contract.admits nway_meaning statics valuation te ->
    Contract.has_type nway_meaning statics valuation v t1 ->
    Contract.has_type nway_meaning statics valuation v t2 ->
    Contract.meet nway_functions te t1 t2 answer ->
    exists (t : flambda_type) (te' : Typing_env.t) (valuation' : env),
      answer = Contract.Ok (t, te')
      /\ Contract.extended nway_meaning te valuation valuation'
      /\ Contract.admits nway_meaning statics valuation' te'
      /\ Contract.has_type nway_meaning statics valuation' v t
      /\ Contract.respected nway_meaning statics valuation' t
      /\ (Contract.valued nway_functions nway_meaning statics valuation te ->
          Contract.valued nway_functions nway_meaning statics valuation' te').
Proof.
  intros te t1 t2 answer statics valuation v Hfits Hplain Hdomain Husable1
    Husable2 Hvalid Hadmits Hv1 Hv2 Hanswer.
  to_beside.
  destruct beside_laws as (_ & _ & [_ Hmeet _ _ _ _ _]).
  exact (Hmeet te t1 t2 answer statics valuation v Hfits Husable1 Husable2
           Hvalid Hadmits Hv1 Hv2
           (nway_meet_agrees te t1 t2 answer Hplain Hdomain Hanswer)).
Qed.

(* [law_meet_bottom], for the first part of its domain only. *)
Theorem nway_meet_bottom_where_plain :
  forall (te : Typing_env.t) (t1 t2 : flambda_type) (statics : static_env)
    (valuation : env) (v : value),
    Contract.fits nway_meaning te ->
    Contract.plain_env nway_meaning te ->
    (Contract.plain nway_meaning t1 /\ Contract.mild nway_meaning t2)
    \/ (Contract.mild nway_meaning t1 /\ Contract.plain nway_meaning t2) ->
    Contract.usable nway_meaning statics valuation te t1 ->
    Contract.usable nway_meaning statics valuation te t2 ->
    statics_valid statics ->
    Contract.admits nway_meaning statics valuation te ->
    Contract.meet nway_functions te t1 t2 Contract.Bottom ->
    ~ (Contract.has_type nway_meaning statics valuation v t1
       /\ Contract.has_type nway_meaning statics valuation v t2).
Proof.
  intros te t1 t2 statics valuation v Hfits Hplain Hdomain Husable1 Husable2
    Hvalid Hadmits Hanswer.
  to_beside.
  destruct beside_laws as (_ & _ & [_ _ Hbottom _ _ _ _]).
  exact (Hbottom te t1 t2 statics valuation v Hfits Husable1 Husable2 Hvalid
           Hadmits
           (nway_meet_agrees te t1 t2
              (@Contract.Bottom (flambda_type * Typing_env.t)) Hplain Hdomain
              Hanswer)).
Qed.

(* ======================================================================== *)
(* What is not proved, and the laws that rest on it                         *)
(* ======================================================================== *)

(* Where one type is of a binder that states nothing, the n-way meet
   answers what the meet of the witness beside answers. *)
Definition binder_meet_agrees : Prop :=
  forall (te : Typing_env.t) (t1 t2 : flambda_type)
    (answer : Contract.or_bottom (flambda_type * Typing_env.t)),
    Contract.fits nway_meaning te ->
    Contract.binder_type_of_nothing nway_functions t1
    \/ Contract.binder_type_of_nothing nway_functions t2 ->
    Contract.meet nway_functions te t1 t2 answer ->
    Contract.meet beside_functions te t1 t2 answer.

(* On a variable that the environment has given no type, an equation
   of the n-way model answers what one of the witness beside answers. *)
Definition untyped_equation_agrees : Prop :=
  forall (te te' : Typing_env.t) (x : variable) (k : flambda_kind)
    (t : flambda_type),
    Contract.fits nway_meaning te ->
    Contract.untyped nway_functions nway_meaning te x k ->
    Contract.add_equation nway_functions te (Name_var x) t te' ->
    Contract.add_equation beside_functions te (Name_var x) t te'.

Theorem nway_add_equation :
  untyped_equation_agrees ->
  Contract.law_add_equation nway_functions nway_meaning.
Proof.
  intros Huntyped. unfold Contract.law_add_equation. plain_types.
  intros te te' n t statics valuation v Hfits Hdomain Husable Hvalid
    Hadmits Hvalue Hv Hadd.
  destruct Hdomain as [(x & k & -> & Hx & _) | (Hplain & Hmild)].
  - pose proof (Huntyped te te' x k t Hfits Hx Hadd) as Hbeside.
    to_beside.
    destruct beside_laws as (_ & _ & [Hequation _ _ _ _ _ _]).
    exact (Hequation te te' (Name_var x) t statics valuation v Hfits Husable
             Hvalid Hadmits Hvalue Hv Hbeside).
  - exact (nway_add_equation_where_plain te te' n t statics valuation v Hfits
             Hplain Hmild Husable Hvalid Hadmits Hvalue Hv Hadd).
Qed.

Theorem nway_meet :
  binder_meet_agrees -> Contract.law_meet nway_functions nway_meaning.
Proof.
  intros Hbinder. unfold Contract.law_meet. plain_types.
  intros te t1 t2 answer statics valuation v Hfits Hdomain Husable1
    Husable2 Hvalid Hadmits Hv1 Hv2 Hanswer.
  destruct Hdomain as [(Hplain & Hdomain) | Hof].
  - exact (nway_meet_where_plain te t1 t2 answer statics valuation v Hfits
             Hplain Hdomain Husable1 Husable2 Hvalid Hadmits Hv1 Hv2
             Hanswer).
  - pose proof (Hbinder te t1 t2 answer Hfits Hof Hanswer) as Hbeside.
    to_beside.
    destruct beside_laws as (_ & _ & [_ Hmeet _ _ _ _ _]).
    exact (Hmeet te t1 t2 answer statics valuation v Hfits Husable1 Husable2
             Hvalid Hadmits Hv1 Hv2 Hbeside).
Qed.

Theorem nway_meet_bottom :
  binder_meet_agrees -> Contract.law_meet_bottom nway_functions nway_meaning.
Proof.
  intros Hbinder. unfold Contract.law_meet_bottom. plain_types.
  intros te t1 t2 statics valuation v Hfits Hdomain Husable1 Husable2
    Hvalid Hadmits Hanswer.
  destruct Hdomain as [(Hplain & Hdomain) | Hof].
  - exact (nway_meet_bottom_where_plain te t1 t2 statics valuation v Hfits
             Hplain Hdomain Husable1 Husable2 Hvalid Hadmits Hanswer).
  - pose proof (Hbinder te t1 t2 _ Hfits Hof Hanswer) as Hbeside.
    to_beside.
    destruct beside_laws as (_ & _ & [_ _ Hbottom _ _ _ _]).
    exact (Hbottom te t1 t2 statics valuation v Hfits Husable1 Husable2
             Hvalid Hadmits Hbeside).
Qed.

Theorem nway_meet_binder_states_nothing :
  binder_meet_agrees ->
  Contract.law_meet_binder_states_nothing nway_functions nway_meaning.
Proof.
  intros Hbinder te te' binder other t k Hfits _ _ Hof _ _
    [Hanswer | Hanswer].
  - exact (beside_meet_no_new_variable te te' binder other t Hfits
             (Hbinder te binder other _ Hfits (or_introl Hof) Hanswer)).
  - exact (beside_meet_no_new_variable te te' other binder t Hfits
             (Hbinder te other binder _ Hfits (or_intror Hof) Hanswer)).
Qed.

Theorem nway_untyped_equation :
  untyped_equation_agrees ->
  Contract.law_untyped_equation nway_functions nway_meaning.
Proof.
  intros Huntyped te te' x k t Hfits Hx _ _ Hadd.
  exact (beside_equation_no_new_variable te te' (Name_var x) t Hfits
           (Huntyped te te' x k t Hfits Hx Hadd)).
Qed.

Theorem nway_new_variable_equation :
  untyped_equation_agrees ->
  Contract.law_new_variable_equation nway_functions nway_meaning.
Proof.
  intros Huntyped te te1 te' x k t Hfits Hfresh Hx Htype Hkind Hadd.
  destruct (nway_add_variable te te1 x k empty_static_env []
              (Value_const (Tagged_immediate 0%Z)) Hfits Hfresh Hx)
    as (Hfits1 & _ & Hx_kind & _).
  assert (Huntyped1 : Contract.untyped nway_functions nway_meaning te1 x k)
    by exact (Contract.Untyped_defined nway_functions nway_meaning te te1 x
                k Hfits Hfresh Hx).
  destruct (beside_equation_no_new_variable te1 te' (Name_var x) t Hfits1
              (Huntyped te1 te' x k t Hfits1 Huntyped1 Hadd))
    as (Hknown & Hstored).
  destruct (model_add_variable_names nway_join only_get_tag_of_blocks
              (fuel_of_meet fuel) A join_choices join_depth fuel target_width
              te te1 x k Hx) as (Honly & _).
  split.
  - intros [y | sym] Hn.
    + exact (Honly _ (Hknown y Hn)).
    + exact (Honly _
               (model_add_equation_symbols nway_join only_get_tag_of_blocks
                  (fuel_of_meet fuel) A join_choices join_depth fuel
                  target_width nway_keeps te1 te' (Name_var x) t k Hfits1
                  Htype Hkind Hx_kind Hadd sym Hn)).
  - intros y Hy.
    destruct (Hstored y Hy) as [Hbefore | Himported];
      [ | destruct Himported ].
    destruct (Honly _ Hbefore) as [Heq | Hbefore'].
    + left. injection Heq as ->. reflexivity.
    + right. left. exact Hbefore'.
Qed.

(* The laws of the first class, of the n-way model, under the three
   premises. *)
Theorem nway_model_has_the_first_class :
  binder_meet_agrees ->
  untyped_equation_agrees ->
  Contract.law_call_keeps_passed_over nway_functions nway_meaning ->
  Contract.first_class_slice nway_functions nway_meaning.
Proof.
  intros Hbinder Huntyped Hpassed. constructor.
  - exact nway_start.
  - exact nway_create_returns.
  - exact nway_create.
  - exact nway_bottom.
  - exact nway_alias_type_of.
  - exact nway_these_tagged_immediates.
  - exact nway_any_tagged_immediate.
  - exact nway_these_naked_immediates.
  - exact nway_unknown_with_subkind.
  - exact nway_creators_usable.
  - exact nway_more_creators_usable.
  - exact nway_kind.
  - exact nway_kind_determined.
  - exact nway_creators_kind.
  - exact nway_more_creators_kind.
  - exact nway_arity_of_list.
  - exact nway_add_variable.
  - exact nway_add_symbol_definition.
  - exact nway_machine_width.
  - exact nway_find_kind.
  - exact nway_type_simple_in_term.
  - exact (nway_add_equation Huntyped).
  - exact nway_add_equation_keeps.
  - exact (nway_meet Hbinder).
  - exact (nway_meet_bottom Hbinder).
  - exact nway_meet_keeps.
  - exact nway_meet_equals_tagged_immediates.
  - exact nway_admits_valid_statics.
  - exact nway_in_terms_known.
  - exact nway_create_in_terms.
  - exact nway_add_variable_in_terms.
  - exact nway_add_symbol_definition_in_terms.
  - exact nway_add_equation_in_terms.
  - exact nway_meet_in_terms.
  - exact nway_type_simple_in_term_in_terms.
  - exact (nway_new_variable_equation Huntyped).
  - exact nway_plain_mild.
  - exact nway_plain_creators.
  - exact nway_create_plain.
  - exact nway_plain_env_kept.
  - exact nway_add_equation_plain.
  - exact nway_meet_plain.
  - exact (nway_meet_binder_states_nothing Hbinder).
  - exact (nway_untyped_equation Huntyped).
  - exact nway_passed_over_made.
  - exact Hpassed.
  - exact nway_passed_over_not_answered.
  - exact nway_meet_one_kind.
  - exact nway_meet_ok_one_kind.
  - exact nway_type_simple_in_term_alias.
  - exact nway_kind_returns.
  - exact nway_machine_width_returns.
  - exact nway_create_at.
  - exact nway_create_at_width.
  - exact nway_find_kind_stored.
  - exact nway_in_terms_stored.
  - exact nway_meet_shape.
  - exact nway_tagged_immediate_alias_to.
  - exact nway_tagged_immediate_alias_to_kind.
  - exact nway_tagged_immediate_alias_to_usable.
  - exact nway_tagged_immediate_alias_to_plain.
  - exact nway_tag_immediate.
  - exact nway_tag_immediate_kind.
  - exact nway_tag_immediate_usable.
  - exact nway_tag_immediate_plain.
  - exact nway_agree_quiet.
Qed.

End Nway.
