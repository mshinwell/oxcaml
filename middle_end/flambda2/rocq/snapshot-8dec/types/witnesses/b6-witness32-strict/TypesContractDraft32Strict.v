(* A DRAFT, in scratch: the witness of the contract of
   TypesContractDraft32Spec.v whose meet makes the compiler's choice at
   [Get_tag].

   Nothing here is in the tree. The file is compiled against the model
   in which a [Get_tag] relation holds only of a block (item B2S; the
   tree overnight-8dec/stream-b/b2/strict-trial/tree), and against the
   copy of TypesContractDraft32Model.v beside it.

   THE IMPLEMENTATION is the model's functions, as in
   TypesContractDraft32Model.v, with these parameters: inside the meet,
   the join that forgets ([forgetful_join], FlambdaMeetExamplesSpec.v)
   and the choices [only_get_tag_of_blocks] (FlambdaMeetChoicesSpec.v):
   the step for [Get_tag] gives the scrutinee the compiler's type
   [blocks_with_these_tags], a variable that the environment knows is
   not defined again, and the variables of a single case are lifted. At
   a join point it is the model's n-way join over the meet of expanded
   types of that meet.

   THE MEANING is [model_meaning] of TypesContractDraft32Model.v:
   [type_satisfied] and strict satisfaction, in which a [Get_tag]
   relation holds only of a block. Every valuation respects every type.

   WHAT IS PROVED, with no premise, for every fuel of the meet, every
   type of identifiers of uses, every test for recovering relations,
   depth and fuel of the join, and every machine width:
   [strict_model_is_a_witness] and
   [strict_model_is_an_unrestricted_witness], the implementation is a
   witness, with the laws that have no domain besides; [strict_laws],
   [strict_slices] and [strict_unrestricted], the laws of the three
   records for the meaning of this file;
   [strict_model_has_the_first_class] and
   [strict_model_has_the_second_class], the laws of the two classes;
   [strict_model_has_the_range_laws], the laws of the range;
   [strict_model_has_the_second_range_laws], the laws of the second
   record of the range, and
   [strict_model_has_law_range_join_one_use], the last of them by its
   name; [strict_model_has_law_kind_returns],
   [strict_model_has_law_machine_width_returns] and
   [strict_model_has_the_laws_of_create_at]; [strict_target_width],
   the width of the meaning; [strict_model_has_the_quiet_slice], the
   laws of the resolver, where every environment is quiet;
   [strict_model_guarded_slices], [strict_model_is_a_guarded_witness],
   [strict_model_has_the_guarded_first_class] and
   [strict_model_has_the_guarded_second_class], the guarded records;
   [strict_model_admits_the_start] and
   [strict_model_join_inputs_exist]. They are proved as the theorems
   of the section [Forgetful] of TypesContractDraft32Model.v are, from
   [model_laws_under_contracts] and the model's theorem
   [only_get_tag_with_forgetful_join] (FlambdaMeetChoicesProofs.v). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetExamplesSpec FlambdaMeetChoicesSpec
  FlambdaMeetChoicesProofs FlambdaJoinEnv FlambdaJoinMeet
  TypesContractDraft32Spec TypesContractDraft32Model.
From OxCamlFlambda2Types Require FlambdaMeetScopesProofs.
Import ListNotations.

(* The choices of the meet: the compiler's at [Get_tag], and the two
   others repaired. *)
Definition strict_choices : meet_choices := only_get_tag_of_blocks.

Section Strict.


Variable fuel : nat.
Variable A : Type.
Variable join_choices : Join_env.choices.
Variable join_depth : nat.
Variable join_fuel : fuels.
Variable target_width : Contract.width.

(* The model's library with, inside the meet, the join that forgets and
   the compiler's choice at [Get_tag], and at a join point the model's
   n-way join over the meet of expanded types of that meet. *)
Definition strict_implementation : Contract.implementation model_calls :=
  model_implementation forgetful_join strict_choices fuel A join_choices
    join_depth join_fuel target_width.

Definition strict_functions : Contract.functions :=
  Contract.graph strict_implementation.

Definition strict_meaning : Contract.meaning strict_functions :=
  model_meaning forgetful_join strict_choices fuel A join_choices
    join_depth join_fuel target_width.

(* The meet of expanded types of that implementation has its two
   contracts. *)
Lemma strict_contracts :
  meet_expanded_head_keeps
    (Meet.meet_expanded_head forgetful_join strict_choices fuel)
  /\ meet_expanded_head_sound
       (Meet.meet_expanded_head forgetful_join strict_choices fuel).
Proof. exact (proj2 (only_get_tag_with_forgetful_join fuel)). Qed.

(* The model's library, with these parameters of its meet, has the laws
   of the three records, for every fuel of the meet, every type of
   identifiers of uses, and every test for recovering relations, depth
   and fuel of the join. *)
Theorem strict_laws
    : Contract.first_slice strict_functions strict_meaning
      /\ Contract.join_slice strict_functions strict_meaning
      /\ Contract.unrestricted_slice strict_functions strict_meaning.
Proof.
  destruct strict_contracts as (Hk & Hs).
  exact (model_laws_under_contracts forgetful_join strict_choices fuel A
           join_choices join_depth join_fuel target_width Hk Hs
           (meet_expanded_head_is_steady forgetful_join strict_choices fuel
              forgetful_join_answers_its_env)
           (HoldsAliasedMeet.answering_join_keeps_aliased forgetful_join
              strict_choices forgetful_join_answers_its_env)
           (PassedOverMeet.answering_join_keeps_passed forgetful_join
              strict_choices eq_refl forgetful_join_answers_its_env)
           eq_refl).
Qed.

(* The laws in their domains, of the meaning of this file. *)
Theorem strict_slices
    : Contract.first_slice strict_functions strict_meaning
      /\ Contract.join_slice strict_functions strict_meaning.
Proof.
  destruct strict_laws as (Hfirst & Hjoin & _).
  exact (conj Hfirst Hjoin).
Qed.

(* The laws with no domain, of the meaning of this file. *)
Theorem strict_unrestricted
    : Contract.unrestricted_slice strict_functions strict_meaning.
Proof. exact (proj2 (proj2 strict_laws)). Qed.

(* So it is a witness of the contract, and a witness that has the laws
   with no domain besides. *)
Theorem strict_model_is_an_unrestricted_witness
    : Contract.unrestricted_witness strict_implementation.
Proof. exists strict_meaning. exact strict_laws. Qed.

Theorem strict_model_is_a_witness : Contract.witness strict_implementation.
Proof.
  exact (Contract.unrestricted_witness_is_a_witness _
           strict_model_is_an_unrestricted_witness).
Qed.

(* The witness has the laws of the first class. *)
Theorem strict_model_has_the_first_class
    : Contract.first_class_slice strict_functions strict_meaning.
Proof.
  exact (Contract.first_class_of_first_slice strict_functions
           strict_meaning (proj1 strict_slices)).
Qed.

(* The witness has the laws of the second class. *)
Theorem strict_model_has_the_second_class
    : Contract.second_class_slice strict_functions strict_meaning.
Proof.
  exact (Contract.second_class_of_slices strict_functions
           strict_meaning (proj1 strict_slices)
           (proj2 strict_slices)).
Qed.

(* Every static environment agrees, so the witness admits the empty
   valuation, in the environment that [create] returns, under every valid
   static environment. *)
Theorem strict_model_admits_the_start (statics : static_env) :
  statics_valid statics ->
  exists te : Typing_env.t,
    Contract.create strict_functions te
    /\ typing_env_satisfied_strictly statics [] te.
Proof.
  intros Hvalid.
  destruct (Contract.something_is_admitted strict_functions
              strict_meaning (proj1 strict_slices) statics Hvalid I)
    as (te & Hte & Hadmits & _).
  exists te. split; [ exact Hte | exact Hadmits ].
Qed.

(* The inputs of the laws of the join exist: an environment that has the
   invariant is a fork, at its scope, of uses that are the fork one scope
   further, with identifiers that differ. *)
Theorem strict_model_join_inputs_exist (fork : Typing_env.t) (ids : list A) :
  typing_env_fits fork ->
  NoDup ids ->
  Contract.join_inputs_fit strict_functions strict_meaning fork
    (Typing_env.current_scope fork)
    (map (fun id => (Typing_env.increment_scope fork, id)) ids).
Proof.
  intros Hfits Hnodup.
  split; [ exact Hfits | ]. split.
  { rewrite map_map. cbn. rewrite map_id. exact Hnodup. }
  intros use id Hin. apply in_map_iff in Hin.
  destruct Hin as (id' & Heq & _). injection Heq as <- <-.
  split;
    [ exact (FlambdaMeetScopesProofs.increment_scope_fits fork Hfits) | ].
  split.
  - intros sym Hsym. exact Hsym.
  - intros n kind ty _ Hfind. exists ty. exact Hfind.
Qed.

(* The guarded records, which are the contract of draft 32: six laws
   have the premise [resolves_nothing] there. The witness has each of
   the six with no premise, so each guarded record is a converse lemma
   of the Spec applied. *)
Theorem strict_model_guarded_slices
    : Contract.guarded_first_slice strict_functions strict_meaning
      /\ Contract.guarded_join_slice strict_functions strict_meaning.
Proof.
  destruct strict_slices as (Hfirst & Hjoin).
  exact (conj (Contract.guarded_of_first_slice _ _ Hfirst)
           (Contract.guarded_of_join_slice _ _ Hjoin)).
Qed.

Theorem strict_model_is_a_guarded_witness
    : Contract.guarded_witness strict_implementation.
Proof.
  exact (Contract.witness_is_guarded _ strict_model_is_a_witness).
Qed.

Theorem strict_model_has_the_guarded_first_class
    : Contract.guarded_first_class_slice strict_functions
        strict_meaning.
Proof.
  exact (Contract.guarded_of_first_class_slice _ _
           strict_model_has_the_first_class).
Qed.

Theorem strict_model_has_the_guarded_second_class
    : Contract.guarded_second_class_slice strict_functions
        strict_meaning.
Proof.
  exact (Contract.guarded_of_second_class_slice _ _
           strict_model_has_the_second_class).
Qed.

(* The meaning of the witness has the premise of the six guarded laws:
   the model has no resolver. So the witness is no evidence for the
   six laws where a resolver answers types. *)
Lemma strict_model_resolves_nothing
    : Contract.resolves_nothing strict_meaning.
Proof. exact I. Qed.

(* The two predicates of the range, of the witness. *)
Definition strict_range_meaning : Contract.range_meaning strict_functions :=
  model_range_meaning forgetful_join strict_choices fuel A join_choices
    join_depth join_fuel target_width.

(* The witness has the laws of the range. *)
Theorem strict_model_has_the_range_laws
    : Contract.range_laws strict_functions strict_meaning
        strict_range_meaning.
Proof.
  exact (model_range_laws forgetful_join strict_choices fuel A join_choices
           join_depth join_fuel target_width).
Qed.

(* The two predicates of the second record of the range, of the
   witness: those with the flag. *)
Definition strict_second_range_meaning
    : Contract.range_meaning strict_functions :=
  model_range_meaning_with forgetful_join strict_choices fuel A
    join_choices join_depth join_fuel target_width true.

(* The witness has the laws of the second record of the range: the
   join that forgets answers the environment that it is given. *)
Theorem strict_model_has_the_second_range_laws
    : Contract.second_range_laws strict_functions strict_meaning
        strict_second_range_meaning.
Proof.
  exact (model_second_range_laws forgetful_join strict_choices fuel A
           join_choices join_depth join_fuel target_width
           forgetful_join_joins_two_of_nothing).
Qed.

(* The law of the range of the join of one use, by its name. *)
Theorem strict_model_has_law_range_join_one_use
    : Contract.law_range_join_one_use_no_domain strict_functions
        strict_meaning strict_second_range_meaning.
Proof.
  exact (Contract.range_join_one_use _ _ _
           strict_model_has_the_second_range_laws).
Qed.

(* [kind] returns for every type. *)
Theorem strict_model_has_law_kind_returns
    : Contract.law_kind_returns strict_functions.
Proof.
  exact (Contract.slice_kind_returns _ _ (proj1 strict_slices)).
Qed.

(* [machine_width] returns for every environment. *)
Theorem strict_model_has_law_machine_width_returns
    : Contract.law_machine_width_returns strict_functions.
Proof.
  exact (Contract.slice_machine_width_returns _ _ (proj1 strict_slices)).
Qed.

(* The two laws of [create_at]: what it answers at the width of the
   meaning, [create] answers, and [machine_width] answers its width for
   that environment. *)
Theorem strict_model_has_the_laws_of_create_at
    : Contract.law_create_at strict_functions strict_meaning
      /\ Contract.law_create_at_width strict_functions.
Proof.
  split.
  - exact (Contract.slice_create_at _ _ (proj1 strict_slices)).
  - exact (Contract.slice_create_at_width _ _ (proj1 strict_slices)).
Qed.

(* The width of that meaning is the width that it was made at. *)
Lemma strict_target_width
    : Contract.target_width strict_meaning = target_width.
Proof. reflexivity. Qed.

(* The resolver of an environment, for that witness, and its laws. *)
Definition strict_resolver_meaning
    : Contract.resolver_meaning strict_functions :=
  model_resolver_meaning forgetful_join strict_choices fuel A join_choices
    join_depth join_fuel target_width.

Theorem strict_model_has_the_quiet_slice
    : Contract.quiet_slice strict_functions strict_meaning
        strict_resolver_meaning.
Proof.
  exact (model_quiet_slice forgetful_join strict_choices fuel A join_choices
           join_depth join_fuel target_width).
Qed.

End Strict.
