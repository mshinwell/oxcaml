(* A DRAFT, in scratch: the witness of the contract of
   TypesContractDraft32Spec.v whose meet joins nothing: one case is cut
   and added; two or more cases are forgotten.

   Nothing here is in the tree. The file is compiled against the model
   in which a [Get_tag] relation holds only of a block, with one
   premise more in the contract of the join inside the meet
   (CutAndAddLaw.v), and against the copy of
   TypesContractDraft32Model.v beside it.

   THE IMPLEMENTATION is the model's functions, as in
   TypesContractDraft32Model.v, with these parameters: inside the meet,
   the join [cut_and_add] (CutAndAdd.v), and any choices that give a
   [Get_tag] scrutinee one of the two types ([get_tag_choice_sound]),
   do not define again a variable that the environment knows, and lift
   the variables of a single case. At a join point it is the model's
   n-way join over the meet of expanded types of that meet.

   THE MEANING is [model_meaning] of TypesContractDraft32Model.v:
   [type_satisfied] and strict satisfaction, in which a [Get_tag]
   relation holds only of a block. Every valuation respects every type.

   WHAT IS PROVED, with no premise more, for every fuel of the meet,
   every type of identifiers of uses, every test for recovering
   relations, depth and fuel of the join, and every machine width:
   [cut_and_add_model_is_a_witness] and
   [cut_and_add_model_is_an_unrestricted_witness], the implementation
   is a witness, with the laws that have no domain besides;
   [cut_and_add_laws], [cut_and_add_slices] and
   [cut_and_add_unrestricted], the laws of the three records for the
   meaning of this file; [cut_and_add_has_law_meet_unrestricted] and
   the six theorems beside it, each law that has no domain by its
   name; [cut_and_add_model_has_the_first_class] and
   [cut_and_add_model_has_the_second_class], the laws of the two
   classes; [cut_and_add_model_has_the_range_laws], the laws of the
   range, and [cut_and_add_has_law_range_these_tagged_immediates],
   [cut_and_add_has_law_range_meet_equals_tagged_immediates] and
   [cut_and_add_has_law_range_prove_equals_tagged_immediates], three
   of them by their names; [cut_and_add_joins_two_of_nothing], this join
   answers the typing environment that it was given where it is given
   two environments ([joins_two_of_nothing], NumbersInRange.v), and so
   [cut_and_add_model_has_the_second_range_laws], the laws of the
   second record of the range, and
   [cut_and_add_has_law_range_join_one_use], the last of them by its
   name; [cut_and_add_has_law_kind_returns],
   [cut_and_add_has_law_machine_width_returns] and
   [cut_and_add_has_the_laws_of_create_at];
   [cut_and_add_target_width], the width of the meaning;
   [cut_and_add_has_the_quiet_slice], the laws of the resolver, where
   every environment is quiet;
   [cut_and_add_model_guarded_slices],
   [cut_and_add_model_is_a_guarded_witness],
   [cut_and_add_model_has_the_guarded_first_class] and
   [cut_and_add_model_has_the_guarded_second_class], the guarded
   records;
   [cut_and_add_model_admits_the_start] and
   [cut_and_add_model_join_inputs_exist]. They are proved from
   [model_laws_under_contracts]: the two contracts of the meet are
   [meet_has_contracts] (CutAndAddLawStrict.v), the third is
   [cut_and_add_meet_steady] (MeetCutAndAdd.v), and what the meet
   keeps is [cut_and_add_keeps_aliased] and [cut_and_add_keeps_passed]
   (MeetCutAndAddKept.v).

   [witness_at_the_compilers_get_tag],
   [guarded_witness_at_the_compilers_get_tag] and
   [witness_at_repaired_choices]
   are the two cases [only_get_tag_of_blocks] (FlambdaMeetChoicesSpec.v)
   and [repaired_choices] (FlambdaMeet.v);
   [unrestricted_witness_at_the_compilers_get_tag],
   [range_laws_at_the_compilers_get_tag],
   [second_range_laws_at_the_compilers_get_tag],
   [range_join_one_use_at_the_compilers_get_tag],
   [kind_returns_at_the_compilers_get_tag],
   [machine_width_returns_at_the_compilers_get_tag] and
   [create_at_laws_at_the_compilers_get_tag] are of the first case. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetChoicesSpec FlambdaJoinEnv FlambdaJoinMeet
  TypesContractDraft32Spec TypesContractDraft32Model CutAndAdd
  CutAndAddLaw CutAndAddLawStrict MeetCutAndAdd MeetCutAndAddKept.
From OxCamlFlambda2Types Require NumbersInRange.
From OxCamlFlambda2Types Require FlambdaMeetScopesProofs.
Import ListNotations.

(* Where it is given two environments, [cut_and_add] answers the
   environment of the meet as it was given. So it has the premise of
   the second record of the range, for any choices. *)
Lemma cut_and_add_joins_two_of_nothing (choices : meet_choices)
    : NumbersInRange.joins_two_of_nothing (cut_and_add choices).
Proof.
  intros mh env result Hjoin. cbn in Hjoin. injection Hjoin as <-.
  reflexivity.
Qed.

Section Cut_and_add.

(* The choices of the meet: any that give a [Get_tag] scrutinee one of
   the two types, do not define a known variable again, and lift the
   variables of a single case. *)
Variable choices : meet_choices.
Hypothesis get_tag : get_tag_choice_sound choices.
Hypothesis define_once : define_again choices = false.
Hypothesis lift : lift_variables_of_single_case choices = true.

Variable fuel : nat.
Variable A : Type.
Variable join_choices : Join_env.choices.
Variable join_depth : nat.
Variable join_fuel : fuels.
Variable target_width : Contract.width.

(* The model's library with, inside the meet, the join [cut_and_add]
   and these choices, and at a join point the model's n-way join over
   the meet of expanded types of that meet. *)
Definition cut_and_add_implementation : Contract.implementation model_calls :=
  model_implementation (cut_and_add choices) choices fuel A join_choices
    join_depth join_fuel target_width.

Definition cut_and_add_functions : Contract.functions :=
  Contract.graph cut_and_add_implementation.

Definition cut_and_add_meaning : Contract.meaning cut_and_add_functions :=
  model_meaning (cut_and_add choices) choices fuel A join_choices
    join_depth join_fuel target_width.

(* The meet of expanded types of that implementation has its two
   contracts. *)
Lemma cut_and_add_contracts :
  meet_expanded_head_keeps
    (Meet.meet_expanded_head (cut_and_add choices) choices fuel)
  /\ meet_expanded_head_sound
       (Meet.meet_expanded_head (cut_and_add choices) choices fuel).
Proof. exact (meet_has_contracts choices get_tag define_once lift fuel). Qed.

(* The model's library, with these parameters of its meet, has the laws
   of the three records, for every fuel of the meet, every type of
   identifiers of uses, and every test for recovering relations, depth
   and fuel of the join. *)
Theorem cut_and_add_laws
    : Contract.first_slice cut_and_add_functions cut_and_add_meaning
      /\ Contract.join_slice cut_and_add_functions cut_and_add_meaning
      /\ Contract.unrestricted_slice cut_and_add_functions cut_and_add_meaning.
Proof.
  destruct cut_and_add_contracts as (Hk & Hs).
  exact (model_laws_under_contracts (cut_and_add choices) choices fuel A
           join_choices join_depth join_fuel target_width Hk Hs
           (cut_and_add_meet_steady choices fuel)
           (cut_and_add_keeps_aliased choices)
           (cut_and_add_keeps_passed choices define_once) define_once).
Qed.

(* The laws in their domains, of the meaning of this file. *)
Theorem cut_and_add_slices
    : Contract.first_slice cut_and_add_functions cut_and_add_meaning
      /\ Contract.join_slice cut_and_add_functions cut_and_add_meaning.
Proof.
  destruct cut_and_add_laws as (Hfirst & Hjoin & _).
  exact (conj Hfirst Hjoin).
Qed.

(* The laws with no domain, of the meaning of this file. *)
Theorem cut_and_add_unrestricted
    : Contract.unrestricted_slice cut_and_add_functions cut_and_add_meaning.
Proof. exact (proj2 (proj2 cut_and_add_laws)). Qed.

(* THE LAWS WITH NO DOMAIN, each by its name: the five laws of the
   values of an equation, of the meet, of the meet that answers bottom,
   of an extension and of the join, and the two laws of the values of
   the relations. *)
Theorem cut_and_add_has_law_add_equation_unrestricted
    : Contract.law_add_equation_unrestricted cut_and_add_functions
        cut_and_add_meaning.
Proof.
  exact (Contract.unrestricted_add_equation _ _
           cut_and_add_unrestricted).
Qed.

Theorem cut_and_add_has_law_meet_unrestricted
    : Contract.law_meet_unrestricted cut_and_add_functions
        cut_and_add_meaning.
Proof.
  exact (Contract.unrestricted_meet _ _
           cut_and_add_unrestricted).
Qed.

Theorem cut_and_add_has_law_meet_bottom_unrestricted
    : Contract.law_meet_bottom_unrestricted cut_and_add_functions
        cut_and_add_meaning.
Proof.
  exact (Contract.unrestricted_meet_bottom _ _
           cut_and_add_unrestricted).
Qed.

Theorem cut_and_add_has_law_add_env_extension_unrestricted
    : Contract.law_add_env_extension_unrestricted cut_and_add_functions
        cut_and_add_meaning.
Proof.
  exact (Contract.unrestricted_add_env_extension _ _
           cut_and_add_unrestricted).
Qed.

Theorem cut_and_add_has_law_join_unrestricted
    : Contract.law_join_unrestricted cut_and_add_functions
        cut_and_add_meaning.
Proof.
  exact (Contract.unrestricted_join _ _
           cut_and_add_unrestricted).
Qed.

Theorem cut_and_add_has_law_add_get_tag_relation
    : Contract.law_add_get_tag_relation cut_and_add_functions
        cut_and_add_meaning.
Proof.
  exact (Contract.unrestricted_add_get_tag_relation _ _
           cut_and_add_unrestricted).
Qed.

Theorem cut_and_add_has_law_add_is_int_relation
    : Contract.law_add_is_int_relation cut_and_add_functions
        cut_and_add_meaning.
Proof.
  exact (Contract.unrestricted_add_is_int_relation _ _
           cut_and_add_unrestricted).
Qed.

(* So it is a witness of the contract, and a witness that has the laws
   with no domain besides. *)
Theorem cut_and_add_model_is_an_unrestricted_witness
    : Contract.unrestricted_witness cut_and_add_implementation.
Proof. exists cut_and_add_meaning. exact cut_and_add_laws. Qed.

Theorem cut_and_add_model_is_a_witness
    : Contract.witness cut_and_add_implementation.
Proof.
  exact (Contract.unrestricted_witness_is_a_witness _
           cut_and_add_model_is_an_unrestricted_witness).
Qed.

(* The witness has the laws of the first class. *)
Theorem cut_and_add_model_has_the_first_class
    : Contract.first_class_slice cut_and_add_functions cut_and_add_meaning.
Proof.
  exact (Contract.first_class_of_first_slice cut_and_add_functions
           cut_and_add_meaning (proj1 cut_and_add_slices)).
Qed.

(* The witness has the laws of the second class. *)
Theorem cut_and_add_model_has_the_second_class
    : Contract.second_class_slice cut_and_add_functions cut_and_add_meaning.
Proof.
  exact (Contract.second_class_of_slices cut_and_add_functions
           cut_and_add_meaning (proj1 cut_and_add_slices)
           (proj2 cut_and_add_slices)).
Qed.

(* Every static environment agrees, so the witness admits the empty
   valuation, in the environment that [create] returns, under every valid
   static environment. *)
Theorem cut_and_add_model_admits_the_start (statics : static_env) :
  statics_valid statics ->
  exists te : Typing_env.t,
    Contract.create cut_and_add_functions te
    /\ typing_env_satisfied_strictly statics [] te.
Proof.
  intros Hvalid.
  destruct (Contract.something_is_admitted cut_and_add_functions
              cut_and_add_meaning (proj1 cut_and_add_slices) statics Hvalid I)
    as (te & Hte & Hadmits & _).
  exists te. split; [ exact Hte | exact Hadmits ].
Qed.

(* The inputs of the laws of the join exist: an environment that has the
   invariant is a fork, at its scope, of uses that are the fork one scope
   further, with identifiers that differ. *)
Theorem cut_and_add_model_join_inputs_exist (fork : Typing_env.t)
    (ids : list A) :
  typing_env_fits fork ->
  NoDup ids ->
  Contract.join_inputs_fit cut_and_add_functions cut_and_add_meaning fork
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
Theorem cut_and_add_model_guarded_slices
    : Contract.guarded_first_slice cut_and_add_functions cut_and_add_meaning
      /\ Contract.guarded_join_slice cut_and_add_functions cut_and_add_meaning.
Proof.
  destruct cut_and_add_slices as (Hfirst & Hjoin).
  exact (conj (Contract.guarded_of_first_slice _ _ Hfirst)
           (Contract.guarded_of_join_slice _ _ Hjoin)).
Qed.

Theorem cut_and_add_model_is_a_guarded_witness
    : Contract.guarded_witness cut_and_add_implementation.
Proof.
  exact (Contract.witness_is_guarded _ cut_and_add_model_is_a_witness).
Qed.

Theorem cut_and_add_model_has_the_guarded_first_class
    : Contract.guarded_first_class_slice cut_and_add_functions
        cut_and_add_meaning.
Proof.
  exact (Contract.guarded_of_first_class_slice _ _
           cut_and_add_model_has_the_first_class).
Qed.

Theorem cut_and_add_model_has_the_guarded_second_class
    : Contract.guarded_second_class_slice cut_and_add_functions
        cut_and_add_meaning.
Proof.
  exact (Contract.guarded_of_second_class_slice _ _
           cut_and_add_model_has_the_second_class).
Qed.

(* The meaning of the witness has the premise of the six guarded laws:
   the model has no resolver. So the witness is no evidence for the
   six laws where a resolver answers types. *)
Lemma cut_and_add_model_resolves_nothing
    : Contract.resolves_nothing cut_and_add_meaning.
Proof. exact I. Qed.

(* The two predicates of the range, of the witness. *)
Definition cut_and_add_range_meaning
    : Contract.range_meaning cut_and_add_functions :=
  model_range_meaning (cut_and_add choices) choices fuel A join_choices
    join_depth join_fuel target_width.

(* The witness has the laws of the range. *)
Theorem cut_and_add_model_has_the_range_laws
    : Contract.range_laws cut_and_add_functions cut_and_add_meaning
        cut_and_add_range_meaning.
Proof.
  exact (model_range_laws (cut_and_add choices) choices fuel A
           join_choices join_depth join_fuel target_width).
Qed.

(* The law of the range of a set of tagged immediates, by its name. *)
Theorem cut_and_add_has_law_range_these_tagged_immediates
    : Contract.law_range_these_tagged_immediates cut_and_add_functions
        cut_and_add_range_meaning.
Proof.
  exact (Contract.range_these_tagged_immediates _ _ _
           cut_and_add_model_has_the_range_laws).
Qed.

(* The laws of the range of the answers of
   [meet_equals_tagged_immediates] and of
   [prove_equals_tagged_immediates], by their names. *)
Theorem cut_and_add_has_law_range_meet_equals_tagged_immediates
    : Contract.law_range_meet_equals_tagged_immediates cut_and_add_functions
        cut_and_add_meaning cut_and_add_range_meaning.
Proof.
  exact (Contract.range_meet_equals_tagged_immediates _ _ _
           cut_and_add_model_has_the_range_laws).
Qed.

Theorem cut_and_add_has_law_range_prove_equals_tagged_immediates
    : Contract.law_range_prove_equals_tagged_immediates
        cut_and_add_functions cut_and_add_meaning cut_and_add_range_meaning.
Proof.
  exact (Contract.range_prove_equals_tagged_immediates _ _ _
           cut_and_add_model_has_the_range_laws).
Qed.

(* The two predicates of the second record of the range, of the
   witness: those with the flag. *)
Definition cut_and_add_second_range_meaning
    : Contract.range_meaning cut_and_add_functions :=
  model_range_meaning_with (cut_and_add choices) choices fuel A
    join_choices join_depth join_fuel target_width true.

(* The witness has the laws of the second record of the range. *)
Theorem cut_and_add_model_has_the_second_range_laws
    : Contract.second_range_laws cut_and_add_functions cut_and_add_meaning
        cut_and_add_second_range_meaning.
Proof.
  exact (model_second_range_laws (cut_and_add choices) choices fuel A
           join_choices join_depth join_fuel target_width
           (cut_and_add_joins_two_of_nothing choices)).
Qed.

(* The law of the range of the join of one use, by its name. *)
Theorem cut_and_add_has_law_range_join_one_use
    : Contract.law_range_join_one_use_no_domain cut_and_add_functions
        cut_and_add_meaning cut_and_add_second_range_meaning.
Proof.
  exact (Contract.range_join_one_use _ _ _
           cut_and_add_model_has_the_second_range_laws).
Qed.

(* [kind] returns for every type. *)
Theorem cut_and_add_has_law_kind_returns
    : Contract.law_kind_returns cut_and_add_functions.
Proof.
  exact (Contract.slice_kind_returns _ _ (proj1 cut_and_add_slices)).
Qed.

(* [machine_width] returns for every environment. *)
Theorem cut_and_add_has_law_machine_width_returns
    : Contract.law_machine_width_returns cut_and_add_functions.
Proof.
  exact (Contract.slice_machine_width_returns _ _
           (proj1 cut_and_add_slices)).
Qed.

(* The two laws of [create_at]: what it answers at the width of the
   meaning, [create] answers, and [machine_width] answers its width for
   that environment. *)
Theorem cut_and_add_has_the_laws_of_create_at
    : Contract.law_create_at cut_and_add_functions cut_and_add_meaning
      /\ Contract.law_create_at_width cut_and_add_functions.
Proof.
  split.
  - exact (Contract.slice_create_at _ _ (proj1 cut_and_add_slices)).
  - exact (Contract.slice_create_at_width _ _ (proj1 cut_and_add_slices)).
Qed.

(* The width of that meaning is the width that it was made at. *)
Lemma cut_and_add_target_width
    : Contract.target_width cut_and_add_meaning = target_width.
Proof. reflexivity. Qed.

(* The resolver of an environment, for that witness, and its laws. *)
Definition cut_and_add_resolver_meaning
    : Contract.resolver_meaning cut_and_add_functions :=
  model_resolver_meaning (cut_and_add choices) choices fuel A join_choices
    join_depth join_fuel target_width.

Theorem cut_and_add_has_the_quiet_slice
    : Contract.quiet_slice cut_and_add_functions cut_and_add_meaning
        cut_and_add_resolver_meaning.
Proof.
  exact (model_quiet_slice (cut_and_add choices) choices fuel A join_choices
           join_depth join_fuel target_width).
Qed.

End Cut_and_add.

(* The two cases. *)
Theorem witness_at_the_compilers_get_tag (fuel : nat) (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (target_width : Contract.width) :
  Contract.witness
    (model_implementation (cut_and_add only_get_tag_of_blocks)
       only_get_tag_of_blocks fuel A join_choices join_depth join_fuel
       target_width).
Proof.
  exact (cut_and_add_model_is_a_witness only_get_tag_of_blocks
           (or_introl eq_refl) eq_refl eq_refl fuel A join_choices join_depth
           join_fuel target_width).
Qed.

(* There it is a witness of the contract of the guarded records. *)
Theorem guarded_witness_at_the_compilers_get_tag (fuel : nat) (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (target_width : Contract.width) :
  Contract.guarded_witness
    (model_implementation (cut_and_add only_get_tag_of_blocks)
       only_get_tag_of_blocks fuel A join_choices join_depth join_fuel
       target_width).
Proof.
  exact (Contract.witness_is_guarded _
           (witness_at_the_compilers_get_tag fuel A join_choices join_depth
              join_fuel target_width)).
Qed.

(* At the compiler's type at [Get_tag] it has the laws with no domain
   besides, and the laws of the range. *)
Theorem unrestricted_witness_at_the_compilers_get_tag (fuel : nat)
    (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (join_fuel : fuels) (target_width : Contract.width) :
  Contract.unrestricted_witness
    (model_implementation (cut_and_add only_get_tag_of_blocks)
       only_get_tag_of_blocks fuel A join_choices join_depth join_fuel
       target_width).
Proof.
  exact (cut_and_add_model_is_an_unrestricted_witness
           only_get_tag_of_blocks (or_introl eq_refl) eq_refl eq_refl fuel
           A join_choices join_depth join_fuel target_width).
Qed.

Theorem range_laws_at_the_compilers_get_tag (fuel : nat) (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (target_width : Contract.width) :
  Contract.range_laws
    (cut_and_add_functions only_get_tag_of_blocks fuel A join_choices
       join_depth join_fuel target_width)
    (cut_and_add_meaning only_get_tag_of_blocks fuel A join_choices
       join_depth join_fuel target_width)
    (cut_and_add_range_meaning only_get_tag_of_blocks fuel A join_choices
       join_depth join_fuel target_width).
Proof.
  exact (cut_and_add_model_has_the_range_laws only_get_tag_of_blocks fuel
           A join_choices join_depth join_fuel target_width).
Qed.

(* At the compiler's type at [Get_tag]: the laws of the second record
   of the range, and [kind] returns. *)
Theorem second_range_laws_at_the_compilers_get_tag (fuel : nat) (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (target_width : Contract.width) :
  Contract.second_range_laws
    (cut_and_add_functions only_get_tag_of_blocks fuel A join_choices
       join_depth join_fuel target_width)
    (cut_and_add_meaning only_get_tag_of_blocks fuel A join_choices
       join_depth join_fuel target_width)
    (cut_and_add_second_range_meaning only_get_tag_of_blocks fuel A
       join_choices join_depth join_fuel target_width).
Proof.
  exact (cut_and_add_model_has_the_second_range_laws only_get_tag_of_blocks
           fuel A join_choices join_depth join_fuel target_width).
Qed.

Theorem kind_returns_at_the_compilers_get_tag (fuel : nat) (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (target_width : Contract.width) :
  Contract.law_kind_returns
    (cut_and_add_functions only_get_tag_of_blocks fuel A join_choices
       join_depth join_fuel target_width).
Proof.
  exact (cut_and_add_has_law_kind_returns only_get_tag_of_blocks
           (or_introl eq_refl) eq_refl eq_refl fuel A join_choices
           join_depth join_fuel target_width).
Qed.

Theorem machine_width_returns_at_the_compilers_get_tag (fuel : nat)
    (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (join_fuel : fuels) (target_width : Contract.width) :
  Contract.law_machine_width_returns
    (cut_and_add_functions only_get_tag_of_blocks fuel A join_choices
       join_depth join_fuel target_width).
Proof.
  exact (cut_and_add_has_law_machine_width_returns only_get_tag_of_blocks
           (or_introl eq_refl) eq_refl eq_refl fuel A join_choices
           join_depth join_fuel target_width).
Qed.

Theorem create_at_laws_at_the_compilers_get_tag (fuel : nat)
    (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (join_fuel : fuels) (target_width : Contract.width) :
  Contract.law_create_at
    (cut_and_add_functions only_get_tag_of_blocks fuel A join_choices
       join_depth join_fuel target_width)
    (cut_and_add_meaning only_get_tag_of_blocks fuel A join_choices
       join_depth join_fuel target_width)
  /\ Contract.law_create_at_width
       (cut_and_add_functions only_get_tag_of_blocks fuel A join_choices
          join_depth join_fuel target_width).
Proof.
  exact (cut_and_add_has_the_laws_of_create_at only_get_tag_of_blocks
           (or_introl eq_refl) eq_refl eq_refl fuel A join_choices
           join_depth join_fuel target_width).
Qed.

Theorem range_join_one_use_at_the_compilers_get_tag (fuel : nat)
    (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (join_fuel : fuels) (target_width : Contract.width) :
  Contract.law_range_join_one_use_no_domain
    (cut_and_add_functions only_get_tag_of_blocks fuel A join_choices
       join_depth join_fuel target_width)
    (cut_and_add_meaning only_get_tag_of_blocks fuel A join_choices
       join_depth join_fuel target_width)
    (cut_and_add_second_range_meaning only_get_tag_of_blocks fuel A
       join_choices join_depth join_fuel target_width).
Proof.
  exact (cut_and_add_has_law_range_join_one_use only_get_tag_of_blocks
           fuel A join_choices join_depth join_fuel target_width).
Qed.

Theorem witness_at_repaired_choices (fuel : nat) (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (target_width : Contract.width) :
  Contract.witness
    (model_implementation (cut_and_add repaired_choices) repaired_choices
       fuel A join_choices join_depth join_fuel target_width).
Proof.
  exact (cut_and_add_model_is_a_witness repaired_choices
           (or_intror eq_refl) eq_refl eq_refl fuel A join_choices join_depth
           join_fuel target_width).
Qed.
