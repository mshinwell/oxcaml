(* THE JOIN OF ONE PLAIN USE, OF THE MODEL WITH THE N-WAY JOIN INSIDE
   THE MEET: the statement, and what follows from it.

   THE STATEMENT ([nway_join_of_one_plain_use_statement]). The model's
   join at a join point is given a fork and ONE use, both plain
   ([plain_env], Domain.v), any scope to cut after, any names to
   avoid, any test for recovering relations, any depth, fuels and
   choices of the meet. Where it answers with the n-way join inside
   the meet, its answer is plain, and the same join with THE JOIN THAT
   FORGETS inside the meet gives the same answer: the same
   environment and the same analysis. Nothing else is asked: not the
   invariant, not that the use comes from the fork.

   THE STATEMENT IS NOT PROVED HERE. What is proved here is what
   follows from it, for the functions [nway_functions] and the meaning
   [nway_meaning] of NwayFirstClass.v (draft 32, the choices
   [only_get_tag_of_blocks]):
   - [nway_join_laws_of_the_statement]: the three laws of the join of
     one use that the second class has, [law_join],
     [law_join_one_use_variables] and [law_join_one_use_plain];
   - [nway_model_has_the_second_class_under_the_statement]: the record
     [second_class_slice], under the statement and the two laws
     [law_alias_made] and [law_call_keeps_equal].
   The first comes from the law with no domain of the witness beside
   ([beside_laws]); the second from the Model file's count of the
   variables of an answer, at the witness beside; the third is the
   statement.

   The law of the range for the join of one use does not wait for the
   statement: NwayRangeLaws.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetExamplesSpec FlambdaMeetChoicesSpec FlambdaJoinMeet
  FlambdaJoinEnvSpec FlambdaJoinEnvProofs FlambdaJoinMeetSpec
  TypesContractDraft32Spec TypesContractDraft32Model Domain
  NwayFirstClass NwayFirstClassNoPremise NwaySecondClass.
From OxCamlFlambda2Types Require ChecksPassOneUse.
Import ListNotations.

(* ======================================================================== *)
(* The statement                                                            *)
(* ======================================================================== *)

(* The inputs of a join of one use. *)
Definition one_use_inputs {A : Type} (fork : Typing_env.t)
    (cut_after : Scope.t) (id : A) (use : Typing_env.t) : join_inputs A :=
  {| source := fork; cut_after := cut_after; uses := [(id, use)] |}.

Definition nway_join_of_one_plain_use_statement : Prop :=
  forall (A : Type) (join_choices : Join_env.choices) (choices : meet_choices)
    (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (cut_after : Scope.t) (fork use te' : Typing_env.t) (id : A)
    (a : Analysis.t A),
    plain_env fork = true ->
    plain_env use = true ->
    model_join_with join_choices join_depth fuel
      (Meet.meet_expanded_head
         (model_join_scoped_envs join_choices join_depth fuel) choices
         (fuel_of_meet fuel))
      avoid (one_use_inputs fork cut_after id use)
    = Some (te', a) ->
    plain_env te' = true
    /\ model_join_with join_choices join_depth fuel
         (Meet.meet_expanded_head forgetful_join choices (fuel_of_meet fuel))
         avoid (one_use_inputs fork cut_after id use)
       = Some (te', a).

(* ======================================================================== *)
(* What follows from it                                                     *)
(* ======================================================================== *)

Section Nway.

Variable A : Type.
Variable join_choices : Join_env.choices.
Variable join_depth : nat.
Variable fuel : fuels.
Variable target_width : Contract.width.

Local Abbreviation F :=
  (nway_functions A join_choices join_depth fuel target_width).
Local Abbreviation M :=
  (nway_meaning A join_choices join_depth fuel target_width).
Local Abbreviation F_beside :=
  (beside_functions A join_choices join_depth fuel target_width).
Local Abbreviation M_beside :=
  (beside_meaning A join_choices join_depth fuel target_width).

(* The model's join, with a join inside the meet, answers: the call of
   the contract answers the same. *)
Lemma call_of_join (join : join_scoped_envs) (fork te' : Typing_env.t)
    (cut_after : Scope.t) (us : list (Typing_env.t * A)) (a : Analysis.t A) :
  model_join_with join_choices join_depth fuel
    (Meet.meet_expanded_head join only_get_tag_of_blocks (fuel_of_meet fuel))
    (model_avoid A fork us) (model_join_inputs A fork cut_after us)
  = Some (te', a) ->
  Contract.cut_and_n_way_join
    (model_functions join only_get_tag_of_blocks (fuel_of_meet fuel) A
       join_choices join_depth fuel target_width)
    fork cut_after us (te', Some a).
Proof.
  intros Hjoin. cbn. unfold model_cut_and_n_way_join. rewrite Hjoin.
  reflexivity.
Qed.

(* ---------------------------------------------------------------------- *)
(* The notions of a join that the two meanings share                        *)
(* ---------------------------------------------------------------------- *)

(* As in NwayFirstClass.v: a proof that passes a law of the witness
   beside to the n-way model first says its hypotheses and its goal
   with the witness beside, by these lemmas, so that Rocq does not
   compare the two records of functions. *)

(* The types of the two records of functions are the model's. *)
Ltac join_types :=
  change (Contract.tenv F) with Typing_env.t;
  change (Contract.join_context F) with Scope.t;
  change (Contract.use_id F) with A;
  change (Contract.analysis F) with (Analysis.t A);
  change (Contract.tenv F_beside) with Typing_env.t;
  change (Contract.join_context F_beside) with Scope.t;
  change (Contract.use_id F_beside) with A;
  change (Contract.analysis F_beside) with (Analysis.t A).

Lemma nway_joinable_is_beside :
  @eq (Typing_env.t -> Scope.t -> Typing_env.t -> Prop)
    (@Contract.joinable F M) (@Contract.joinable F_beside M_beside).
Proof.
  change (@Contract.joinable F M) with model_joinable.
  change (@Contract.joinable F_beside M_beside) with model_joinable.
  reflexivity.
Qed.

Lemma nway_join_inputs_fit_is_beside :
  @eq (Typing_env.t -> Scope.t -> list (Typing_env.t * A) -> Prop)
    (Contract.join_inputs_fit F M)
    (Contract.join_inputs_fit F_beside M_beside).
Proof.
  unfold Contract.join_inputs_fit. join_types.
  rewrite (nway_fits_is_beside A join_choices join_depth fuel target_width),
    nway_joinable_is_beside.
  reflexivity.
Qed.

Lemma nway_brought_in_known_is_beside :
  @eq (Typing_env.t -> Typing_env.t -> Typing_env.t ->
       list (Typing_env.t * A) -> Prop)
    (Contract.brought_in_known F M)
    (Contract.brought_in_known F_beside M_beside).
Proof.
  unfold Contract.brought_in_known. join_types.
  rewrite (nway_stores_is_beside A join_choices join_depth fuel
             target_width).
  reflexivity.
Qed.

(* The two functions of an analysis do not read the join inside the
   meet: each is a function of the Model file. *)
Lemma nway_kept_defined_at_uses_is_beside :
  @eq (Typing_env.t -> Scope.t -> list (Typing_env.t * A) -> Analysis.t A ->
       bool -> Prop)
    (Contract.kept_defined_at_uses F) (Contract.kept_defined_at_uses F_beside).
Proof.
  lazy beta iota delta
    [Contract.kept_defined_at_uses Contract.i_kept_defined_at_uses
     nway_functions beside_functions model_functions Contract.graph
     model_implementation].
  reflexivity.
Qed.

Lemma nway_created_at_join_is_beside :
  @eq (Analysis.t A -> list (name * flambda_kind * list (A * simple)) ->
       Prop)
    (Contract.created_at_join F) (Contract.created_at_join F_beside).
Proof.
  lazy beta iota delta
    [Contract.created_at_join Contract.i_created_at_join nway_functions
     beside_functions model_functions Contract.graph model_implementation].
  reflexivity.
Qed.

(* The hypotheses and the goal of the law of the join, said with the
   witness beside. Each lemma is tried once. *)
Ltac join_to_beside :=
  try rewrite nway_join_inputs_fit_is_beside in *;
  try rewrite nway_brought_in_known_is_beside in *;
  try rewrite nway_kept_defined_at_uses_is_beside in *;
  try rewrite nway_created_at_join_is_beside in *;
  try rewrite (nway_admits_is_beside A join_choices join_depth fuel
                 target_width) in *;
  try rewrite (nway_extended_is_beside A join_choices join_depth fuel
                 target_width) in *;
  try rewrite (nway_valued_is_beside A join_choices join_depth fuel
                 target_width) in *.

Section Under_the_statement.

Hypothesis Hstatement : nway_join_of_one_plain_use_statement.

(* A call of the n-way model with one use, where the fork and the use
   are plain: the answer is plain, and it is the answer of the same
   call of the witness beside. *)
Lemma one_use_call_beside (fork te' use : Typing_env.t) (cut_after : Scope.t)
    (id : A) (a : Analysis.t A) :
  plain_env fork = true ->
  plain_env use = true ->
  Contract.cut_and_n_way_join F fork cut_after [(use, id)] (te', Some a) ->
  plain_env te' = true
  /\ Contract.cut_and_n_way_join F_beside fork cut_after [(use, id)]
       (te', Some a).
Proof.
  intros Hfork Huse Hcall.
  pose proof (join_call (nway_join join_choices join_depth fuel)
                only_get_tag_of_blocks (fuel_of_meet fuel) A join_choices
                join_depth fuel target_width fork te' cut_after [(use, id)]
                a Hcall) as Hjoin.
  destruct (Hstatement A join_choices only_get_tag_of_blocks join_depth fuel
              (model_avoid A fork [(use, id)]) cut_after fork use te' id a
              Hfork Huse Hjoin) as [Hplain Hbeside].
  split; [ exact Hplain | ].
  exact (call_of_join forgetful_join fork te' cut_after [(use, id)] a
           Hbeside).
Qed.

(* The domain of the join, of the n-way model: the fork and the one
   use are plain. *)
Lemma domain_plain (fork : Typing_env.t) (us : list (Typing_env.t * A)) :
  Contract.join_in_domain F M fork us ->
  plain_env fork = true
  /\ exists (use : Typing_env.t) (id : A),
       us = [(use, id)] /\ plain_env use = true.
Proof.
  intros (Hfork & use & id & Hus & Huse & _).
  split; [ exact Hfork | ]. exists use, id. split; [ exact Hus | exact Huse ].
Qed.

Theorem nway_join_one_use_plain : Contract.law_join_one_use_plain F M.
Proof.
  unfold Contract.law_join_one_use_plain. join_types.
  intros fork te' use cut_after id a _ Hdomain Hcall.
  destruct (domain_plain fork _ Hdomain)
    as (Hfork & use0 & id0 & Hus & Huse).
  injection Hus as <- <-.
  exact (proj1 (one_use_call_beside fork te' use cut_after id a Hfork Huse
                  Hcall)).
Qed.

Theorem nway_join_one_use_variables
    : Contract.law_join_one_use_variables F M.
Proof.
  unfold Contract.law_join_one_use_variables. join_types.
  intros fork te' use cut_after id a (Hfits & _) Hdomain Hcall.
  destruct (domain_plain fork _ Hdomain)
    as (Hfork & use0 & id0 & Hus & Huse).
  injection Hus as <- <-.
  destruct (one_use_call_beside fork te' use cut_after id a Hfork Huse Hcall)
    as [_ Hbeside].
  pose proof (join_call forgetful_join only_get_tag_of_blocks
                (fuel_of_meet fuel) A join_choices join_depth fuel
                target_width fork te' cut_after [(use, id)] a Hbeside)
    as Hjoin.
  pose proof (ChecksPassOneUse.join_of_one_use_has_no_definition A
                join_choices join_depth fuel
                (Meet.meet_expanded_head forgetful_join
                   only_get_tag_of_blocks (fuel_of_meet fuel))
                (model_avoid A fork [(use, id)])
                (model_join_inputs A fork cut_after [(use, id)]) id use te' a
                eq_refl Hjoin)
    as Hnone.
  pose proof (join_accounted forgetful_join only_get_tag_of_blocks
                (fuel_of_meet fuel) A join_choices join_depth fuel
                target_width (beside_steady fuel) fork te' cut_after
                [(use, id)] a Hfits Hbeside)
    as Haccounted.
  assert (Hvariables :
    forall x : variable,
      Typing_env.mem None te' (Name_var x) = true ->
      Typing_env.mem None fork (Name_var x) = true
      \/ Typing_env.mem None use (Name_var x) = true).
  { intros x Hx. unfold accounted_b in Haccounted.
    pose proof (proj1 (forallb_forall _ _) Haccounted x
                  (proj2 (variables_of_env_knows te' x) Hx))
      as Hone.
    cbv beta in Hone. rewrite Hnone in Hone. cbn in Hone.
    rewrite !orb_false_r in Hone.
    apply orb_true_iff in Hone. exact Hone. }
  split.
  - exact Hvariables.
  - intros x Hx. destruct (Hvariables x Hx) as [Hknown | Hknown].
    + left. exact Hknown.
    + right. left. exact Hknown.
Qed.

(* The law of the values, from the law with no domain of the witness
   beside. *)
Theorem nway_join_law : Contract.law_join F M.
Proof.
  unfold Contract.law_join. join_types.
  intros fork te' use cut_after us id a created statics valuation Hfit
    Hdomain Hcall Htest Hcreated Hin Hbrought Hvalid Hadmits Hadmits_fork
    Hvalued Hvalued_fork.
  destruct (domain_plain fork _ Hdomain)
    as (Hfork & use0 & id0 & -> & Huse).
  destruct Hin as [Heq | []]. injection Heq as -> ->.
  destruct (one_use_call_beside fork te' use cut_after id a Hfork Huse Hcall)
    as [_ Hbeside].
  join_to_beside.
  exact (Contract.unrestricted_join F_beside M_beside
           (proj2 (proj2 (beside_laws A join_choices join_depth fuel
                            target_width)))
           fork te' use cut_after [(use, id)] id a created statics valuation
           Hfit Hbeside Htest Hcreated (or_introl eq_refl) Hbrought Hvalid
           Hadmits Hadmits_fork Hvalued Hvalued_fork).
Qed.

(* The record of the second class, under the statement and the two
   laws of the aliases. *)
Theorem second_class_under_the_statement :
  Contract.law_alias_made F M ->
  Contract.law_call_keeps_equal F M ->
  Contract.second_class_slice F M.
Proof.
  intros Halias_made Hkeeps_equal.
  exact (nway_model_has_the_second_class_under_five A join_choices join_depth
           fuel target_width Halias_made Hkeeps_equal nway_join_law
           nway_join_one_use_variables nway_join_one_use_plain).
Qed.

End Under_the_statement.

End Nway.

(* ======================================================================== *)
(* The statement is enough                                                  *)
(* ======================================================================== *)

Theorem nway_join_laws_of_the_statement (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (target_width : Contract.width) :
  nway_join_of_one_plain_use_statement ->
  Contract.law_join
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width)
  /\ Contract.law_join_one_use_variables
       (nway_functions A join_choices join_depth fuel target_width)
       (nway_meaning A join_choices join_depth fuel target_width)
  /\ Contract.law_join_one_use_plain
       (nway_functions A join_choices join_depth fuel target_width)
       (nway_meaning A join_choices join_depth fuel target_width).
Proof.
  intros Hstatement.
  split; [ | split ].
  - exact (nway_join_law A join_choices join_depth fuel target_width
             Hstatement).
  - exact (nway_join_one_use_variables A join_choices join_depth fuel
             target_width Hstatement).
  - exact (nway_join_one_use_plain A join_choices join_depth fuel
             target_width Hstatement).
Qed.

Theorem nway_model_has_the_second_class_under_the_statement (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (target_width : Contract.width) :
  nway_join_of_one_plain_use_statement ->
  Contract.law_alias_made
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width) ->
  Contract.law_call_keeps_equal
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width) ->
  Contract.second_class_slice
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width).
Proof.
  exact (second_class_under_the_statement A join_choices join_depth fuel
           target_width).
Qed.
