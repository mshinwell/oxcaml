(* THE MODEL WITH THE N-WAY JOIN INSIDE THE MEET HAS THE FIRST CLASS OF
   DRAFT 32, WITH NO PREMISE, at the choices [only_get_tag_of_blocks].

   [nway_model_has_the_first_class_with_no_premise]: the record
   [first_class_slice] of TypesContractDraft32Spec.v, of the functions
   [nway_functions] and the meaning [nway_meaning] of NwayFirstClass.v,
   for every type of identifiers of uses, test for recovering
   relations, depth and fuel of the join, and width.

   THE FUNCTIONS are those of the Model file: [nway_functions] is
   [n_way_functions] at [only_get_tag_of_blocks]
   ([nway_functions_are_those_of_the_model]). THE MEANING is B2S's
   [nway_meaning]: [n_way_meaning] of the Model file but for three
   fields, what a plain environment, a plain type and a mild type are
   (Domain.v). With [n_way_meaning] every type is plain and mild, so
   the domain of [law_add_equation] and of [law_meet] is every call;
   that is not what is proved here.

   The record follows from three things. B2S's
   NwayFirstClass.v, BinderMeetLaw.v and UntypedEquationLaw.v give it
   under one premise, [law_call_keeps_passed_over] (K). K of the Model
   file's [n_way_meaning] is [n_way_call_keeps_passed_over_at_get_tag_of_blocks]
   (PassedCarriedNWay.v). [nway_call_keeps_passed_over] is K of B2S's
   meaning: the law reads four fields of the meaning, [fits], [knows],
   [joinable] and [passed_over], and the two meanings have the same
   four. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaJoinEnv FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetChoicesSpec FlambdaJoinMeet FlambdaJoinMeetSpec
  TypesContractDraft32Spec TypesContractDraft32Model PassedCarriedNWay
  NwayFirstClass BinderMeetLaw UntypedEquationLaw.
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

(* The functions are those of the Model file. *)
Lemma nway_functions_are_those_of_the_model : F = F_model.
Proof. reflexivity. Qed.

(* The width of the meaning is the width that it was made at. *)
Lemma nway_target_width : Contract.target_width M = target_width.
Proof. reflexivity. Qed.

(* The resolver of an environment, where every environment is quiet,
   and its laws, proved as the Model file proves them of its witness. *)
Definition nway_resolver_meaning : Contract.resolver_meaning F :=
  Contract.Build_resolver_meaning F (fun _ => True).

Theorem nway_quiet_slice : Contract.quiet_slice F M nway_resolver_meaning.
Proof.
  constructor.
  - intros _ te _. exact I.
  - intros te te' _ _ _. exact I.
  - intros te te' _ _. exact I.
  - intros te te' _ _. exact I.
  - intros te te' ages _ _. exact I.
  - intros te n k t _ Hfind.
    exact (nway_find_kind A join_choices join_depth fuel target_width I te n
             k t Hfind).
Qed.

(* A call of B2S's meaning is a call of the meaning of the Model
   file. *)
Lemma call_step_of_the_model (te te' : Typing_env.t) :
  Contract.call_step F M te te' -> Contract.call_step F_model M_model te te'.
Proof.
  intros Hstep.
  destruct Hstep
    as [ te te' x k Hfresh Hadd
       | te te' sym Hadd
       | te te' n t Hadd
       | te te' n scrutinee Hadd
       | te te' n scrutinee Hadd
       | te te' t1 t2 t Hcall
       | te te' equations Hcall
       | te te' cut_after us a Hfit Hcall ].
  - exact (Contract.Step_variable F_model M_model te te' x k Hfresh Hadd).
  - exact (Contract.Step_symbol F_model M_model te te' sym Hadd).
  - exact (Contract.Step_equation F_model M_model te te' n t Hadd).
  - exact (Contract.Step_get_tag F_model M_model te te' n scrutinee Hadd).
  - exact (Contract.Step_is_int F_model M_model te te' n scrutinee Hadd).
  - exact (Contract.Step_meet F_model M_model te te' t1 t2 t Hcall).
  - exact (Contract.Step_extension F_model M_model te te' equations Hcall).
  - exact (Contract.Step_join F_model M_model te te' cut_after us a Hfit
             Hcall).
Qed.

(* K, of B2S's meaning. *)
Theorem nway_call_keeps_passed_over
    : Contract.law_call_keeps_passed_over F M.
Proof.
  intros te te' x Hfits Hstep Hpassed.
  exact (n_way_call_keeps_passed_over_at_get_tag_of_blocks A join_choices
           join_depth fuel target_width te te' x Hfits
           (call_step_of_the_model te te' Hstep) Hpassed).
Qed.

(* THE FIRST CLASS, WITH NO PREMISE. *)
Theorem nway_model_has_the_first_class_with_no_premise
    : Contract.first_class_slice F M.
Proof.
  exact (nway_model_has_the_first_class_under_one A join_choices join_depth
           fuel target_width nway_call_keeps_passed_over).
Qed.

(* The guarded record of the first class, which is the contract of
   draft 32: two of its laws have the premise [resolves_nothing].
   The n-way model has each with no premise, so the record is the
   converse lemma of the Spec applied. *)
Theorem nway_model_has_the_guarded_first_class
    : Contract.guarded_first_class_slice F M.
Proof.
  exact (Contract.guarded_of_first_class_slice _ _
           nway_model_has_the_first_class_with_no_premise).
Qed.

(* The meaning has the premise of the guarded laws: the model has no
   resolver. So the witness is no evidence for those laws where a
   resolver answers types. *)
Lemma nway_resolves_nothing : Contract.resolves_nothing M.
Proof. exact I. Qed.

End Nway.
