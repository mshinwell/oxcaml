(* The second premise of the first class on the n-way meet is proved,
   on draft 32.

   This copy is B2S's file (overnight-8dec/stream-b/b2/untyped-equation)
   for draft 32 of the contract of the types, beside the copies of
   NwayFirstClass.v and BinderMeetLaw.v: the model with the strict
   Get_tag. It is not in the tree. It follows no file of the compiler.
   The first three sections are B2S's text. The last is new: in draft
   29 the third rule of [Contract.untyped] asks that the variable that
   is given the alias type has itself been given no type, which is the
   premise that B2S's [untyped_in_turn] added to the rule of draft 18.
   So B2S's proof for [untyped_in_turn] is here a proof for
   [Contract.untyped], and the fact that B2S's file left open is not
   needed.

   The premise, [untyped_equation_agrees], says: on a variable that
   the environment has given no type ([Contract.untyped]), an equation
   of the n-way model answers what one of the witness beside (the join
   that forgets) answers. Here, with UntypedEquation.v:
   - [nway_new_variable_equation_with_no_premise]:
     [law_new_variable_equation] holds of the n-way model. It needs
     only a variable that was just defined;
   - [untyped_still]: a variable that the environment has given no
     type is untouched, and the aliases are consistent;
   - [nway_untyped_equation_agrees]: THE PREMISE HOLDS;
   - [nway_add_equation_with_no_premise] and
     [nway_untyped_equation_with_no_premise]: the two laws that rested
     on it;
   - [nway_model_has_the_first_class_under_one]: the laws of the first
     class under the one premise that is left,
     [law_call_keeps_passed_over]. *)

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

From OxCamlFlambda2Types Require Import NwayFirstClass BinderMeet
  BinderMeetLaw UntypedEquation.
Import ListNotations.

(* The aliases of the environment are consistent, and the variable is
   untouched. *)
Definition still (te : Typing_env.t) (x : variable) (k : flambda_kind)
    : Prop :=
  aliases_consistent (Typing_env.aliases te) /\ untouched te x k.

(* The aliases of an environment that has the invariant are
   consistent. *)
Lemma fits_consistent (te : Typing_env.t) :
  typing_env_fits te -> aliases_consistent (Typing_env.aliases te).
Proof.
  intros ((Hwf & _) & _).
  pose proof (proj1 (typing_env_well_formed_iff te) Hwf) as Hconditions.
  destruct Hconditions as (_ & _ & Hconsistent & _). exact Hconsistent.
Qed.

Lemma alias_type_of_alias (k : flambda_kind) (a : simple) :
  get_alias_opt (alias_type_of k a) = Some a.
Proof. destruct k as [ | [ ] | | ]; reflexivity. Qed.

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
Local Abbreviation F_beside :=
  (beside_functions A join_choices join_depth fuel target_width).

(* ======================================================================== *)
(* Where the n-way model answers what the witness beside answers            *)
(* ======================================================================== *)

Theorem still_equation_agrees (te te' : Typing_env.t) (x : variable)
    (k : flambda_kind) (t : flambda_type) :
  still te x k ->
  Contract.add_equation F te (Name_var x) t te' ->
  Contract.add_equation F_beside te (Name_var x) t te'.
Proof.
  intros [Hconsistent Hx] Hadd.
  exact (proj1 (equation_on_untouched _ forgetful_join _ _ te te' x k t
                  Hconsistent Hx Hadd)).
Qed.

(* A variable that was just defined, on an environment that has the
   invariant and did not know it. *)
Lemma defined_still (before te : Typing_env.t) (x : variable)
    (k : flambda_kind) :
  Contract.fits M before ->
  ~ Contract.knows M before (Name_var x) ->
  Contract.add_variable F before x k te ->
  still te x k.
Proof.
  intros Hfits Hfresh Hx.
  change (Some (Typing_env.add_variable_definition before x k
                  Name_mode.normal)
          = Some te) in Hx.
  injection Hx as <-.
  change (typing_env_fits before) in Hfits.
  change (~ Typing_env.mem None before (Name_var x) = true) in Hfresh.
  split.
  - exact (fits_consistent before Hfits).
  - apply defined_is_untouched.
    + destruct Hfits as ((Hwf & _) & _). exact Hwf.
    + destruct (Typing_env.mem None before (Name_var x));
        [ exfalso; exact (Hfresh eq_refl) | reflexivity ].
Qed.

(* Another variable is defined. *)
Lemma other_defined_still (te te' : Typing_env.t) (x y : variable)
    (k k' : flambda_kind) :
  still te x k ->
  y <> x ->
  Contract.add_variable F te y k' te' ->
  still te' x k.
Proof.
  intros [Hconsistent Hx] Hne Hy.
  change (Some (Typing_env.add_variable_definition te y k' Name_mode.normal)
          = Some te') in Hy.
  injection Hy as <-.
  split; [ exact Hconsistent | ].
  exact (other_defined_keeps_untouched te x y k k' _ Hx Hne).
Qed.

(* ======================================================================== *)
(* The law that needs only a variable just defined                          *)
(* ======================================================================== *)

Theorem nway_new_variable_equation_with_no_premise
    : Contract.law_new_variable_equation F M.
Proof.
  intros te te1 te' x k t Hfits Hfresh Hx Htype Hkind Hadd.
  destruct (nway_add_variable A join_choices join_depth fuel target_width te
              te1 x k empty_static_env []
              (Value_const (Tagged_immediate 0%Z)) Hfits Hfresh Hx)
    as (Hfits1 & _ & Hx_kind & _).
  destruct (beside_equation_no_new_variable A join_choices join_depth fuel
              target_width te1 te' (Name_var x) t Hfits1
              (still_equation_agrees te1 te' x k t
                 (defined_still te te1 x k Hfits Hfresh Hx) Hadd))
    as (Hknown & Hstored).
  destruct (model_add_variable_names
              (nway_join join_choices join_depth fuel)
              only_get_tag_of_blocks (fuel_of_meet fuel) A join_choices
              join_depth fuel target_width te te1 x k Hx) as (Honly & _).
  split.
  - intros [y | sym] Hn.
    + exact (Honly _ (Hknown y Hn)).
    + exact (Honly _
               (model_add_equation_symbols
                  (nway_join join_choices join_depth fuel)
                  only_get_tag_of_blocks (fuel_of_meet fuel) A join_choices
                  join_depth fuel target_width
                  (nway_keeps join_choices join_depth fuel) te1 te'
                  (Name_var x) t k Hfits1 Htype Hkind Hx_kind Hadd sym Hn)).
  - intros y Hy.
    destruct (Hstored y Hy) as [Hbefore | Himported];
      [ | destruct Himported ].
    destruct (Honly _ Hbefore) as [Heq | Hbefore'].
    + left. injection Heq as ->. reflexivity.
    + right. left. exact Hbefore'.
Qed.

(* ======================================================================== *)
(* The premise                                                              *)
(* ======================================================================== *)

(* A variable that the environment has given no type is untouched, and
   the aliases are consistent. In the third rule of [Contract.untyped]
   the variable that is given the alias type has itself been given no
   type, so the equation of that rule is on an untouched variable, and
   it leaves every other untouched variable as it is
   ([equation_on_untouched]). *)
Theorem untyped_still (te : Typing_env.t) (x : variable)
    (k : flambda_kind) :
  Contract.untyped F M te x k -> still te x k.
Proof.
  induction 1
    as [before te x k Hfits Hfresh Hx
       | te te' x y k k' _ IH Hne Hy
       | te te' x y k k' a t _ IHx _ IHy Hne Ha Ht Hadd].
  - exact (defined_still before te x k Hfits Hfresh Hx).
  - exact (other_defined_still te te' x y k k' IH Hne Hy).
  - destruct IHx as [Hconsistent Hxu]. destruct IHy as [_ Hyu].
    change (Some (alias_type_of k' a) = Some t) in Ht.
    injection Ht as <-.
    destruct (equation_on_untouched _ forgetful_join _ _ te te' y k' _
                Hconsistent Hyu Hadd) as [_ [Hconsistent' Hframe]].
    split; [ exact Hconsistent' | ].
    apply (Hframe x k Hxu); [ intros Heq; exact (Hne (eq_sym Heq)) | ].
    rewrite alias_type_of_alias. intros Heq. injection Heq as Heq.
    exact (Ha Heq).
Qed.

(* THE PREMISE HOLDS. *)
Theorem nway_untyped_equation_agrees
    : untyped_equation_agrees A join_choices join_depth fuel target_width.
Proof.
  intros te te' x k t _ Hx Hadd.
  exact (still_equation_agrees te te' x k t (untyped_still te x k Hx) Hadd).
Qed.

(* The two laws that rested on it. *)
Theorem nway_add_equation_with_no_premise : Contract.law_add_equation F M.
Proof.
  exact (nway_add_equation A join_choices join_depth fuel target_width
           nway_untyped_equation_agrees).
Qed.

Theorem nway_untyped_equation_with_no_premise
    : Contract.law_untyped_equation F M.
Proof.
  exact (nway_untyped_equation A join_choices join_depth fuel target_width
           nway_untyped_equation_agrees).
Qed.

(* The laws of the first class, of the n-way model, under the one
   premise that is left. *)
Theorem nway_model_has_the_first_class_under_one :
  Contract.law_call_keeps_passed_over F M ->
  Contract.first_class_slice F M.
Proof.
  exact (nway_model_has_the_first_class_under_two A join_choices join_depth
           fuel target_width nway_untyped_equation_agrees).
Qed.

End Nway.
