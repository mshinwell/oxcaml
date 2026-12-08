(* The model's meet keeps what an environment passes over, where it
   defines no known variable again.

   The relation [passed_over] and the relation [passed_kept] of a call
   are in PassedOver.v. The choices of the meet are any with
   [define_again choices] false (FlambdaMeet.v): the meet then defines
   no variable that the environment knows. The join inside the meet is
   any join with which every answer of the meet of expanded types has
   the relation of the walk, at every fuel ([passed_at_every_fuel]).
   A join that answers the typing environment of the environment of
   the meet that it is given ([join_answers_its_env],
   MeetSteadyInterface1.v) is one ([answering_join_keeps_passed]); the
   join that forgets answers it. The fuel is any.

   The relation of the walk is [steady_passed]: from an environment
   that has [defined_known], the call is steady, and where the aliases
   are consistent they stay consistent and the call has [passed_kept].
   The functions of [Meet_env] have it by the walk of MeetEnvSteady.v.
   For a join that answers its environment, a step of the meet of
   expanded types has it by [meet_expanded_head_step_keeps_once] of
   MeetStepOnce.v, and the meet at every fuel by induction.

   KEPT. [add_equation_steady_passed] and the same for
   [add_env_extension], [add_equations_on_params], the three relations,
   [Meet.meet] and [Meet.meet_shape]. From an environment that has the
   invariant ([typing_env_invariant]), each keeps what is passed over
   ([add_equation_keeps_passed_over] and the others).

   A path. [call] is one call of a function that Simplify calls on a
   typing environment, the join apart; a variable that is defined is
   one that the environment does not know. [calls_keep_passed_over]:
   any number of calls, from an environment that has the invariant,
   keep what is passed over. [let_of_simple_invariant]: the
   environment after the Let of a simple has the invariant.
   [let_variable_never_answered]: after the Let of a simple and any
   calls, neither query answers the variable of the Let. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaEnvAliasesProofs FlambdaCodeAgeRelation FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetEnvAliasStepProofs
  MeetSteadyInterface1 MeetEnvSteady HoldsAliased HoldsAliasedMeet
  PassedOver MeetStepOnce.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The relation of the walk                                                 *)
(* ======================================================================== *)

(* Where the aliases of the first environment are consistent, those of
   the second are, and the call has [passed_kept]. *)
Definition classes_passed (tenv tenv' : Typing_env.t) : Prop :=
  aliases_consistent (Typing_env.aliases tenv) ->
  aliases_consistent (Typing_env.aliases tenv') /\ passed_kept tenv tenv'.

(* The call is steady, and it keeps the classes and what is passed
   over. *)
Definition steady_passed (tenv tenv' : Typing_env.t) : Prop :=
  defined_known tenv ->
  (defined_known tenv' /\ no_new_variable tenv tenv')
  /\ classes_passed tenv tenv'.

Lemma classes_passed_refl (tenv : Typing_env.t) : classes_passed tenv tenv.
Proof.
  intros Hconsistent. split; [ exact Hconsistent | apply passed_kept_refl ].
Qed.

Lemma classes_passed_trans (tenv1 tenv2 tenv3 : Typing_env.t) :
  classes_passed tenv1 tenv2 -> classes_passed tenv2 tenv3 ->
  classes_passed tenv1 tenv3.
Proof.
  intros H12 H23 Hconsistent.
  destruct (H12 Hconsistent) as [Hconsistent2 Hkept12].
  destruct (H23 Hconsistent2) as [Hconsistent3 Hkept23].
  split; [ exact Hconsistent3 | ].
  exact (passed_kept_trans _ _ _ Hkept12 Hkept23).
Qed.

(* A call that leaves the aliases as they are and has [passed_kept]. *)
Lemma classes_passed_same (tenv tenv' : Typing_env.t) :
  Typing_env.aliases tenv' = Typing_env.aliases tenv ->
  passed_kept tenv tenv' ->
  classes_passed tenv tenv'.
Proof.
  intros Haliases Hkept Hconsistent. split; [ | exact Hkept ].
  rewrite Haliases. exact Hconsistent.
Qed.

Lemma steady_passed_intro (tenv tenv' : Typing_env.t) :
  steady tenv tenv' -> classes_passed tenv tenv' -> steady_passed tenv tenv'.
Proof. intros Hsteady Hkept Hknown. exact (conj (Hsteady Hknown) Hkept). Qed.

Lemma steady_passed_steady (tenv tenv' : Typing_env.t) :
  steady_passed tenv tenv' -> steady tenv tenv'.
Proof. intros H Hknown. exact (proj1 (H Hknown)). Qed.

Lemma steady_passed_assume (tenv tenv' : Typing_env.t) :
  (defined_known tenv -> steady_passed tenv tenv') ->
  steady_passed tenv tenv'.
Proof. intros H Hknown. exact (H Hknown Hknown). Qed.

Lemma steady_passed_refl (tenv : Typing_env.t) : steady_passed tenv tenv.
Proof.
  exact (steady_passed_intro _ _ (steady_refl tenv)
           (classes_passed_refl tenv)).
Qed.

Lemma steady_passed_trans (tenv1 tenv2 tenv3 : Typing_env.t) :
  steady_passed tenv1 tenv2 -> steady_passed tenv2 tenv3 ->
  steady_passed tenv1 tenv3.
Proof.
  intros H12 H23 Hknown.
  destruct (H12 Hknown) as [[Hknown2 Hnew12] Hkept12].
  destruct (H23 Hknown2) as [[Hknown3 Hnew23] Hkept23].
  split.
  - split; [ exact Hknown3 | ]. intros x Hx. exact (Hnew12 x (Hnew23 x Hx)).
  - exact (classes_passed_trans _ _ _ Hkept12 Hkept23).
Qed.

(* ======================================================================== *)
(* The steps of a typing environment                                        *)
(* ======================================================================== *)

Lemma steady_passed_replace_equation (tenv : Typing_env.t) (n : name)
    (ty : flambda_type) :
  steady_passed tenv (Typing_env.replace_equation tenv n ty).
Proof.
  apply steady_passed_intro.
  - exact (same_variables_steady _ _
             (replace_equation_same_variables tenv n ty)).
  - apply classes_passed_same;
      [ apply replace_equation_aliases | apply replace_equation_passed_kept ].
Qed.

Lemma steady_passed_make_bottom (tenv : Typing_env.t) :
  steady_passed tenv (Typing_env.make_bottom tenv).
Proof.
  apply steady_passed_intro.
  - exact (same_variables_steady _ _ (make_bottom_same_variables tenv)).
  - apply classes_passed_same;
      [ reflexivity | apply make_bottom_passed_kept ].
Qed.

Lemma steady_passed_increment_scope (tenv : Typing_env.t) :
  steady_passed tenv (Typing_env.increment_scope tenv).
Proof.
  apply steady_passed_intro.
  - exact (proj1 (increment_scope_steady tenv)).
  - apply classes_passed_same;
      [ reflexivity | apply increment_scope_passed_kept ].
Qed.

(* Two canonical elements are made aliases: the aliases stay
   consistent, no two simples leave a class, no simple becomes
   canonical, and the names and their times are as they were. *)
Lemma add_alias_classes_passed (tenv : Typing_env.t) (c1 c2 : simple)
    (result : Typing_env.add_alias_result) :
  Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
  may_be_aliased tenv c1 ->
  may_be_aliased tenv c2 ->
  classes_passed tenv (Typing_env.add_alias_result_t result).
Proof.
  intros Hadd Hc1 Hc2 Hconsistent.
  destruct (add_alias_some tenv c1 c2 result Hadd) as (added & Hadded & ->).
  pose proof (Hc1 Hconsistent) as Hcanonical1.
  pose proof (Hc2 Hconsistent) as Hcanonical2.
  split.
  - exact (add_consistent _ _ _ _ c1 c2 added Hconsistent Hcanonical1
             Hcanonical2 Hadded).
  - split; [ reflexivity | ]. split; [ intros y _; reflexivity | ].
    cbn [Typing_env.aliases Typing_env.with_aliases
      Typing_env.with_current_level Typing_env.just_after_level
      Cached_level.with_aliases Cached_level.aliases].
    split.
    + intros s1 s2 Haliased.
      apply (add_aliased _ _ _ _ c1 c2 added s1 s2 Hconsistent Hcanonical1
               Hcanonical2 Hadded).
      left. exact Haliased.
    + intros s Hnot Hcanonical. apply Hnot.
      assert (Hs : canonical_element_of (Aliases.add_result_t added) s = s).
      { unfold canonical_element_of. unfold is_canonical in Hcanonical.
        rewrite Hcanonical. reflexivity. }
      rewrite (add_canonical_element _ _ _ _ c1 c2 added s Hconsistent
                 Hcanonical1 Hcanonical2 Hadded) in Hs.
      destruct (simple_equal _ _).
      * pose proof (add_result _ _ _ _ c1 c2 added Hadded) as Hresult.
        destruct (Aliases.defined_earlier _ _ c1 c2);
          destruct Hresult as [Hresult _]; rewrite Hresult in Hs;
          rewrite <- Hs; assumption.
      * rewrite <- Hs.
        exact (canonical_element_canonical _ s Hconsistent).
Qed.

Lemma steady_passed_add_alias (tenv : Typing_env.t) (c1 c2 : simple)
    (result : Typing_env.add_alias_result) :
  Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
  may_be_aliased tenv c1 ->
  may_be_aliased tenv c2 ->
  steady_passed tenv (Typing_env.add_alias_result_t result).
Proof.
  intros Hadd Hc1 Hc2. apply steady_passed_intro.
  - exact (same_variables_steady _ _
             (add_alias_same_variables tenv c1 c2 result Hadd)).
  - exact (add_alias_classes_passed tenv c1 c2 result Hadd Hc1 Hc2).
Qed.

(* ======================================================================== *)
(* The meet of expanded types                                               *)
(* ======================================================================== *)

(* A premise of a lemma of the walk of MeetEnvSteady.v, at
   [steady_passed] and [may_be_aliased]. *)
Ltac at_steady_passed Hin :=
  first
    [ exact Hin
    | exact steady_passed_refl
    | exact steady_passed_trans
    | exact steady_passed_replace_equation
    | exact steady_passed_make_bottom
    | exact steady_passed_add_alias
    | exact canonical_may_be_aliased
    | exact const_may_be_aliased
    | exact is_canonical_may_be_aliased
    | exact in_types_may_be_aliased ].

(* The four functions of [Meet_env] that a step of the meet calls. *)
Lemma meet_env_functions_steady_passed : meet_env_functions_R steady_passed.
Proof.
  intros mh Hmh.
  assert (Hin : meet_in steady_passed mh) by exact Hmh.
  refine (conj _ (conj _ (conj _ _))).
  - intros env env' n ty H.
    apply (add_equation_strict_in steady_passed may_be_aliased)
      with (mh := mh) in H;
      [ exact H | at_steady_passed Hin .. ].
  - intros env env' extension H.
    apply (add_env_extension_strict_in steady_passed may_be_aliased)
      with (mh := mh) in H;
      [ exact H | at_steady_passed Hin .. ].
  - intros env env' s1 s2 H.
    apply (add_alias_in steady_passed may_be_aliased) with (mh := mh) in H;
      [ exact H | at_steady_passed Hin .. ].
  - intros env env' t1 t2 r H.
    apply (meet_type_in steady_passed may_be_aliased) with (mh := mh) in H;
      [ exact H | at_steady_passed Hin .. ].
Qed.

(* One step of the meet of expanded types. *)
Theorem meet_expanded_head_step_steady_passed (join : join_scoped_envs)
    (choices : meet_choices) (mh_rec : meet_expanded_head) :
  define_again choices = false ->
  join_answers_its_env join ->
  meet_R steady_passed mh_rec ->
  meet_R steady_passed (meet_expanded_head_step join choices mh_rec).
Proof.
  exact (meet_expanded_head_step_keeps_once steady_passed steady_passed_refl
           steady_passed_trans steady_passed_steady steady_passed_assume
           steady_passed_increment_scope cut_variables_known
           meet_env_functions_steady_passed join choices mh_rec).
Qed.

(* With this join inside the meet, every answer of the meet of
   expanded types has the relation of the walk, at every fuel. *)
Definition passed_at_every_fuel (join : join_scoped_envs)
    (choices : meet_choices) : Prop :=
  forall fuel : nat,
    meet_R steady_passed (Meet.meet_expanded_head join choices fuel).

(* A join that answers its environment is such a join. *)
Theorem answering_join_keeps_passed (join : join_scoped_envs)
    (choices : meet_choices) :
  define_again choices = false ->
  join_answers_its_env join ->
  passed_at_every_fuel join choices.
Proof.
  intros Honce Hjoin fuel. induction fuel as [ | fuel IH].
  - intros menv menv' e1 e2 r H. discriminate H.
  - exact (meet_expanded_head_step_steady_passed join choices _ Honce Hjoin
             IH).
Qed.

(* The meet of expanded types, at a fuel. *)
Theorem meet_expanded_head_steady_passed (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) :
  define_again choices = false ->
  passed_at_every_fuel join choices ->
  meet_R steady_passed (Meet.meet_expanded_head join choices fuel).
Proof. intros _ Hmeet. exact (Hmeet fuel). Qed.

(* ======================================================================== *)
(* The functions that Simplify calls                                        *)
(* ======================================================================== *)

(* From an environment that has the invariant, a call that has
   [steady_passed] has [passed_kept]. *)
Lemma steady_passed_kept (tenv tenv' : Typing_env.t) :
  typing_env_invariant tenv ->
  steady_passed tenv tenv' ->
  passed_kept tenv tenv'.
Proof.
  intros Hinvariant H.
  destruct (H (invariant_defined_known tenv Hinvariant)) as [_ Hkept].
  exact (proj2 (Hkept (proj1 (proj2 (proj2 (invariant_parts tenv
                                              Hinvariant)))))).
Qed.

Section Calls.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variable fuel : nat.

Hypothesis defines_once : define_again choices = false.
Hypothesis meet_passed : passed_at_every_fuel join choices.

Let mh : meet_expanded_head := Meet.meet_expanded_head join choices fuel.

Let mh_in : meet_in steady_passed mh :=
  meet_expanded_head_steady_passed join choices fuel defines_once
    meet_passed.

Lemma use_meet_env_steady_passed (tenv tenv' : Typing_env.t)
    (f : Meet_env.t -> option Meet_env.t) :
  (forall env env' : Meet_env.t,
     f env = Some env' ->
     steady_passed (Meet_env.typing_env env) (Meet_env.typing_env env')) ->
  Meet_env.use_meet_env tenv f = Some tenv' ->
  steady_passed tenv tenv'.
Proof.
  unfold Meet_env.use_meet_env. intros Hf H.
  destruct (f (Meet_env.create tenv)) as [env' | ] eqn:Hcall;
    [ | discriminate H ].
  injection H as <-. exact (Hf _ _ Hcall).
Qed.

Theorem add_equation_steady_passed (tenv tenv' : Typing_env.t) (n : name)
    (ty : flambda_type) :
  Flambda2_types.add_equation join choices fuel tenv n ty = Some tenv' ->
  steady_passed tenv tenv'.
Proof.
  apply use_meet_env_steady_passed. intros env env' H.
  apply (add_equation_in steady_passed may_be_aliased) with (mh := mh) in H;
    [ exact H | at_steady_passed mh_in .. ].
Qed.

Theorem add_env_extension_steady_passed (tenv tenv' : Typing_env.t)
    (extension : env_extension) :
  Flambda2_types.add_env_extension join choices fuel tenv extension
  = Some tenv' ->
  steady_passed tenv tenv'.
Proof.
  apply use_meet_env_steady_passed. intros env env' H.
  apply (add_env_extension_in steady_passed may_be_aliased) with (mh := mh)
    in H;
    [ exact H | at_steady_passed mh_in .. ].
Qed.

Theorem add_equations_on_params_steady_passed (tenv tenv' : Typing_env.t)
    (params : list (variable * flambda_kind))
    (param_types : list flambda_type) :
  Flambda2_types.add_equations_on_params join choices fuel tenv params
    param_types
  = Some tenv' ->
  steady_passed tenv tenv'.
Proof.
  apply use_meet_env_steady_passed. intros env env' H.
  apply (add_equations_on_params_in steady_passed may_be_aliased)
    with (mh := mh) in H;
    [ exact H | at_steady_passed mh_in .. ].
Qed.

Lemma add_relation_steady_passed (tenv tenv' : Typing_env.t) (n : name)
    (scrutinee : simple) (name_ty : flambda_type)
    (scrutinee_head : variable -> head_of_kind_value) :
  Flambda2_types.add_relation join choices fuel tenv n scrutinee name_ty
    scrutinee_head
  = Some tenv' ->
  steady_passed tenv tenv'.
Proof.
  apply use_meet_env_steady_passed. intros env env' H. cbv beta in H.
  destruct (Meet_env.add_equation env n name_ty
              (Meet.meet_expanded_head join choices fuel))
    as [env1 | ] eqn:Hfirst; [ | discriminate H ].
  apply (add_equation_in steady_passed may_be_aliased) with (mh := mh)
    in Hfirst;
    [ | at_steady_passed mh_in .. ].
  destruct n as [var | sym].
  - apply (add_equation_on_simple_in steady_passed may_be_aliased)
      with (mh := mh) in H;
      [ | at_steady_passed mh_in .. ].
    exact (steady_passed_trans _ _ _ Hfirst H).
  - injection H as <-. exact Hfirst.
Qed.

Theorem add_is_null_relation_steady_passed (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) :
  Flambda2_types.add_is_null_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  steady_passed tenv tenv'.
Proof. apply add_relation_steady_passed. Qed.

Theorem add_is_int_relation_steady_passed (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) :
  Flambda2_types.add_is_int_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  steady_passed tenv tenv'.
Proof. apply add_relation_steady_passed. Qed.

Theorem add_get_tag_relation_steady_passed (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) :
  Flambda2_types.add_get_tag_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  steady_passed tenv tenv'.
Proof. apply add_relation_steady_passed. Qed.

Theorem meet_steady_passed (tenv tenv' : Typing_env.t)
    (t1 t2 ty : flambda_type) :
  Meet.meet join choices fuel tenv t1 t2 = Some (Or_bottom.Ok (ty, tenv')) ->
  steady_passed tenv tenv'.
Proof.
  unfold Meet.meet. intros H.
  destruct (Typing_env.is_bottom tenv); [ discriminate H | ].
  destruct (Meet_env.meet_type (Meet_env.create tenv) t1 t2
              (Meet.meet_expanded_head join choices fuel))
    as [result | ] eqn:Hmeet; [ | discriminate H ].
  destruct result as [r | r env']; [ discriminate H | ].
  destruct (is_obviously_bottom (extract_value r t1 t2));
    [ discriminate H | ].
  cbn [Meet_env.final_typing_env_strict] in H. injection H as _ <-.
  apply (meet_type_in steady_passed may_be_aliased) with (mh := mh)
    in Hmeet;
    [ exact Hmeet | at_steady_passed mh_in .. ].
Qed.

Theorem meet_shape_steady_passed (tenv tenv' : Typing_env.t)
    (t shape : flambda_type) :
  Meet.meet_shape join choices fuel tenv t shape = Some (Or_bottom.Ok tenv') ->
  steady_passed tenv tenv'.
Proof.
  unfold Meet.meet_shape. intros H.
  destruct (Typing_env.is_bottom tenv); [ discriminate H | ].
  destruct (Meet.meet join choices fuel tenv t shape)
    as [[[ty tenv1] | ] | ] eqn:Hmeet; try discriminate H.
  injection H as <-. exact (meet_steady_passed _ _ _ _ _ Hmeet).
Qed.

(* KEPT, from an environment that has the invariant. *)

Theorem add_equation_keeps_passed_over (tenv tenv' : Typing_env.t)
    (n : name) (ty : flambda_type) (x : variable) :
  typing_env_invariant tenv ->
  Flambda2_types.add_equation join choices fuel tenv n ty = Some tenv' ->
  passed_over tenv x ->
  passed_over tenv' x.
Proof.
  intros Hinvariant H. apply passed_kept_passed_over.
  exact (steady_passed_kept _ _ Hinvariant
           (add_equation_steady_passed _ _ _ _ H)).
Qed.

Theorem add_env_extension_keeps_passed_over (tenv tenv' : Typing_env.t)
    (extension : env_extension) (x : variable) :
  typing_env_invariant tenv ->
  Flambda2_types.add_env_extension join choices fuel tenv extension
  = Some tenv' ->
  passed_over tenv x ->
  passed_over tenv' x.
Proof.
  intros Hinvariant H. apply passed_kept_passed_over.
  exact (steady_passed_kept _ _ Hinvariant
           (add_env_extension_steady_passed _ _ _ H)).
Qed.

Theorem add_equations_on_params_keeps_passed_over
    (tenv tenv' : Typing_env.t) (params : list (variable * flambda_kind))
    (param_types : list flambda_type) (x : variable) :
  typing_env_invariant tenv ->
  Flambda2_types.add_equations_on_params join choices fuel tenv params
    param_types
  = Some tenv' ->
  passed_over tenv x ->
  passed_over tenv' x.
Proof.
  intros Hinvariant H. apply passed_kept_passed_over.
  exact (steady_passed_kept _ _ Hinvariant
           (add_equations_on_params_steady_passed _ _ _ _ H)).
Qed.

Theorem add_is_null_relation_keeps_passed_over (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) (x : variable) :
  typing_env_invariant tenv ->
  Flambda2_types.add_is_null_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  passed_over tenv x ->
  passed_over tenv' x.
Proof.
  intros Hinvariant H. apply passed_kept_passed_over.
  exact (steady_passed_kept _ _ Hinvariant
           (add_is_null_relation_steady_passed _ _ _ _ H)).
Qed.

Theorem add_is_int_relation_keeps_passed_over (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) (x : variable) :
  typing_env_invariant tenv ->
  Flambda2_types.add_is_int_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  passed_over tenv x ->
  passed_over tenv' x.
Proof.
  intros Hinvariant H. apply passed_kept_passed_over.
  exact (steady_passed_kept _ _ Hinvariant
           (add_is_int_relation_steady_passed _ _ _ _ H)).
Qed.

Theorem add_get_tag_relation_keeps_passed_over (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) (x : variable) :
  typing_env_invariant tenv ->
  Flambda2_types.add_get_tag_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  passed_over tenv x ->
  passed_over tenv' x.
Proof.
  intros Hinvariant H. apply passed_kept_passed_over.
  exact (steady_passed_kept _ _ Hinvariant
           (add_get_tag_relation_steady_passed _ _ _ _ H)).
Qed.

Theorem meet_keeps_passed_over (tenv tenv' : Typing_env.t)
    (t1 t2 ty : flambda_type) (x : variable) :
  typing_env_invariant tenv ->
  Meet.meet join choices fuel tenv t1 t2 = Some (Or_bottom.Ok (ty, tenv')) ->
  passed_over tenv x ->
  passed_over tenv' x.
Proof.
  intros Hinvariant H. apply passed_kept_passed_over.
  exact (steady_passed_kept _ _ Hinvariant (meet_steady_passed _ _ _ _ _ H)).
Qed.

Theorem meet_shape_keeps_passed_over (tenv tenv' : Typing_env.t)
    (t shape : flambda_type) (x : variable) :
  typing_env_invariant tenv ->
  Meet.meet_shape join choices fuel tenv t shape = Some (Or_bottom.Ok tenv') ->
  passed_over tenv x ->
  passed_over tenv' x.
Proof.
  intros Hinvariant H. apply passed_kept_passed_over.
  exact (steady_passed_kept _ _ Hinvariant
           (meet_shape_steady_passed _ _ _ _ H)).
Qed.

End Calls.

(* ======================================================================== *)
(* The Let of a simple keeps the invariant                                  *)
(* ======================================================================== *)

(* The simple that the first query answers is known to the
   environment. *)
Lemma typed_answer_known (tenv : Typing_env.t) (s c : simple)
    (ty : flambda_type) :
  typing_env_invariant tenv ->
  Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) s
  = Some (Some (ty, c)) ->
  Typing_env.mem_simple None tenv c = true.
Proof.
  intros Hinvariant Hquery.
  destruct (invariant_for_queries tenv Hinvariant)
    as (Hsymbols & Hconsistent & _).
  destruct (invariant_parts tenv Hinvariant) as (_ & _ & _ & Hknown).
  destruct (invariant_elim tenv Hinvariant)
    as [((_ & _ & _ & _ & Hdefined & _) & _) _].
  destruct (type_simple_in_term_answer tenv s c ty Hsymbols Hquery)
    as [_ Hanswer].
  pose proof (canonical_at_mode_aliased _ _ _ _ _ _ _ _ c Hconsistent
                Hanswer) as Haliased.
  assert (Hs : Typing_env.mem_simple None tenv s = true).
  { unfold Typing_env.type_simple_in_term_exn,
      Typing_env.find_with_binding_time_and_mode,
      Typing_env.find_with_binding_time_and_mode' in Hquery.
    destruct s as [y | sym | cst]; [ | | reflexivity ].
    - cbn [Typing_env.mem_simple]. rewrite mem_var_is_bound.
      unfold Keyed.is_bound.
      destruct (Keyed.lookup name_eqb (Name_var y)
                  (Typing_env.names_to_types tenv));
        [ reflexivity | discriminate Hquery ].
    - cbn [Typing_env.mem_simple Typing_env.mem].
      destruct (Keyed.lookup name_eqb (Name_symbol sym)
                  (Typing_env.names_to_types tenv)) as [[ty0 b] | ]
        eqn:Hlookup; [ exact (Hdefined sym ty0 b Hlookup) | ].
      destruct (among sym (Typing_env.defined_symbols tenv));
        [ reflexivity | discriminate Hquery ]. }
  pose proof (canonical_known tenv s Hknown Hs) as Hcanonical.
  unfold aliased in Haliased. rewrite <- Haliased in Hcanonical.
  unfold canonical_element_of, Aliases.canonical in Hcanonical.
  destruct c as [y | sym | cst]; cbn [name_of_simple] in Hcanonical;
    [ | | reflexivity ].
  - destruct (Keyed.lookup name_eqb (Name_var y)
                (Aliases.canonical_elements (Typing_env.aliases tenv)))
      as [c0 | ] eqn:Hdemoted; [ | exact Hcanonical ].
    exact (proj1 (Hknown (Name_var y) c0 Hdemoted)).
  - destruct (Keyed.lookup name_eqb (Name_symbol sym)
                (Aliases.canonical_elements (Typing_env.aliases tenv)))
      as [c0 | ] eqn:Hdemoted; [ | exact Hcanonical ].
    exact (proj1 (Hknown (Name_symbol sym) c0 Hdemoted)).
Qed.

(* The environment after the Let of a simple has the invariant. *)
Theorem let_of_simple_invariant (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (tenv tenv' : Typing_env.t)
    (x : variable) (name_mode : Name_mode.t) (s c : simple)
    (ty : flambda_type) :
  typing_env_invariant tenv ->
  Typing_env.mem None tenv (Name_var x) = false ->
  Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) s
  = Some (Some (ty, c)) ->
  Flambda2_types.add_equation join choices fuel
    (Typing_env.add_variable_definition tenv x (kind ty) name_mode)
    (Name_var x) ty
  = Some tenv' ->
  typing_env_invariant tenv'.
Proof.
  intros Hinvariant Hunknown Hquery Hadd.
  destruct (invariant_for_queries tenv Hinvariant) as (Hsymbols & _).
  destruct (type_simple_in_term_answer tenv s c ty Hsymbols Hquery)
    as [Hty _].
  rewrite Hty in Hadd. rewrite alias_step_kind_alias_type_of in Hadd.
  exact (alias_of_new_variable_invariant join choices fuel tenv tenv' x
           (kind ty) name_mode c Hinvariant Hunknown Hadd
           (typed_answer_known tenv s c ty Hinvariant Hquery)).
Qed.

(* ======================================================================== *)
(* Any calls                                                                *)
(* ======================================================================== *)

(* The call keeps the invariant [defined_known], the classes and what
   is passed over. A call that defines a variable has this, and is not
   steady. *)
Definition passed_carried (tenv tenv' : Typing_env.t) : Prop :=
  defined_known tenv -> defined_known tenv' /\ classes_passed tenv tenv'.

Lemma steady_passed_carried (tenv tenv' : Typing_env.t) :
  steady_passed tenv tenv' -> passed_carried tenv tenv'.
Proof.
  intros H Hknown. destruct (H Hknown) as [[Hknown' _] Hkept].
  exact (conj Hknown' Hkept).
Qed.

Lemma passed_carried_refl (tenv : Typing_env.t) : passed_carried tenv tenv.
Proof. intros Hknown. exact (conj Hknown (classes_passed_refl tenv)). Qed.

Lemma passed_carried_trans (tenv1 tenv2 tenv3 : Typing_env.t) :
  passed_carried tenv1 tenv2 -> passed_carried tenv2 tenv3 ->
  passed_carried tenv1 tenv3.
Proof.
  intros H12 H23 Hknown.
  destruct (H12 Hknown) as [Hknown2 Hkept12].
  destruct (H23 Hknown2) as [Hknown3 Hkept23].
  exact (conj Hknown3 (classes_passed_trans _ _ _ Hkept12 Hkept23)).
Qed.

Lemma add_variable_definition_passed_carried (tenv : Typing_env.t)
    (x : variable) (k : flambda_kind) (name_mode : Name_mode.t) :
  Typing_env.mem None tenv (Name_var x) = false ->
  passed_carried tenv (Typing_env.add_variable_definition tenv x k name_mode).
Proof.
  intros Hunknown Hknown. split.
  - exact (add_variable_definition_defined_known tenv x k name_mode Hknown).
  - apply classes_passed_same; [ reflexivity | ].
    exact (add_variable_definition_passed_kept tenv x k name_mode Hunknown).
Qed.

(* A call that leaves the levels, the names and their types, the
   aliases and the least binding time as they are. *)
Lemma unchanged_passed_carried (tenv tenv' : Typing_env.t) :
  all_levels tenv' = all_levels tenv ->
  Typing_env.names_to_types tenv' = Typing_env.names_to_types tenv ->
  Typing_env.aliases tenv' = Typing_env.aliases tenv ->
  Typing_env.min_binding_time tenv' = Typing_env.min_binding_time tenv ->
  passed_carried tenv tenv'.
Proof.
  intros Hlevels Hnames Haliases Hmin Hknown. split.
  - intros level x Hin Hx. rewrite Hlevels in Hin.
    rewrite mem_var_is_bound, Hnames, <- mem_var_is_bound.
    exact (Hknown level x Hin Hx).
  - apply classes_passed_same; [ exact Haliases | ].
    exact (passed_kept_same tenv tenv' Hmin Haliases Hnames).
Qed.

Section Path.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variable fuel : nat.

Hypothesis defines_once : define_again choices = false.
Hypothesis meet_passed : passed_at_every_fuel join choices.

(* One call of a function that Simplify calls on a typing environment,
   the join apart. A variable that is defined is one that the
   environment does not know. *)
Inductive call : Typing_env.t -> Typing_env.t -> Prop :=
  | Call_add_variable_definition (tenv : Typing_env.t) (x : variable)
      (k : flambda_kind) (name_mode : Name_mode.t) :
    Typing_env.mem None tenv (Name_var x) = false ->
    call tenv (Typing_env.add_variable_definition tenv x k name_mode)
  | Call_add_symbol_definition (tenv : Typing_env.t) (sym : symbol) :
    call tenv (Typing_env.add_symbol_definition tenv sym)
  | Call_increment_scope (tenv : Typing_env.t) :
    call tenv (Typing_env.increment_scope tenv)
  | Call_bump_current_level_scope (tenv : Typing_env.t) :
    call tenv (Typing_env.bump_current_level_scope tenv)
  | Call_with_code_age_relation (tenv : Typing_env.t)
      (rel : Code_age_relation.t) :
    call tenv (Typing_env.with_code_age_relation tenv rel)
  | Call_add_equation (tenv tenv' : Typing_env.t) (n : name)
      (ty : flambda_type) :
    Flambda2_types.add_equation join choices fuel tenv n ty = Some tenv' ->
    call tenv tenv'
  | Call_add_env_extension (tenv tenv' : Typing_env.t)
      (extension : env_extension) :
    Flambda2_types.add_env_extension join choices fuel tenv extension
    = Some tenv' ->
    call tenv tenv'
  | Call_add_is_int_relation (tenv tenv' : Typing_env.t) (n : name)
      (scrutinee : simple) :
    Flambda2_types.add_is_int_relation join choices fuel tenv n scrutinee
    = Some tenv' ->
    call tenv tenv'
  | Call_add_get_tag_relation (tenv tenv' : Typing_env.t) (n : name)
      (scrutinee : simple) :
    Flambda2_types.add_get_tag_relation join choices fuel tenv n scrutinee
    = Some tenv' ->
    call tenv tenv'
  | Call_meet (tenv tenv' : Typing_env.t) (t1 t2 ty : flambda_type) :
    Meet.meet join choices fuel tenv t1 t2 = Some (Or_bottom.Ok (ty, tenv')) ->
    call tenv tenv'.

(* Calls one after the other. *)
Inductive calls : Typing_env.t -> Typing_env.t -> Prop :=
  | Calls_none (tenv : Typing_env.t) : calls tenv tenv
  | Calls_more (tenv1 tenv2 tenv3 : Typing_env.t) :
    call tenv1 tenv2 -> calls tenv2 tenv3 -> calls tenv1 tenv3.

Lemma call_passed_carried (tenv tenv' : Typing_env.t) :
  call tenv tenv' -> passed_carried tenv tenv'.
Proof.
  intros [tenv0 x k name_mode Hunknown | tenv0 sym | tenv0 | tenv0
         | tenv0 rel | tenv0 tenv1 n ty H | tenv0 tenv1 extension H
         | tenv0 tenv1 n scrutinee H | tenv0 tenv1 n scrutinee H
         | tenv0 tenv1 t1 t2 ty H].
  - exact (add_variable_definition_passed_carried tenv0 x k name_mode
             Hunknown).
  - apply unchanged_passed_carried; reflexivity.
  - exact (steady_passed_carried _ _ (steady_passed_increment_scope tenv0)).
  - apply unchanged_passed_carried; reflexivity.
  - apply unchanged_passed_carried; reflexivity.
  - exact (steady_passed_carried _ _
             (add_equation_steady_passed join choices fuel defines_once
                meet_passed _ _ _ _ H)).
  - exact (steady_passed_carried _ _
             (add_env_extension_steady_passed join choices fuel defines_once
                meet_passed _ _ _ H)).
  - exact (steady_passed_carried _ _
             (add_is_int_relation_steady_passed join choices fuel
                defines_once meet_passed _ _ _ _ H)).
  - exact (steady_passed_carried _ _
             (add_get_tag_relation_steady_passed join choices fuel
                defines_once meet_passed _ _ _ _ H)).
  - exact (steady_passed_carried _ _
             (meet_steady_passed join choices fuel defines_once meet_passed
                _ _ _ _ _ H)).
Qed.

Lemma calls_passed_carried (tenv tenv' : Typing_env.t) :
  calls tenv tenv' -> passed_carried tenv tenv'.
Proof.
  induction 1 as [tenv0 | tenv1 tenv2 tenv3 Hcall _ IH].
  - apply passed_carried_refl.
  - exact (passed_carried_trans _ _ _ (call_passed_carried _ _ Hcall) IH).
Qed.

(* From an environment that has the invariant, calls keep what the
   environment passes over. *)
Theorem calls_keep_passed_over (tenv tenv' : Typing_env.t) (x : variable) :
  typing_env_invariant tenv ->
  calls tenv tenv' ->
  passed_over tenv x ->
  passed_over tenv' x.
Proof.
  intros Hinvariant Hcalls. apply passed_kept_passed_over.
  destruct (calls_passed_carried _ _ Hcalls
              (invariant_defined_known tenv Hinvariant)) as [_ Hkept].
  exact (proj2 (Hkept (proj1 (proj2 (proj2 (invariant_parts tenv
                                              Hinvariant)))))).
Qed.

(* The Let of a simple, and calls after it. The environment has the
   invariant, is not bottom, has no bottom type and does not know the
   variable. The first query answers a type for a simple; the variable
   is defined at the kind of that type and given the type; calls
   follow, to an environment that has the invariant. There neither
   query answers the variable, whatever simple is asked about. *)
Theorem let_variable_never_answered (tenv tenv1 tenv2 : Typing_env.t)
    (x : variable) (name_mode : Name_mode.t) (s c : simple)
    (ty : flambda_type) :
  typing_env_invariant tenv ->
  no_bottom_types tenv ->
  Typing_env.is_bottom tenv = false ->
  Typing_env.mem None tenv (Name_var x) = false ->
  Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) s
  = Some (Some (ty, c)) ->
  Flambda2_types.add_equation join choices fuel
    (Typing_env.add_variable_definition tenv x (kind ty) name_mode)
    (Name_var x) ty
  = Some tenv1 ->
  calls tenv1 tenv2 ->
  typing_env_invariant tenv2 ->
  (forall (s' c' : simple) (ty' : flambda_type),
     Typing_env.type_simple_in_term_exn tenv2 (Some Name_mode.normal) s'
     = Some (Some (ty', c')) ->
     c' <> Var x)
  /\ forall s' c' : simple,
       Typing_env.get_canonical_simple_exn tenv2 (Some Name_mode.normal) None
         s'
       = Some (Some c') ->
       c' <> Var x.
Proof.
  intros Hinvariant Hno_bottom Hnot_bottom Hunknown Hquery Hadd Hcalls
    Hinvariant2.
  pose proof (let_of_simple_invariant join choices fuel tenv tenv1 x
                name_mode s c ty Hinvariant Hunknown Hquery Hadd)
    as Hinvariant1.
  pose proof (let_of_simple_made join choices fuel tenv tenv1 x name_mode s c
                ty Hinvariant Hno_bottom Hnot_bottom Hunknown Hquery Hadd)
    as Hmade.
  pose proof (calls_keep_passed_over tenv1 tenv2 x Hinvariant1 Hcalls Hmade)
    as Hpassed.
  split.
  - intros s' c' ty'.
    exact (passed_over_not_typed tenv2 x s' c' ty' Hinvariant2 Hpassed).
  - intros s' c'.
    exact (passed_over_not_canonical tenv2 x s' c' Hinvariant2 Hpassed).
Qed.

End Path.
