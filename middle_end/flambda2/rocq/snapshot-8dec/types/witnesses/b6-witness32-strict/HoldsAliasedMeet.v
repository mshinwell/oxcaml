(* The model's meet keeps what an environment holds aliased, and an
   equation of an alias type makes the name and the simple aliased.

   The relation [holds_aliased] is in HoldsAliased.v. The join inside
   the meet is any join with which every answer of the meet of
   expanded types has the relation of the walk, at every fuel
   ([aliased_at_every_fuel]). A join that answers the typing
   environment of the environment of the meet that it is given
   ([join_answers_its_env], MeetSteadyInterface1.v) is one
   ([answering_join_keeps_aliased]); the join that forgets answers it.
   The choices and the fuel are any.

   The relation of the walk is [steady_aliased]: from an environment
   that has [defined_known], the call is steady, and where the aliases
   are consistent they stay consistent and what was held aliased is
   held aliased. The functions of [Meet_env] have it by the walk of
   MeetEnvSteady.v. For a join that answers its environment, a step of
   the meet of expanded types has it by [meet_expanded_head_step_keeps]
   of MeetStepSteady.v, and the meet at every fuel by induction.

   KEPT. [add_equation_steady_aliased] and the same for
   [add_env_extension], [add_equations_on_params], the three relations,
   [Meet.meet] and [Meet.meet_shape]. From an environment that has the
   invariant ([typing_env_invariant]), each keeps what is held aliased
   ([add_equation_keeps_aliased] and the others).

   MADE. [add_equation_alias_made]: from an environment that has the
   invariant, [Flambda2_types.add_equation] of the alias type of a
   simple on a name answers an environment that holds the name and the
   simple aliased. Nothing is asked of the name, the simple or the
   kind.

   The whole path. [calls] is any number of calls of the functions that
   Simplify calls on a typing environment, the join apart.
   [alias_through_calls]: calls from an environment that has the
   invariant, then the equation of an alias type on a name, then other
   calls; every valuation that satisfies the last environment strictly
   gives the name the value of the simple, or gives neither a value. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaEnvAliasesProofs FlambdaCodeAgeRelation FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec MeetSteadyInterface1
  MeetEnvSteady MeetStepSteady HoldsAliased.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The relation of the walk                                                 *)
(* ======================================================================== *)

(* Where the aliases of the first environment are consistent, those of
   the second are, and the second holds aliased what the first holds
   aliased. *)
Definition aliases_kept (tenv tenv' : Typing_env.t) : Prop :=
  aliases_consistent (Typing_env.aliases tenv) ->
  aliases_consistent (Typing_env.aliases tenv') /\ keeps_aliased tenv tenv'.

(* The call is steady, and it keeps the aliases. *)
Definition steady_aliased (tenv tenv' : Typing_env.t) : Prop :=
  defined_known tenv ->
  (defined_known tenv' /\ no_new_variable tenv tenv')
  /\ aliases_kept tenv tenv'.

(* What may be given to [Typing_env.add_alias]: a simple that is
   canonical, where the aliases are consistent. *)
Definition may_be_aliased (tenv : Typing_env.t) (c : simple) : Prop :=
  aliases_consistent (Typing_env.aliases tenv) ->
  is_canonical (Typing_env.aliases tenv) c.

Lemma aliases_kept_refl (tenv : Typing_env.t) : aliases_kept tenv tenv.
Proof.
  intros Hconsistent. split; [ exact Hconsistent | apply keeps_aliased_refl ].
Qed.

Lemma aliases_kept_trans (tenv1 tenv2 tenv3 : Typing_env.t) :
  aliases_kept tenv1 tenv2 -> aliases_kept tenv2 tenv3 ->
  aliases_kept tenv1 tenv3.
Proof.
  intros H12 H23 Hconsistent.
  destruct (H12 Hconsistent) as [Hconsistent2 Hkept12].
  destruct (H23 Hconsistent2) as [Hconsistent3 Hkept23].
  split; [ exact Hconsistent3 | ].
  exact (keeps_aliased_trans _ _ _ Hkept12 Hkept23).
Qed.

Lemma aliases_kept_same (tenv tenv' : Typing_env.t) :
  Typing_env.is_bottom tenv' = Typing_env.is_bottom tenv ->
  Typing_env.aliases tenv' = Typing_env.aliases tenv ->
  aliases_kept tenv tenv'.
Proof.
  intros Hbottom Haliases Hconsistent. split.
  - rewrite Haliases. exact Hconsistent.
  - exact (keeps_aliased_same tenv tenv' Hbottom Haliases).
Qed.

Lemma steady_aliased_intro (tenv tenv' : Typing_env.t) :
  steady tenv tenv' -> aliases_kept tenv tenv' -> steady_aliased tenv tenv'.
Proof. intros Hsteady Hkept Hknown. exact (conj (Hsteady Hknown) Hkept). Qed.

Lemma steady_aliased_steady (tenv tenv' : Typing_env.t) :
  steady_aliased tenv tenv' -> steady tenv tenv'.
Proof. intros H Hknown. exact (proj1 (H Hknown)). Qed.

Lemma steady_aliased_assume (tenv tenv' : Typing_env.t) :
  (defined_known tenv -> steady_aliased tenv tenv') ->
  steady_aliased tenv tenv'.
Proof. intros H Hknown. exact (H Hknown Hknown). Qed.

Lemma steady_aliased_refl (tenv : Typing_env.t) : steady_aliased tenv tenv.
Proof.
  exact (steady_aliased_intro _ _ (steady_refl tenv) (aliases_kept_refl tenv)).
Qed.

Lemma steady_aliased_trans (tenv1 tenv2 tenv3 : Typing_env.t) :
  steady_aliased tenv1 tenv2 -> steady_aliased tenv2 tenv3 ->
  steady_aliased tenv1 tenv3.
Proof.
  intros H12 H23 Hknown.
  destruct (H12 Hknown) as [[Hknown2 Hnew12] Hkept12].
  destruct (H23 Hknown2) as [[Hknown3 Hnew23] Hkept23].
  split.
  - split; [ exact Hknown3 | ]. intros x Hx. exact (Hnew12 x (Hnew23 x Hx)).
  - exact (aliases_kept_trans _ _ _ Hkept12 Hkept23).
Qed.

(* ======================================================================== *)
(* The steps of a typing environment                                        *)
(* ======================================================================== *)

Lemma steady_aliased_replace_equation (tenv : Typing_env.t) (n : name)
    (ty : flambda_type) :
  steady_aliased tenv (Typing_env.replace_equation tenv n ty).
Proof.
  apply steady_aliased_intro.
  - exact (same_variables_steady _ _
             (replace_equation_same_variables tenv n ty)).
  - apply aliases_kept_same; [ reflexivity | ].
    apply replace_equation_aliases.
Qed.

Lemma steady_aliased_make_bottom (tenv : Typing_env.t) :
  steady_aliased tenv (Typing_env.make_bottom tenv).
Proof.
  apply steady_aliased_intro.
  - exact (same_variables_steady _ _ (make_bottom_same_variables tenv)).
  - intros Hconsistent. split; [ exact Hconsistent | ].
    intros s1 s2 _. apply make_bottom_holds_aliased.
Qed.

Lemma steady_aliased_increment_scope (tenv : Typing_env.t) :
  steady_aliased tenv (Typing_env.increment_scope tenv).
Proof.
  apply steady_aliased_intro.
  - exact (proj1 (increment_scope_steady tenv)).
  - apply aliases_kept_same; reflexivity.
Qed.

(* Two canonical elements are made aliases: the aliases stay
   consistent, and no two simples leave a class. *)
Lemma add_alias_aliases_kept (tenv : Typing_env.t) (c1 c2 : simple)
    (result : Typing_env.add_alias_result) :
  Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
  may_be_aliased tenv c1 ->
  may_be_aliased tenv c2 ->
  aliases_kept tenv (Typing_env.add_alias_result_t result).
Proof.
  intros Hadd Hc1 Hc2 Hconsistent.
  destruct (add_alias_some tenv c1 c2 result Hadd) as (added & Hadded & ->).
  split.
  - exact (add_consistent _ _ _ _ c1 c2 added Hconsistent (Hc1 Hconsistent)
             (Hc2 Hconsistent) Hadded).
  - intros s1 s2 [Hbottom | Haliased]; [ left; exact Hbottom | ].
    right.
    apply (add_aliased _ _ _ _ c1 c2 added s1 s2 Hconsistent
             (Hc1 Hconsistent) (Hc2 Hconsistent) Hadded).
    left. exact Haliased.
Qed.

Lemma steady_aliased_add_alias (tenv : Typing_env.t) (c1 c2 : simple)
    (result : Typing_env.add_alias_result) :
  Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
  may_be_aliased tenv c1 ->
  may_be_aliased tenv c2 ->
  steady_aliased tenv (Typing_env.add_alias_result_t result).
Proof.
  intros Hadd Hc1 Hc2. apply steady_aliased_intro.
  - exact (same_variables_steady _ _
             (add_alias_same_variables tenv c1 c2 result Hadd)).
  - exact (add_alias_aliases_kept tenv c1 c2 result Hadd Hc1 Hc2).
Qed.

(* The simples that the meet gives to [Typing_env.add_alias]. *)

Lemma canonical_may_be_aliased (tenv : Typing_env.t) (s : simple) :
  may_be_aliased tenv
    (Typing_env.get_canonical_simple_ignoring_name_mode tenv s).
Proof. exact (canonical_is_canonical tenv s). Qed.

Lemma const_may_be_aliased (tenv : Typing_env.t) (c : const) :
  may_be_aliased tenv (Const c).
Proof. intros _. reflexivity. Qed.

Lemma is_canonical_may_be_aliased (tenv : Typing_env.t) (n : name) :
  Aliases.canonical (Typing_env.aliases tenv) (simple_of_name n)
  = Aliases.Is_canonical ->
  may_be_aliased tenv (simple_of_name n).
Proof. intros Hcanonical _. exact Hcanonical. Qed.

(* Every name mode is at least the mode of the names of types. *)
Lemma at_least_in_types (name_mode : Name_mode.t) :
  name_mode_at_least name_mode Name_mode.in_types.
Proof.
  destruct name_mode; eexists; (split; [ reflexivity | lia ]).
Qed.

Lemma in_types_may_be_aliased (tenv : Typing_env.t) (ty : flambda_type)
    (s : simple) :
  Typing_env.get_alias_then_canonical_simple_exn tenv
    (Some Name_mode.in_types) None ty
  = Some (Some s) ->
  may_be_aliased tenv s.
Proof.
  unfold Typing_env.get_alias_then_canonical_simple_exn,
    Typing_env.get_canonical_simple_exn.
  intros H Hconsistent.
  destruct (get_alias_opt ty) as [alias | ]; [ | discriminate H ].
  destruct (option_map Binding_time.With_name_mode.name_mode
              (Typing_env.binding_time_and_mode_of_simple tenv alias))
    as [name_mode_simple | ]; [ | discriminate H ].
  injection H as H.
  rewrite canonical_at_mode in H; [ | apply at_least_in_types ].
  injection H as <-.
  exact (canonical_element_canonical _ alias Hconsistent).
Qed.

(* ======================================================================== *)
(* The meet of expanded types                                               *)
(* ======================================================================== *)

(* A premise of a lemma of the walk of MeetEnvSteady.v, at
   [steady_aliased] and [may_be_aliased]. *)
Ltac at_steady_aliased Hin :=
  first
    [ exact Hin
    | exact steady_aliased_refl
    | exact steady_aliased_trans
    | exact steady_aliased_replace_equation
    | exact steady_aliased_make_bottom
    | exact steady_aliased_add_alias
    | exact canonical_may_be_aliased
    | exact const_may_be_aliased
    | exact is_canonical_may_be_aliased
    | exact in_types_may_be_aliased ].

(* The four functions of [Meet_env] that a step of the meet calls. *)
Lemma meet_env_functions_steady_aliased : meet_env_functions_R steady_aliased.
Proof.
  intros mh Hmh.
  assert (Hin : meet_in steady_aliased mh) by exact Hmh.
  refine (conj _ (conj _ (conj _ _))).
  - intros env env' n ty H.
    apply (add_equation_strict_in steady_aliased may_be_aliased)
      with (mh := mh) in H;
      [ exact H | at_steady_aliased Hin .. ].
  - intros env env' extension H.
    apply (add_env_extension_strict_in steady_aliased may_be_aliased)
      with (mh := mh) in H;
      [ exact H | at_steady_aliased Hin .. ].
  - intros env env' s1 s2 H.
    apply (add_alias_in steady_aliased may_be_aliased) with (mh := mh) in H;
      [ exact H | at_steady_aliased Hin .. ].
  - intros env env' t1 t2 r H.
    apply (meet_type_in steady_aliased may_be_aliased) with (mh := mh) in H;
      [ exact H | at_steady_aliased Hin .. ].
Qed.

Lemma steady_aliased_add_definition (env env' : Meet_env.t) (x : variable)
    (name_mode : Name_mode.t) (kind : flambda_kind) :
  Meet_env.add_definition env (Name_var x) name_mode kind = Some env' ->
  Typing_env.mem None (Meet_env.typing_env env) (Name_var x) = true ->
  st steady_aliased env env'.
Proof.
  intros H Hmem. unfold st. apply steady_aliased_intro.
  - exact (steady_add_definition add_definition_steady env env' x name_mode
             kind H Hmem).
  - unfold Meet_env.add_definition in H.
    cbn [Typing_env.add_definition] in H. injection H as <-.
    apply aliases_kept_same; reflexivity.
Qed.

(* One step of the meet of expanded types. *)
Theorem meet_expanded_head_step_steady_aliased (join : join_scoped_envs)
    (choices : meet_choices) (mh_rec : meet_expanded_head) :
  join_answers_its_env join ->
  meet_R steady_aliased mh_rec ->
  meet_R steady_aliased (meet_expanded_head_step join choices mh_rec).
Proof.
  exact (meet_expanded_head_step_keeps steady_aliased steady_aliased_refl
           steady_aliased_trans steady_aliased_steady steady_aliased_assume
           steady_aliased_increment_scope steady_aliased_add_definition
           cut_variables_known meet_env_functions_steady_aliased join choices
           mh_rec).
Qed.

(* With this join inside the meet, every answer of the meet of
   expanded types has the relation of the walk, at every fuel. *)
Definition aliased_at_every_fuel (join : join_scoped_envs)
    (choices : meet_choices) : Prop :=
  forall fuel : nat,
    meet_R steady_aliased (Meet.meet_expanded_head join choices fuel).

(* A join that answers its environment is such a join. *)
Theorem answering_join_keeps_aliased (join : join_scoped_envs)
    (choices : meet_choices) :
  join_answers_its_env join -> aliased_at_every_fuel join choices.
Proof.
  intros Hjoin fuel. induction fuel as [ | fuel IH].
  - intros menv menv' e1 e2 r H. discriminate H.
  - exact (meet_expanded_head_step_steady_aliased join choices _ Hjoin IH).
Qed.

(* The meet of expanded types, at a fuel. *)
Theorem meet_expanded_head_steady_aliased (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) :
  aliased_at_every_fuel join choices ->
  meet_R steady_aliased (Meet.meet_expanded_head join choices fuel).
Proof. intros Hmeet. exact (Hmeet fuel). Qed.

(* ======================================================================== *)
(* The functions that Simplify calls                                        *)
(* ======================================================================== *)

(* From an environment that has the invariant, a call that has
   [steady_aliased] keeps what the environment holds aliased. *)
Lemma steady_aliased_keeps (tenv tenv' : Typing_env.t) :
  typing_env_invariant tenv ->
  steady_aliased tenv tenv' ->
  keeps_aliased tenv tenv'.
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

Hypothesis meet_aliased : aliased_at_every_fuel join choices.

Let mh : meet_expanded_head := Meet.meet_expanded_head join choices fuel.

Let mh_in : meet_in steady_aliased mh :=
  meet_expanded_head_steady_aliased join choices fuel meet_aliased.

Lemma use_meet_env_steady_aliased (tenv tenv' : Typing_env.t)
    (f : Meet_env.t -> option Meet_env.t) :
  (forall env env' : Meet_env.t,
     f env = Some env' ->
     steady_aliased (Meet_env.typing_env env) (Meet_env.typing_env env')) ->
  Meet_env.use_meet_env tenv f = Some tenv' ->
  steady_aliased tenv tenv'.
Proof.
  unfold Meet_env.use_meet_env. intros Hf H.
  destruct (f (Meet_env.create tenv)) as [env' | ] eqn:Hcall;
    [ | discriminate H ].
  injection H as <-. exact (Hf _ _ Hcall).
Qed.

Theorem add_equation_steady_aliased (tenv tenv' : Typing_env.t) (n : name)
    (ty : flambda_type) :
  Flambda2_types.add_equation join choices fuel tenv n ty = Some tenv' ->
  steady_aliased tenv tenv'.
Proof.
  apply use_meet_env_steady_aliased. intros env env' H.
  apply (add_equation_in steady_aliased may_be_aliased) with (mh := mh) in H;
    [ exact H | at_steady_aliased mh_in .. ].
Qed.

Theorem add_env_extension_steady_aliased (tenv tenv' : Typing_env.t)
    (extension : env_extension) :
  Flambda2_types.add_env_extension join choices fuel tenv extension
  = Some tenv' ->
  steady_aliased tenv tenv'.
Proof.
  apply use_meet_env_steady_aliased. intros env env' H.
  apply (add_env_extension_in steady_aliased may_be_aliased) with (mh := mh)
    in H;
    [ exact H | at_steady_aliased mh_in .. ].
Qed.

Theorem add_equations_on_params_steady_aliased (tenv tenv' : Typing_env.t)
    (params : list (variable * flambda_kind))
    (param_types : list flambda_type) :
  Flambda2_types.add_equations_on_params join choices fuel tenv params
    param_types
  = Some tenv' ->
  steady_aliased tenv tenv'.
Proof.
  apply use_meet_env_steady_aliased. intros env env' H.
  apply (add_equations_on_params_in steady_aliased may_be_aliased)
    with (mh := mh) in H;
    [ exact H | at_steady_aliased mh_in .. ].
Qed.

Lemma add_relation_steady_aliased (tenv tenv' : Typing_env.t) (n : name)
    (scrutinee : simple) (name_ty : flambda_type)
    (scrutinee_head : variable -> head_of_kind_value) :
  Flambda2_types.add_relation join choices fuel tenv n scrutinee name_ty
    scrutinee_head
  = Some tenv' ->
  steady_aliased tenv tenv'.
Proof.
  apply use_meet_env_steady_aliased. intros env env' H. cbv beta in H.
  destruct (Meet_env.add_equation env n name_ty
              (Meet.meet_expanded_head join choices fuel))
    as [env1 | ] eqn:Hfirst; [ | discriminate H ].
  apply (add_equation_in steady_aliased may_be_aliased) with (mh := mh)
    in Hfirst;
    [ | at_steady_aliased mh_in .. ].
  destruct n as [var | sym].
  - apply (add_equation_on_simple_in steady_aliased may_be_aliased)
      with (mh := mh) in H;
      [ | at_steady_aliased mh_in .. ].
    exact (steady_aliased_trans _ _ _ Hfirst H).
  - injection H as <-. exact Hfirst.
Qed.

Theorem add_is_null_relation_steady_aliased (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) :
  Flambda2_types.add_is_null_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  steady_aliased tenv tenv'.
Proof. apply add_relation_steady_aliased. Qed.

Theorem add_is_int_relation_steady_aliased (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) :
  Flambda2_types.add_is_int_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  steady_aliased tenv tenv'.
Proof. apply add_relation_steady_aliased. Qed.

Theorem add_get_tag_relation_steady_aliased (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) :
  Flambda2_types.add_get_tag_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  steady_aliased tenv tenv'.
Proof. apply add_relation_steady_aliased. Qed.

Theorem meet_steady_aliased (tenv tenv' : Typing_env.t)
    (t1 t2 ty : flambda_type) :
  Meet.meet join choices fuel tenv t1 t2 = Some (Or_bottom.Ok (ty, tenv')) ->
  steady_aliased tenv tenv'.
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
  apply (meet_type_in steady_aliased may_be_aliased) with (mh := mh)
    in Hmeet;
    [ exact Hmeet | at_steady_aliased mh_in .. ].
Qed.

Theorem meet_shape_steady_aliased (tenv tenv' : Typing_env.t)
    (t shape : flambda_type) :
  Meet.meet_shape join choices fuel tenv t shape = Some (Or_bottom.Ok tenv') ->
  steady_aliased tenv tenv'.
Proof.
  unfold Meet.meet_shape. intros H.
  destruct (Typing_env.is_bottom tenv); [ discriminate H | ].
  destruct (Meet.meet join choices fuel tenv t shape)
    as [[[ty tenv1] | ] | ] eqn:Hmeet; try discriminate H.
  injection H as <-. exact (meet_steady_aliased _ _ _ _ _ Hmeet).
Qed.

End Calls.

(* ======================================================================== *)
(* KEPT and MADE, from an environment that has the invariant                *)
(* ======================================================================== *)

Lemma add_alias_not_unknown (tenv : Typing_env.t) (c1 c2 : simple) :
  Typing_env.add_alias tenv c1 c2 <> Some Unknown.
Proof.
  unfold Typing_env.add_alias.
  destruct (Typing_env.aliases_add tenv c1 c2) as [[added | ] | ];
    discriminate.
Qed.

Section Laws.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variable fuel : nat.

Hypothesis meet_aliased : aliased_at_every_fuel join choices.

(* KEPT. *)

Theorem add_equation_keeps_aliased (tenv tenv' : Typing_env.t) (n : name)
    (ty : flambda_type) :
  typing_env_invariant tenv ->
  Flambda2_types.add_equation join choices fuel tenv n ty = Some tenv' ->
  keeps_aliased tenv tenv'.
Proof.
  intros Hinvariant H. apply (steady_aliased_keeps _ _ Hinvariant).
  exact (add_equation_steady_aliased join choices fuel meet_aliased _ _ _ _
           H).
Qed.

Theorem add_env_extension_keeps_aliased (tenv tenv' : Typing_env.t)
    (extension : env_extension) :
  typing_env_invariant tenv ->
  Flambda2_types.add_env_extension join choices fuel tenv extension
  = Some tenv' ->
  keeps_aliased tenv tenv'.
Proof.
  intros Hinvariant H. apply (steady_aliased_keeps _ _ Hinvariant).
  exact (add_env_extension_steady_aliased join choices fuel meet_aliased _ _
           _ H).
Qed.

Theorem add_equations_on_params_keeps_aliased (tenv tenv' : Typing_env.t)
    (params : list (variable * flambda_kind))
    (param_types : list flambda_type) :
  typing_env_invariant tenv ->
  Flambda2_types.add_equations_on_params join choices fuel tenv params
    param_types
  = Some tenv' ->
  keeps_aliased tenv tenv'.
Proof.
  intros Hinvariant H. apply (steady_aliased_keeps _ _ Hinvariant).
  exact (add_equations_on_params_steady_aliased join choices fuel
           meet_aliased _ _ _ _ H).
Qed.

Theorem add_is_null_relation_keeps_aliased (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) :
  typing_env_invariant tenv ->
  Flambda2_types.add_is_null_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  keeps_aliased tenv tenv'.
Proof.
  intros Hinvariant H. apply (steady_aliased_keeps _ _ Hinvariant).
  exact (add_is_null_relation_steady_aliased join choices fuel meet_aliased
           _ _ _ _ H).
Qed.

Theorem add_is_int_relation_keeps_aliased (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) :
  typing_env_invariant tenv ->
  Flambda2_types.add_is_int_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  keeps_aliased tenv tenv'.
Proof.
  intros Hinvariant H. apply (steady_aliased_keeps _ _ Hinvariant).
  exact (add_is_int_relation_steady_aliased join choices fuel meet_aliased
           _ _ _ _ H).
Qed.

Theorem add_get_tag_relation_keeps_aliased (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) :
  typing_env_invariant tenv ->
  Flambda2_types.add_get_tag_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  keeps_aliased tenv tenv'.
Proof.
  intros Hinvariant H. apply (steady_aliased_keeps _ _ Hinvariant).
  exact (add_get_tag_relation_steady_aliased join choices fuel meet_aliased
           _ _ _ _ H).
Qed.

Theorem meet_keeps_aliased (tenv tenv' : Typing_env.t)
    (t1 t2 ty : flambda_type) :
  typing_env_invariant tenv ->
  Meet.meet join choices fuel tenv t1 t2 = Some (Or_bottom.Ok (ty, tenv')) ->
  keeps_aliased tenv tenv'.
Proof.
  intros Hinvariant H. apply (steady_aliased_keeps _ _ Hinvariant).
  exact (meet_steady_aliased join choices fuel meet_aliased _ _ _ _ _ H).
Qed.

Theorem meet_shape_keeps_aliased (tenv tenv' : Typing_env.t)
    (t shape : flambda_type) :
  typing_env_invariant tenv ->
  Meet.meet_shape join choices fuel tenv t shape = Some (Or_bottom.Ok tenv') ->
  keeps_aliased tenv tenv'.
Proof.
  intros Hinvariant H. apply (steady_aliased_keeps _ _ Hinvariant).
  exact (meet_shape_steady_aliased join choices fuel meet_aliased _ _ _ _ H).
Qed.

(* MADE: a name is given the alias type of a simple; the environment
   answered holds the name and the simple aliased. *)
Theorem add_equation_alias_made_from (tenv tenv' : Typing_env.t) (n : name)
    (k : flambda_kind) (a : simple) :
  defined_known tenv ->
  aliases_consistent (Typing_env.aliases tenv) ->
  Flambda2_types.add_equation join choices fuel tenv n (alias_type_of k a)
  = Some tenv' ->
  holds_aliased tenv' (simple_of_name n) a.
Proof.
  intros Hknown Hconsistent Hadd.
  pose proof (meet_expanded_head_steady_aliased join choices fuel
                meet_aliased) as Hmeet.
  unfold Flambda2_types.add_equation, Meet_env.use_meet_env in Hadd.
  destruct (Meet_env.add_equation (Meet_env.create tenv) n
              (alias_type_of k a) _) as [env' | ] eqn:Henv;
    [ | discriminate Hadd ].
  cbn in Hadd. injection Hadd as <-.
  unfold Meet_env.add_equation, Meet_env.bottom_on_exception in Henv.
  destruct (Meet_env.add_equation0 true _ _ _ _) as [[env0 | ] | ] eqn:H0;
    [ | | discriminate Henv ].
  2: { injection Henv as <-. left. reflexivity. }
  injection Henv as <-.
  unfold Meet_env.add_equation0, Meet_env.add_equation_on_simple0 in H0.
  cbn [Meet_env.typing_env Meet_env.create] in H0.
  assert (Halias : get_alias_opt (alias_type_of k a) = Some a).
  { destruct k as [ | [] | | ]; reflexivity. }
  rewrite Halias in H0.
  set (c1 :=
    Typing_env.get_canonical_simple_ignoring_name_mode tenv
      (simple_of_name n)) in H0.
  set (c2 := Typing_env.get_canonical_simple_ignoring_name_mode tenv a)
    in H0.
  unfold Meet_env.add_alias_between_canonicals in H0.
  destruct (simple_equal c1 c2) eqn:Hequal.
  { injection H0 as <-. right. cbn [Meet_env.typing_env Meet_env.create].
    unfold aliased. rewrite <- !get_canonical_simple.
    exact (proj1 (simple_equal_decides_equality c1 c2) Hequal). }
  cbn [Meet_env.typing_env Meet_env.create] in H0.
  destruct (Typing_env.add_alias tenv c1 c2) as [[ | result | ] | ]
    eqn:Hresult; [ | | discriminate H0 | discriminate H0 ].
  { exfalso. exact (add_alias_not_unknown tenv c1 c2 Hresult). }
  apply (record_demotion_in steady_aliased may_be_aliased)
    with (mh := Meet.meet_expanded_head join choices fuel) in H0;
    [ | at_steady_aliased Hmeet .. ].
  cbn [Meet_env.typing_env Meet_env.with_typing_env] in H0.
  pose proof (steady_aliased_add_alias tenv c1 c2 result Hresult
                (canonical_may_be_aliased tenv (simple_of_name n))
                (canonical_may_be_aliased tenv a)) as Hstep.
  destruct (Hstep Hknown) as [[Hknown1 _] Hkept1].
  destruct (Hkept1 Hconsistent) as [Hconsistent1 _].
  destruct (H0 Hknown1) as [_ Hkept0].
  destruct (Hkept0 Hconsistent1) as [_ Hkeeps].
  apply Hkeeps. right.
  destruct (add_alias_some tenv c1 c2 result Hresult)
    as (added & Hadded & ->).
  apply (add_aliased _ _ _ _ c1 c2 added (simple_of_name n) a Hconsistent
           (canonical_is_canonical tenv (simple_of_name n) Hconsistent)
           (canonical_is_canonical tenv a Hconsistent) Hadded).
  right. left.
  split; [ exact (aliased_canonical tenv (simple_of_name n) Hconsistent)
         | exact (aliased_canonical tenv a Hconsistent) ].
Qed.

Theorem add_equation_alias_made (tenv tenv' : Typing_env.t) (n : name)
    (k : flambda_kind) (a : simple) :
  typing_env_invariant tenv ->
  Flambda2_types.add_equation join choices fuel tenv n (alias_type_of k a)
  = Some tenv' ->
  holds_aliased tenv' (simple_of_name n) a.
Proof.
  intros Hinvariant.
  exact (add_equation_alias_made_from tenv tenv' n k a
           (invariant_defined_known tenv Hinvariant)
           (proj1 (proj2 (proj2 (invariant_parts tenv Hinvariant))))).
Qed.

End Laws.

(* ======================================================================== *)
(* Any calls after the equation                                             *)
(* ======================================================================== *)

(* The call keeps the invariant [defined_known] and the aliases. A call
   that defines a variable has this, and is not steady. *)
Definition aliases_carried (tenv tenv' : Typing_env.t) : Prop :=
  defined_known tenv -> defined_known tenv' /\ aliases_kept tenv tenv'.

Lemma steady_aliased_carried (tenv tenv' : Typing_env.t) :
  steady_aliased tenv tenv' -> aliases_carried tenv tenv'.
Proof.
  intros H Hknown. destruct (H Hknown) as [[Hknown' _] Hkept].
  exact (conj Hknown' Hkept).
Qed.

Lemma aliases_carried_refl (tenv : Typing_env.t) : aliases_carried tenv tenv.
Proof. intros Hknown. exact (conj Hknown (aliases_kept_refl tenv)). Qed.

Lemma aliases_carried_trans (tenv1 tenv2 tenv3 : Typing_env.t) :
  aliases_carried tenv1 tenv2 -> aliases_carried tenv2 tenv3 ->
  aliases_carried tenv1 tenv3.
Proof.
  intros H12 H23 Hknown.
  destruct (H12 Hknown) as [Hknown2 Hkept12].
  destruct (H23 Hknown2) as [Hknown3 Hkept23].
  exact (conj Hknown3 (aliases_kept_trans _ _ _ Hkept12 Hkept23)).
Qed.

Lemma add_variable_definition_carried (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (name_mode : Name_mode.t) :
  aliases_carried tenv (Typing_env.add_variable_definition tenv x k name_mode).
Proof.
  intros Hknown. split.
  - exact (add_variable_definition_defined_known tenv x k name_mode Hknown).
  - apply aliases_kept_same; reflexivity.
Qed.

Lemma add_definitions_of_params_carried
    (params : list (variable * flambda_kind)) (tenv : Typing_env.t) :
  aliases_carried tenv (Typing_env.add_definitions_of_params tenv params).
Proof.
  unfold Typing_env.add_definitions_of_params. revert tenv.
  induction params as [ | param params IH]; intros tenv;
    [ apply aliases_carried_refl | ].
  cbn [List.fold_left].
  exact (aliases_carried_trans _ _ _
           (add_variable_definition_carried tenv _ _ _) (IH _)).
Qed.

(* A call that leaves the levels, the variables that are known, the
   aliases and the flag of bottom as they are. *)
Lemma unchanged_carried (tenv tenv' : Typing_env.t) :
  all_levels tenv' = all_levels tenv ->
  (forall x : variable,
     Typing_env.mem None tenv' (Name_var x)
     = Typing_env.mem None tenv (Name_var x)) ->
  Typing_env.is_bottom tenv' = Typing_env.is_bottom tenv ->
  Typing_env.aliases tenv' = Typing_env.aliases tenv ->
  aliases_carried tenv tenv'.
Proof.
  intros Hlevels Hmem Hbottom Haliases Hknown. split.
  - intros level x Hin Hx. rewrite Hlevels in Hin. rewrite Hmem.
    exact (Hknown level x Hin Hx).
  - exact (aliases_kept_same tenv tenv' Hbottom Haliases).
Qed.

Section Path.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variable fuel : nat.

Hypothesis meet_aliased : aliased_at_every_fuel join choices.

(* One call of a function that Simplify calls on a typing environment,
   the join apart. *)
Inductive call : Typing_env.t -> Typing_env.t -> Prop :=
  | Call_add_variable_definition (tenv : Typing_env.t) (x : variable)
      (k : flambda_kind) (name_mode : Name_mode.t) :
    call tenv (Typing_env.add_variable_definition tenv x k name_mode)
  | Call_add_symbol_definition (tenv : Typing_env.t) (sym : symbol) :
    call tenv (Typing_env.add_symbol_definition tenv sym)
  | Call_add_definitions_of_params (tenv : Typing_env.t)
      (params : list (variable * flambda_kind)) :
    call tenv (Typing_env.add_definitions_of_params tenv params)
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

Lemma call_carried (tenv tenv' : Typing_env.t) :
  call tenv tenv' -> aliases_carried tenv tenv'.
Proof.
  intros [tenv0 x k name_mode | tenv0 sym | tenv0 params | tenv0 | tenv0
         | tenv0 rel | tenv0 tenv1 n ty H | tenv0 tenv1 extension H
         | tenv0 tenv1 n scrutinee H | tenv0 tenv1 n scrutinee H
         | tenv0 tenv1 t1 t2 ty H].
  - apply add_variable_definition_carried.
  - apply unchanged_carried; reflexivity.
  - apply add_definitions_of_params_carried.
  - exact (steady_aliased_carried _ _ (steady_aliased_increment_scope tenv0)).
  - apply unchanged_carried; reflexivity.
  - apply unchanged_carried; reflexivity.
  - exact (steady_aliased_carried _ _
             (add_equation_steady_aliased join choices fuel meet_aliased _ _
                _ _ H)).
  - exact (steady_aliased_carried _ _
             (add_env_extension_steady_aliased join choices fuel meet_aliased
                _ _ _ H)).
  - exact (steady_aliased_carried _ _
             (add_is_int_relation_steady_aliased join choices fuel
                meet_aliased _ _ _ _ H)).
  - exact (steady_aliased_carried _ _
             (add_get_tag_relation_steady_aliased join choices fuel
                meet_aliased _ _ _ _ H)).
  - exact (steady_aliased_carried _ _
             (meet_steady_aliased join choices fuel meet_aliased _ _ _ _ _
                H)).
Qed.

Lemma calls_carried (tenv tenv' : Typing_env.t) :
  calls tenv tenv' -> aliases_carried tenv tenv'.
Proof.
  induction 1 as [tenv0 | tenv1 tenv2 tenv3 Hcall _ IH].
  - apply aliases_carried_refl.
  - exact (aliases_carried_trans _ _ _ (call_carried _ _ Hcall) IH).
Qed.

(* From an environment that has the invariant, calls keep what the
   environment holds aliased. *)
Theorem calls_keep_aliased (tenv tenv' : Typing_env.t) :
  typing_env_invariant tenv -> calls tenv tenv' -> keeps_aliased tenv tenv'.
Proof.
  intros Hinvariant Hcalls.
  destruct (calls_carried _ _ Hcalls
              (invariant_defined_known tenv Hinvariant)) as [_ Hkept].
  exact (proj2 (Hkept (proj1 (proj2 (proj2 (invariant_parts tenv
                                              Hinvariant)))))).
Qed.

(* The whole path. Calls come first, from an environment that has the
   invariant; a name is then given the alias type of a simple; other
   calls follow. Every valuation that satisfies the last environment
   strictly gives the name the value of the simple, or gives neither a
   value. *)
Theorem alias_through_calls (tenv0 tenv1 tenv2 tenv3 : Typing_env.t)
    (n : name) (k : flambda_kind) (a : simple) (statics : static_env)
    (valuation : env) :
  typing_env_invariant tenv0 ->
  calls tenv0 tenv1 ->
  Flambda2_types.add_equation join choices fuel tenv1 n (alias_type_of k a)
  = Some tenv2 ->
  calls tenv2 tenv3 ->
  typing_env_satisfied_strictly statics valuation tenv3 ->
  eval_simple valuation (simple_of_name n) = eval_simple valuation a.
Proof.
  intros Hinvariant Hbefore Hequation Hafter Hsatisfied.
  destruct (calls_carried _ _ Hbefore
              (invariant_defined_known tenv0 Hinvariant))
    as [Hknown1 Hkept1].
  destruct (Hkept1 (proj1 (proj2 (proj2 (invariant_parts tenv0
                                           Hinvariant)))))
    as [Hconsistent1 _].
  pose proof (add_equation_alias_made_from join choices fuel meet_aliased
                tenv1 tenv2 n k a Hknown1 Hconsistent1 Hequation) as Hmade.
  destruct (add_equation_steady_aliased join choices fuel meet_aliased _ _ _
              _ Hequation Hknown1) as [[Hknown2 _] Hkept2].
  destruct (Hkept2 Hconsistent1) as [Hconsistent2 _].
  destruct (calls_carried _ _ Hafter Hknown2) as [_ Hkept3].
  destruct (Hkept3 Hconsistent2) as [_ Hkeeps].
  exact (holds_aliased_forces statics valuation tenv3 (simple_of_name n) a
           (Hkeeps _ _ Hmade) Hsatisfied).
Qed.

End Path.
