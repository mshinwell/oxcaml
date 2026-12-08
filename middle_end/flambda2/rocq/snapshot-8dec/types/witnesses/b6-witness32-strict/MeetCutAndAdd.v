(* The model's meet with the join [cut_and_add] inside it (CutAndAdd.v)
   keeps a relation between typing environments.

   The join answers the environment of the meet as it was given, but
   where it is given ONE environment: then it cuts the level out of
   that environment, defines the variables of the level and adds the
   extension of the level. So it does not answer the typing
   environment that it is given, and the theorems of MeetStepSteady.v
   and of MeetStepOnce.v are not about it. Those of MeetStepJoined.v
   are.

   [cut_and_add_within]: the join has [join_within R] (MeetStepJoined.v)
   at a meet of expanded types [mh], for a relation [R] that
   [Meet_env.add_env_extension] with [mh] has, where that function
   also keeps the variables that are known.

   [steady_known] is the relation of a call that is steady
   (MeetSteadyInterface1.v) and after which every variable that was
   known is known. [cut_and_add_steady_known]: every answer of the
   meet of expanded types with this join has it, at every fuel and for
   any choices. So that meet is steady ([cut_and_add_meet_steady]):
   it brings no variable in.

   [cut_and_add_keeps_where]: for a relation that has the premises of
   the step (MeetStepJoined.v) and that [Meet_env.add_env_extension]
   has, every answer of the meet of expanded types with this join has
   the relation, at every fuel. [cut_and_add_keeps] and
   [cut_and_add_keeps_once] are the two cases of MeetStepJoined.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvInvariantSpec FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  MeetSteadyInterface1 MeetEnvSteady MeetStepJoined CutAndAdd.
Import ListNotations.

(* ======================================================================== *)
(* The join, under a relation                                               *)
(* ======================================================================== *)

Section Join.

Variable R : Typing_env.t -> Typing_env.t -> Prop.

Hypothesis R_refl : forall tenv : Typing_env.t, R tenv tenv.
Hypothesis R_trans :
  forall tenv1 tenv2 tenv3 : Typing_env.t,
    R tenv1 tenv2 -> R tenv2 tenv3 -> R tenv1 tenv3.
Hypothesis R_steady :
  forall tenv tenv' : Typing_env.t, R tenv tenv' -> steady tenv tenv'.

Variable choices : meet_choices.

Hypothesis R_define :
  forall (env env' : Meet_env.t) (x : variable) (kind : flambda_kind),
    define_in_types choices env x kind = Some env' ->
    Typing_env.mem None (Meet_env.typing_env env) (Name_var x) = true ->
    st R env env'.

Variable mh : meet_expanded_head.

(* What is assumed of [Meet_env.add_env_extension] with [mh]: its
   answer has the relation, and knows the variables that the
   environment given knows if that one has the invariant. *)
Hypothesis added_has_R :
  forall (env env' : Meet_env.t) (extension : env_extension),
    Meet_env.add_env_extension env extension mh = Some env' -> st R env env'.
Hypothesis added_knows :
  forall (env env' : Meet_env.t) (extension : env_extension),
    Meet_env.add_env_extension env extension mh = Some env' ->
    defined_known (Meet_env.typing_env env) ->
    forall y : variable,
      Typing_env.mem None (Meet_env.typing_env env) (Name_var y) = true ->
      Typing_env.mem None (Meet_env.typing_env env') (Name_var y) = true.

Lemma cut_and_add_within : join_within R (cut_and_add choices) mh.
Proof.
  intros cut_after initial_env result initial_tenv scoped_envs Hknown
    Hjoined Hjoin.
  destruct scoped_envs as [ | scoped_env [ | scoped_env' rest]];
    cbn [cut_and_add] in Hjoin.
  - injection Hjoin as <-. split; [ apply R_refl | intros y Hy; exact Hy ].
  - destruct (Typing_env.cut scoped_env cut_after) as [level | ] eqn:Hcut;
      [ | discriminate Hjoin ].
    cbv beta iota in Hjoin.
    destruct (add_defined_vars choices initial_env level) as [defined | ]
      eqn:Hadd; [ | discriminate Hjoin ].
    cbv beta iota in Hjoin.
    exact (cut_define_add_within R R_refl R_trans R_steady
             cut_variables_known choices R_define cut_after initial_env
             defined result scoped_env level Hknown
             (Hjoined scoped_env (or_introl eq_refl)) Hcut Hadd
             (added_has_R _ _ _ Hjoin) (added_knows _ _ _ Hjoin)).
  - injection Hjoin as <-. split; [ apply R_refl | intros y Hy; exact Hy ].
Qed.

End Join.

(* ======================================================================== *)
(* Steady, and what is known stays known                                    *)
(* ======================================================================== *)

(* From an environment that has the invariant, the call is steady and
   the second environment knows every variable that the first knows. *)
Definition steady_known (tenv tenv' : Typing_env.t) : Prop :=
  defined_known tenv ->
  (defined_known tenv' /\ no_new_variable tenv tenv')
  /\ forall y : variable,
       Typing_env.mem None tenv (Name_var y) = true ->
       Typing_env.mem None tenv' (Name_var y) = true.

Lemma steady_known_steady (tenv tenv' : Typing_env.t) :
  steady_known tenv tenv' -> steady tenv tenv'.
Proof. intros H Hknown. exact (proj1 (H Hknown)). Qed.

Lemma steady_known_assume (tenv tenv' : Typing_env.t) :
  (defined_known tenv -> steady_known tenv tenv') -> steady_known tenv tenv'.
Proof. intros H Hknown. exact (H Hknown Hknown). Qed.

Lemma steady_known_refl (tenv : Typing_env.t) : steady_known tenv tenv.
Proof.
  intros Hknown.
  split; [ exact (steady_refl tenv Hknown) | intros y Hy; exact Hy ].
Qed.

Lemma steady_known_trans (tenv1 tenv2 tenv3 : Typing_env.t) :
  steady_known tenv1 tenv2 -> steady_known tenv2 tenv3 ->
  steady_known tenv1 tenv3.
Proof.
  intros H12 H23 Hknown.
  destruct (H12 Hknown) as [[Hknown2 Hnew2] Hkept2].
  destruct (H23 Hknown2) as [[Hknown3 Hnew3] Hkept3].
  split; [ split; [ exact Hknown3 | ] | ].
  - intros x Hx. exact (Hnew2 x (Hnew3 x Hx)).
  - intros y Hy. exact (Hkept3 y (Hkept2 y Hy)).
Qed.

Lemma same_variables_steady_known (tenv tenv' : Typing_env.t) :
  same_variables tenv tenv' -> steady_known tenv tenv'.
Proof.
  intros Hsame Hknown.
  split; [ exact (same_variables_steady _ _ Hsame Hknown) | ].
  intros y Hy. rewrite (proj1 Hsame y). exact Hy.
Qed.

Lemma steady_known_increment_scope (tenv : Typing_env.t) :
  steady_known tenv (Typing_env.increment_scope tenv).
Proof.
  exact (same_variables_steady_known _ _
           (increment_scope_same_variables tenv)).
Qed.

Lemma steady_known_add_definition (env env' : Meet_env.t) (x : variable)
    (name_mode : Name_mode.t) (kind : flambda_kind) :
  Meet_env.add_definition env (Name_var x) name_mode kind = Some env' ->
  Typing_env.mem None (Meet_env.typing_env env) (Name_var x) = true ->
  st steady_known env env'.
Proof.
  intros H Hmem Hknown. split.
  - destruct (add_definition_steady env env' (Name_var x) name_mode kind H)
      as [Hkept Hnew].
    split; [ exact (Hkept Hknown) | ].
    intros y Hy. destruct (Hnew y Hy) as [Heq | Hy']; [ | exact Hy' ].
    injection Heq as <-. exact Hmem.
  - intros y Hy.
    exact (add_definition_keeps_known env env' (Name_var x) name_mode kind y
             H Hy).
Qed.

(* A premise of a lemma of the walk of MeetEnvSteady.v, at
   [steady_known] and with nothing asked of what is given to
   [Typing_env.add_alias]. *)
Ltac at_steady_known Hin :=
  first
    [ exact Hin
    | exact steady_known_refl
    | exact steady_known_trans
    | (intros; apply same_variables_steady_known;
       apply replace_equation_same_variables)
    | (intros; apply same_variables_steady_known;
       apply make_bottom_same_variables)
    | (intros; apply same_variables_steady_known;
       eapply add_alias_same_variables; eassumption)
    | (intros; exact I) ].

(* The four functions of [Meet_env] that a step of the meet calls. *)
Lemma meet_env_functions_steady_known : meet_env_functions_R steady_known.
Proof.
  intros mh Hmh.
  assert (Hin : meet_in steady_known mh) by exact Hmh.
  refine (conj _ (conj _ (conj _ _))).
  - intros env env' n ty H.
    apply (add_equation_strict_in steady_known (fun _ _ => True))
      with (mh := mh) in H;
      [ exact H | at_steady_known Hin .. ].
  - intros env env' extension H.
    apply (add_env_extension_strict_in steady_known (fun _ _ => True))
      with (mh := mh) in H;
      [ exact H | at_steady_known Hin .. ].
  - intros env env' s1 s2 H.
    apply (add_alias_in steady_known (fun _ _ => True)) with (mh := mh) in H;
      [ exact H | at_steady_known Hin .. ].
  - intros env env' t1 t2 r H.
    apply (meet_type_in steady_known (fun _ _ => True)) with (mh := mh) in H;
      [ exact H | at_steady_known Hin .. ].
Qed.

(* And the function that the join calls. *)
Lemma add_env_extension_steady_known (mh : meet_expanded_head) :
  meet_R steady_known mh ->
  forall (env env' : Meet_env.t) (extension : env_extension),
    Meet_env.add_env_extension env extension mh = Some env' ->
    st steady_known env env'.
Proof.
  intros Hmh env env' extension H.
  assert (Hin : meet_in steady_known mh) by exact Hmh.
  apply (add_env_extension_in steady_known (fun _ _ => True)) with (mh := mh)
    in H;
    [ exact H | at_steady_known Hin .. ].
Qed.

(* ======================================================================== *)
(* The meet with this join                                                  *)
(* ======================================================================== *)

Theorem cut_and_add_steady_known (choices : meet_choices) (fuel : nat) :
  meet_R steady_known
    (Meet.meet_expanded_head (cut_and_add choices) choices fuel).
Proof.
  induction fuel as [ | fuel IH].
  - intros menv menv' e1 e2 r H. discriminate H.
  - apply (meet_expanded_head_step_keeps_joined steady_known
             steady_known_refl steady_known_trans steady_known_steady
             steady_known_assume steady_known_increment_scope
             steady_known_add_definition cut_variables_known
             meet_env_functions_steady_known (cut_and_add choices) choices _);
      [ | exact IH ].
    apply (cut_and_add_within steady_known steady_known_refl
             steady_known_trans steady_known_steady choices).
    + exact (define_in_types_known steady_known choices steady_known_refl
               steady_known_add_definition).
    + exact (add_env_extension_steady_known _ IH).
    + intros env env' extension H Hknown.
      exact (proj2 (add_env_extension_steady_known _ IH env env' extension H
                      Hknown)).
Qed.

(* The meet of expanded types with this join brings no variable in. *)
Theorem cut_and_add_meet_steady (choices : meet_choices) (fuel : nat) :
  meet_steady (Meet.meet_expanded_head (cut_and_add choices) choices fuel).
Proof.
  intros menv menv' e1 e2 r H.
  exact (steady_known_steady _ _
           (cut_and_add_steady_known choices fuel menv menv' e1 e2 r H)).
Qed.

(* ======================================================================== *)
(* Another relation                                                         *)
(* ======================================================================== *)

Section Kept.

Variable R : Typing_env.t -> Typing_env.t -> Prop.

Hypothesis R_refl : forall tenv : Typing_env.t, R tenv tenv.
Hypothesis R_trans :
  forall tenv1 tenv2 tenv3 : Typing_env.t,
    R tenv1 tenv2 -> R tenv2 tenv3 -> R tenv1 tenv3.
Hypothesis R_steady :
  forall tenv tenv' : Typing_env.t, R tenv tenv' -> steady tenv tenv'.
Hypothesis R_assume :
  forall tenv tenv' : Typing_env.t,
    (defined_known tenv -> R tenv tenv') -> R tenv tenv'.
Hypothesis R_increment_scope :
  forall tenv : Typing_env.t, R tenv (Typing_env.increment_scope tenv).
Hypothesis functions_have_R : meet_env_functions_R R.

(* [Meet_env.add_env_extension], which the join calls, has the
   relation under [meet_R] of the meet that it is given. *)
Hypothesis added_has_R :
  forall mh : meet_expanded_head,
    meet_R R mh ->
    forall (env env' : Meet_env.t) (extension : env_extension),
      Meet_env.add_env_extension env extension mh = Some env' ->
      st R env env'.

Variable choices : meet_choices.

Theorem cut_and_add_keeps_where (fuel : nat) :
  (forall (env env' : Meet_env.t) (x : variable) (kind : flambda_kind),
     define_in_types choices env x kind = Some env' ->
     Typing_env.mem None (Meet_env.typing_env env) (Name_var x) = true ->
     st R env env') ->
  meet_R R (Meet.meet_expanded_head (cut_and_add choices) choices fuel).
Proof.
  intros R_define. induction fuel as [ | fuel IH].
  - intros menv menv' e1 e2 r H. discriminate H.
  - apply (meet_expanded_head_step_keeps_joined_where R R_refl R_trans
             R_steady R_assume R_increment_scope choices R_define
             cut_variables_known functions_have_R (cut_and_add choices) _);
      [ | exact IH ].
    apply (cut_and_add_within R R_refl R_trans R_steady choices R_define).
    + exact (added_has_R _ IH).
    + intros env env' extension H Hknown.
      exact (proj2 (add_env_extension_steady_known _
                      (cut_and_add_steady_known choices fuel) env env'
                      extension H Hknown)).
Qed.

(* For a relation that the definition of a known variable has. *)
Theorem cut_and_add_keeps (fuel : nat) :
  (forall (env env' : Meet_env.t) (x : variable) (name_mode : Name_mode.t)
     (kind : flambda_kind),
     Meet_env.add_definition env (Name_var x) name_mode kind = Some env' ->
     Typing_env.mem None (Meet_env.typing_env env) (Name_var x) = true ->
     st R env env') ->
  meet_R R (Meet.meet_expanded_head (cut_and_add choices) choices fuel).
Proof.
  intros Hdefinition. apply cut_and_add_keeps_where.
  exact (define_in_types_known R choices R_refl Hdefinition).
Qed.

(* For choices that do not define a known variable again. *)
Theorem cut_and_add_keeps_once (fuel : nat) :
  define_again choices = false ->
  meet_R R (Meet.meet_expanded_head (cut_and_add choices) choices fuel).
Proof.
  intros Honce. apply cut_and_add_keeps_where.
  intros env env' x kind Hdefine Hknown.
  rewrite (define_in_types_once choices env env' x kind Honce Hdefine Hknown).
  apply R_refl.
Qed.

End Kept.
