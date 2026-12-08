(* A typing environment holds two simples aliased: the relation, what
   it forces of a valuation, the calls that keep it, and the equation
   that makes it for a variable that is just defined.

   [holds_aliased tenv s1 s2]: the environment is bottom, or the two
   simples are in one class of its aliases ([aliased],
   FlambdaEnvAliasesSpec.v). [keeps_aliased tenv tenv']: what the first
   holds aliased, the second holds aliased.

   FORCES. [holds_aliased_forces]: under a valuation that satisfies the
   environment strictly, two simples that it holds aliased have the
   same value, or neither has a value. [holds_aliased_forces_but] is
   the same with any names exempt.

   KEPT, by the calls that do not meet. [add_variable_definition],
   [add_symbol_definition], [increment_scope],
   [bump_current_level_scope], [with_code_age_relation], [closure_env],
   [add_definitions_of_params] and [replace_equation] hold aliased
   after exactly what was held before. [make_bottom] holds every two
   simples aliased.

   MADE, for a variable that is just defined. The environment [tenv]
   has the invariant ([typing_env_invariant]) and does not know the
   variable [p]. [p] is defined at the kind [k] and
   [Flambda2_types.add_equation] then gives it the alias type of a
   simple [a] at [k], with any join, choices, fuel and name mode. For
   every environment [tenv'] that the equation answers:
   - [alias_of_new_variable_made]: [tenv'] holds [p] and [a] aliased;
   - [alias_of_new_variable_kept]: [tenv'] holds aliased what [tenv]
     holds aliased;
   - [alias_of_new_variable_mem]: [tenv'] knows the names that the
     environment knows after the definition;
   - [alias_of_new_variable_invariant]: [tenv'] has the invariant, if
     [tenv] knows [a].
   Nothing is asked of [a] for the first three. The proof goes through
   every answer of the equation ([alias_of_new_variable_cases]): the
   variable is demoted, its type has no head, and a meet whose left
   head is unknown or bottom adds nothing.

   The parameters of a handler. [params_aliased] defines each
   parameter and gives it the alias type of its argument, in turn.
   [params_aliased_hold]: from an environment that has the invariant,
   does not know the parameters and knows the arguments, the last
   environment holds each parameter and its argument aliased.
   [params_aliased_values]: so every valuation that satisfies the last
   environment strictly gives each parameter the value of its
   argument, or gives neither a value. *)

(* This copy is B6's file with the places changed that the model with a
   number of turns in the meet's environment forces (item B2S; the tree
   overnight-8dec/stream-b/b2/strict-trial/tree). There the functions
   that add a type to a canonical element are one function on a number
   of turns. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs FlambdaCodeAgeRelation
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetEnvAliasStepProofs.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The relation                                                             *)
(* ======================================================================== *)

(* The environment holds the two simples aliased: it is bottom, or the
   two are in one class of its aliases. *)
Definition holds_aliased (tenv : Typing_env.t) (s1 s2 : simple) : Prop :=
  Typing_env.is_bottom tenv = true
  \/ aliased (Typing_env.aliases tenv) s1 s2.

(* What the first environment holds aliased, the second holds aliased. *)
Definition keeps_aliased (tenv tenv' : Typing_env.t) : Prop :=
  forall s1 s2 : simple,
    holds_aliased tenv s1 s2 -> holds_aliased tenv' s1 s2.

Lemma holds_aliased_refl (tenv : Typing_env.t) (s : simple) :
  holds_aliased tenv s s.
Proof. right. reflexivity. Qed.

Lemma holds_aliased_sym (tenv : Typing_env.t) (s1 s2 : simple) :
  holds_aliased tenv s1 s2 -> holds_aliased tenv s2 s1.
Proof.
  intros [H | H]; [ left; exact H | right; symmetry; exact H ].
Qed.

Lemma holds_aliased_trans (tenv : Typing_env.t) (s1 s2 s3 : simple) :
  holds_aliased tenv s1 s2 -> holds_aliased tenv s2 s3 ->
  holds_aliased tenv s1 s3.
Proof.
  intros [H | H] [H' | H']; try (left; assumption).
  right. exact (eq_trans H H').
Qed.

Lemma keeps_aliased_refl (tenv : Typing_env.t) : keeps_aliased tenv tenv.
Proof. intros s1 s2 H. exact H. Qed.

Lemma keeps_aliased_trans (tenv1 tenv2 tenv3 : Typing_env.t) :
  keeps_aliased tenv1 tenv2 -> keeps_aliased tenv2 tenv3 ->
  keeps_aliased tenv1 tenv3.
Proof. intros H12 H23 s1 s2 H. exact (H23 s1 s2 (H12 s1 s2 H)). Qed.

(* ======================================================================== *)
(* The relation forces the values                                           *)
(* ======================================================================== *)

(* Under a valuation that satisfies the environment, with any names
   exempt, two simples that the environment holds aliased have the same
   value, or neither has a value. *)
Theorem holds_aliased_forces_but (exempt : name -> Prop)
    (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (s1 s2 : simple) :
  holds_aliased tenv s1 s2 ->
  typing_env_satisfied_but exempt statics valuation tenv ->
  eval_simple valuation s1 = eval_simple valuation s2.
Proof.
  intros [Hbottom | Haliased] (Hnot_bottom & _ & Hrespected).
  - rewrite Hbottom in Hnot_bottom. discriminate Hnot_bottom.
  - exact (respected_aliased _ valuation s1 s2 Hrespected Haliased).
Qed.

Theorem holds_aliased_forces (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (s1 s2 : simple) :
  holds_aliased tenv s1 s2 ->
  typing_env_satisfied_strictly statics valuation tenv ->
  eval_simple valuation s1 = eval_simple valuation s2.
Proof. exact (holds_aliased_forces_but _ statics valuation tenv s1 s2). Qed.

(* ======================================================================== *)
(* Calls that keep the aliases and the flag of bottom                       *)
(* ======================================================================== *)

Lemma holds_aliased_same (tenv tenv' : Typing_env.t) (s1 s2 : simple) :
  Typing_env.is_bottom tenv' = Typing_env.is_bottom tenv ->
  Typing_env.aliases tenv' = Typing_env.aliases tenv ->
  (holds_aliased tenv' s1 s2 <-> holds_aliased tenv s1 s2).
Proof.
  intros Hbottom Haliases. unfold holds_aliased.
  rewrite Hbottom, Haliases. reflexivity.
Qed.

Lemma keeps_aliased_same (tenv tenv' : Typing_env.t) :
  Typing_env.is_bottom tenv' = Typing_env.is_bottom tenv ->
  Typing_env.aliases tenv' = Typing_env.aliases tenv ->
  keeps_aliased tenv tenv'.
Proof.
  intros Hbottom Haliases s1 s2.
  exact (proj2 (holds_aliased_same tenv tenv' s1 s2 Hbottom Haliases)).
Qed.

Theorem add_variable_definition_holds_aliased (tenv : Typing_env.t)
    (var : variable) (kind : flambda_kind) (name_mode : Name_mode.t)
    (s1 s2 : simple) :
  holds_aliased (Typing_env.add_variable_definition tenv var kind name_mode)
    s1 s2
  <-> holds_aliased tenv s1 s2.
Proof. apply holds_aliased_same; reflexivity. Qed.

Theorem add_symbol_definition_holds_aliased (tenv : Typing_env.t)
    (sym : symbol) (s1 s2 : simple) :
  holds_aliased (Typing_env.add_symbol_definition tenv sym) s1 s2
  <-> holds_aliased tenv s1 s2.
Proof. apply holds_aliased_same; reflexivity. Qed.

Theorem increment_scope_holds_aliased (tenv : Typing_env.t)
    (s1 s2 : simple) :
  holds_aliased (Typing_env.increment_scope tenv) s1 s2
  <-> holds_aliased tenv s1 s2.
Proof. apply holds_aliased_same; reflexivity. Qed.

Theorem bump_current_level_scope_holds_aliased (tenv : Typing_env.t)
    (s1 s2 : simple) :
  holds_aliased (Typing_env.bump_current_level_scope tenv) s1 s2
  <-> holds_aliased tenv s1 s2.
Proof. apply holds_aliased_same; reflexivity. Qed.

Theorem with_code_age_relation_holds_aliased (tenv : Typing_env.t)
    (rel : Code_age_relation.t) (s1 s2 : simple) :
  holds_aliased (Typing_env.with_code_age_relation tenv rel) s1 s2
  <-> holds_aliased tenv s1 s2.
Proof. apply holds_aliased_same; reflexivity. Qed.

Theorem closure_env_holds_aliased (tenv : Typing_env.t) (s1 s2 : simple) :
  holds_aliased (Typing_env.closure_env tenv) s1 s2
  <-> holds_aliased tenv s1 s2.
Proof. apply holds_aliased_same; reflexivity. Qed.

Theorem add_definitions_of_params_holds_aliased
    (params : list (variable * flambda_kind)) (tenv : Typing_env.t)
    (s1 s2 : simple) :
  holds_aliased (Typing_env.add_definitions_of_params tenv params) s1 s2
  <-> holds_aliased tenv s1 s2.
Proof.
  unfold Typing_env.add_definitions_of_params. revert tenv.
  induction params as [ | param params IH]; intros tenv; [ reflexivity | ].
  cbn [List.fold_left]. rewrite IH.
  apply add_variable_definition_holds_aliased.
Qed.

Theorem replace_equation_holds_aliased (tenv : Typing_env.t) (n : name)
    (ty : flambda_type) (s1 s2 : simple) :
  holds_aliased (Typing_env.replace_equation tenv n ty) s1 s2
  <-> holds_aliased tenv s1 s2.
Proof.
  apply holds_aliased_same; [ reflexivity | ].
  apply replace_equation_aliases.
Qed.

Theorem make_bottom_holds_aliased (tenv : Typing_env.t) (s1 s2 : simple) :
  holds_aliased (Typing_env.make_bottom tenv) s1 s2.
Proof. left. reflexivity. Qed.

(* ======================================================================== *)
(* The canonical elements of a typing environment                           *)
(* ======================================================================== *)

(* The canonical element that the environment answers for a simple is
   that of the class of the simple. *)
Lemma get_canonical_simple (tenv : Typing_env.t) (s : simple) :
  Typing_env.get_canonical_simple_ignoring_name_mode tenv s
  = canonical_element_of (Typing_env.aliases tenv) s.
Proof.
  destruct s as [x | sym | c];
    cbn [Typing_env.get_canonical_simple_ignoring_name_mode].
  - exact (get_canonical_ignoring_name_mode _ (Name_var x)).
  - exact (get_canonical_ignoring_name_mode _ (Name_symbol sym)).
  - reflexivity.
Qed.

Lemma canonical_is_canonical (tenv : Typing_env.t) (s : simple) :
  aliases_consistent (Typing_env.aliases tenv) ->
  is_canonical (Typing_env.aliases tenv)
    (Typing_env.get_canonical_simple_ignoring_name_mode tenv s).
Proof.
  intros Hconsistent. rewrite get_canonical_simple.
  exact (canonical_element_canonical _ s Hconsistent).
Qed.

Lemma aliased_canonical (tenv : Typing_env.t) (s : simple) :
  aliases_consistent (Typing_env.aliases tenv) ->
  aliased (Typing_env.aliases tenv) s
    (Typing_env.get_canonical_simple_ignoring_name_mode tenv s).
Proof.
  intros Hconsistent. unfold aliased. rewrite get_canonical_simple.
  symmetry. exact (canonical_element_idempotent _ s Hconsistent).
Qed.

(* The parts of the invariant that are used here. *)
Lemma invariant_parts (tenv : Typing_env.t) :
  typing_env_invariant tenv ->
  binding_times_bounded tenv
  /\ binding_times_in_range tenv
  /\ aliases_consistent (Typing_env.aliases tenv)
  /\ aliases_known tenv.
Proof.
  intros Hinvariant.
  destruct (invariant_elim tenv Hinvariant)
    as [((Hbounded & Hrange & _) & _ & (Hconsistent & _ & Hknown & _)) _].
  auto.
Qed.

(* A variable that the environment does not know is the canonical
   element of its class, and of no other simple. *)
Lemma unknown_variable_canonical (tenv : Typing_env.t) (p : variable) :
  typing_env_invariant tenv ->
  Typing_env.mem None tenv (Name_var p) = false ->
  canonical_element_of (Typing_env.aliases tenv) (Var p) = Var p.
Proof.
  intros Hinvariant Hunknown.
  destruct (invariant_parts tenv Hinvariant) as (_ & _ & Hconsistent & Hknown).
  rewrite <- (get_canonical_ignoring_name_mode _ (Name_var p)).
  apply canonical_element_unmentioned. intros Hmention.
  rewrite (mentioned_known tenv _ Hconsistent Hknown Hmention) in Hunknown.
  discriminate Hunknown.
Qed.

Lemma canonical_unknown_variable (tenv : Typing_env.t) (p : variable)
    (a : simple) :
  typing_env_invariant tenv ->
  Typing_env.mem None tenv (Name_var p) = false ->
  canonical_element_of (Typing_env.aliases tenv) a = Var p ->
  a = Var p.
Proof.
  intros Hinvariant Hunknown Hcanonical.
  destruct (invariant_parts tenv Hinvariant) as (_ & _ & Hconsistent & Hknown).
  assert (Hname :
    forall n : name,
      canonical_element_of (Typing_env.aliases tenv) (simple_of_name n)
      = Var p ->
      n = Name_var p).
  { intros n Hn. rewrite <- (get_canonical_ignoring_name_mode _ n) in Hn.
    destruct (canonical_element_mentioned _ n (Name_var p) Hn)
      as [Heq | Hmention]; [ symmetry; exact Heq | ].
    rewrite (mentioned_known tenv _ Hconsistent Hknown Hmention) in Hunknown.
    discriminate Hunknown. }
  destruct a as [y | sym | c].
  - injection (Hname (Name_var y) Hcanonical) as ->. reflexivity.
  - discriminate (Hname (Name_symbol sym) Hcanonical).
  - discriminate Hcanonical.
Qed.

(* A variable that is just defined is not earlier than another simple,
   in the order that chooses the canonical element. *)
Lemma new_variable_not_earlier (tenv : Typing_env.t) (p : variable)
    (k : flambda_kind) (name_mode : Name_mode.t) (c : simple) :
  typing_env_invariant tenv ->
  c <> Var p ->
  let defined := Typing_env.add_variable_definition tenv p k name_mode in
  Aliases.defined_earlier (Typing_env.binding_time_resolver defined)
    (Typing_env.names_to_types defined) (Var p) c
  = false.
Proof.
  intros Hinvariant Hother defined.
  destruct (invariant_parts tenv Hinvariant) as (Hbounded & Hrange & _).
  destruct c as [y | sym | cst]; [ | reflexivity | reflexivity ].
  destruct (Aliases.defined_earlier _ _ (Var p) (Var y)) eqn:Hearlier;
    [ exfalso | reflexivity ].
  change (Var p) with (simple_of_name (Name_var p)) in Hearlier.
  change (Var y) with (simple_of_name (Name_var y)) in Hearlier.
  rewrite defined_earlier_names in Hearlier.
  apply variable_earlier in Hearlier.
  assert (Hp :
    binding_time_in (Typing_env.names_to_types defined) p
    = Typing_env.next_binding_time tenv).
  { unfold binding_time_in, Aliases.binding_time_and_name_mode, defined.
    rewrite add_variable_definition_lookup. cbn. rewrite Pos.eqb_refl.
    reflexivity. }
  assert (Hy :
    binding_time_in (Typing_env.names_to_types defined) y
    < Typing_env.next_binding_time tenv).
  { unfold binding_time_in, Aliases.binding_time_and_name_mode, defined.
    rewrite add_variable_definition_lookup.
    assert (Hne : name_eqb (Name_var y) (Name_var p) = false).
    { cbn. apply Pos.eqb_neq. intros ->. apply Hother. reflexivity. }
    rewrite Hne.
    destruct (Keyed.lookup name_eqb (Name_var y)
                (Typing_env.names_to_types tenv))
      as [[ty binding_time_and_mode] | ] eqn:Hlookup.
    - exact (proj2 (Hrange y ty binding_time_and_mode Hlookup)).
    - destruct Hbounded as [Hmin Hnext]. cbn.
      unfold Binding_time.imported_variables.
      unfold Binding_time.earliest_var in Hmin. lia. }
  rewrite Hp in Hearlier. lia.
Qed.

(* ======================================================================== *)
(* A new variable is given the alias type of a simple                       *)
(* ======================================================================== *)

(* A meet whose left head is unknown or bottom, where it answers an
   environment, answers the one that it is given, with the right input
   or both. *)
Lemma meet_of_no_head_left (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (env env' : Meet_env.t)
    (e1 e2 : Expanded_type.t) (r : meet_return_value Expanded_type.t) :
  Expanded_type.descr e1 = Unknown \/ Expanded_type.descr e1 = Bottom ->
  Meet.meet_expanded_head join choices fuel env e1 e2
  = Some (Meet_result.Ok r env') ->
  env' = env /\ (r = Right_input \/ r = Both_inputs).
Proof.
  intros Hleft Hmeet. destruct fuel as [ | fuel]; [ discriminate Hmeet | ].
  cbn [Meet.meet_expanded_head] in Hmeet.
  unfold meet_expanded_head_step, meet_or_unknown_or_bottom in Hmeet.
  destruct Hleft as [Hleft | Hleft]; rewrite Hleft in Hmeet;
    destruct (Expanded_type.descr e2); try discriminate Hmeet;
    injection Hmeet as <- <-; auto.
Qed.

(* A head that is unknown or bottom, added to a canonical element in an
   environment of the meet that is adding no other equation, raises
   bottom or leaves the environment as it is. *)
Lemma no_head_on_canonical (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (env : Meet_env.t) (c : simple)
    (e : Expanded_type.t) (r : Or_bottom.t Meet_env.t) :
  Meet_env.adding_equations_for_names env = [] ->
  Expanded_type.descr e = Unknown \/ Expanded_type.descr e = Bottom ->
  Meet_env.add_or_delay_concrete_equation_on_canonical true env c e
    (Meet.meet_expanded_head join choices fuel)
  = Some r ->
  r = Or_bottom.Bottom \/ r = Or_bottom.Ok env.
Proof.
  intros Hnames Hdescr Hadd.
  assert (Hname :
    forall (again : Meet_env.add_to_canonical) (n : name),
      Meet_env.add_or_delay_concrete_equation_on_canonical_name_with again
        true env n e (Meet.meet_expanded_head join choices fuel)
      = Some r ->
      r = Or_bottom.Bottom \/ r = Or_bottom.Ok env).
  { intros again n Hn.
    unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name_with
      in Hn.
    rewrite Hnames in Hn. cbn [Keyed.among existsb] in Hn.
    unfold Meet_env.adding_equation_for_name,
      Meet_env.add_concrete_equation_on_canonical_name_with in Hn.
    cbn [Meet_env.typing_env] in Hn.
    destruct (Typing_env.find _ n _) as [existing | ]; [ | discriminate Hn ].
    destruct (Expanded_type.of_non_alias_type existing) as [e2 | ];
      [ | discriminate Hn ].
    destruct (Meet.meet_expanded_head join choices fuel _ e e2)
      as [[r0 | r0 env3] | ] eqn:Hmeet; [ | | discriminate Hn ].
    - injection Hn as <-. left. reflexivity.
    - destruct (meet_of_no_head_left _ _ _ _ _ _ _ _ Hdescr Hmeet)
        as [-> [-> | ->]]; injection Hn as <-; right;
        destruct env as [tenv names avoid]; cbn in Hnames; subst names;
        reflexivity. }
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical in Hadd.
  cbn [Meet_env.add_or_delay_concrete_equation_on_canonical_fuel] in Hadd.
  cbv zeta in Hadd.
  destruct c as [y | sym | cst];
    [ exact (Hname _ _ Hadd) | exact (Hname _ _ Hadd) | ].
  unfold Meet_env.add_concrete_equation_on_const in Hadd.
  destruct (Meet.meet_expanded_head join choices fuel env e _)
    as [[r0 | r0 env3] | ] eqn:Hmeet; [ | | discriminate Hadd ].
  - injection Hadd as <-. left. reflexivity.
  - destruct (meet_of_no_head_left _ _ _ _ _ _ _ _ Hdescr Hmeet) as [-> _].
    injection Hadd as <-. right. reflexivity.
Qed.

(* The type that the environment finds for a variable that is just
   defined, whatever its aliases. *)
Lemma find_new_variable (tenv : Typing_env.t) (p : variable)
    (k : flambda_kind) (name_mode : Name_mode.t) (aliases : Aliases.t) :
  Typing_env.find
    (Typing_env.with_aliases
       (Typing_env.add_variable_definition tenv p k name_mode) aliases)
    (Name_var p) (Some k)
  = Some (if Typing_env.is_bottom tenv then bottom k else unknown k).
Proof.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  cbn. rewrite Pos.eqb_refl.
  unfold Typing_env.check_optional_kind_matches.
  rewrite alias_step_kind_unknown, alias_step_kind_eqb_refl. cbn.
  destruct (Typing_env.is_bottom tenv); reflexivity.
Qed.

(* That type has no head. *)
Lemma expand_new_variable (tenv : Typing_env.t) (k : flambda_kind)
    (is_bottom : bool) (known : option simple) :
  exists e : Expanded_type.t,
    expand_head0 tenv (if is_bottom then bottom k else unknown k) known
    = Some e
    /\ (Expanded_type.descr e = Unknown \/ Expanded_type.descr e = Bottom).
Proof.
  destruct is_bottom, k as [ | [] | | ]; eexists;
    (split; [ reflexivity | cbn; auto ]).
Qed.

(* The three answers of the equation: the environment as it is, where
   the simple is the variable itself; the environment made bottom; or
   the aliases with the variable demoted to the canonical element of
   the simple, and the variable given the alias type of that element. *)
Lemma alias_of_new_variable_cases (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (tenv tenv' : Typing_env.t)
    (p : variable) (k : flambda_kind) (name_mode : Name_mode.t)
    (a : simple) :
  typing_env_invariant tenv ->
  Typing_env.mem None tenv (Name_var p) = false ->
  let defined := Typing_env.add_variable_definition tenv p k name_mode in
  let c := canonical_element_of (Typing_env.aliases tenv) a in
  Flambda2_types.add_equation join choices fuel defined (Name_var p)
    (alias_type_of k a)
  = Some tenv' ->
  (a = Var p /\ tenv' = defined)
  \/ tenv' = Typing_env.make_bottom defined
  \/ exists added : Aliases.add_result,
       Aliases.add (Typing_env.binding_time_resolver defined)
         (Typing_env.names_to_types defined) (Typing_env.aliases tenv)
         (Var p) c
       = Some (Or_bottom.Ok added)
       /\ c <> Var p
       /\ Aliases.demoted_name added = Name_var p
       /\ Aliases.canonical_element added = c
       /\ tenv'
          = Typing_env.replace_equation
              (Typing_env.with_aliases defined (Aliases.add_result_t added))
              (Name_var p) (alias_type_of k c).
Proof.
  intros Hinvariant Hunknown defined c Hadd.
  unfold Flambda2_types.add_equation, Meet_env.use_meet_env in Hadd.
  destruct (Meet_env.add_equation (Meet_env.create defined) (Name_var p)
              (alias_type_of k a) _) as [env' | ] eqn:Henv;
    [ | discriminate Hadd ].
  cbn in Hadd. injection Hadd as <-.
  unfold Meet_env.add_equation, Meet_env.bottom_on_exception in Henv.
  destruct (Meet_env.add_equation0 true _ _ _ _) as [[env0 | ] | ] eqn:H0;
    [ | | discriminate Henv ].
  2: { injection Henv as <-. right. left. reflexivity. }
  injection Henv as <-.
  unfold Meet_env.add_equation0, Meet_env.add_equation_on_simple0 in H0.
  cbn [simple_of_name Meet_env.typing_env Meet_env.create] in H0.
  rewrite alias_step_get_alias_opt_alias_type_of in H0.
  rewrite !get_canonical_simple in H0.
  change (Typing_env.aliases defined) with (Typing_env.aliases tenv) in H0.
  rewrite (unknown_variable_canonical tenv p Hinvariant Hunknown) in H0.
  fold c in H0.
  rewrite alias_step_kind_alias_type_of in H0.
  unfold Meet_env.add_alias_between_canonicals in H0.
  destruct (simple_equal (Var p) c) eqn:Hequal.
  { injection H0 as <-. left. split; [ | reflexivity ].
    apply simple_equal_decides_equality in Hequal.
    exact (canonical_unknown_variable tenv p a Hinvariant Hunknown
             (eq_sym Hequal)). }
  assert (Hother : c <> Var p).
  { intros Hc. rewrite Hc in Hequal.
    rewrite (proj2 (simple_equal_decides_equality (Var p) (Var p)) eq_refl)
      in Hequal.
    discriminate Hequal. }
  cbn [Meet_env.typing_env Meet_env.create] in H0.
  unfold Typing_env.add_alias, Typing_env.aliases_add in H0.
  change (Typing_env.aliases defined) with (Typing_env.aliases tenv) in H0.
  destruct (Aliases.add _ _ (Typing_env.aliases tenv) (Var p) c)
    as [[added | ] | ] eqn:Hadded; [ | discriminate H0 | discriminate H0 ].
  pose proof (add_result _ _ _ _ (Var p) c added Hadded) as Hresult.
  pose proof (new_variable_not_earlier tenv p k name_mode c Hinvariant Hother)
    as Hnot_earlier.
  cbv zeta in Hnot_earlier. fold defined in Hnot_earlier.
  rewrite Hnot_earlier in Hresult. destruct Hresult as [Hcanonical Hdemoted].
  assert (Hdemoted_name : Aliases.demoted_name added = Name_var p).
  { destruct (Aliases.demoted_name added) as [x | sym];
      [ injection Hdemoted as ->; reflexivity | discriminate Hdemoted ]. }
  cbn [Typing_env.demoted_name Typing_env.canonical_element
    Typing_env.add_alias_result_t] in H0.
  rewrite Hdemoted_name, Hcanonical in H0.
  unfold Meet_env.record_demotion in H0.
  cbn [Meet_env.typing_env Meet_env.with_typing_env Meet_env.create] in H0.
  unfold defined in H0 at 1. rewrite find_new_variable in H0.
  unfold Meet_env.map_typing_env, Meet_env.with_typing_env in H0.
  cbn [Meet_env.typing_env Meet_env.adding_equations_for_names
    Meet_env.names_to_avoid] in H0.
  match type of H0 with
  | context [expand_head0 ?tenv0 ?ty ?known] =>
    destruct (expand_new_variable tenv0 k (Typing_env.is_bottom tenv) known)
      as (e & Hexpand & Hdescr)
  end.
  rewrite Hexpand in H0.
  pose proof
    (fun Hnames => no_head_on_canonical _ _ _ _ _ _ _ Hnames Hdescr H0)
    as Hanswer.
  destruct (Hanswer eq_refl) as [Hr | Hr];
    [ discriminate Hr | injection Hr as -> ].
  right. right. exists added. repeat split; try assumption.
Qed.

(* The canonical element of a simple that the environment knows is
   known to the environment. *)
Lemma canonical_known (tenv : Typing_env.t) (a : simple) :
  aliases_known tenv ->
  Typing_env.mem_simple None tenv a = true ->
  Typing_env.mem_simple None tenv
    (canonical_element_of (Typing_env.aliases tenv) a)
  = true.
Proof.
  intros Hknown Ha. unfold canonical_element_of, Aliases.canonical.
  destruct (name_of_simple a) as [n | ]; [ | exact Ha ].
  destruct (Keyed.lookup name_eqb n
              (Aliases.canonical_elements (Typing_env.aliases tenv)))
    as [canonical_element | ] eqn:Hlookup; [ | exact Ha ].
  exact (proj2 (Hknown n canonical_element Hlookup)).
Qed.

(* What the environment knows, it knows after the definition of a
   variable that it does not know. *)
Lemma mem_simple_defined (tenv : Typing_env.t) (p : variable)
    (k : flambda_kind) (name_mode : Name_mode.t) (s : simple) :
  Typing_env.mem None tenv (Name_var p) = false ->
  Typing_env.mem_simple None tenv s = true ->
  Typing_env.mem_simple None
    (Typing_env.add_variable_definition tenv p k name_mode) s
  = true.
Proof.
  intros Hunknown Hs. destruct s as [x | sym | c];
    [ | exact Hs | reflexivity ].
  cbn [Typing_env.mem_simple] in Hs |- *.
  rewrite mem_add_variable_definition; [ exact Hs | ].
  intros ->. rewrite Hunknown in Hs. discriminate Hs.
Qed.

Lemma mem_new_variable (tenv : Typing_env.t) (p : variable)
    (k : flambda_kind) (name_mode : Name_mode.t) :
  Typing_env.mem None (Typing_env.add_variable_definition tenv p k name_mode)
    (Name_var p)
  = true.
Proof.
  apply mem_var_lookup. eexists. eexists.
  rewrite add_variable_definition_lookup. cbn. rewrite Pos.eqb_refl.
  reflexivity.
Qed.

(* The names that the environment knows after the variable is demoted
   and given a type. *)
Lemma mem_after_alias (tenv : Typing_env.t) (p : variable)
    (k : flambda_kind) (name_mode : Name_mode.t) (aliases : Aliases.t)
    (ty : flambda_type) (n : name) :
  let defined := Typing_env.add_variable_definition tenv p k name_mode in
  Typing_env.mem None
    (Typing_env.replace_equation (Typing_env.with_aliases defined aliases)
       (Name_var p) ty)
    n
  = Typing_env.mem None defined n.
Proof.
  intros defined. destruct n as [x | sym]; [ | reflexivity ].
  rewrite !mem_var_is_bound. unfold defined.
  rewrite alias_step_names_to_types.
  unfold Keyed.is_bound. cbn [Keyed.lookup].
  rewrite add_variable_definition_lookup.
  destruct (name_eqb (Name_var x) (Name_var p)); reflexivity.
Qed.

Lemma free_variables_of_alias_type (k : flambda_kind) (s : simple)
    (x : variable) :
  In x (free_variables (alias_type_of k s)) -> s = Var x.
Proof.
  destruct k as [ | [] | | ]; destruct s as [y | sym | c]; cbn;
    intros Hin; try contradiction; destruct Hin as [-> | []]; reflexivity.
Qed.

Lemma alias_type_not_obviously_unknown (k : flambda_kind) (s : simple) :
  is_obviously_unknown (alias_type_of k s) = false.
Proof. destruct k as [ | [] | | ]; reflexivity. Qed.

Section New_variable.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variable fuel : nat.
Variable tenv tenv' : Typing_env.t.
Variable p : variable.
Variable k : flambda_kind.
Variable name_mode : Name_mode.t.
Variable a : simple.

Let defined : Typing_env.t :=
  Typing_env.add_variable_definition tenv p k name_mode.

Hypothesis tenv_invariant : typing_env_invariant tenv.
Hypothesis p_unknown : Typing_env.mem None tenv (Name_var p) = false.
Hypothesis equation_added :
  Flambda2_types.add_equation join choices fuel defined (Name_var p)
    (alias_type_of k a)
  = Some tenv'.

Let aliases_are_consistent :
  aliases_consistent (Typing_env.aliases tenv) :=
  proj1 (proj2 (proj2 (invariant_parts tenv tenv_invariant))).

Let p_is_canonical : is_canonical (Typing_env.aliases tenv) (Var p).
Proof.
  pose proof (canonical_element_canonical _ (Var p) aliases_are_consistent)
    as Hcanonical.
  rewrite (unknown_variable_canonical tenv p tenv_invariant p_unknown)
    in Hcanonical.
  exact Hcanonical.
Qed.

(* MADE: the environment answered holds the variable and the simple
   aliased. *)
Theorem alias_of_new_variable_made : holds_aliased tenv' (Var p) a.
Proof.
  destruct (alias_of_new_variable_cases join choices fuel tenv tenv' p k
              name_mode a tenv_invariant p_unknown equation_added)
    as [[-> _] | [-> | (added & Hadded & _ & _ & _ & ->)]].
  - apply holds_aliased_refl.
  - apply make_bottom_holds_aliased.
  - right. rewrite replace_equation_aliases.
    cbn [Typing_env.aliases Typing_env.with_aliases
      Typing_env.with_current_level Typing_env.just_after_level
      Cached_level.with_aliases Cached_level.aliases].
    apply (add_aliased _ _ _ _ _ _ added (Var p) a aliases_are_consistent
             p_is_canonical
             (canonical_element_canonical _ a aliases_are_consistent)
             Hadded).
    right. left. split; [ reflexivity | ].
    unfold aliased. symmetry.
    exact (canonical_element_idempotent _ a aliases_are_consistent).
Qed.

(* KEPT: what the first environment holds aliased, the environment
   answered holds aliased. *)
Theorem alias_of_new_variable_kept : keeps_aliased tenv tenv'.
Proof.
  intros s1 s2 Hheld.
  apply (add_variable_definition_holds_aliased tenv p k name_mode) in Hheld.
  fold defined in Hheld.
  destruct (alias_of_new_variable_cases join choices fuel tenv tenv' p k
              name_mode a tenv_invariant p_unknown equation_added)
    as [[_ ->] | [-> | (added & Hadded & _ & _ & _ & ->)]].
  - exact Hheld.
  - apply make_bottom_holds_aliased.
  - destruct Hheld as [Hbottom | Haliased]; [ left; exact Hbottom | ].
    right. rewrite replace_equation_aliases.
    cbn [Typing_env.aliases Typing_env.with_aliases
      Typing_env.with_current_level Typing_env.just_after_level
      Cached_level.with_aliases Cached_level.aliases].
    apply (add_aliased _ _ _ _ _ _ added s1 s2 aliases_are_consistent
             p_is_canonical
             (canonical_element_canonical _ a aliases_are_consistent)
             Hadded).
    left. exact Haliased.
Qed.

(* The environment answered knows the names that the environment knows
   after the definition. *)
Theorem alias_of_new_variable_mem (n : name) :
  Typing_env.mem None tenv' n = Typing_env.mem None defined n.
Proof.
  destruct (alias_of_new_variable_cases join choices fuel tenv tenv' p k
              name_mode a tenv_invariant p_unknown equation_added)
    as [[_ ->] | [-> | (added & _ & _ & _ & _ & ->)]].
  - reflexivity.
  - destruct n; reflexivity.
  - apply mem_after_alias.
Qed.

(* The environment answered has the invariant, if the first environment
   knows the simple. *)
Theorem alias_of_new_variable_invariant :
  Typing_env.mem_simple None tenv a = true -> typing_env_invariant tenv'.
Proof.
  intros Ha.
  assert (Hdefined : typing_env_invariant defined).
  { exact (add_variable_definition_invariant tenv p k name_mode
             tenv_invariant p_unknown). }
  destruct (alias_of_new_variable_cases join choices fuel tenv tenv' p k
              name_mode a tenv_invariant p_unknown equation_added)
    as [[_ ->] | [-> | (added & Hadded & Hother & Hdemoted & Hcanonical & ->)]].
  - exact Hdefined.
  - exact (make_bottom_invariant defined Hdefined).
  - set (c := canonical_element_of (Typing_env.aliases tenv) a) in *.
    set (after := Typing_env.with_aliases defined (Aliases.add_result_t added)).
    assert (Hc_canonical : is_canonical (Typing_env.aliases tenv) c).
    { exact (canonical_element_canonical _ a aliases_are_consistent). }
    assert (Hafter : typing_env_invariant after).
    { apply (add_alias_invariant defined (Var p) c
               {| Typing_env.canonical_element :=
                    Aliases.canonical_element added;
                  Typing_env.demoted_name := Aliases.demoted_name added;
                  Typing_env.add_alias_result_t := after |}
               Hdefined p_is_canonical Hc_canonical).
      - exact (mem_new_variable tenv p k name_mode).
      - apply mem_simple_defined; [ exact p_unknown | ].
        exact (canonical_known tenv a
                 (proj2 (proj2 (proj2 (invariant_parts tenv tenv_invariant))))
                 Ha).
      - unfold Typing_env.add_alias, Typing_env.aliases_add.
        change (Typing_env.aliases defined) with (Typing_env.aliases tenv).
        unfold defined. rewrite Hadded. reflexivity. }
    apply (replace_equation_invariant after (Name_var p) (alias_type_of k c)
             Hafter).
    + exact (mem_new_variable tenv p k name_mode).
    + intros x Hx. apply free_variables_of_alias_type in Hx.
      change (Typing_env.mem_simple None after (Var x) = true).
      rewrite <- Hx.
      change (Typing_env.mem_simple None defined c = true).
      apply mem_simple_defined; [ exact p_unknown | ].
      exact (canonical_known tenv a
               (proj2 (proj2 (proj2 (invariant_parts tenv tenv_invariant))))
               Ha).
    + intros ty' binding_time_and_mode Hlookup.
      change (Typing_env.names_to_types after)
        with (Typing_env.names_to_types defined) in Hlookup.
      unfold defined in Hlookup.
      rewrite add_variable_definition_lookup in Hlookup.
      cbn in Hlookup. rewrite Pos.eqb_refl in Hlookup.
      injection Hlookup as <- _.
      rewrite alias_step_kind_alias_type_of, alias_step_kind_unknown.
      reflexivity.
    + intros alias _ Hp_canonical.
      change (Typing_env.aliases after) with (Aliases.add_result_t added)
        in Hp_canonical.
      apply (add_is_canonical _ _ _ _ (Var p) c added (Var p)
               aliases_are_consistent p_is_canonical Hc_canonical
               (fun H => Hother (eq_sym H)) Hadded) in Hp_canonical.
      destruct Hp_canonical as [_ Hne]. apply Hne.
      rewrite Hdemoted. reflexivity.
    + left. apply alias_type_not_obviously_unknown.
Qed.

End New_variable.

(* ======================================================================== *)
(* Parameters that are given the alias types of their arguments             *)
(* ======================================================================== *)

Section Parameters.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variable fuel : nat.
Variable name_mode : Name_mode.t.

(* The parameters, each with its kind and its argument, in turn: the
   parameter is defined and is then given the alias type of its
   argument. *)
Fixpoint params_aliased (tenv : Typing_env.t)
    (params : list (variable * flambda_kind * simple))
    : option Typing_env.t :=
  match params with
  | [] => Some tenv
  | (p, k, a) :: params =>
    let* tenv :=
      Flambda2_types.add_equation join choices fuel
        (Typing_env.add_variable_definition tenv p k name_mode) (Name_var p)
        (alias_type_of k a)
    in
    params_aliased tenv params
  end.

Definition param_variable (param : variable * flambda_kind * simple)
    : variable :=
  fst (fst param).

(* The parameters differ, the environment knows none of them, and it
   knows every argument. *)
Definition params_new (tenv : Typing_env.t)
    (params : list (variable * flambda_kind * simple)) : Prop :=
  NoDup (map param_variable params)
  /\ forall (p : variable) (k : flambda_kind) (a : simple),
       In (p, k, a) params ->
       Typing_env.mem None tenv (Name_var p) = false
       /\ Typing_env.mem_simple None tenv a = true.

(* The last environment has the invariant, holds aliased what the first
   holds aliased, and holds each parameter and its argument aliased. *)
Theorem params_aliased_hold
    (params : list (variable * flambda_kind * simple))
    (tenv tenv' : Typing_env.t) :
  typing_env_invariant tenv ->
  params_new tenv params ->
  params_aliased tenv params = Some tenv' ->
  typing_env_invariant tenv'
  /\ keeps_aliased tenv tenv'
  /\ forall (p : variable) (k : flambda_kind) (a : simple),
       In (p, k, a) params -> holds_aliased tenv' (Var p) a.
Proof.
  revert tenv.
  induction params as [ | [[p k] a] params IH];
    intros tenv Hinvariant [Hdiffer Hnew] Hadded.
  - injection Hadded as <-. split; [ exact Hinvariant | ].
    split; [ apply keeps_aliased_refl | ]. intros p k a [].
  - cbn [params_aliased] in Hadded.
    destruct (Flambda2_types.add_equation join choices fuel _ (Name_var p)
                (alias_type_of k a)) as [tenv1 | ] eqn:Hequation;
      [ | discriminate Hadded ].
    destruct (Hnew p k a (or_introl eq_refl)) as [Hp Ha].
    pose proof (alias_of_new_variable_made join choices fuel tenv tenv1 p k
                  name_mode a Hinvariant Hp Hequation) as Hmade.
    pose proof (alias_of_new_variable_kept join choices fuel tenv tenv1 p k
                  name_mode a Hinvariant Hp Hequation) as Hkept.
    pose proof (alias_of_new_variable_invariant join choices fuel tenv tenv1
                  p k name_mode a Hinvariant Hp Hequation Ha) as Hinvariant1.
    pose proof (alias_of_new_variable_mem join choices fuel tenv tenv1 p k
                  name_mode a Hinvariant Hp Hequation) as Hmem.
    cbn [map] in Hdiffer. apply NoDup_cons_iff in Hdiffer.
    destruct Hdiffer as [Hp_not_later Hdiffer].
    assert (Hnew1 : params_new tenv1 params).
    { split; [ exact Hdiffer | ]. intros p' k' a' Hin.
      destruct (Hnew p' k' a' (or_intror Hin)) as [Hp' Ha']. split.
      - rewrite Hmem. rewrite mem_add_variable_definition; [ exact Hp' | ].
        intros ->. apply Hp_not_later.
        exact (in_map param_variable params (p, k', a') Hin).
      - pose proof (mem_simple_defined tenv p k name_mode a' Hp Ha')
          as Hdefined.
        destruct a' as [x | sym | c]; [ | | reflexivity ];
          cbn [Typing_env.mem_simple] in Hdefined |- *; rewrite Hmem;
          exact Hdefined. }
    destruct (IH tenv1 Hinvariant1 Hnew1 Hadded)
      as (Hinvariant' & Hkept' & Hparams).
    split; [ exact Hinvariant' | ].
    split; [ exact (keeps_aliased_trans _ _ _ Hkept Hkept') | ].
    intros p' k' a' [Heq | Hin].
    + injection Heq as <- <- <-. exact (Hkept' _ _ Hmade).
    + exact (Hparams p' k' a' Hin).
Qed.

(* So every valuation that satisfies the last environment strictly
   gives each parameter the value of its argument, or gives neither a
   value. *)
Theorem params_aliased_values
    (params : list (variable * flambda_kind * simple))
    (tenv tenv' : Typing_env.t) (statics : static_env) (valuation : env) :
  typing_env_invariant tenv ->
  params_new tenv params ->
  params_aliased tenv params = Some tenv' ->
  typing_env_satisfied_strictly statics valuation tenv' ->
  forall (p : variable) (k : flambda_kind) (a : simple),
    In (p, k, a) params ->
    eval_simple valuation (Var p) = eval_simple valuation a.
Proof.
  intros Hinvariant Hnew Hadded Hsatisfied p k a Hin.
  destruct (params_aliased_hold params tenv tenv' Hinvariant Hnew Hadded)
    as (_ & _ & Hparams).
  exact (holds_aliased_forces statics valuation tenv' (Var p) a
           (Hparams p k a Hin) Hsatisfied).
Qed.

End Parameters.
