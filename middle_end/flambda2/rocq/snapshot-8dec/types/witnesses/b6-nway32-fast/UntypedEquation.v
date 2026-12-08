(* An equation on a variable that the environment has given no type.

   This file is in scratch, on the model with the strict Get_tag
   (b2/strict-trial/tree) and the files of the domain of the meet
   (b2/domain, seal 16). It is not in the tree. It follows no file of
   the compiler.

   A variable is UNTOUCHED in a typing environment at a kind: the
   environment has for it the unknown type of the kind, and the aliases
   of the environment do not mention it. A variable that was just
   defined is untouched ([defined_is_untouched]), and it stays so where
   another variable is defined ([other_defined_keeps_untouched]).

   WHAT IS PROVED. For every two joins inside the meet, every choice of
   the meet, every fuel, every type and every typing environment whose
   aliases are consistent: where an equation on an untouched variable
   answers with the first join, the equation with the second join
   answers the same environment ([equation_on_untouched]). The aliases
   of the environment answered are consistent, and every other
   untouched variable is untouched in it, if the type is not an alias
   of that variable.

   WHY. The equation calls no join. The type that the variable has is
   unknown, or it is bottom where the environment is bottom. The meet
   of expanded types with such a type on one side answers at once: an
   input, or bottom, and the environment that it was given. A type that
   is not an alias is met once with the type of the variable. An alias
   makes the variable and the canonical element of the alias one class:
   the name that is demoted gives its type to the other, and one of the
   two types is the type of the variable. The functions of the
   environment of the meet then run the same with both joins. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetExamplesSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinMeet.
From OxCamlFlambda2Types Require Import
  Domain DomainSim DomainWalk.
Import ListNotations.

(* ======================================================================== *)
(* The meet beside a type that is unknown or bottom                         *)
(* ======================================================================== *)

(* An expanded type is blank: it is unknown, or it is bottom. *)
Definition blank (e : Expanded_type.t) : Prop :=
  Expanded_type.descr e = Unknown \/ Expanded_type.descr e = Bottom.

(* Where the type on the left is blank, the second meet answers as the
   first does, and what is answered is the environment given, with the
   right input or both. *)
Definition quick_left (mh1 mh2 : meet_expanded_head) : Prop :=
  forall (env : Meet_env.t) (e1 e2 : Expanded_type.t)
    (result : Meet_result.t Expanded_type.t),
    blank e1 ->
    mh1 env e1 e2 = Some result ->
    mh2 (erase env) e1 e2 = Some (erase_result result)
    /\ forall (r : meet_return_value Expanded_type.t) (env' : Meet_env.t),
         result = Meet_result.Ok r env' ->
         env' = env /\ (r = Right_input \/ r = Both_inputs).

(* The same where the type on the right is blank. *)
Definition quick_right (mh1 mh2 : meet_expanded_head) : Prop :=
  forall (env : Meet_env.t) (e1 e2 : Expanded_type.t)
    (result : Meet_result.t Expanded_type.t),
    blank e2 ->
    mh1 env e1 e2 = Some result ->
    mh2 (erase env) e1 e2 = Some (erase_result result)
    /\ forall (r : meet_return_value Expanded_type.t) (env' : Meet_env.t),
         result = Meet_result.Ok r env' ->
         env' = env /\ (r = Left_input \/ r = Both_inputs).

Lemma step_quick_left (join1 join2 : join_scoped_envs)
    (choices1 choices2 : meet_choices) (mh1 mh2 : meet_expanded_head) :
  quick_left (meet_expanded_head_step join1 choices1 mh1)
    (meet_expanded_head_step join2 choices2 mh2).
Proof.
  intros env e1 e2 result Hblank H.
  unfold meet_expanded_head_step, meet_or_unknown_or_bottom in H |- *.
  destruct Hblank as [Hd | Hd]; rewrite Hd in H |- *;
    destruct (Expanded_type.descr e2) as [ | head2 | ];
    injection H as <-; (split; [ reflexivity | ]); intros r env' Hr;
    first
      [ discriminate Hr
      | injection Hr as <- <-; split;
        [ reflexivity | first [ left; reflexivity | right; reflexivity ] ] ].
Qed.

Lemma step_quick_right (join1 join2 : join_scoped_envs)
    (choices1 choices2 : meet_choices) (mh1 mh2 : meet_expanded_head) :
  quick_right (meet_expanded_head_step join1 choices1 mh1)
    (meet_expanded_head_step join2 choices2 mh2).
Proof.
  intros env e1 e2 result Hblank H.
  unfold meet_expanded_head_step, meet_or_unknown_or_bottom in H |- *.
  destruct Hblank as [Hd | Hd]; rewrite Hd in H |- *;
    destruct (Expanded_type.descr e1) as [ | head1 | ];
    injection H as <-; (split; [ reflexivity | ]); intros r env' Hr;
    first
      [ discriminate Hr
      | injection Hr as <- <-; split;
        [ reflexivity | first [ left; reflexivity | right; reflexivity ] ] ].
Qed.

(* The meet of expanded types, at every fuel and with every two
   joins. *)
Theorem meet_expanded_head_quick_left (join1 join2 : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) :
  quick_left (Meet.meet_expanded_head join1 choices fuel)
    (Meet.meet_expanded_head join2 choices fuel).
Proof.
  destruct fuel as [ | fuel].
  - intros env e1 e2 result _ H. discriminate H.
  - exact (step_quick_left join1 join2 choices choices _ _).
Qed.

Theorem meet_expanded_head_quick_right (join1 join2 : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) :
  quick_right (Meet.meet_expanded_head join1 choices fuel)
    (Meet.meet_expanded_head join2 choices fuel).
Proof.
  destruct fuel as [ | fuel].
  - intros env e1 e2 result _ H. discriminate H.
  - exact (step_quick_right join1 join2 choices choices _ _).
Qed.

(* ======================================================================== *)
(* A variable that is untouched                                             *)
(* ======================================================================== *)

(* The environment has for the variable the unknown type of the kind. *)
Definition has_unknown (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) : Prop :=
  exists bt : Binding_time.With_name_mode.t,
    Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
    = Some (unknown k, bt).

(* The variable is its own canonical element. *)
Definition own_canonical (tenv : Typing_env.t) (x : variable) : Prop :=
  Typing_env.get_canonical_simple_ignoring_name_mode tenv (Var x) = Var x.

(* The variable has the unknown type and is its own canonical element.
   Other names may be aliases of it. *)
Definition quiet (tenv : Typing_env.t) (x : variable) (k : flambda_kind)
    : Prop :=
  has_unknown tenv x k /\ own_canonical tenv x.

(* The variable has the unknown type, and the aliases do not mention
   it. *)
Definition untouched (tenv : Typing_env.t) (x : variable) (k : flambda_kind)
    : Prop :=
  has_unknown tenv x k
  /\ ~ aliases_mention (Typing_env.aliases tenv) (Name_var x).

(* The type that is found for such a variable is not an alias, and it
   is blank. *)
Lemma has_unknown_find (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (asked : option flambda_kind) (ty : flambda_type) :
  has_unknown tenv x k ->
  Typing_env.find tenv (Name_var x) asked = Some ty ->
  get_alias_opt ty = None
  /\ exists e : Expanded_type.t,
       Expanded_type.of_non_alias_type ty = Some e /\ blank e.
Proof.
  intros [bt Hlookup] H.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode' in H.
  rewrite Hlookup in H.
  destruct (Typing_env.check_optional_kind_matches (unknown k) asked);
    [ | discriminate H ].
  destruct (Typing_env.is_bottom tenv); cbn in H; injection H as <-;
    destruct k as [ | [ ] | | ]; (split; [ reflexivity | ]); eexists;
    (split; [ reflexivity | ]);
    first [ left; reflexivity | right; reflexivity ].
Qed.

Lemma untouched_own_canonical (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) :
  untouched tenv x k -> own_canonical tenv x.
Proof.
  intros [_ Hnot].
  exact (canonical_element_unmentioned (Typing_env.aliases tenv)
           (Name_var x) Hnot).
Qed.

Lemma unmentioned_is_canonical (t : Aliases.t) (x : variable) :
  ~ aliases_mention t (Name_var x) -> is_canonical t (Var x).
Proof.
  intros Hnot. unfold is_canonical, Aliases.canonical.
  cbn [name_of_simple].
  destruct (Keyed.lookup name_eqb (Name_var x) (Aliases.canonical_elements t))
    as [c | ] eqn:Hc; [ | reflexivity ].
  exfalso. apply Hnot. left. exists c. exact Hc.
Qed.

(* A variable that is its own canonical element, in consistent
   aliases, is canonical. *)
Lemma own_canonical_is_canonical (tenv : Typing_env.t) (x : variable) :
  aliases_consistent (Typing_env.aliases tenv) ->
  own_canonical tenv x ->
  is_canonical (Typing_env.aliases tenv) (Var x).
Proof.
  intros Hconsistent Hown. unfold own_canonical in Hown.
  cbn [Typing_env.get_canonical_simple_ignoring_name_mode] in Hown.
  rewrite (get_canonical_ignoring_name_mode (Typing_env.aliases tenv)
             (Name_var x)) in Hown.
  cbn [simple_of_name] in Hown.
  pose proof (canonical_element_canonical (Typing_env.aliases tenv) (Var x)
                Hconsistent) as Hcanonical.
  rewrite Hown in Hcanonical. exact Hcanonical.
Qed.

(* The canonical element of a simple, in consistent aliases, is
   canonical. *)
Lemma canonical_simple_is_canonical (tenv : Typing_env.t) (s : simple) :
  aliases_consistent (Typing_env.aliases tenv) ->
  is_canonical (Typing_env.aliases tenv)
    (Typing_env.get_canonical_simple_ignoring_name_mode tenv s).
Proof.
  intros Hconsistent.
  destruct s as [x | sym | c];
    cbn [Typing_env.get_canonical_simple_ignoring_name_mode].
  - rewrite (get_canonical_ignoring_name_mode (Typing_env.aliases tenv)
               (Name_var x)).
    exact (canonical_element_canonical _ _ Hconsistent).
  - rewrite (get_canonical_ignoring_name_mode (Typing_env.aliases tenv)
               (Name_symbol sym)).
    exact (canonical_element_canonical _ _ Hconsistent).
  - reflexivity.
Qed.

(* The canonical element of another simple is not a variable that the
   aliases do not mention. *)
Lemma canonical_simple_other (tenv : Typing_env.t) (x : variable)
    (s : simple) :
  ~ aliases_mention (Typing_env.aliases tenv) (Name_var x) ->
  s <> Var x ->
  Typing_env.get_canonical_simple_ignoring_name_mode tenv s <> Var x.
Proof.
  intros Hnot Hs Hc.
  destruct s as [y | sym | c];
    cbn [Typing_env.get_canonical_simple_ignoring_name_mode] in Hc.
  - destruct (canonical_element_mentioned (Typing_env.aliases tenv)
                (Name_var y) (Name_var x) Hc) as [Heq | Hm].
    + injection Heq as Heq. apply Hs. rewrite Heq. reflexivity.
    + exact (Hnot Hm).
  - destruct (canonical_element_mentioned (Typing_env.aliases tenv)
                (Name_symbol sym) (Name_var x) Hc) as [Heq | Hm].
    + discriminate Heq.
    + exact (Hnot Hm).
  - discriminate Hc.
Qed.

(* ======================================================================== *)
(* What the functions of the typing environment keep                        *)
(* ======================================================================== *)

Lemma lookup_replace_equation (tenv : Typing_env.t) (n n' : name)
    (ty : flambda_type) :
  n' <> n ->
  Keyed.lookup name_eqb n'
    (Typing_env.names_to_types (Typing_env.replace_equation tenv n ty))
  = Keyed.lookup name_eqb n' (Typing_env.names_to_types tenv).
Proof.
  intros Hne.
  assert (Heqb : name_eqb n' n = false).
  { destruct (name_eqb n' n) eqn:Heqb; [ | reflexivity ].
    exfalso. apply Hne. exact (proj1 (name_eqb_eq n' n) Heqb). }
  unfold Typing_env.replace_equation, Typing_env.names_to_types,
    Typing_env.with_current_level.
  cbn [Typing_env.just_after_level].
  destruct n as [var | sym].
  - unfold Cached_level.replace_variable_binding.
    destruct (Keyed.lookup name_eqb (Name_var var)
                (Cached_level.names_to_types
                   (Typing_env.just_after_level tenv)))
      as [[ty0 btm] | ]; [ | reflexivity ].
    cbn [Cached_level.names_to_types Keyed.lookup]. rewrite Heqb.
    reflexivity.
  - unfold Cached_level.add_or_replace_binding.
    cbn [Cached_level.names_to_types Keyed.lookup]. rewrite Heqb.
    reflexivity.
Qed.

Lemma aliases_replace_equation (tenv : Typing_env.t) (n : name)
    (ty : flambda_type) :
  Typing_env.aliases (Typing_env.replace_equation tenv n ty)
  = Typing_env.aliases tenv.
Proof.
  unfold Typing_env.replace_equation, Typing_env.aliases,
    Typing_env.with_current_level.
  cbn [Typing_env.just_after_level].
  destruct n as [var | sym].
  - unfold Cached_level.replace_variable_binding.
    destruct (Keyed.lookup name_eqb (Name_var var)
                (Cached_level.names_to_types
                   (Typing_env.just_after_level tenv)))
      as [[ty0 btm] | ]; reflexivity.
  - reflexivity.
Qed.

Lemma untouched_replace_equation (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (n : name) (ty : flambda_type) :
  untouched tenv x k ->
  n <> Name_var x ->
  untouched (Typing_env.replace_equation tenv n ty) x k.
Proof.
  intros [[bt Hlookup] Hnot] Hne. split.
  - exists bt. rewrite lookup_replace_equation; [ exact Hlookup | ].
    intros Heq. exact (Hne (eq_sym Heq)).
  - rewrite aliases_replace_equation. exact Hnot.
Qed.

(* What [Typing_env.add_alias] answers, in terms of [Aliases.add]. *)
Lemma add_alias_cases (tenv : Typing_env.t) (c1 c2 : simple)
    (added : Typing_env.add_alias_result) :
  Typing_env.add_alias tenv c1 c2 = Some (Ok added) ->
  exists r : Aliases.add_result,
    Aliases.add (Typing_env.binding_time_resolver tenv)
      (Typing_env.names_to_types tenv) (Typing_env.aliases tenv) c1 c2
    = Some (Or_bottom.Ok r)
    /\ Typing_env.canonical_element added = Aliases.canonical_element r
    /\ Typing_env.demoted_name added = Aliases.demoted_name r
    /\ Typing_env.add_alias_result_t added
       = Typing_env.with_aliases tenv (Aliases.add_result_t r).
Proof.
  unfold Typing_env.add_alias, Typing_env.aliases_add. intros H.
  destruct (Aliases.add (Typing_env.binding_time_resolver tenv)
              (Typing_env.names_to_types tenv) (Typing_env.aliases tenv) c1
              c2) as [[r | ] | ]; [ | discriminate H | discriminate H ].
  injection H as <-. exists r. repeat split; reflexivity.
Qed.

(* Of the two that are made aliases, one is demoted and the other is
   the canonical element. *)
Lemma demoted_and_canonical {A : Type}
    (resolver : name -> Binding_time.With_name_mode.t)
    (times : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (c1 c2 : simple) (r : Aliases.add_result) :
  Aliases.add resolver times t c1 c2 = Some (Or_bottom.Ok r) ->
  (Aliases.canonical_element r = c1
   /\ simple_of_name (Aliases.demoted_name r) = c2)
  \/ (Aliases.canonical_element r = c2
      /\ simple_of_name (Aliases.demoted_name r) = c1).
Proof.
  intros H. pose proof (add_result A resolver times t c1 c2 r H) as Hr.
  destruct (Aliases.defined_earlier resolver times c1 c2);
    [ left | right ]; exact Hr.
Qed.

Lemma untouched_add_alias (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (c1 c2 : simple)
    (added : Typing_env.add_alias_result) :
  untouched tenv x k ->
  c1 <> Var x ->
  c2 <> Var x ->
  Typing_env.add_alias tenv c1 c2 = Some (Ok added) ->
  untouched (Typing_env.add_alias_result_t added) x k.
Proof.
  intros [Hunknown Hnot] H1 H2 Hadd.
  destruct (add_alias_cases _ _ _ _ Hadd) as (r & Hr & _ & _ & ->).
  split; [ exact Hunknown | ].
  intros Hm.
  change (aliases_mention (Aliases.add_result_t r) (Name_var x)) in Hm.
  destruct (add_mentioned _ _ _ _ c1 c2 r (Name_var x) Hr Hm)
    as [Hbefore | [Heq | Heq]].
  - exact (Hnot Hbefore).
  - exact (H1 (eq_sym Heq)).
  - exact (H2 (eq_sym Heq)).
Qed.

Lemma consistent_add_alias (tenv : Typing_env.t) (c1 c2 : simple)
    (added : Typing_env.add_alias_result) :
  aliases_consistent (Typing_env.aliases tenv) ->
  is_canonical (Typing_env.aliases tenv) c1 ->
  is_canonical (Typing_env.aliases tenv) c2 ->
  Typing_env.add_alias tenv c1 c2 = Some (Ok added) ->
  aliases_consistent (Typing_env.aliases (Typing_env.add_alias_result_t added)).
Proof.
  intros Hconsistent H1 H2 Hadd.
  destruct (add_alias_cases _ _ _ _ Hadd) as (r & Hr & _ & _ & ->).
  exact (add_consistent _ _ _ _ c1 c2 r Hconsistent H1 H2 Hr).
Qed.

Lemma untouched_replace_concrete_equation (tenv tenv' : Typing_env.t)
    (x : variable) (k : flambda_kind) (n : name) (ty : flambda_type) :
  untouched tenv x k ->
  n <> Name_var x ->
  Meet_env.replace_concrete_equation tenv n ty = Some tenv' ->
  untouched tenv' x k.
Proof.
  intros Hx Hne H. unfold Meet_env.replace_concrete_equation in H.
  destruct (must_be_singleton ty) as [[c | ] | ]; [ | | discriminate H ].
  - destruct (Typing_env.add_alias tenv (simple_of_name n) (Const c))
      as [[ | added | ] | ] eqn:Hadd; try discriminate H.
    destruct (name_eqb (Typing_env.demoted_name added) n) eqn:Hdemoted;
      cbn [andb] in H; [ | discriminate H ].
    destruct (simple_equal (Typing_env.canonical_element added) (Const c));
      [ | discriminate H ].
    injection H as <-.
    rewrite (proj1 (name_eqb_eq _ _) Hdemoted).
    apply untouched_replace_equation; [ | exact Hne ].
    apply (untouched_add_alias tenv x k (simple_of_name n) (Const c) added
             Hx); [ | discriminate | exact Hadd ].
    intros Heq. apply Hne.
    destruct n as [y | sym]; cbn in Heq;
      [ injection Heq as ->; reflexivity | discriminate Heq ].
  - destruct (get_alias_opt ty); [ discriminate H | ]. injection H as <-.
    exact (untouched_replace_equation _ _ _ _ _ Hx Hne).
Qed.

Lemma consistent_replace_concrete_equation (tenv tenv' : Typing_env.t)
    (n : name) (ty : flambda_type) :
  aliases_consistent (Typing_env.aliases tenv) ->
  is_canonical (Typing_env.aliases tenv) (simple_of_name n) ->
  Meet_env.replace_concrete_equation tenv n ty = Some tenv' ->
  aliases_consistent (Typing_env.aliases tenv').
Proof.
  intros Hconsistent Hn H. unfold Meet_env.replace_concrete_equation in H.
  destruct (must_be_singleton ty) as [[c | ] | ]; [ | | discriminate H ].
  - destruct (Typing_env.add_alias tenv (simple_of_name n) (Const c))
      as [[ | added | ] | ] eqn:Hadd; try discriminate H.
    destruct (name_eqb (Typing_env.demoted_name added) n
              && simple_equal (Typing_env.canonical_element added) (Const c));
      [ | discriminate H ].
    injection H as <-. rewrite aliases_replace_equation.
    apply (consistent_add_alias tenv (simple_of_name n) (Const c) added
             Hconsistent Hn); [ reflexivity | exact Hadd ].
  - destruct (get_alias_opt ty); [ discriminate H | ]. injection H as <-.
    rewrite aliases_replace_equation. exact Hconsistent.
Qed.

(* ======================================================================== *)
(* The functions of the environment of the meet                             *)
(* ======================================================================== *)

(* The environment of a meet after a name is demoted: the name has the
   alias type of its canonical element. *)
Definition demote (env : Meet_env.t) (k : flambda_kind) (demoted : name)
    (canonical : simple) : Meet_env.t :=
  Meet_env.map_typing_env env
    (fun tenv =>
       Typing_env.replace_equation tenv demoted (alias_type_of k canonical)).

Lemma typing_env_demote (env : Meet_env.t) (k : flambda_kind) (demoted : name)
    (canonical : simple) :
  Meet_env.typing_env (demote env k demoted canonical)
  = Typing_env.replace_equation (Meet_env.typing_env env) demoted
      (alias_type_of k canonical).
Proof. reflexivity. Qed.

Lemma typing_env_with_typing_env (env : Meet_env.t) (tenv : Typing_env.t) :
  Meet_env.typing_env (Meet_env.with_typing_env env tenv) = tenv.
Proof. reflexivity. Qed.

Section Quick.

Variables mh1 mh2 : meet_expanded_head.
Hypothesis Hleft : quick_left mh1 mh2.
Hypothesis Hright : quick_right mh1 mh2.

(* ----- A blank type is added to a canonical element. -------------------- *)

Lemma add_blank_to_canonical_name_with
    (again1 again2 : Meet_env.add_to_canonical) (raise_on_bottom : bool)
    (env : Meet_env.t) (n : name) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t) :
  blank ty ->
  Meet_env.add_concrete_equation_on_canonical_name_with again1
    raise_on_bottom env n ty mh1
  = Some result ->
  Meet_env.add_concrete_equation_on_canonical_name_with again2
    raise_on_bottom (erase env) n ty mh2
  = Some (erase_or_bottom result)
  /\ (raise_on_bottom = true ->
      forall env' : Meet_env.t, result = Or_bottom.Ok env' -> env' = env).
Proof.
  unfold Meet_env.add_concrete_equation_on_canonical_name_with.
  intros Hblank H. cbv zeta in H |- *. rewrite typing_env_erase.
  destruct (Typing_env.find (Meet_env.typing_env env) n
              (Some (Expanded_type.kind ty)))
    as [existing_ty_of_name | ] eqn:Hfind; [ | discriminate H ].
  destruct (Expanded_type.of_non_alias_type existing_ty_of_name)
    as [existing | ] eqn:Hexisting; [ | discriminate H ].
  destruct (mh1 env ty existing) as [met | ] eqn:Hmeet; [ | discriminate H ].
  destruct (Hleft env ty existing met Hblank Hmeet) as [Hmeet2 Hpost].
  rewrite Hmeet2.
  destruct met as [r | r env1]; cbn [erase_result]; cbv beta iota in H |- *.
  - destruct raise_on_bottom; injection H as <-; (split; [ reflexivity | ]).
    + intros _ env' Hr. discriminate Hr.
    + intros Hrb. discriminate Hrb.
  - destruct (Hpost r env1 eq_refl) as [-> [-> | ->]];
      cbv beta iota in H |- *; injection H as <-;
      (split; [ reflexivity | ]); intros _ env' Hr; injection Hr as <-;
      reflexivity.
Qed.

Lemma add_blank_to_canonical_name
    (again1 again2 : Meet_env.add_to_canonical) (raise_on_bottom : bool)
    (env : Meet_env.t) (n : name) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t) :
  blank ty ->
  Meet_env.add_or_delay_concrete_equation_on_canonical_name_with again1
    raise_on_bottom env n ty mh1
  = Some result ->
  Meet_env.add_or_delay_concrete_equation_on_canonical_name_with again2
    raise_on_bottom (erase env) n ty mh2
  = Some (erase_or_bottom result)
  /\ (raise_on_bottom = true ->
      forall env' : Meet_env.t, result = Or_bottom.Ok env' -> env' = env).
Proof.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name_with.
  intros Hblank H. rewrite adding_erase.
  destruct (Keyed.among name_eqb n (Meet_env.adding_equations_for_names env)).
  - injection H as <-. split; [ reflexivity | ].
    intros _ env' Hr. injection Hr as <-. reflexivity.
  - unfold Meet_env.adding_equation_for_name in H |- *.
    cbv beta zeta in H |- *.
    destruct (Meet_env.add_concrete_equation_on_canonical_name_with again1
                raise_on_bottom _ n ty mh1) as [answer | ] eqn:Hin;
      [ | discriminate H ].
    destruct (add_blank_to_canonical_name_with again1 again2 _ _ _ _ _
                Hblank Hin) as [Hin2 Hpost].
    split.
    + run2 Hin2. destruct answer as [env1 | ]; injection H as <-;
        reflexivity.
    + intros Hrb env' Hr.
      destruct answer as [env1 | ]; injection H as <-; [ | discriminate Hr ].
      injection Hr as <-. rewrite (Hpost Hrb env1 eq_refl).
      destruct env; reflexivity.
Qed.

Lemma add_blank_to_const (raise_on_bottom : bool) (env : Meet_env.t)
    (c : const) (ty : Expanded_type.t) (result : Or_bottom.t Meet_env.t) :
  blank ty ->
  Meet_env.add_concrete_equation_on_const raise_on_bottom env c ty mh1
  = Some result ->
  Meet_env.add_concrete_equation_on_const raise_on_bottom (erase env) c ty
    mh2
  = Some (erase_or_bottom result)
  /\ forall env' : Meet_env.t, result = Or_bottom.Ok env' -> env' = env.
Proof.
  unfold Meet_env.add_concrete_equation_on_const. intros Hblank H.
  destruct (mh1 env ty (Expanded_type.create_const c)) as [met | ] eqn:Hmeet;
    [ | discriminate H ].
  destruct (Hleft _ _ _ _ Hblank Hmeet) as [Hmeet2 Hpost].
  rewrite Hmeet2. destruct met as [r | r env1]; cbn [erase_result].
  - destruct raise_on_bottom; injection H as <-; (split; [ reflexivity | ]);
      intros env' Hr; [ discriminate Hr | ].
    injection Hr as <-. reflexivity.
  - destruct (Hpost r env1 eq_refl) as [-> _]. injection H as <-.
    split; [ reflexivity | ]. intros env' Hr. injection Hr as <-.
    reflexivity.
Qed.

Lemma add_blank_to_canonical (raise_on_bottom : bool) (env : Meet_env.t)
    (s : simple) (ty : Expanded_type.t) (result : Or_bottom.t Meet_env.t) :
  blank ty ->
  Meet_env.add_or_delay_concrete_equation_on_canonical raise_on_bottom env s
    ty mh1
  = Some result ->
  Meet_env.add_or_delay_concrete_equation_on_canonical raise_on_bottom
    (erase env) s ty mh2
  = Some (erase_or_bottom result)
  /\ (raise_on_bottom = true ->
      forall env' : Meet_env.t, result = Or_bottom.Ok env' -> env' = env).
Proof.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical.
  intros Hblank H.
  cbn [Meet_env.add_or_delay_concrete_equation_on_canonical_fuel] in H |- *.
  cbv zeta in H |- *.
  destruct s as [x | sym | c].
  - exact (add_blank_to_canonical_name _ _ _ _ _ _ _ Hblank H).
  - exact (add_blank_to_canonical_name _ _ _ _ _ _ _ Hblank H).
  - destruct (add_blank_to_const _ _ _ _ _ Hblank H) as [H2 Hpost].
    split; [ exact H2 | ]. intros _. exact Hpost.
Qed.

(* ----- A type is added to a variable that is quiet. --------------------- *)

(* What is answered where a type is added to a quiet variable: the
   environment given, or that environment with the type as the type of
   the variable. *)
Definition recorded (env env' : Meet_env.t) (x : variable)
    (ty : Expanded_type.t) : Prop :=
  env' = env
  \/ exists tenv' : Typing_env.t,
       Meet_env.replace_concrete_equation (Meet_env.typing_env env)
         (Name_var x) (Expanded_type.to_type ty)
       = Some tenv'
       /\ env' = Meet_env.with_typing_env env tenv'.

Lemma add_to_quiet_name_with (again1 again2 : Meet_env.add_to_canonical)
    (raise_on_bottom : bool) (env : Meet_env.t) (x : variable)
    (k : flambda_kind) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t) :
  quiet (Meet_env.typing_env env) x k ->
  Meet_env.add_concrete_equation_on_canonical_name_with again1
    raise_on_bottom env (Name_var x) ty mh1
  = Some result ->
  Meet_env.add_concrete_equation_on_canonical_name_with again2
    raise_on_bottom (erase env) (Name_var x) ty mh2
  = Some (erase_or_bottom result)
  /\ (raise_on_bottom = true ->
      forall env' : Meet_env.t,
        result = Or_bottom.Ok env' -> recorded env env' x ty).
Proof.
  unfold Meet_env.add_concrete_equation_on_canonical_name_with.
  intros [Hunknown Hown] H. cbv zeta in H |- *. rewrite typing_env_erase.
  destruct (Typing_env.find (Meet_env.typing_env env) (Name_var x)
              (Some (Expanded_type.kind ty)))
    as [existing_ty_of_name | ] eqn:Hfind; [ | discriminate H ].
  destruct (has_unknown_find _ _ _ _ _ Hunknown Hfind)
    as (_ & existing & Hexisting & Hblank).
  rewrite Hexisting in H |- *. cbv beta iota in H |- *.
  destruct (mh1 env ty existing) as [met | ] eqn:Hmeet; [ | discriminate H ].
  destruct (Hright env ty existing met Hblank Hmeet) as [Hmeet2 Hpost].
  rewrite Hmeet2.
  destruct met as [r | r env1]; cbn [erase_result]; cbv beta iota in H |- *.
  - destruct raise_on_bottom; injection H as <-; (split; [ reflexivity | ]).
    + intros _ env' Hr. discriminate Hr.
    + intros Hrb. discriminate Hrb.
  - destruct (Hpost r env1 eq_refl) as [-> [-> | ->]];
      cbv beta iota in H |- *.
    + (* The type given is answered: it becomes the type of the
         variable, which is still its own canonical element. *)
      unfold Meet_env.record_result in H |- *. cbv zeta in H |- *.
      rewrite typing_env_erase. cbn [simple_of_name] in H |- *.
      unfold own_canonical in Hown. rewrite Hown in H |- *.
      rewrite (proj2 (simple_equal_eq (Var x) (Var x)) eq_refl) in H |- *.
      cbv beta iota in H |- *.
      destruct (Meet_env.replace_concrete_equation (Meet_env.typing_env env)
                  (Name_var x) (Expanded_type.to_type ty))
        as [tenv' | ] eqn:Hreplace; [ | discriminate H ].
      injection H as <-. split; [ reflexivity | ].
      intros _ env' Hr. injection Hr as <-. right. exists tenv'.
      split; [ exact Hreplace | reflexivity ].
    + injection H as <-. split; [ reflexivity | ].
      intros _ env' Hr. injection Hr as <-. left. reflexivity.
Qed.

Lemma add_to_quiet_name (again1 again2 : Meet_env.add_to_canonical)
    (raise_on_bottom : bool) (env : Meet_env.t) (x : variable)
    (k : flambda_kind) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t) :
  quiet (Meet_env.typing_env env) x k ->
  Meet_env.add_or_delay_concrete_equation_on_canonical_name_with again1
    raise_on_bottom env (Name_var x) ty mh1
  = Some result ->
  Meet_env.add_or_delay_concrete_equation_on_canonical_name_with again2
    raise_on_bottom (erase env) (Name_var x) ty mh2
  = Some (erase_or_bottom result)
  /\ (raise_on_bottom = true ->
      forall env' : Meet_env.t,
        result = Or_bottom.Ok env' -> recorded env env' x ty).
Proof.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name_with.
  intros Hquiet H. rewrite adding_erase.
  destruct (Keyed.among name_eqb (Name_var x)
              (Meet_env.adding_equations_for_names env)).
  - injection H as <-. split; [ reflexivity | ].
    intros _ env' Hr. injection Hr as <-. left. reflexivity.
  - unfold Meet_env.adding_equation_for_name in H |- *.
    cbv beta zeta in H |- *.
    destruct (Meet_env.add_concrete_equation_on_canonical_name_with again1
                raise_on_bottom _ (Name_var x) ty mh1) as [answer | ] eqn:Hin;
      [ | discriminate H ].
    match type of Hin with
    | Meet_env.add_concrete_equation_on_canonical_name_with _ _ ?entered _ _
        _
      = _ =>
      destruct (add_to_quiet_name_with again1 again2 raise_on_bottom entered
                  x k ty answer Hquiet Hin) as [Hin2 Hpost]
    end.
    split.
    + run2 Hin2. destruct answer as [env1 | ]; injection H as <-;
        reflexivity.
    + intros Hrb env' Hr.
      destruct answer as [env1 | ]; injection H as <-; [ | discriminate Hr ].
      injection Hr as <-.
      destruct (Hpost Hrb env1 eq_refl) as [-> | (tenv' & Hreplace & ->)].
      * left. destruct env; reflexivity.
      * right. exists tenv'. split; [ exact Hreplace | ].
        destruct env; reflexivity.
Qed.

Lemma add_to_quiet (raise_on_bottom : bool) (env : Meet_env.t)
    (x : variable) (k : flambda_kind) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t) :
  quiet (Meet_env.typing_env env) x k ->
  Meet_env.add_or_delay_concrete_equation_on_canonical raise_on_bottom env
    (Var x) ty mh1
  = Some result ->
  Meet_env.add_or_delay_concrete_equation_on_canonical raise_on_bottom
    (erase env) (Var x) ty mh2
  = Some (erase_or_bottom result)
  /\ (raise_on_bottom = true ->
      forall env' : Meet_env.t,
        result = Or_bottom.Ok env' -> recorded env env' x ty).
Proof.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical.
  intros Hquiet H.
  cbn [Meet_env.add_or_delay_concrete_equation_on_canonical_fuel] in H |- *.
  cbv zeta in H |- *.
  exact (add_to_quiet_name _ _ _ _ _ _ _ _ Hquiet H).
Qed.

(* ----- A name is demoted. ----------------------------------------------- *)

(* The variable with the unknown type is demoted: its type, which is
   blank, is added to the canonical element. *)
Lemma record_demotion_of_unknown (raise_on_bottom : bool) (env : Meet_env.t)
    (kd : flambda_kind) (x : variable) (k : flambda_kind) (c : simple)
    (result : Or_bottom.t Meet_env.t) :
  has_unknown (Meet_env.typing_env env) x k ->
  Meet_env.record_demotion raise_on_bottom env kd (Name_var x) c mh1
  = Some result ->
  Meet_env.record_demotion raise_on_bottom (erase env) kd (Name_var x) c mh2
  = Some (erase_or_bottom result)
  /\ (raise_on_bottom = true ->
      forall env' : Meet_env.t,
        result = Or_bottom.Ok env' -> env' = demote env kd (Name_var x) c).
Proof.
  intros Hunknown H. unfold Meet_env.record_demotion in H |- *.
  cbv zeta in H |- *. rewrite typing_env_erase.
  destruct (Typing_env.find (Meet_env.typing_env env) (Name_var x) (Some kd))
    as [ty_of_demoted | ] eqn:Hfind; [ | discriminate H ].
  destruct (has_unknown_find _ _ _ _ _ Hunknown Hfind)
    as (Hnone & e & He & Hblank).
  unfold expand_head0 in H |- *. rewrite Hnone, He in H |- *.
  cbv beta iota in H |- *.
  exact (add_blank_to_canonical raise_on_bottom (demote env kd (Name_var x) c)
           c e result Hblank H).
Qed.

(* Another name is demoted to the quiet variable: the type of the name
   is added to the variable. *)
Lemma record_demotion_to_quiet (raise_on_bottom : bool) (env : Meet_env.t)
    (kd : flambda_kind) (d : name) (x : variable) (k : flambda_kind)
    (result : Or_bottom.t Meet_env.t) :
  d <> Name_var x ->
  quiet (Meet_env.typing_env env) x k ->
  Meet_env.record_demotion raise_on_bottom env kd d (Var x) mh1
  = Some result ->
  Meet_env.record_demotion raise_on_bottom (erase env) kd d (Var x) mh2
  = Some (erase_or_bottom result)
  /\ (raise_on_bottom = true ->
      forall env' : Meet_env.t,
        result = Or_bottom.Ok env' ->
        exists ty : Expanded_type.t,
          recorded (demote env kd d (Var x)) env' x ty).
Proof.
  intros Hd [[bt Hlookup] Hown] H. unfold Meet_env.record_demotion in H.
  cbv zeta in H.
  destruct (Typing_env.find (Meet_env.typing_env env) d (Some kd))
    as [ty_of_demoted | ] eqn:Hfind; [ | discriminate H ].
  destruct (expand_head0 _ ty_of_demoted _) as [e | ] eqn:Hexpand in H;
    [ | discriminate H ].
  assert (Hquiet : quiet (Meet_env.typing_env (demote env kd d (Var x))) x k).
  { rewrite typing_env_demote. split.
    - exists bt.
      rewrite lookup_replace_equation; [ exact Hlookup | ].
      intros Heq. exact (Hd (eq_sym Heq)).
    - unfold own_canonical in Hown |- *.
      cbn [Typing_env.get_canonical_simple_ignoring_name_mode] in Hown |- *.
      rewrite aliases_replace_equation. exact Hown. }
  destruct (add_to_quiet raise_on_bottom (demote env kd d (Var x)) x k e
              result Hquiet H) as [H2 Hpost].
  split.
  - unfold Meet_env.record_demotion. cbv zeta. rewrite typing_env_erase.
    rewrite Hfind. run2 Hexpand. exact H2.
  - intros Hrb env' Hr. exists e. exact (Hpost Hrb env' Hr).
Qed.

(* ----- An equation on an untouched variable. ---------------------------- *)

(* What is said of the environment after the equation: its aliases are
   consistent, and every other variable that was untouched is
   untouched, if the type is not an alias of that variable. *)
Definition after (tenv tenv' : Typing_env.t) (x : variable)
    (alias : option simple) : Prop :=
  aliases_consistent (Typing_env.aliases tenv')
  /\ forall (z : variable) (kz : flambda_kind),
       untouched tenv z kz ->
       z <> x ->
       alias <> Some (Var z) ->
       untouched tenv' z kz.

Lemma after_nothing (tenv : Typing_env.t) (x : variable)
    (alias : option simple) :
  aliases_consistent (Typing_env.aliases tenv) -> after tenv tenv x alias.
Proof.
  intros Hconsistent. split; [ exact Hconsistent | ].
  intros z kz Hz _ _. exact Hz.
Qed.

Lemma add_equation_on_untouched (raise_on_bottom : bool) (env : Meet_env.t)
    (x : variable) (k : flambda_kind) (t : flambda_type)
    (result : Or_bottom.t Meet_env.t) :
  aliases_consistent (Typing_env.aliases (Meet_env.typing_env env)) ->
  untouched (Meet_env.typing_env env) x k ->
  Meet_env.add_equation_on_simple0 raise_on_bottom env (Var x) t mh1
  = Some result ->
  Meet_env.add_equation_on_simple0 raise_on_bottom (erase env) (Var x) t mh2
  = Some (erase_or_bottom result)
  /\ (raise_on_bottom = true ->
      forall env' : Meet_env.t,
        result = Or_bottom.Ok env' ->
        after (Meet_env.typing_env env) (Meet_env.typing_env env') x
          (get_alias_opt t)).
Proof.
  intros Hconsistent Hx H.
  pose proof (untouched_own_canonical _ _ _ Hx) as Hown.
  assert (Hquiet : quiet (Meet_env.typing_env env) x k)
    by exact (conj (proj1 Hx) Hown).
  assert (Hcx : is_canonical (Typing_env.aliases (Meet_env.typing_env env))
                  (Var x))
    by exact (unmentioned_is_canonical _ _ (proj2 Hx)).
  unfold own_canonical in Hown.
  unfold Meet_env.add_equation_on_simple0 in H |- *. cbv zeta in H |- *.
  rewrite typing_env_erase.
  destruct (get_alias_opt t) as [alias | ] eqn:Halias.
  - (* The type is an alias. *)
    rewrite Hown in H |- *.
    remember (Typing_env.get_canonical_simple_ignoring_name_mode
                (Meet_env.typing_env env) alias) as ca eqn:Hca_is.
    unfold Meet_env.add_alias_between_canonicals in H |- *.
    rewrite typing_env_erase.
    destruct (simple_equal (Var x) ca) eqn:Hequal.
    { injection H as <-. split; [ reflexivity | ].
      intros _ env' Hr. injection Hr as <-.
      exact (after_nothing _ _ _ Hconsistent). }
    assert (Hca : ca <> Var x).
    { intros Hc. rewrite Hc in Hequal.
      rewrite (proj2 (simple_equal_eq (Var x) (Var x)) eq_refl) in Hequal.
      discriminate Hequal. }
    destruct (Typing_env.add_alias (Meet_env.typing_env env) (Var x) ca)
      as [[ | added | ] | ] eqn:Hadd; [ | | | discriminate H ].
    { injection H as <-. split; [ reflexivity | ].
      intros _ env' Hr. injection Hr as <-.
      exact (after_nothing _ _ _ Hconsistent). }
    2: { destruct raise_on_bottom; injection H as <-;
           (split; [ reflexivity | ]).
         - intros _ env' Hr. discriminate Hr.
         - intros Hrb. discriminate Hrb. }
    destruct (add_alias_cases _ _ _ _ Hadd)
      as (r & Hr & Hcanonical & Hdemoted & Ht).
    assert (Hcca : is_canonical
                     (Typing_env.aliases (Meet_env.typing_env env)) ca).
    { rewrite Hca_is.
      exact (canonical_simple_is_canonical _ alias Hconsistent). }
    pose proof (consistent_add_alias _ _ _ _ Hconsistent Hcx Hcca Hadd)
      as Hconsistent1.
    assert (Hca_other :
              forall (z : variable) (kz : flambda_kind),
                untouched (Meet_env.typing_env env) z kz ->
                Some alias <> Some (Var z) ->
                ca <> Var z).
    { intros z kz Hz Hza. rewrite Hca_is.
      apply (canonical_simple_other _ z alias (proj2 Hz)).
      intros Ha. apply Hza. rewrite Ha. reflexivity. }
    assert (Hothers :
              forall (z : variable) (kz : flambda_kind),
                untouched (Meet_env.typing_env env) z kz ->
                z <> x ->
                Some alias <> Some (Var z) ->
                untouched (Typing_env.add_alias_result_t added) z kz).
    { intros z kz Hz Hzx Hza.
      apply (untouched_add_alias _ z kz (Var x) ca added Hz);
        [ | exact (Hca_other z kz Hz Hza) | exact Hadd ].
      intros Heq. injection Heq as Heq. exact (Hzx (eq_sym Heq)). }
    rewrite Hcanonical, Hdemoted in H |- *.
    destruct (demoted_and_canonical _ _ _ _ _ _ Hr) as [[Hc Hd] | [Hc Hd]].
    + (* The other name is demoted, to the variable. *)
      rewrite Hc in H |- *.
      assert (Hdx : Aliases.demoted_name r <> Name_var x).
      { intros Hdx. apply Hca. rewrite <- Hd, Hdx. reflexivity. }
      assert (Hquiet1 : quiet (Typing_env.add_alias_result_t added) x k).
      { rewrite Ht. split; [ exact (proj1 Hx) | ].
        unfold own_canonical.
        change (Aliases.get_canonical_ignoring_name_mode
                  (Aliases.add_result_t r) (Name_var x)
                = Var x).
        rewrite (get_canonical_ignoring_name_mode (Aliases.add_result_t r)
                   (Name_var x)).
        cbn [simple_of_name].
        rewrite (add_canonical_element _ _ _ _ (Var x) ca r (Var x)
                   Hconsistent Hcx Hcca Hr).
        assert (Hbefore :
                  canonical_element_of
                    (Typing_env.aliases (Meet_env.typing_env env)) (Var x)
                  = Var x).
        { pose proof Hcx as Hcx'. unfold is_canonical in Hcx'.
          unfold canonical_element_of. rewrite Hcx'. reflexivity. }
        rewrite Hbefore, Hc.
        destruct (simple_equal (Var x)
                    (simple_of_name (Aliases.demoted_name r)));
          reflexivity. }
      destruct (record_demotion_to_quiet raise_on_bottom
                  (Meet_env.with_typing_env env
                     (Typing_env.add_alias_result_t added))
                  (kind t) (Aliases.demoted_name r) x k result Hdx Hquiet1 H)
        as [H2 Hpost].
      split; [ exact H2 | ].
      intros Hrb env' Hres.
      assert (Hconsistent2 :
                aliases_consistent
                  (Typing_env.aliases
                     (Meet_env.typing_env
                        (demote
                           (Meet_env.with_typing_env env
                              (Typing_env.add_alias_result_t added))
                           (kind t) (Aliases.demoted_name r) (Var x))))).
      { rewrite typing_env_demote, typing_env_with_typing_env.
        rewrite aliases_replace_equation. exact Hconsistent1. }
      assert (Hothers2 :
                forall (z : variable) (kz : flambda_kind),
                  untouched (Meet_env.typing_env env) z kz ->
                  z <> x ->
                  Some alias <> Some (Var z) ->
                  untouched
                    (Meet_env.typing_env
                       (demote
                          (Meet_env.with_typing_env env
                             (Typing_env.add_alias_result_t added))
                          (kind t) (Aliases.demoted_name r) (Var x))) z kz).
      { intros z kz Hz Hzx Hza.
        rewrite typing_env_demote, typing_env_with_typing_env.
        apply untouched_replace_equation;
          [ exact (Hothers z kz Hz Hzx Hza) | ].
        intros Hdz. apply (Hca_other z kz Hz Hza). rewrite <- Hd, Hdz.
        reflexivity. }
      assert (Hcx2 :
                is_canonical
                  (Typing_env.aliases
                     (Meet_env.typing_env
                        (demote
                           (Meet_env.with_typing_env env
                              (Typing_env.add_alias_result_t added))
                           (kind t) (Aliases.demoted_name r) (Var x))))
                  (Var x)).
      { rewrite typing_env_demote, typing_env_with_typing_env.
        rewrite aliases_replace_equation.
        exact (own_canonical_is_canonical _ x Hconsistent1 (proj2 Hquiet1)). }
      destruct (Hpost Hrb env' Hres)
        as (ty & [-> | (tenv' & Hreplace & ->)]).
      * split; [ exact Hconsistent2 | exact Hothers2 ].
      * rewrite typing_env_with_typing_env. split.
        -- exact (consistent_replace_concrete_equation _ _ (Name_var x) _
                    Hconsistent2 Hcx2 Hreplace).
        -- intros z kz Hz Hzx Hza.
           apply (untouched_replace_concrete_equation _ tenv' z kz
                    (Name_var x) (Expanded_type.to_type ty)
                    (Hothers2 z kz Hz Hzx Hza)); [ | exact Hreplace ].
           intros Heq. injection Heq as Heq. exact (Hzx (eq_sym Heq)).
    + (* The variable is demoted. *)
      rewrite Hc in H |- *.
      assert (Hd' : Aliases.demoted_name r = Name_var x).
      { destruct (Aliases.demoted_name r) as [y | sym]; cbn in Hd;
          [ injection Hd as ->; reflexivity | discriminate Hd ]. }
      rewrite Hd' in H |- *.
      assert (Hunknown1 :
                has_unknown (Typing_env.add_alias_result_t added) x k).
      { rewrite Ht. exact (proj1 Hx). }
      destruct (record_demotion_of_unknown raise_on_bottom
                  (Meet_env.with_typing_env env
                     (Typing_env.add_alias_result_t added))
                  (kind t) x k ca result Hunknown1 H) as [H2 Hpost].
      split; [ exact H2 | ].
      intros Hrb env' Hres. rewrite (Hpost Hrb env' Hres).
      rewrite typing_env_demote, typing_env_with_typing_env. split.
      * rewrite aliases_replace_equation. exact Hconsistent1.
      * intros z kz Hz Hzx Hza.
        apply untouched_replace_equation;
          [ exact (Hothers z kz Hz Hzx Hza) | ].
        intros Heq. injection Heq as Heq. exact (Hzx (eq_sym Heq)).
  - (* The type is not an alias. *)
    destruct (Expanded_type.of_non_alias_type t) as [e | ] eqn:He;
      [ | discriminate H ].
    unfold Meet_env.add_concrete_equation_on_simple in H |- *.
    rewrite typing_env_erase. rewrite Hown in H |- *.
    destruct (add_to_quiet raise_on_bottom env x k e result Hquiet H)
      as [H2 Hpost].
    split; [ exact H2 | ].
    intros Hrb env' Hr.
    destruct (Hpost Hrb env' Hr) as [-> | (tenv' & Hreplace & ->)];
      [ exact (after_nothing _ _ _ Hconsistent) | ].
    rewrite typing_env_with_typing_env. split.
    + exact (consistent_replace_concrete_equation _ _ (Name_var x) _
               Hconsistent Hcx Hreplace).
    + intros z kz Hz Hzx _.
      apply (untouched_replace_concrete_equation _ tenv' z kz (Name_var x)
               (Expanded_type.to_type e) Hz); [ | exact Hreplace ].
      intros Heq. injection Heq as Heq. exact (Hzx (eq_sym Heq)).
Qed.

End Quick.

(* ======================================================================== *)
(* The equation of the model                                                *)
(* ======================================================================== *)

Theorem equation_on_untouched (join1 join2 : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (tenv tenv' : Typing_env.t)
    (x : variable) (k : flambda_kind) (t : flambda_type) :
  aliases_consistent (Typing_env.aliases tenv) ->
  untouched tenv x k ->
  Flambda2_types.add_equation join1 choices fuel tenv (Name_var x) t
  = Some tenv' ->
  Flambda2_types.add_equation join2 choices fuel tenv (Name_var x) t
  = Some tenv'
  /\ after tenv tenv' x (get_alias_opt t).
Proof.
  intros Hconsistent Hx H.
  unfold Flambda2_types.add_equation, Meet_env.use_meet_env,
    Meet_env.add_equation, Meet_env.bottom_on_exception, option_map
    in H |- *.
  unfold Meet_env.add_equation0 in H |- *. cbn [simple_of_name] in H |- *.
  destruct (Meet_env.add_equation_on_simple0 true (Meet_env.create tenv)
              (Var x) t (Meet.meet_expanded_head join1 choices fuel))
    as [added | ] eqn:Hadded; [ | discriminate H ].
  destruct (add_equation_on_untouched _ _
              (meet_expanded_head_quick_left join1 join2 choices fuel)
              (meet_expanded_head_quick_right join1 join2 choices fuel) true
              (Meet_env.create tenv) x k t added Hconsistent Hx Hadded)
    as [Hadded2 Hpost].
  split.
  - run2 Hadded2.
    destruct added as [env1 | ]; cbn [erase_or_bottom]; exact H.
  - destruct added as [env1 | ]; injection H as <-.
    + exact (Hpost eq_refl env1 eq_refl).
    + exact (after_nothing _ _ _ Hconsistent).
Qed.

(* ======================================================================== *)
(* Where a variable is untouched                                            *)
(* ======================================================================== *)

(* A variable that is defined in an environment that is well formed and
   did not have it is untouched. *)
Theorem defined_is_untouched (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (mode : Name_mode.t) :
  typing_env_well_formed tenv = true ->
  Typing_env.mem None tenv (Name_var x) = false ->
  untouched (Typing_env.add_variable_definition tenv x k mode) x k.
Proof.
  intros Hwf Hmem. split.
  - eexists.
    unfold Typing_env.add_variable_definition, Typing_env.names_to_types,
      Typing_env.with_current_level_and_next_binding_time,
      Cached_level.add_or_replace_binding.
    cbn [Typing_env.just_after_level Cached_level.names_to_types
           Keyed.lookup name_eqb].
    rewrite Pos.eqb_refl. reflexivity.
  - intros Hm.
    change (aliases_mention (Typing_env.aliases tenv) (Name_var x)) in Hm.
    pose proof (well_formed_mentioned_known tenv (Name_var x) Hwf Hm)
      as Hknown.
    rewrite Hmem in Hknown. discriminate Hknown.
Qed.

(* It stays untouched where another variable is defined. *)
Theorem other_defined_keeps_untouched (tenv : Typing_env.t) (x y : variable)
    (k k' : flambda_kind) (mode : Name_mode.t) :
  untouched tenv x k ->
  y <> x ->
  untouched (Typing_env.add_variable_definition tenv y k' mode) x k.
Proof.
  intros [[bt Hlookup] Hnot] Hne. split.
  - exists bt.
    unfold Typing_env.add_variable_definition, Typing_env.names_to_types,
      Typing_env.with_current_level_and_next_binding_time,
      Cached_level.add_or_replace_binding.
    cbn [Typing_env.just_after_level Cached_level.names_to_types
           Keyed.lookup name_eqb].
    destruct (Pos.eqb x y) eqn:Heq; [ | exact Hlookup ].
    apply Pos.eqb_eq in Heq. exfalso. exact (Hne (eq_sym Heq)).
  - exact Hnot.
Qed.
