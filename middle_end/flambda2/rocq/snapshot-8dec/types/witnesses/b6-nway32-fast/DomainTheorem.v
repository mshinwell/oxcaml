(* The domain of the meet: the theorems.

   A plain environment, and two types of which one is flat and the
   other mild (Domain.v). The meet with the n-way join inside it is
   the model's ([model_meet], [model_add_equation], FlambdaJoinMeet.v);
   the meet with the join that forgets is that of the witness of the
   contract of the types.

   - [model_meet_in_domain]: where the model's meet answers, the meet
     with the join that forgets answers the same: the same type and
     the same typing environment, or bottom.
   - [model_add_equation_in_domain]: the same for an equation of a
     mild type on a name.
   - [model_meet_keeps_plain], [model_add_equation_keeps_plain]: where
     both types are flat, the type that the model's meet answers is
     flat and the environment is plain; an equation of a flat type
     keeps the environment plain.
   - [creators_are_flat], [create_is_plain],
     [add_variable_definition_keeps_plain],
     [add_symbol_definition_keeps_plain]: the types of nine creators
     are flat; the first environment is plain, and a new variable and
     a new symbol keep an environment plain.
   - [meet_expanded_head_simulated]: the same for the meet of two
     expanded types, at every fuel, for every join that answers the
     environment of the meet where it joins two copies of it one scope
     further; there the environments of the two meets differ in their
     names to avoid, and in nothing else. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetExamplesSpec FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinMeet.
From OxCamlFlambda2Types Require Import
  Domain DomainSim DomainWalk DomainDisjunction
  DomainHeads DomainJoin.
Import ListNotations.

(* ======================================================================== *)
(* One step of the meet of expanded types                                   *)
(* ======================================================================== *)

Lemma answer_fine (e1 e2 : Expanded_type.t)
    (r : meet_return_value Expanded_type.t) (env' : Meet_env.t) :
  inv env' -> mild_x e1 = true -> mild_x e2 = true ->
  (forall e : Expanded_type.t,
     r = New_result e ->
     mild_x e = true
     /\ (flat_x e1 = true -> flat_x e2 = true -> flat_x e = true)
     /\ same_sort e1 e /\ same_sort e2 e) ->
  answer_in_domain e1 e2 r env'.
Proof.
  intros Hinv Hmild1 Hmild2 Hnew. unfold answer_in_domain.
  split; [ exact Hinv | ].
  destruct r as [ | | | e]; cbn [extract_value].
  - split; [ exact Hmild1 | ].
    split; [ intros Hf _; exact Hf | intros e He; discriminate He ].
  - split; [ exact Hmild2 | ].
    split; [ intros _ Hf; exact Hf | intros e He; discriminate He ].
  - split; [ exact Hmild1 | ].
    split; [ intros Hf _; exact Hf | intros e He; discriminate He ].
  - destruct (Hnew e eq_refl) as [Hmild [Hflat [Hsort1 Hsort2]]].
    split; [ exact Hmild | ]. split; [ exact Hflat | ].
    intros e' He'. injection He' as <-. split; assumption.
Qed.

Theorem step_simulated (join : join_scoped_envs) (choices : meet_choices)
    (mh1 mh2 : meet_expanded_head) :
  join_keeps_two_scoped join -> simulated mh1 mh2 ->
  simulated (meet_expanded_head_step join choices mh1)
    (meet_expanded_head_step forgetful_join choices mh2).
Proof.
  intros Hjoin Hmh env e1 e2 result Hinv Hdom H.
  destruct (in_domain_mild _ _ Hdom) as [Hmild1 Hmild2].
  unfold meet_expanded_head_step, meet_or_unknown_or_bottom in H |- *.
  destruct (Expanded_type.descr e1) as [ | head1 | ] eqn:Hd1;
    destruct (Expanded_type.descr e2) as [ | head2 | ] eqn:Hd2;
    try (injection H as <-; split; [ reflexivity | ];
         intros r env' Hr;
         first [ discriminate Hr
               | injection Hr as <- <-;
                 apply answer_fine; try assumption;
                 intros e He; discriminate He ]).
  unfold meet_expanded_head0 in H |- *.
  destruct head1 as [h1 | h1 | k1 h1 | h1 | h1];
    destruct head2 as [h2 | h2 | k2 h2 | h2 | h2]; try discriminate H.
  - (* Two heads of kind value. *)
    set (strict := flat_x e1 = true /\ flat_x e2 = true).
    assert (Hdomv :
              (flat_head_of_kind_value h1 = true /\ value_fine strict h2)
              \/ (value_fine strict h1 /\ flat_head_of_kind_value h2 = true)).
    { unfold mild_x in Hmild1, Hmild2. rewrite Hd1 in Hmild1.
      rewrite Hd2 in Hmild2. cbn in Hmild1, Hmild2.
      destruct Hdom as [[Hflat _] | [_ Hflat]]; unfold flat_x in Hflat.
      - rewrite Hd1 in Hflat. cbn in Hflat. left.
        split; [ exact Hflat | ]. split; [ exact Hmild2 | ].
        intros [_ Hs]. unfold flat_x in Hs. rewrite Hd2 in Hs. exact Hs.
      - rewrite Hd2 in Hflat. cbn in Hflat. right.
        split; [ | exact Hflat ]. split; [ exact Hmild1 | ].
        intros [Hs _]. unfold flat_x in Hs. rewrite Hd1 in Hs. exact Hs. }
    unfold option_map in H |- *.
    destruct (meet_head_of_kind_value join choices mh1 env h1 h2)
      as [met | ] eqn:Hmeet; [ | discriminate H ].
    destruct (value_simulated join choices mh1 mh2 Hjoin Hmh strict h1 h2
                Hdomv env met Hinv Hmeet) as [Hmeet2 Hpost].
    rewrite Hmeet2. injection H as <-.
    destruct met as [r0 | r0 env1]; cbn [erase_result map_result].
    + split; [ reflexivity | ]. intros r env' Hr. discriminate Hr.
    + destruct (Hpost r0 env1 eq_refl) as [Hinv1 [Hmildv Hflatv]].
      split; [ destruct r0; reflexivity | ].
      intros r env' Hr.
      destruct r0 as [ | | | h]; cbn [map_result] in Hr;
        injection Hr as <- <-; apply answer_fine; try assumption;
        intros e He; try discriminate He.
      injection He as <-. cbn [extract_value] in Hmildv, Hflatv.
      split; [ exact Hmildv | ].
      split; [ intros Hf1 Hf2; exact (Hflatv (conj Hf1 Hf2)) | ].
      unfold same_sort. rewrite Hd1, Hd2. cbn. split; exact I.
  - (* Two heads of naked immediates. *)
    assert (Hno1 : no_relation h1 = true)
      by (unfold mild_x in Hmild1; rewrite Hd1 in Hmild1; exact Hmild1).
    assert (Hno2 : no_relation h2 = true)
      by (unfold mild_x in Hmild2; rewrite Hd2 in Hmild2; exact Hmild2).
    unfold option_map in H |- *.
    destruct (meet_head_of_kind_naked_immediate choices mh1 env h1 h2)
      as [met | ] eqn:Hmeet; [ | discriminate H ].
    destruct (naked_immediate_simulated choices mh1 mh2 env h1 h2 met Hno1
                Hno2 Hmeet) as [Hmeet2 Hpost].
    rewrite Hmeet2. injection H as <-.
    destruct met as [r0 | r0 env1]; cbn [erase_result map_result].
    + split; [ reflexivity | ]. intros r env' Hr. discriminate Hr.
    + destruct (Hpost r0 env1 eq_refl) as [-> Hno].
      split; [ destruct r0; reflexivity | ].
      intros r env' Hr.
      destruct r0 as [ | | | h]; cbn [map_result] in Hr;
        injection Hr as <- <-; apply answer_fine; try assumption;
        intros e He; try discriminate He.
      injection He as <-. cbn [extract_value] in Hno.
      split; [ exact Hno | ]. split; [ intros _ _; exact Hno | ].
      unfold same_sort. rewrite Hd1, Hd2. cbn. split; exact I.
  - (* Two heads of naked numbers. *)
    match type of H with
    | (if ?test then _ else _) = _ => destruct test; [ | discriminate H ]
    end.
    unfold meet_head_of_kind_naked_number, set_meet in H |- *.
    destruct (Keyed.all_among Z.eqb h1 h2), (Keyed.all_among Z.eqb h2 h1);
      try destruct (Keyed.is_empty (Keyed.inter Z.eqb h1 h2));
      cbn [map_result] in H |- *; injection H as <-;
      (split; [ reflexivity | ]); intros r env' Hr;
      first [ discriminate Hr
            | injection Hr as <- <-; apply answer_fine; try assumption;
              intros e He; try discriminate He ].
    injection He as <-.
    split; [ reflexivity | ]. split; [ intros _ _; reflexivity | ].
    unfold same_sort. rewrite Hd1, Hd2. cbn. split; exact I.
  - (* [Rec_info]. *)
    cbn in H |- *. injection H as <-. split; [ reflexivity | ].
    intros r env' Hr. injection Hr as <- <-.
    apply answer_fine; try assumption. intros e He. discriminate He.
  - (* [Region]. *)
    cbn in H |- *. injection H as <-. split; [ reflexivity | ].
    intros r env' Hr. injection Hr as <- <-.
    apply answer_fine; try assumption. intros e He. discriminate He.
Qed.

(* ======================================================================== *)
(* The meet of expanded types, at every fuel                                *)
(* ======================================================================== *)

Theorem meet_expanded_head_simulated (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) :
  join_keeps_two_scoped join ->
  simulated (Meet.meet_expanded_head join choices fuel)
    (Meet.meet_expanded_head forgetful_join choices fuel).
Proof.
  intros Hjoin. induction fuel as [ | fuel IH].
  - intros env e1 e2 result _ _ H. discriminate H.
  - exact (step_simulated join choices _ _ Hjoin IH).
Qed.

(* ======================================================================== *)
(* The meet of two types, and an equation                                   *)
(* ======================================================================== *)

Theorem meet_in_domain_agrees (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (tenv : Typing_env.t)
    (t1 t2 : flambda_type)
    (answer : Or_bottom.t (flambda_type * Typing_env.t)) :
  join_keeps_two_scoped join ->
  plain_env tenv = true ->
  (flat t1 = true /\ mild t2 = true) \/ (mild t1 = true /\ flat t2 = true) ->
  Meet.meet join choices fuel tenv t1 t2 = Some answer ->
  Meet.meet forgetful_join choices fuel tenv t1 t2 = Some answer.
Proof.
  intros Hjoin Hplain Hdom H. unfold Meet.meet in H |- *.
  destruct (Typing_env.is_bottom tenv); [ exact H | ].
  destruct (Meet_env.meet_type (Meet_env.create tenv) t1 t2
              (Meet.meet_expanded_head join choices fuel))
    as [met | ] eqn:Hmeet; [ | discriminate H ].
  destruct (meet_type_simulated _ _
              (meet_expanded_head_simulated join choices fuel Hjoin)
              (Meet_env.create tenv) t1 t2 met Hplain Hdom Hmeet)
    as [Hmeet2 _].
  run2 Hmeet2.
  destruct met as [r | r env1]; cbn [erase_result]; exact H.
Qed.

Theorem add_equation_in_domain_agrees (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (tenv tenv' : Typing_env.t)
    (n : name) (ty : flambda_type) :
  join_keeps_two_scoped join ->
  plain_env tenv = true ->
  mild ty = true ->
  Flambda2_types.add_equation join choices fuel tenv n ty = Some tenv' ->
  Flambda2_types.add_equation forgetful_join choices fuel tenv n ty
  = Some tenv'.
Proof.
  intros Hjoin Hplain Hmild H.
  unfold Flambda2_types.add_equation, Meet_env.use_meet_env,
    Meet_env.add_equation, Meet_env.bottom_on_exception, option_map
    in H |- *.
  destruct (Meet_env.add_equation0 true (Meet_env.create tenv) n ty
              (Meet.meet_expanded_head join choices fuel))
    as [added | ] eqn:Hadded; [ | discriminate H ].
  destruct (add_equation0_simulated _ _
              (meet_expanded_head_simulated join choices fuel Hjoin) true
              (Meet_env.create tenv) n ty added Hplain Hmild Hadded)
    as [Hadded2 _].
  run2 Hadded2.
  destruct added as [env1 | ]; cbn [erase_or_bottom]; exact H.
Qed.

(* Where both types are flat, the type answered is flat and the
   environment answered is plain. *)
Theorem meet_keeps_plain (join : join_scoped_envs) (choices : meet_choices)
    (fuel : nat) (tenv tenv' : Typing_env.t) (t1 t2 ty : flambda_type) :
  join_keeps_two_scoped join ->
  plain_env tenv = true -> flat t1 = true -> flat t2 = true ->
  Meet.meet join choices fuel tenv t1 t2 = Some (Or_bottom.Ok (ty, tenv')) ->
  plain_env tenv' = true /\ flat ty = true.
Proof.
  intros Hjoin Hplain Hflat1 Hflat2 H. unfold Meet.meet in H.
  destruct (Typing_env.is_bottom tenv); [ discriminate H | ].
  destruct (Meet_env.meet_type (Meet_env.create tenv) t1 t2
              (Meet.meet_expanded_head join choices fuel))
    as [met | ] eqn:Hmeet; [ | discriminate H ].
  destruct (meet_type_simulated _ _
              (meet_expanded_head_simulated join choices fuel Hjoin)
              (Meet_env.create tenv) t1 t2 met Hplain
              (or_introl (conj Hflat1 (flat_is_mild _ Hflat2))) Hmeet)
    as [_ Hpost].
  destruct met as [r | r env1]; [ discriminate H | ].
  destruct (Hpost r env1 eq_refl) as [Hinv' Hnew].
  cbv beta iota zeta in H.
  destruct (is_obviously_bottom (extract_value r t1 t2));
    [ discriminate H | ].
  unfold Meet_env.final_typing_env_strict in H. injection H as <- <-.
  split.
  - exact (Hinv' (conj (or_intror Hflat2) (or_intror Hflat1))).
  - destruct r as [ | | | t]; cbn [extract_value]; try assumption.
    destruct (Hnew t eq_refl) as [e [-> [_ [Hflat _]]]].
    exact (to_type_flat _ (Hflat Hflat1 Hflat2)).
Qed.

(* An equation of a flat type keeps the environment plain. *)
Theorem add_equation_keeps_plain (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (tenv tenv' : Typing_env.t)
    (n : name) (ty : flambda_type) :
  join_keeps_two_scoped join ->
  plain_env tenv = true -> flat ty = true ->
  Flambda2_types.add_equation join choices fuel tenv n ty = Some tenv' ->
  plain_env tenv' = true.
Proof.
  intros Hjoin Hplain Hflat H.
  unfold Flambda2_types.add_equation, Meet_env.use_meet_env,
    Meet_env.add_equation, Meet_env.bottom_on_exception, option_map in H.
  destruct (Meet_env.add_equation0 true (Meet_env.create tenv) n ty
              (Meet.meet_expanded_head join choices fuel))
    as [added | ] eqn:Hadded; [ | discriminate H ].
  destruct (add_equation0_simulated _ _
              (meet_expanded_head_simulated join choices fuel Hjoin) true
              (Meet_env.create tenv) n ty added Hplain
              (flat_is_mild _ Hflat) Hadded) as [_ Hpost].
  destruct added as [env1 | ]; injection H as <-.
  - exact (Hpost Hflat env1 eq_refl).
  - exact Hplain.
Qed.

(* ======================================================================== *)
(* The model's meet, with the n-way join inside it                          *)
(* ======================================================================== *)

Theorem model_join_keeps_two_scoped (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) :
  join_keeps_two_scoped (model_join_scoped_envs join_choices join_depth fuel).
Proof.
  intros mh menv result H. unfold model_join_scoped_envs in H.
  destruct (nway_join_of_two_scoped _ _ _ _ _ _ _ H) as [Htenv Hadding].
  unfold erase, Meet_env.with_names_to_avoid.
  rewrite Htenv, Hadding. reflexivity.
Qed.

Theorem model_meet_in_domain (join_choices : Join_env.choices)
    (choices : meet_choices) (join_depth : nat) (fuel : fuels)
    (tenv : Typing_env.t) (t1 t2 : flambda_type)
    (answer : Or_bottom.t (flambda_type * Typing_env.t)) :
  plain_env tenv = true ->
  (flat t1 = true /\ mild t2 = true) \/ (mild t1 = true /\ flat t2 = true) ->
  model_meet join_choices choices join_depth fuel tenv t1 t2 = Some answer ->
  Meet.meet forgetful_join choices (fuel_of_meet fuel) tenv t1 t2
  = Some answer.
Proof.
  intros Hplain Hdom H.
  exact (meet_in_domain_agrees _ choices _ tenv t1 t2 answer
           (model_join_keeps_two_scoped join_choices join_depth fuel) Hplain
           Hdom H).
Qed.

Theorem model_add_equation_in_domain (join_choices : Join_env.choices)
    (choices : meet_choices) (join_depth : nat) (fuel : fuels)
    (tenv tenv' : Typing_env.t) (n : name) (ty : flambda_type) :
  plain_env tenv = true ->
  mild ty = true ->
  model_add_equation join_choices choices join_depth fuel tenv n ty
  = Some tenv' ->
  Flambda2_types.add_equation forgetful_join choices (fuel_of_meet fuel) tenv
    n ty
  = Some tenv'.
Proof.
  intros Hplain Hmild H.
  exact (add_equation_in_domain_agrees _ choices _ tenv tenv' n ty
           (model_join_keeps_two_scoped join_choices join_depth fuel) Hplain
           Hmild H).
Qed.

Theorem model_meet_keeps_plain (join_choices : Join_env.choices)
    (choices : meet_choices) (join_depth : nat) (fuel : fuels)
    (tenv tenv' : Typing_env.t) (t1 t2 ty : flambda_type) :
  plain_env tenv = true -> flat t1 = true -> flat t2 = true ->
  model_meet join_choices choices join_depth fuel tenv t1 t2
  = Some (Or_bottom.Ok (ty, tenv')) ->
  plain_env tenv' = true /\ flat ty = true.
Proof.
  exact (meet_keeps_plain _ choices _ tenv tenv' t1 t2 ty
           (model_join_keeps_two_scoped join_choices join_depth fuel)).
Qed.

Theorem model_add_equation_keeps_plain (join_choices : Join_env.choices)
    (choices : meet_choices) (join_depth : nat) (fuel : fuels)
    (tenv tenv' : Typing_env.t) (n : name) (ty : flambda_type) :
  plain_env tenv = true -> flat ty = true ->
  model_add_equation join_choices choices join_depth fuel tenv n ty
  = Some tenv' ->
  plain_env tenv' = true.
Proof.
  exact (add_equation_keeps_plain _ choices _ tenv tenv' n ty
           (model_join_keeps_two_scoped join_choices join_depth fuel)).
Qed.

(* ======================================================================== *)
(* What is flat, and what is plain                                          *)
(* ======================================================================== *)

(* The types of these creators are flat. [unknown_with_subkind] is the
   model's: of a binder that states nothing. *)
Theorem creators_are_flat :
  (forall (k : flambda_kind) (s : simple), flat (alias_type_of k s) = true)
  /\ (forall i : Z, flat (this_tagged_immediate i) = true)
  /\ (forall i : Z, flat (this_naked_immediate i) = true)
  /\ (forall imms : list Z, flat (these_tagged_immediates imms) = true)
  /\ (forall imms : list Z, flat (these_naked_immediates imms) = true)
  /\ flat any_tagged_immediate = true
  /\ (forall k : flambda_kind, flat (unknown k) = true)
  /\ (forall k : flambda_kind, flat (unknown_with_subkind k) = true)
  /\ (forall k : flambda_kind, flat (bottom k) = true).
Proof.
  split; [ exact alias_is_flat | ].
  split; [ intros i; reflexivity | ].
  split; [ intros i; reflexivity | ].
  split; [ intros [ | i [ | j imms]]; reflexivity | ].
  split; [ intros [ | i [ | j imms]]; reflexivity | ].
  split; [ reflexivity | ].
  split; [ exact unknown_is_flat | ].
  split; [ intros [ | [ ] | | ]; reflexivity | exact bottom_is_flat ].
Qed.

Theorem create_is_plain : plain_env Typing_env.create = true.
Proof. reflexivity. Qed.

Theorem add_variable_definition_keeps_plain (tenv : Typing_env.t)
    (x : variable) (k : flambda_kind) (mode : Name_mode.t) :
  plain_env tenv = true ->
  plain_env (Typing_env.add_variable_definition tenv x k mode) = true.
Proof. apply plain_add_variable_definition. Qed.

Theorem add_symbol_definition_keeps_plain (tenv : Typing_env.t)
    (sym : symbol) :
  plain_env (Typing_env.add_symbol_definition tenv sym) = plain_env tenv.
Proof. reflexivity. Qed.
