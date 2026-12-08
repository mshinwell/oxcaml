(* The n-way join of two environments that have added nothing.

   Where the meet of a value that may be null with another has both
   alternatives left, and neither has added an equation, it joins two
   copies of its environment one scope further. The n-way join then
   answers the environment of the meet with other names to avoid: its
   typing environment and the names that an equation is being added to
   are those given ([nway_join_of_two_scoped]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinMeet
  FlambdaMeetEnvAliasOfBlockProofs.
Import ListNotations.

(* An environment that is bottom is the one that [make_bottom] makes
   of it. *)
Lemma make_bottom_of_bottom (tenv : Typing_env.t) :
  Typing_env.is_bottom tenv = true -> Typing_env.make_bottom tenv = tenv.
Proof.
  intros H. destruct tenv. cbn in H. subst. reflexivity.
Qed.

(* The join of two copies of the environment of the meet, one scope
   further, cut after its scope. *)
Lemma nway_join_of_two_scoped (p : Join_env.parameters) (fuel : nat)
    (choices : Join_env.choices) (join_type : Join_env.n_way_join_type)
    (mh : meet_expanded_head) (menv result : Meet_env.t) :
  Join_env.cut_and_n_way_join meet_env_functions p fuel choices join_type mh
    (Typing_env.current_scope (Meet_env.typing_env menv)) menv
    (Meet_env.typing_env menv)
    [Typing_env.increment_scope (Meet_env.typing_env menv);
     Typing_env.increment_scope (Meet_env.typing_env menv)]
  = Some result ->
  Meet_env.typing_env result = Meet_env.typing_env menv
  /\ Meet_env.adding_equations_for_names result
     = Meet_env.adding_equations_for_names menv.
Proof.
  unfold Join_env.cut_and_n_way_join. intros H.
  cbn [Index.number length seq combine Join_env.cut_for_joins] in H.
  rewrite cut_increment_scope in H.
  change (Typing_env.is_bottom
            (Typing_env.increment_scope (Meet_env.typing_env menv)))
    with (Typing_env.is_bottom (Meet_env.typing_env menv)) in H.
  destruct (Typing_env.is_bottom (Meet_env.typing_env menv)) eqn:Hbottom.
  - cbn in H. injection H as <-. cbn.
    split; [ exact (make_bottom_of_bottom _ Hbottom) | reflexivity ].
  - cbn [Typing_env_level.equations Typing_env_level.empty] in H.
    unfold Join_env.cut_and_n_way_join0 in H.
    cbn [Keyed.is_empty] in H. cbv zeta in H.
    destruct fuel as [ | fuel]; [ cbn in H; discriminate H | ].
    destruct (Join_env.join_depth p) as [ | depth] eqn:Hdepth;
      cbn in H; rewrite ?Hdepth in H; cbn in H;
      injection H as <-; split; reflexivity.
Qed.
