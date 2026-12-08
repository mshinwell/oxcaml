(******************************************************************************
 *                                  OxCaml                                    *
 * -------------------------------------------------------------------------- *
 *                               MIT License                                  *
 *                                                                            *
 * Copyright (c) 2026 Jane Street Group LLC                                   *
 * opensource-contacts@janestreet.com                                         *
 *                                                                            *
 * Permission is hereby granted, free of charge, to any person obtaining a    *
 * copy of this software and associated documentation files (the "Software"), *
 * to deal in the Software without restriction, including without limitation  *
 * the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
 * and/or sell copies of the Software, and to permit persons to whom the      *
 * Software is furnished to do so, subject to the following conditions:       *
 *                                                                            *
 * The above copyright notice and this permission notice shall be included    *
 * in all copies or substantial portions of the Software.                     *
 *                                                                            *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
 * THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
 * FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
 * DEALINGS IN THE SOFTWARE.                                                  *
 ******************************************************************************)



(* Proofs of the statements of FlambdaMeetAliasUnknownSpec.v. Nothing
   here needs review.

   The meet of an alias with [unknown_with_subkind k] answers only
   where the two kinds are the same, so the alias has the kind [k];
   and since the first type is an alias, the type that it answers is
   the alias. The meet then computes the canonical element of the
   alias and meets the type of that element with the expansion of
   [unknown_with_subkind k]. At the kind [Value] that meet of heads is
   a disjunction whose two alternatives add nothing, so a join that
   has [join_of_nothing] keeps the typing environment; at the other
   kinds the meet adds nothing either. So the environment answered is
   the one given, or the canonical name, whose type expands to the
   unknown type, gets the type [unknown_with_subkind k] if it is its own
   canonical element, which it is where the aliases are consistent.
   [expand_head] reads the type of the same name at the kind of the
   alias, so in the second case the head of the alias is unknown. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaEnvAliasesProofs FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetEnvProofs
  FlambdaMeetDepthSpec FlambdaMeetDepthProofs FlambdaJoinEnv FlambdaJoinMeet
  FlambdaMeetAliasUnknownSpec.
Import ListNotations.

(* ======================================================================== *)
(* Kinds                                                                    *)
(* ======================================================================== *)

Lemma kind_eqb_true (k k' : flambda_kind) : kind_eqb k k' = true -> k = k'.
Proof.
  unfold kind_eqb. destruct (kind_eq_dec k k'); [ auto | discriminate ].
Qed.

(* The kind of [unknown_with_subkind k] is [k]. *)
Lemma kind_unknown_with_subkind (k : flambda_kind) :
  kind (unknown_with_subkind k) = k.
Proof. destruct k as [ | [] | | ]; reflexivity. Qed.

(* ======================================================================== *)
(* The meet of an alias answers the alias                                   *)
(* ======================================================================== *)

(* Where the first type is an alias, [Meet_env.meet] answers its left
   input or both inputs. *)
Lemma meet_env_alias_left_return (menv menv' : Meet_env.t)
    (t1 t2 : flambda_type) (mh : meet_expanded_head)
    (r : meet_return_value Expanded_type.t) (s : simple) :
  get_alias_opt t1 = Some s ->
  Meet_env.meet menv t1 t2 mh = Some (Meet_result.Ok r menv') ->
  r = Left_input ∨ r = Both_inputs.
Proof.
  intros Halias Hmeet.
  unfold Meet_env.meet in Hmeet. cbv zeta in Hmeet.
  destruct (Typing_env.get_alias_then_canonical_simple_exn
              (Meet_env.typing_env menv) (Some Name_mode.in_types) None t1)
    as [ simple1 | ] eqn:Hcanonical_of_t1.
  - (* The first type is an alias, so it has a canonical element. *)
    destruct (alias_then_canonical_cases _ _ _ Hcanonical_of_t1)
      as [ [Hnone _] | (alias & _ & ->) ]; [ congruence | ].
    repeat (match type of Hmeet with
            | context [ match ?x with _ => _ end ] =>
              destruct x; cbv beta iota in Hmeet; try discriminate Hmeet
            end).
    all: injection Hmeet as Hr _; rewrite <- Hr; auto.
  - destruct (negb (kind_eqb (kind t1) (kind t2))); discriminate Hmeet.
Qed.

(* Where the first type is an alias, the type that [Meet_env.meet_type]
   answers is the first type. *)
Lemma meet_type_alias_left (menv menv' : Meet_env.t) (t1 t2 : flambda_type)
    (mh : meet_expanded_head) (r : meet_return_value flambda_type)
    (s : simple) :
  get_alias_opt t1 = Some s ->
  Meet_env.meet_type menv t1 t2 mh = Some (Meet_result.Ok r menv') ->
  extract_value r t1 t2 = t1.
Proof.
  intros Halias Hmeet. unfold Meet_env.meet_type in Hmeet.
  destruct (Meet_env.meet menv t1 t2 mh) as [ [ r_bottom | r0 menv0 ] | ]
    eqn:Hmeet_env; [ discriminate Hmeet | | discriminate Hmeet ].
  destruct (meet_env_alias_left_return menv menv0 t1 t2 mh r0 s Halias
              Hmeet_env) as [ -> | -> ];
    cbn in Hmeet; injection Hmeet as <- _; reflexivity.
Qed.

(* ======================================================================== *)
(* The meet of the unknown head of values                                   *)
(* ======================================================================== *)

(* The cut of an environment entered with nothing added, in an answer:
   it is the empty level. *)
Ltac cut_entered_in H :=
  repeat
    match type of H with
    | context [Typing_env.cut (Typing_env.increment_scope ?t) ?s] =>
      replace (Typing_env.cut (Typing_env.increment_scope t) s)
        with (Some Typing_env_level.empty) in H
        by (symmetry; apply cut_entered)
    end.

(* The meet of the head of values whose parts are unknown, on the left,
   with any head of values. Neither alternative of the disjunction adds
   anything, so the join, where it is called, is given what
   [join_of_nothing] speaks of. The typing environment is kept and the
   answer is the right input or both inputs. *)
Lemma meet_unknown_value_head (join : join_scoped_envs)
    (choices : meet_choices) (mh : meet_expanded_head) (env env' : Meet_env.t)
    (head2 : head_of_kind_value) (r : meet_return_value head_of_kind_value) :
  join_of_nothing join ->
  meet_head_of_kind_value join choices mh env
    (Head_of_kind_value Unknown (Maybe_null None)) head2
  = Some (Meet_result.Ok r env') ->
  Meet_env.typing_env env' = Meet_env.typing_env env
  ∧ (r = Right_input ∨ r = Both_inputs).
Proof.
  intros Hjoin Hmeet. destruct head2 as [non_null2 is_null2].
  unfold meet_head_of_kind_value, meet_disjunction, Meet_env.enter_scope,
    Meet_env.final_typing_env_strict, Meet_env.final_typing_env in Hmeet.
  cbv zeta in Hmeet.
  destruct non_null2 as [ | head | ], is_null2 as [ | [var | ] ];
    cbn [meet_or_unknown_or_bottom meet_relation option_map map_result
         Meet_env.typing_env Meet_env.with_names_to_avoid
         Meet_env.names_to_avoid] in Hmeet;
    cut_entered_in Hmeet.
  (* Where both alternatives answer, the join is given the environment
     entered twice, with nothing added. *)
  all:
    try
      match type of Hjoin with
      | join_of_nothing ?j =>
        match type of Hmeet with
        | context [j ?mh0 ?scope ?env0 ?tenv0 ?envs] =>
          destruct (Hjoin env0 envs) as (result & Hresult & Hjoined);
          [ discriminate
          | intros scoped Hin; destruct Hin as [<- | [<- | []]];
            reflexivity
          | replace (j mh0 scope env0 tenv0 envs) with (Some result)
              in Hmeet by (symmetry; exact (Hjoined mh0)) ]
        end
      end.
  all:
    cbn [Meet_env.typing_env Meet_env.with_names_to_avoid
         Meet_env.names_to_avoid] in Hmeet;
    cut_entered_in Hmeet;
    rewrite ?add_defined_vars_empty, ?extension_of_empty_level,
      ?add_empty_extension_strict in Hmeet.
  all:
    repeat
      match type of Hmeet with
      | context [Typing_env.is_bottom ?t] => destruct (Typing_env.is_bottom t)
      end.
  all: cbn in Hmeet; try discriminate Hmeet.
  all: injection Hmeet as Hr Henv; subst r env'.
  all: split; [ cbn; try reflexivity; cbn in Hresult; exact Hresult | auto ].
Qed.

(* The step of the meet on the expansion of [unknown_with_subkind k],
   on the left, and any expanded type: it keeps the typing environment,
   and answers the right input, both inputs, or the left input where
   the other type is unknown, with the environment given. *)
Lemma step_unknown_with_subkind (join : join_scoped_envs)
    (choices : meet_choices) (mh : meet_expanded_head) (k : flambda_kind)
    (eu e2 : Expanded_type.t) (env env' : Meet_env.t)
    (r : meet_return_value Expanded_type.t) :
  join_of_nothing join ->
  Expanded_type.of_non_alias_type (unknown_with_subkind k) = Some eu ->
  meet_expanded_head_step join choices mh env eu e2
  = Some (Meet_result.Ok r env') ->
  Meet_env.typing_env env' = Meet_env.typing_env env
  ∧ (r = Right_input ∨ r = Both_inputs
     ∨ (r = Left_input ∧ env' = env ∧ Expanded_type.descr e2 = Unknown)).
Proof.
  intros Hjoin Heu Hstep.
  destruct k as [ | [] | | ]; cbn in Heu; injection Heu as <-.
  1: {
    unfold meet_expanded_head_step in Hstep.
    cbn [Expanded_type.descr] in Hstep.
    destruct (Expanded_type.descr e2) as [ | h2 | ] eqn:Hdescr;
      cbn [meet_or_unknown_or_bottom] in Hstep; try discriminate Hstep.
    - injection Hstep as <- <-. split; [ reflexivity | auto ].
    - destruct h2 as [ v2 | i2 | k2 n2 | ri | rg ];
        cbn [meet_expanded_head0] in Hstep; try discriminate Hstep.
      destruct (meet_head_of_kind_value join choices mh env _ v2)
        as [ [ rb | r0 env0 ] | ] eqn:Hvalue;
        cbn in Hstep; try discriminate Hstep.
      destruct (meet_unknown_value_head _ _ _ _ _ _ _ Hjoin Hvalue)
        as [ Henv [ -> | -> ] ];
        cbn in Hstep; injection Hstep as <- <-; split; auto. }
  all:
    match type of Hstep with
    | meet_expanded_head_step _ _ _ _ ?e1 _ = _ =>
      destruct (step_of_nothing_left join choices mh mh env e1 e2
                  (or_introl eq_refl))
        as [ _ [ Hanswer | [ Hanswer | [ rb Hanswer ] ] ] ]
    end;
    rewrite Hanswer in Hstep; try discriminate Hstep;
    injection Hstep as <- <-; split; auto.
Qed.

(* The same of the meet of expanded types of any fuel. *)
Lemma meet_head_unknown_with_subkind (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (k : flambda_kind)
    (eu e2 : Expanded_type.t) (env env' : Meet_env.t)
    (r : meet_return_value Expanded_type.t) :
  join_of_nothing join ->
  Expanded_type.of_non_alias_type (unknown_with_subkind k) = Some eu ->
  Meet.meet_expanded_head join choices fuel env eu e2
  = Some (Meet_result.Ok r env') ->
  Meet_env.typing_env env' = Meet_env.typing_env env
  ∧ (r = Right_input ∨ r = Both_inputs
     ∨ (r = Left_input ∧ env' = env ∧ Expanded_type.descr e2 = Unknown)).
Proof.
  intros Hjoin Heu Hmeet. destruct fuel as [ | fuel ];
    [ discriminate Hmeet | ].
  exact (step_unknown_with_subkind _ _ _ _ _ _ _ _ _ Hjoin Heu Hmeet).
Qed.

(* ======================================================================== *)
(* The meet of an alias with the unknown type of a kind                     *)
(* ======================================================================== *)

(* The equation of the expansion of [unknown_with_subkind k] on a
   name: it keeps the typing environment, or the type of the name
   expands to the unknown type and the name, if it is its own canonical
   element, gets the type [unknown_with_subkind k]. *)
Lemma equation_unknown_with_subkind (join : join_scoped_envs) (fuel : nat)
    (k : flambda_kind) (eu : Expanded_type.t) (tenv : Typing_env.t)
    (n : name) (menv : Meet_env.t) :
  join_of_nothing join ->
  Expanded_type.of_non_alias_type (unknown_with_subkind k) = Some eu ->
  Meet_env.add_or_delay_concrete_equation_on_canonical_name true
    (Meet_env.create tenv) n eu
    (Meet.meet_expanded_head join compiler_choices fuel)
  = Some (Or_bottom.Ok menv) ->
  Meet_env.typing_env menv = tenv
  ∨ ∃ (existing : flambda_type) (e2 : Expanded_type.t),
      Typing_env.find tenv n (Some k) = Some existing
      ∧ Expanded_type.of_non_alias_type existing = Some e2
      ∧ Expanded_type.descr e2 = Unknown
      ∧ (Typing_env.get_canonical_simple_ignoring_name_mode tenv
           (simple_of_name n)
         = simple_of_name n ->
         Meet_env.typing_env menv
         = Typing_env.replace_equation tenv n (unknown_with_subkind k)).
Proof.
  intros Hjoin Heu Hadd.
  assert (Hkind : Expanded_type.kind eu = k)
    by (destruct k as [ | [] | | ]; cbn in Heu; injection Heu as <-;
        reflexivity).
  assert (Hreplace :
    Meet_env.replace_concrete_equation tenv n (Expanded_type.to_type eu)
    = Some (Typing_env.replace_equation tenv n (unknown_with_subkind k)))
    by (destruct k as [ | [] | | ]; cbn in Heu; injection Heu as <-;
        reflexivity).
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name,
    Meet_env.add_or_delay_concrete_equation_on_canonical_name_with in Hadd.
  change (Keyed.among name_eqb n
            (Meet_env.adding_equations_for_names (Meet_env.create tenv)))
    with false in Hadd.
  unfold Meet_env.adding_equation_for_name,
    Meet_env.add_concrete_equation_on_canonical_name_with in Hadd.
  cbv zeta in Hadd. cbn [Meet_env.typing_env Meet_env.create] in Hadd.
  rewrite Hkind in Hadd.
  destruct (Typing_env.find tenv n (Some k)) as [ existing | ] eqn:Hfind;
    cbv beta iota in Hadd; [ | discriminate Hadd ].
  destruct (Expanded_type.of_non_alias_type existing)
    as [ e2 | ] eqn:Hexisting_expands;
    cbv beta iota in Hadd; [ | discriminate Hadd ].
  match type of Hadd with
  | context [Meet.meet_expanded_head ?j ?ch ?f ?env0 eu e2] =>
    destruct (Meet.meet_expanded_head j ch f env0 eu e2)
      as [ [ rb | r1 env1 ] | ] eqn:Hmeet;
      cbv beta iota in Hadd; try discriminate Hadd;
    destruct (meet_head_unknown_with_subkind _ _ _ _ _ _ _ _ _ Hjoin Heu
                Hmeet)
      as [ Henv1 [ -> | [ -> | (-> & -> & Hdescr) ] ] ]
  end.
  - cbv beta iota in Hadd. injection Hadd as <-. left. exact Henv1.
  - cbv beta iota in Hadd. injection Hadd as <-. left. exact Henv1.
  - right. exists existing, e2. repeat split; try assumption.
    intros Hcanonical.
    assert (Hequal : simple_equal (simple_of_name n) (simple_of_name n) = true)
      by (destruct n; apply Pos.eqb_refl).
    unfold Meet_env.record_result in Hadd. cbv zeta in Hadd.
    cbn [Meet_env.typing_env] in Hadd.
    rewrite Hcanonical, Hequal, Hreplace in Hadd.
    cbv beta iota in Hadd. injection Hadd as <-. reflexivity.
Qed.

(* The meet of an alias with [unknown_with_subkind k], at a join that
   has [join_of_nothing]: the alias is of the kind [k]; the meet
   answers the alias, in an environment that is not bottom, and the
   environment given, or, the canonical element of the alias being a
   name whose type expands to the unknown type and that is its own
   canonical element, the one in which that name has the type
   [unknown_with_subkind k]. *)
Lemma alias_unknown_with_subkind_canonical (join : join_scoped_envs)
    (fuel : nat) (k : flambda_kind) (tenv : Typing_env.t)
    (t1 : flambda_type) (c : simple) (ty : flambda_type)
    (tenv' : Typing_env.t) :
  join_of_nothing join ->
  get_alias_opt t1 = Some c ->
  compiler_meet join fuel tenv t1 (unknown_with_subkind k)
  = Some (Or_bottom.Ok (ty, tenv')) ->
  kind t1 = k
  ∧ ty = t1
  ∧ Typing_env.is_bottom tenv = false
  ∧ (tenv' = tenv
     ∨ ∃ (n : name) (existing : flambda_type) (e : Expanded_type.t),
         Typing_env.get_alias_then_canonical_simple_exn tenv
           (Some Name_mode.in_types) None t1
         = Some (Some (simple_of_name n))
         ∧ Typing_env.find tenv n (Some k) = Some existing
         ∧ Expanded_type.of_non_alias_type existing = Some e
         ∧ Expanded_type.descr e = Unknown
         ∧ (Typing_env.get_canonical_simple_ignoring_name_mode tenv
              (simple_of_name n)
            = simple_of_name n ->
            tenv'
            = Typing_env.replace_equation tenv n (unknown_with_subkind k))).
Proof.
  intros Hjoin Halias Hmeet.
  unfold compiler_meet, Meet.meet in Hmeet.
  destruct (Typing_env.is_bottom tenv) eqn:Hbottom; [ discriminate Hmeet | ].
  match type of Hmeet with
  | context [ Meet_env.meet_type ?menv0 ?a ?b ?mh ] =>
    destruct (Meet_env.meet_type menv0 a b mh) as [ [ rb | r menv ] | ]
      eqn:Htype; try discriminate Hmeet
  end.
  (* The meet answers only where the two kinds are the same. *)
  assert (Hkind : kind t1 = k).
  { unfold Meet_env.meet_type, Meet_env.meet in Htype.
    destruct (negb (kind_eqb (kind t1) (kind (unknown_with_subkind k))))
      eqn:Hsame_kind; [ discriminate Htype | ].
    apply negb_false_iff, kind_eqb_true in Hsame_kind.
    rewrite Hsame_kind. apply kind_unknown_with_subkind. }
  split; [ exact Hkind | ].
  cbv zeta in Hmeet.
  destruct (is_obviously_bottom (extract_value r t1 _));
    [ discriminate Hmeet | ].
  unfold Meet_env.final_typing_env_strict in Hmeet.
  injection Hmeet as Hty Htenv'.
  split; [ rewrite <- Hty; exact (meet_type_alias_left _ _ _ _ _ _ _ Halias
                                    Htype) | ].
  split; [ reflexivity | ].
  subst tenv'.
  unfold Meet_env.meet_type in Htype.
  match type of Htype with
  | context [ Meet_env.meet ?menv1 ?a ?b ?mh ] =>
    destruct (Meet_env.meet menv1 a b mh) as [ [ rb | r0 menv0 ] | ]
      eqn:Hmeet_env; try discriminate Htype
  end.
  destruct r0; injection Htype as _ <-.
  all: unfold Meet_env.meet in Hmeet_env.
  all: destruct (negb (kind_eqb (kind t1) (kind (unknown_with_subkind k))));
    [ discriminate Hmeet_env | ].
  all: cbv zeta in Hmeet_env;
    cbn [Meet_env.typing_env Meet_env.create] in Hmeet_env.
  all: destruct (Typing_env.get_alias_then_canonical_simple_exn tenv
                   (Some Name_mode.in_types) None t1)
    as [ simple1 | ] eqn:Hcanonical_of_t1; [ | discriminate Hmeet_env ].
  all: destruct (alias_then_canonical_cases _ _ _ Hcanonical_of_t1)
    as [ [ Hnone _ ] | (alias & _ & ->) ]; [ congruence | ].
  all: replace (Typing_env.get_alias_then_canonical_simple_exn tenv
                  (Some Name_mode.in_types) None (unknown_with_subkind k))
    with (Some (@None simple)) in Hmeet_env
    by (destruct k as [ | [] | | ]; reflexivity).
  all: replace (expand_head0 tenv (unknown_with_subkind k) None)
    with (Expanded_type.of_non_alias_type (unknown_with_subkind k))
    in Hmeet_env by (destruct k as [ | [] | | ]; reflexivity).
  all: cbv beta iota in Hmeet_env.
  all: destruct (Expanded_type.of_non_alias_type (unknown_with_subkind k))
    as [ eu | ] eqn:Heu; cbv beta iota in Hmeet_env;
    [ | discriminate Hmeet_env ].
  all:
    match type of Hmeet_env with
    | context [ Meet_env.add_or_delay_concrete_equation_on_canonical true
                  ?menv1 ?s1 ?e ?mh ] =>
      destruct (Meet_env.add_or_delay_concrete_equation_on_canonical true
                  menv1 s1 e mh) as [ [ menv1' | ] | ] eqn:Hadd;
        cbv beta iota in Hmeet_env; try discriminate Hmeet_env
    end.
  all: injection Hmeet_env as Hmenv; subst menv0.
  all: destruct (Typing_env.get_canonical_simple_ignoring_name_mode tenv
                   alias) as [ x | sym | const ] eqn:Hcanonical;
    unfold Meet_env.add_or_delay_concrete_equation_on_canonical in Hadd;
    cbn [Meet_env.add_or_delay_concrete_equation_on_canonical_fuel] in Hadd.
  (* The equation is on the canonical name that [Hcanonical_of_t1]
     computes; the destructions above put that name in the goal too. *)
  1-2:
    destruct (equation_unknown_with_subkind _ _ _ _ _ _ _ Hjoin Heu Hadd)
      as [ Henv | (existing & e2 & Hfind & He2 & Hdescr & Henv) ];
    [ left; exact Henv
    | right;
      match type of Hfind with
      | Typing_env.find _ ?n _ = _ => exists n, existing, e2
      end;
      split; [ reflexivity | repeat split; assumption ] ].
  unfold Meet_env.add_concrete_equation_on_const in Hadd.
  all:
    match type of Hadd with
    | context [ Meet.meet_expanded_head ?j ?ch ?f ?menv1 ?e ?e2 ] =>
      destruct (Meet.meet_expanded_head j ch f menv1 e e2)
        as [ [ rb | r1 env1 ] | ] eqn:Hmeet;
        cbv beta iota in Hadd; try discriminate Hadd;
      destruct (meet_head_unknown_with_subkind _ _ _ _ _ _ _ _ _ Hjoin Heu
                  Hmeet) as [ Henv1 _ ]
    end.
  all: injection Hadd as <-. all: left. all: exact Henv1.
Qed.

Theorem subkind_meet_of_alias_answer
  : subkind_meet_of_alias_answer_statement.
Proof.
  intros join fuel k tenv t1 c ty tenv' Hjoin Hconsistent Halias Hmeet.
  destruct (alias_unknown_with_subkind_canonical join fuel k tenv t1 c ty
              tenv' Hjoin Halias Hmeet)
    as (_ & Hty & Hbottom & Henv).
  split; [ exact Hty | ]. split; [ exact Hbottom | ].
  destruct Henv
    as [ Henv | (n & existing & e & Hcanonical & Hfind & He & Hdescr & Henv) ];
    [ left; exact Henv | right ].
  exists n, existing, e. repeat split; try assumption.
  apply Henv.
  destruct (alias_then_canonical_cases _ _ _ Hcanonical)
    as [ [ _ Hnone ] | (alias & _ & Hsome) ]; [ discriminate Hnone | ].
  injection Hsome as Hsome. rewrite Hsome.
  rewrite !get_canonical_simple_ignoring_name_mode_eq.
  apply canonical_element_of_canonical.
  exact (canonical_element_canonical _ alias Hconsistent).
Qed.

(* ======================================================================== *)
(* Where the head of the alias is not unknown                               *)
(* ======================================================================== *)

(* The head of an alias whose canonical element at the name mode
   [In_types] is the name [n]: it is the expansion of the type that the
   environment has for [n] at the kind of the alias. *)
Lemma expand_head_of_canonical_name (tenv : Typing_env.t)
    (t1 : flambda_type) (c : simple) (n : name) (existing : flambda_type)
    (e : Expanded_type.t) :
  get_alias_opt t1 = Some c ->
  Typing_env.get_alias_then_canonical_simple_exn tenv
    (Some Name_mode.in_types) None t1
  = Some (Some (simple_of_name n)) ->
  Typing_env.find tenv n (Some (kind t1)) = Some existing ->
  Expanded_type.of_non_alias_type existing = Some e ->
  expand_head tenv t1 = Some e.
Proof.
  intros Halias Hcanonical Hfind He.
  unfold Typing_env.get_alias_then_canonical_simple_exn in Hcanonical.
  rewrite Halias in Hcanonical.
  unfold expand_head. rewrite Halias, Hcanonical.
  destruct n as [ x | sym ];
    cbv beta zeta iota delta [simple_of_name expand_head_of_alias_type];
    rewrite Hfind; exact He.
Qed.

Theorem subkind_meet_gives_back : subkind_meet_gives_back_statement.
Proof.
  intros join fuel k tenv t1 c ty tenv' Hjoin Halias Hhead Hmeet.
  destruct (alias_unknown_with_subkind_canonical join fuel k tenv t1 c ty
              tenv' Hjoin Halias Hmeet)
    as (Hkind & Hty & _ & [ Henv
      | (n & existing & e & Hcanonical & Hfind & He & Hdescr & _) ]).
  - exact (conj Hty Henv).
  - exfalso. apply (Hhead e); [ | exact Hdescr ].
    rewrite <- Hkind in Hfind.
    exact (expand_head_of_canonical_name tenv t1 c n existing e Halias
             Hcanonical Hfind He).
Qed.

Theorem subkind_meet_gives_back_at_the_model_join
  : subkind_meet_gives_back_at_the_model_join_statement.
Proof.
  intros join_depth join_fuel fuel k tenv t1 c ty tenv' Hfuel.
  exact
    (subkind_meet_gives_back _ fuel k tenv t1 c ty tenv'
       (model_join_of_nothing Join_env.compiler_choices join_depth join_fuel
          Hfuel)).
Qed.
