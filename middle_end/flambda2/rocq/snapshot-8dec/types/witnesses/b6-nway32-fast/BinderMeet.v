(* The meet with the type of a binder that states nothing.

   This file is in scratch, on the model with the strict Get_tag
   (b2/strict-trial/tree) and the files of the domain of the meet
   (b2/domain, seal 16). It is not in the tree. It follows no file of
   the compiler.

   The type of a binder that states nothing is, in the model,
   [unknown_with_subkind k]: at the kind of values a head whose part
   that is not null is unknown, and that may be null with no variable
   for [Is_null]; at every other kind the unknown type. Such a type is
   called weak here.

   WHAT IS PROVED. For every join inside the meet that answers the
   environment of the meet where it joins two copies of it one scope
   further ([join_keeps_two_scoped], which the n-way join has), every
   choice of the meet, every fuel, EVERY typing environment and EVERY
   other type: where the meet of a weak type and the other type, in
   either order, answers, the meet with the join that forgets answers
   the same ([meet_with_weak_agrees], and for the model's meet
   [model_meet_with_weak_agrees]).

   WHY. The meet of expanded types with a weak type on one side calls
   no meet of less fuel. At the kind of values it is a disjunction
   (not null, or null) in which each alternative answers at once:
   bottom, or the environment that it was given. Where both are left
   the join is given two copies of the environment one scope further.
   The answer is one of the inputs, never a new type. The functions of
   the environment of the meet then run the same on both sides. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetExamplesSpec FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinMeet
  FlambdaMeetEnvAliasOfBlockProofs.
From OxCamlFlambda2Types Require Import
  Domain DomainSim DomainWalk DomainDisjunction
  DomainTheorem.
Import ListNotations.

(* ======================================================================== *)
(* A disjunction whose alternatives answer at once                          *)
(* ======================================================================== *)

(* What the meet of one alternative says, whatever its environment:
   bottom, or the environment that it was given. *)
Inductive verdict (A : Type) : Type :=
  | Says_bottom (r : meet_return_value unit)
  | Says_ok (r : meet_return_value A).

Arguments Says_bottom {A} r.
Arguments Says_ok {A} r.

Definition verdict_answer {A : Type} (v : verdict A) (env : Meet_env.t)
    : Meet_result.t A :=
  match v with
  | Says_bottom r => Meet_result.Bottom r
  | Says_ok r => Meet_result.Ok r env
  end.

(* The meet of an alternative answers at once, with a verdict. *)
Definition inert {A : Type}
    (meet : Meet_env.t -> A -> A -> option (Meet_result.t A)) (x1 x2 : A)
    (v : verdict A) : Prop :=
  forall env : Meet_env.t, meet env x1 x2 = Some (verdict_answer v env).

(* What the disjunction answers with, where it answers an
   environment. *)
Definition both_verdicts {A B : Type} (bottom_a : unit -> A)
    (bottom_b : unit -> B) (a1 a2 : A) (b1 b2 : B) (va : verdict A)
    (vb : verdict B)
    : option (meet_return_value (A * B * variant_extensions)) :=
  match va, vb with
  | Says_bottom _, Says_bottom _ => None
  | Says_ok ra, Says_bottom rb =>
    Some
      (combine_meet_return_values ra rb
         (fun _ => (extract_value ra a1 a2, bottom_b tt, No_extensions)))
  | Says_bottom ra, Says_ok rb =>
    Some
      (combine_meet_return_values ra rb
         (fun _ => (bottom_a tt, extract_value rb b1 b2, No_extensions)))
  | Says_ok ra, Says_ok rb =>
    Some
      (combine_meet_return_values
         (combine_meet_return_values ra rb (fun _ => tt))
         (Both_inputs : meet_return_value unit)
         (fun _ =>
            (extract_value ra a1 a2, extract_value rb b1 b2, No_extensions)))
  end.

(* An empty level adds nothing. *)
Lemma add_nothing (mh : meet_expanded_head) (env : Meet_env.t) :
  Meet_env.add_env_extension_strict env
    (extension_of_level Typing_env_level.empty) mh
  = Some
      (if Typing_env.is_bottom (Meet_env.typing_env env)
       then Or_bottom.Bottom
       else Or_bottom.Ok env).
Proof.
  unfold Meet_env.add_env_extension_strict.
  destruct (Typing_env.is_bottom (Meet_env.typing_env env)); reflexivity.
Qed.

Lemma typing_env_with_names (env : Meet_env.t) (names : list variable) :
  Meet_env.typing_env (Meet_env.with_names_to_avoid env names)
  = Meet_env.typing_env env.
Proof. reflexivity. Qed.

(* The typing environments of the environments of the two meets are
   written alike. *)
Ltac tidy H :=
  rewrite ?typing_env_with_names in H;
  rewrite ?typing_env_with_names, ?typing_env_erase;
  cbn [Meet_env.typing_env] in H |- *;
  rewrite ?typing_env_with_names in H;
  rewrite ?typing_env_with_names, ?typing_env_erase.

Lemma meet_disjunction_inert {A B : Type} (join : join_scoped_envs)
    (choices : meet_choices) (mh1 mh2 : meet_expanded_head)
    (meet_a1 meet_a2 : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (meet_b1 meet_b2 : Meet_env.t -> B -> B -> option (Meet_result.t B))
    (bottom_a : unit -> A) (bottom_b : unit -> B) (initial_env : Meet_env.t)
    (a1 a2 : A) (b1 b2 : B) (va : verdict A) (vb : verdict B)
    (result : Meet_result.t (A * B * variant_extensions)) :
  join_keeps_two_scoped join ->
  inert meet_a1 a1 a2 va -> inert meet_a2 a1 a2 va ->
  inert meet_b1 b1 b2 vb -> inert meet_b2 b1 b2 vb ->
  meet_disjunction join choices mh1 meet_a1 meet_b1 bottom_a bottom_b
    initial_env a1 b1 No_extensions a2 b2 No_extensions
  = Some result ->
  meet_disjunction forgetful_join choices mh2 meet_a2 meet_b2 bottom_a
    bottom_b (erase initial_env) a1 b1 No_extensions a2 b2 No_extensions
  = Some (erase_result result)
  /\ forall (r : meet_return_value (A * B * variant_extensions))
       (env' : Meet_env.t),
       result = Meet_result.Ok r env' ->
       both_verdicts bottom_a bottom_b a1 a2 b1 b2 va vb = Some r.
Proof.
  intros Hjoin Ha1 Ha2 Hb1 Hb2 H.
  unfold meet_disjunction in H |- *.
  cbv beta iota zeta
    delta [Meet_env.enter_scope Meet_env.final_typing_env_strict
             Meet_env.final_typing_env] in H |- *.
  rewrite Ha1 in H. rewrite Ha2.
  destruct va as [ra | ra]; cbn [verdict_answer] in H |- *;
    cbv beta iota in H |- *; rewrite Hb1 in H; rewrite Hb2;
    destruct vb as [rb | rb]; cbn [verdict_answer] in H |- *;
    cbv beta iota in H |- *.
  - injection H as <-. split; [ reflexivity | ].
    intros r env' Hr. discriminate Hr.
  - (* Only the second alternative is left. *)
    tidy H.
    rewrite cut_increment_scope in H |- *. cbv beta iota in H |- *.
    rewrite add_defined_vars_empty in H |- *. cbv beta iota in H |- *.
    rewrite add_nothing in H |- *.
    tidy H.
    destruct (Typing_env.is_bottom (Meet_env.typing_env initial_env));
      cbv beta iota in H |- *; injection H as <-;
      (split; [ reflexivity | ]); intros r env' Hr;
      [ discriminate Hr | injection Hr as <- _; reflexivity ].
  - (* Only the first alternative is left. *)
    tidy H.
    rewrite cut_increment_scope in H |- *. cbv beta iota in H |- *.
    rewrite add_defined_vars_empty in H |- *. cbv beta iota in H |- *.
    rewrite add_nothing in H |- *.
    tidy H.
    destruct (Typing_env.is_bottom (Meet_env.typing_env initial_env));
      cbv beta iota in H |- *; injection H as <-;
      (split; [ reflexivity | ]); intros r env' Hr;
      [ discriminate Hr | injection Hr as <- _; reflexivity ].
  - (* Both are left: the join of two copies of the environment. *)
    tidy H.
    destruct (join mh1 _ _ _ _) as [result_env | ] eqn:Hj in H;
      [ | discriminate H ].
    pose proof (Hjoin mh1
                  (Meet_env.with_names_to_avoid initial_env
                     (Meet_env.names_to_avoid initial_env))
                  result_env Hj) as Herase.
    rewrite cut_increment_scope in H |- *. cbv beta iota in H |- *.
    rewrite !add_defined_vars_empty in H. cbv beta iota in H.
    cbn [Typing_env_level.is_empty Typing_env_level.empty
           Typing_env_level.defined_vars Typing_env_level.binding_times
           Typing_env_level.equations Keyed.is_empty andb] in H.
    injection H as <-.
    unfold forgetful_join. cbv beta iota.
    rewrite !add_defined_vars_empty. cbv beta iota.
    cbn [Typing_env_level.is_empty Typing_env_level.empty
           Typing_env_level.defined_vars Typing_env_level.binding_times
           Typing_env_level.equations Keyed.is_empty andb erase_result].
    split.
    + rewrite Herase. reflexivity.
    + intros r env' Hr. injection Hr as <- _. reflexivity.
Qed.

(* ======================================================================== *)
(* A weak head of kind value, beside any other                              *)
(* ======================================================================== *)

(* The head of the type that a binder that states nothing gives a
   value: nothing is known of what is not null, and the value may be
   null. *)
Definition weak_head : head_of_kind_value :=
  Head_of_kind_value Unknown (Maybe_null None).

(* The verdicts of the two alternatives, with the weak head on the
   left: of what is not null, and of null. *)
Definition left_a (nn2 : or_unknown_or_bottom head_of_kind_value_non_null)
    : verdict (or_unknown_or_bottom head_of_kind_value_non_null) :=
  match nn2 with
  | Bottom => Says_bottom Right_input
  | Unknown => Says_ok Both_inputs
  | Ok _ => Says_ok Right_input
  end.

Definition left_b (in2 : is_null) : verdict is_null :=
  match in2 with
  | Not_null => Says_bottom Right_input
  | Maybe_null None => Says_ok Both_inputs
  | Maybe_null (Some _) => Says_ok Right_input
  end.

(* And with the weak head on the right. *)
Definition right_a (nn1 : or_unknown_or_bottom head_of_kind_value_non_null)
    : verdict (or_unknown_or_bottom head_of_kind_value_non_null) :=
  match nn1 with
  | Bottom => Says_bottom Left_input
  | Unknown => Says_ok Both_inputs
  | Ok _ => Says_ok Left_input
  end.

Definition right_b (in1 : is_null) : verdict is_null :=
  match in1 with
  | Not_null => Says_bottom Left_input
  | Maybe_null None => Says_ok Both_inputs
  | Maybe_null (Some _) => Says_ok Left_input
  end.

Section Heads.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variables mh1 mh2 : meet_expanded_head.
Hypothesis Hjoin : join_keeps_two_scoped join.

(* The weak head on the left: the two meets answer alike, and the
   answer is the right input, or both. *)
Lemma value_weak_left (env : Meet_env.t) (h2 : head_of_kind_value)
    (result : Meet_result.t head_of_kind_value) :
  meet_head_of_kind_value join choices mh1 env weak_head h2 = Some result ->
  meet_head_of_kind_value forgetful_join choices mh2 (erase env) weak_head h2
  = Some (erase_result result)
  /\ forall (r : meet_return_value head_of_kind_value) (env' : Meet_env.t),
       result = Meet_result.Ok r env' -> r = Right_input \/ r = Both_inputs.
Proof.
  destruct h2 as [nn2 in2]. intros H. unfold weak_head in H |- *.
  cbn [meet_head_of_kind_value] in H |- *. cbv zeta in H |- *.
  unfold option_map in H |- *.
  match type of H with
  | context [meet_disjunction _ _ _ ?ma ?mb ?ba ?bb _ _ _ _ _ _ _] =>
    match goal with
    | |- context [meet_disjunction _ _ _ ?ma' ?mb' _ _ _ _ _ _ _ _ _] =>
      assert (Ha : inert ma Unknown nn2 (left_a nn2))
        by (intros e; destruct nn2; reflexivity);
      assert (Ha' : inert ma' Unknown nn2 (left_a nn2))
        by (intros e; destruct nn2; reflexivity);
      assert (Hb : inert mb (Maybe_null None) in2 (left_b in2))
        by (intros e; destruct in2 as [ | [x | ]]; reflexivity);
      assert (Hb' : inert mb' (Maybe_null None) in2 (left_b in2))
        by (intros e; destruct in2 as [ | [x | ]]; reflexivity);
      destruct (meet_disjunction join choices mh1 ma mb ba bb env Unknown
                  (Maybe_null None) No_extensions nn2 in2 No_extensions)
        as [met | ] eqn:Hmeet; [ | discriminate H ];
      destruct (meet_disjunction_inert join choices mh1 mh2 ma ma' mb mb' ba
                  bb env Unknown nn2 (Maybe_null None) in2 (left_a nn2)
                  (left_b in2) met Hjoin Ha Ha' Hb Hb' Hmeet)
        as [Hmeet2 Hpost]
    end
  end.
  rewrite Hmeet2. injection H as <-.
  split; [ destruct met as [r0 | r0 env1]; destruct r0; reflexivity | ].
  intros r env' Hr.
  destruct met as [r0 | r0 env1]; [ destruct r0; discriminate Hr | ].
  pose proof (Hpost r0 env1 eq_refl) as Hr0.
  destruct nn2 as [ | hd2 | ], in2 as [ | [x | ]]; cbn in Hr0;
    try discriminate Hr0; injection Hr0 as <-; cbn [map_result] in Hr;
    injection Hr as <- _; first [ left; reflexivity | right; reflexivity ].
Qed.

(* The weak head on the right: the answer is the left input, or
   both. *)
Lemma value_weak_right (env : Meet_env.t) (h1 : head_of_kind_value)
    (result : Meet_result.t head_of_kind_value) :
  meet_head_of_kind_value join choices mh1 env h1 weak_head = Some result ->
  meet_head_of_kind_value forgetful_join choices mh2 (erase env) h1 weak_head
  = Some (erase_result result)
  /\ forall (r : meet_return_value head_of_kind_value) (env' : Meet_env.t),
       result = Meet_result.Ok r env' -> r = Left_input \/ r = Both_inputs.
Proof.
  destruct h1 as [nn1 in1]. intros H. unfold weak_head in H |- *.
  cbn [meet_head_of_kind_value] in H |- *. cbv zeta in H |- *.
  unfold option_map in H |- *.
  match type of H with
  | context [meet_disjunction _ _ _ ?ma ?mb ?ba ?bb _ _ _ _ _ _ _] =>
    match goal with
    | |- context [meet_disjunction _ _ _ ?ma' ?mb' _ _ _ _ _ _ _ _ _] =>
      assert (Ha : inert ma nn1 Unknown (right_a nn1))
        by (intros e; destruct nn1; reflexivity);
      assert (Ha' : inert ma' nn1 Unknown (right_a nn1))
        by (intros e; destruct nn1; reflexivity);
      assert (Hb : inert mb in1 (Maybe_null None) (right_b in1))
        by (intros e; destruct in1 as [ | [x | ]]; reflexivity);
      assert (Hb' : inert mb' in1 (Maybe_null None) (right_b in1))
        by (intros e; destruct in1 as [ | [x | ]]; reflexivity);
      destruct (meet_disjunction join choices mh1 ma mb ba bb env nn1 in1
                  No_extensions Unknown (Maybe_null None) No_extensions)
        as [met | ] eqn:Hmeet; [ | discriminate H ];
      destruct (meet_disjunction_inert join choices mh1 mh2 ma ma' mb mb' ba
                  bb env nn1 Unknown in1 (Maybe_null None) (right_a nn1)
                  (right_b in1) met Hjoin Ha Ha' Hb Hb' Hmeet)
        as [Hmeet2 Hpost]
    end
  end.
  rewrite Hmeet2. injection H as <-.
  split; [ destruct met as [r0 | r0 env1]; destruct r0; reflexivity | ].
  intros r env' Hr.
  destruct met as [r0 | r0 env1]; [ destruct r0; discriminate Hr | ].
  pose proof (Hpost r0 env1 eq_refl) as Hr0.
  destruct nn1 as [ | hd1 | ], in1 as [ | [x | ]]; cbn in Hr0;
    try discriminate Hr0; injection Hr0 as <-; cbn [map_result] in Hr;
    injection Hr as <- _; first [ left; reflexivity | right; reflexivity ].
Qed.

End Heads.

(* ======================================================================== *)
(* One step of the meet of expanded types, with a weak type on one side     *)
(* ======================================================================== *)

(* An expanded type is weak: it is unknown, or it has the weak head of
   kind value. *)
Definition weak (e : Expanded_type.t) : Prop :=
  Expanded_type.descr e = Unknown
  \/ Expanded_type.descr e = Ok (Expanded_type.Head_value weak_head).

(* The second meet answers as the first does where the type on the
   left is weak, and what is answered is no new type. *)
Definition weak_left_simulated (mh1 mh2 : meet_expanded_head) : Prop :=
  forall (env : Meet_env.t) (e1 e2 : Expanded_type.t)
    (result : Meet_result.t Expanded_type.t),
    weak e1 ->
    mh1 env e1 e2 = Some result ->
    mh2 (erase env) e1 e2 = Some (erase_result result)
    /\ forall (r : meet_return_value Expanded_type.t) (env' : Meet_env.t)
         (e : Expanded_type.t),
         result = Meet_result.Ok r env' -> r <> New_result e.

(* The same where the type on the right is weak. *)
Definition weak_right_simulated (mh1 mh2 : meet_expanded_head) : Prop :=
  forall (env : Meet_env.t) (e1 e2 : Expanded_type.t)
    (result : Meet_result.t Expanded_type.t),
    weak e2 ->
    mh1 env e1 e2 = Some result ->
    mh2 (erase env) e1 e2 = Some (erase_result result)
    /\ forall (r : meet_return_value Expanded_type.t) (env' : Meet_env.t)
         (e : Expanded_type.t),
         result = Meet_result.Ok r env' -> r <> New_result e.

(* An answer that is read off the two descriptions. *)
Ltac at_once H :=
  injection H as <-; (split; [ reflexivity | ]); intros r env' e Hr;
  first [ discriminate Hr | injection Hr as <- _; discriminate ].

Theorem step_weak_left (join : join_scoped_envs) (choices : meet_choices)
    (mh1 mh2 : meet_expanded_head) :
  join_keeps_two_scoped join ->
  weak_left_simulated (meet_expanded_head_step join choices mh1)
    (meet_expanded_head_step forgetful_join choices mh2).
Proof.
  intros Hjoin env e1 e2 result Hweak H.
  unfold meet_expanded_head_step, meet_or_unknown_or_bottom in H |- *.
  destruct Hweak as [Hd1 | Hd1]; rewrite Hd1 in H |- *.
  - destruct (Expanded_type.descr e2) as [ | head2 | ]; at_once H.
  - destruct (Expanded_type.descr e2) as [ | head2 | ];
      [ at_once H | | at_once H ].
    unfold meet_expanded_head0 in H |- *.
    destruct head2 as [h2 | h2 | k2 h2 | h2 | h2]; try discriminate H.
    unfold option_map in H |- *.
    destruct (meet_head_of_kind_value join choices mh1 env weak_head h2)
      as [met | ] eqn:Hmeet; [ | discriminate H ].
    destruct (value_weak_left join choices mh1 mh2 Hjoin env h2 met Hmeet)
      as [Hmeet2 Hpost].
    rewrite Hmeet2. injection H as <-.
    split; [ destruct met as [r0 | r0 env1]; destruct r0; reflexivity | ].
    intros r env' e Hr.
    destruct met as [r0 | r0 env1]; [ destruct r0; discriminate Hr | ].
    destruct (Hpost r0 env1 eq_refl) as [-> | ->]; cbn [map_result] in Hr;
      injection Hr as <- _; discriminate.
Qed.

Theorem step_weak_right (join : join_scoped_envs) (choices : meet_choices)
    (mh1 mh2 : meet_expanded_head) :
  join_keeps_two_scoped join ->
  weak_right_simulated (meet_expanded_head_step join choices mh1)
    (meet_expanded_head_step forgetful_join choices mh2).
Proof.
  intros Hjoin env e1 e2 result Hweak H.
  unfold meet_expanded_head_step, meet_or_unknown_or_bottom in H |- *.
  destruct Hweak as [Hd2 | Hd2]; rewrite Hd2 in H |- *.
  - destruct (Expanded_type.descr e1) as [ | head1 | ]; at_once H.
  - destruct (Expanded_type.descr e1) as [ | head1 | ];
      [ at_once H | | at_once H ].
    unfold meet_expanded_head0 in H |- *.
    destruct head1 as [h1 | h1 | k1 h1 | h1 | h1]; try discriminate H.
    unfold option_map in H |- *.
    destruct (meet_head_of_kind_value join choices mh1 env h1 weak_head)
      as [met | ] eqn:Hmeet; [ | discriminate H ].
    destruct (value_weak_right join choices mh1 mh2 Hjoin env h1 met Hmeet)
      as [Hmeet2 Hpost].
    rewrite Hmeet2. injection H as <-.
    split; [ destruct met as [r0 | r0 env1]; destruct r0; reflexivity | ].
    intros r env' e Hr.
    destruct met as [r0 | r0 env1]; [ destruct r0; discriminate Hr | ].
    destruct (Hpost r0 env1 eq_refl) as [-> | ->]; cbn [map_result] in Hr;
      injection Hr as <- _; discriminate.
Qed.

(* The meet of expanded types, at every fuel. *)
Theorem meet_expanded_head_weak_left (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) :
  join_keeps_two_scoped join ->
  weak_left_simulated (Meet.meet_expanded_head join choices fuel)
    (Meet.meet_expanded_head forgetful_join choices fuel).
Proof.
  intros Hjoin. destruct fuel as [ | fuel].
  - intros env e1 e2 result _ H. discriminate H.
  - exact (step_weak_left join choices _ _ Hjoin).
Qed.

Theorem meet_expanded_head_weak_right (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) :
  join_keeps_two_scoped join ->
  weak_right_simulated (Meet.meet_expanded_head join choices fuel)
    (Meet.meet_expanded_head forgetful_join choices fuel).
Proof.
  intros Hjoin. destruct fuel as [ | fuel].
  - intros env e1 e2 result _ H. discriminate H.
  - exact (step_weak_right join choices _ _ Hjoin).
Qed.

(* ======================================================================== *)
(* The functions of the environment of the meet, given a weak type          *)
(* ======================================================================== *)

Section Walk.

Variables mh1 mh2 : meet_expanded_head.
Hypothesis Hleft : weak_left_simulated mh1 mh2.

(* What is asked of the recursive call. *)
Definition again_weak (again1 again2 : Meet_env.add_to_canonical) : Prop :=
  forall (env : Meet_env.t) (s : simple) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t),
    weak ty ->
    again1 env s ty = Some result ->
    again2 (erase env) s ty = Some (erase_or_bottom result).

Lemma record_result_weak (again1 again2 : Meet_env.add_to_canonical)
    (env : Meet_env.t) (n : name) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t) :
  again_weak again1 again2 -> weak ty ->
  Meet_env.record_result again1 env n ty = Some result ->
  Meet_env.record_result again2 (erase env) n ty
  = Some (erase_or_bottom result).
Proof.
  unfold Meet_env.record_result. intros Hagain Hweak H. cbv zeta in *.
  rewrite typing_env_erase.
  destruct (simple_equal _ _).
  - destruct (Meet_env.replace_concrete_equation (Meet_env.typing_env env) n
                (Expanded_type.to_type ty)) as [tenv | ] eqn:Hreplace;
      [ | discriminate H ].
    injection H as <-. reflexivity.
  - exact (Hagain _ _ _ _ Hweak H).
Qed.

Lemma add_concrete_equation_on_canonical_name_with_weak
    (again1 again2 : Meet_env.add_to_canonical) (raise_on_bottom : bool)
    (env : Meet_env.t) (n : name) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t) :
  again_weak again1 again2 -> weak ty ->
  Meet_env.add_concrete_equation_on_canonical_name_with again1
    raise_on_bottom env n ty mh1
  = Some result ->
  Meet_env.add_concrete_equation_on_canonical_name_with again2
    raise_on_bottom (erase env) n ty mh2
  = Some (erase_or_bottom result).
Proof.
  unfold Meet_env.add_concrete_equation_on_canonical_name_with.
  intros Hagain Hweak H. cbv zeta in *.
  rewrite typing_env_erase.
  destruct (Typing_env.find (Meet_env.typing_env env) n
              (Some (Expanded_type.kind ty)))
    as [existing_ty_of_name | ] eqn:Hfind; [ | discriminate H ].
  destruct (Expanded_type.of_non_alias_type existing_ty_of_name)
    as [existing | ] eqn:Hexisting; [ | discriminate H ].
  destruct (mh1 env ty existing) as [met | ] eqn:Hmeet; [ | discriminate H ].
  destruct (Hleft env ty existing met Hweak Hmeet) as [Hmeet2 Hpost].
  rewrite Hmeet2.
  destruct met as [r | r env1]; cbn [erase_result].
  - destruct raise_on_bottom; injection H as <-; reflexivity.
  - destruct r as [ | | | ty'].
    + exact (record_result_weak _ _ _ _ _ _ Hagain Hweak H).
    + injection H as <-. reflexivity.
    + injection H as <-. reflexivity.
    + exfalso. exact (Hpost _ env1 ty' eq_refl eq_refl).
Qed.

Lemma adding_equation_for_name_weak (env : Meet_env.t) (n : name)
    (f1 f2 : Meet_env.t -> option (Or_bottom.t Meet_env.t))
    (result : Or_bottom.t Meet_env.t) :
  (forall (e : Meet_env.t) (answer : Or_bottom.t Meet_env.t),
     f1 e = Some answer -> f2 (erase e) = Some (erase_or_bottom answer)) ->
  Meet_env.adding_equation_for_name env n f1 = Some result ->
  Meet_env.adding_equation_for_name (erase env) n f2
  = Some (erase_or_bottom result).
Proof.
  unfold Meet_env.adding_equation_for_name. intros Hf H. cbv zeta in *.
  destruct (f1 _) as [answer | ] eqn:Hf1; [ | discriminate H ].
  match type of Hf1 with
  | f1 ?e = _ => pose proof (Hf e answer Hf1) as Hf2
  end.
  run2 Hf2.
  destruct answer as [env1 | ]; injection H as <-; reflexivity.
Qed.

Lemma add_or_delay_concrete_equation_on_canonical_name_with_weak
    (again1 again2 : Meet_env.add_to_canonical) (raise_on_bottom : bool)
    (env : Meet_env.t) (n : name) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t) :
  again_weak again1 again2 -> weak ty ->
  Meet_env.add_or_delay_concrete_equation_on_canonical_name_with again1
    raise_on_bottom env n ty mh1
  = Some result ->
  Meet_env.add_or_delay_concrete_equation_on_canonical_name_with again2
    raise_on_bottom (erase env) n ty mh2
  = Some (erase_or_bottom result).
Proof.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name_with.
  intros Hagain Hweak H. rewrite adding_erase.
  destruct (Keyed.among name_eqb n (Meet_env.adding_equations_for_names env)).
  - injection H as <-. reflexivity.
  - apply (adding_equation_for_name_weak env n
             (fun e =>
                Meet_env.add_concrete_equation_on_canonical_name_with again1
                  raise_on_bottom e n ty mh1)
             (fun e =>
                Meet_env.add_concrete_equation_on_canonical_name_with again2
                  raise_on_bottom e n ty mh2)
             result); [ | exact H ].
    intros e answer Hanswer.
    exact (add_concrete_equation_on_canonical_name_with_weak _ _ _ _ _ _ _
             Hagain Hweak Hanswer).
Qed.

Lemma add_concrete_equation_on_const_weak (raise_on_bottom : bool)
    (env : Meet_env.t) (c : const) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t) :
  weak ty ->
  Meet_env.add_concrete_equation_on_const raise_on_bottom env c ty mh1
  = Some result ->
  Meet_env.add_concrete_equation_on_const raise_on_bottom (erase env) c ty
    mh2
  = Some (erase_or_bottom result).
Proof.
  unfold Meet_env.add_concrete_equation_on_const. intros Hweak H.
  destruct (mh1 env ty (Expanded_type.create_const c)) as [met | ] eqn:Hmeet;
    [ | discriminate H ].
  destruct (Hleft _ _ _ _ Hweak Hmeet) as [Hmeet2 _].
  rewrite Hmeet2. destruct met as [r | r env1]; cbn [erase_result].
  - destruct raise_on_bottom; injection H as <-; reflexivity.
  - injection H as <-. reflexivity.
Qed.

Lemma add_or_delay_concrete_equation_on_canonical_fuel_weak (fuel : nat)
    (raise_on_bottom : bool) :
  again_weak
    (fun e s ty =>
       Meet_env.add_or_delay_concrete_equation_on_canonical_fuel fuel
         raise_on_bottom e s ty mh1)
    (fun e s ty =>
       Meet_env.add_or_delay_concrete_equation_on_canonical_fuel fuel
         raise_on_bottom e s ty mh2).
Proof.
  induction fuel as [ | fuel IH]; intros env s ty result Hweak H;
    [ discriminate H | ].
  cbv beta in *.
  cbn [Meet_env.add_or_delay_concrete_equation_on_canonical_fuel] in *.
  cbv zeta in *.
  destruct s as [x | sym | c].
  - exact (add_or_delay_concrete_equation_on_canonical_name_with_weak _ _ _
             _ _ _ _ IH Hweak H).
  - exact (add_or_delay_concrete_equation_on_canonical_name_with_weak _ _ _
             _ _ _ _ IH Hweak H).
  - exact (add_concrete_equation_on_const_weak _ _ _ _ _ Hweak H).
Qed.

Lemma add_or_delay_concrete_equation_on_canonical_weak
    (raise_on_bottom : bool) (env : Meet_env.t) (s : simple)
    (ty : Expanded_type.t) (result : Or_bottom.t Meet_env.t) :
  weak ty ->
  Meet_env.add_or_delay_concrete_equation_on_canonical raise_on_bottom env s
    ty mh1
  = Some result ->
  Meet_env.add_or_delay_concrete_equation_on_canonical raise_on_bottom
    (erase env) s ty mh2
  = Some (erase_or_bottom result).
Proof.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical.
  intros Hweak H.
  exact (add_or_delay_concrete_equation_on_canonical_fuel_weak _ _ _ _ _ _
           Hweak H).
Qed.

(* ----- The meet of two types, of which one is weak. --------------------- *)

Hypothesis Hright : weak_right_simulated mh1 mh2.

(* A type is weak: it is not an alias, and its expanded type is
   weak. *)
Definition weak_type (t : flambda_type) : Prop :=
  get_alias_opt t = None
  /\ exists e : Expanded_type.t,
       Expanded_type.of_non_alias_type t = Some e /\ weak e.

(* The head of a weak type, with no canonical element given. *)
Lemma expand_weak (tenv : Typing_env.t) (t : flambda_type)
    (e : Expanded_type.t) :
  weak_type t -> expand_head0 tenv t None = Some e -> weak e.
Proof.
  intros [Hnone (e' & He' & Hweak)] H. unfold expand_head0 in H.
  rewrite Hnone, He' in H. injection H as <-. exact Hweak.
Qed.

Lemma meet_weak (env : Meet_env.t) (t1 t2 : flambda_type)
    (result : Meet_result.t Expanded_type.t) :
  weak_type t1 \/ weak_type t2 ->
  Meet_env.meet env t1 t2 mh1 = Some result ->
  Meet_env.meet (erase env) t1 t2 mh2 = Some (erase_result result).
Proof.
  unfold Meet_env.meet. intros Hweak H. cbv zeta in *.
  rewrite typing_env_erase.
  destruct (negb (kind_eqb (kind t1) (kind t2))); [ discriminate H | ].
  destruct (Typing_env.get_alias_then_canonical_simple_exn
              (Meet_env.typing_env env) (Some Name_mode.in_types) None t1)
    as [simple1 | ] eqn:Hs1; [ | discriminate H ].
  destruct (Typing_env.get_alias_then_canonical_simple_exn
              (Meet_env.typing_env env) (Some Name_mode.in_types) None t2)
    as [simple2 | ] eqn:Hs2; [ | discriminate H ].
  destruct simple1 as [s1 | ]; destruct simple2 as [s2 | ].
  - (* Two aliases: neither type is weak. *)
    exfalso.
    destruct (canonical_of_alias _ _ _ _ _ Hs1) as [alias1 Halias1].
    destruct (canonical_of_alias _ _ _ _ _ Hs2) as [alias2 Halias2].
    destruct Hweak as [[Hnone _] | [Hnone _]]; congruence.
  - (* The first is an alias: the second is weak. *)
    destruct (canonical_of_alias _ _ _ _ _ Hs1) as [alias1 Halias1].
    destruct Hweak as [[Hnone _] | Hweak2]; [ congruence | ].
    destruct (expand_head0 (Meet_env.typing_env env) t2 None)
      as [expanded2 | ] eqn:Hexpand2; [ | discriminate H ].
    destruct (Meet_env.add_or_delay_concrete_equation_on_canonical true env
                s1 expanded2 mh1) as [added | ] eqn:Hadd;
      [ | discriminate H ].
    rewrite (add_or_delay_concrete_equation_on_canonical_weak _ _ _ _ _
               (expand_weak _ _ _ Hweak2 Hexpand2) Hadd).
    injection H as <-. destruct added; reflexivity.
  - (* The second is an alias: the first is weak. *)
    destruct (canonical_of_alias _ _ _ _ _ Hs2) as [alias2 Halias2].
    destruct Hweak as [Hweak1 | [Hnone _]]; [ | congruence ].
    destruct (expand_head0 (Meet_env.typing_env env) t1 None)
      as [expanded1 | ] eqn:Hexpand1; [ | discriminate H ].
    destruct (Meet_env.add_or_delay_concrete_equation_on_canonical true env
                s2 expanded1 mh1) as [added | ] eqn:Hadd;
      [ | discriminate H ].
    rewrite (add_or_delay_concrete_equation_on_canonical_weak _ _ _ _ _
               (expand_weak _ _ _ Hweak1 Hexpand1) Hadd).
    injection H as <-. destruct added; reflexivity.
  - (* Neither is an alias with a canonical element. *)
    destruct (expand_head0 (Meet_env.typing_env env) t1 None)
      as [expanded1 | ] eqn:Hexpand1; [ | discriminate H ].
    destruct (expand_head0 (Meet_env.typing_env env) t2 None)
      as [expanded2 | ] eqn:Hexpand2; [ | discriminate H ].
    destruct Hweak as [Hweak1 | Hweak2].
    + exact (proj1 (Hleft _ _ _ _ (expand_weak _ _ _ Hweak1 Hexpand1) H)).
    + exact (proj1 (Hright _ _ _ _ (expand_weak _ _ _ Hweak2 Hexpand2) H)).
Qed.

Lemma meet_type_weak (env : Meet_env.t) (t1 t2 : flambda_type)
    (result : Meet_result.t flambda_type) :
  weak_type t1 \/ weak_type t2 ->
  Meet_env.meet_type env t1 t2 mh1 = Some result ->
  Meet_env.meet_type (erase env) t1 t2 mh2 = Some (erase_result result).
Proof.
  unfold Meet_env.meet_type. intros Hweak H.
  destruct (Meet_env.meet env t1 t2 mh1) as [met | ] eqn:Hmeet;
    [ | discriminate H ].
  rewrite (meet_weak _ _ _ _ Hweak Hmeet). cbn [option_map] in *.
  injection H as <-.
  destruct met as [r | [ | | | e] env1]; reflexivity.
Qed.

End Walk.

(* ======================================================================== *)
(* The meet of two types, of which one is weak                              *)
(* ======================================================================== *)

(* The type of a binder that states nothing is weak, at every kind. *)
Theorem unknown_with_subkind_weak (k : flambda_kind) :
  weak_type (unknown_with_subkind k).
Proof.
  destruct k as [ | [ ] | | ]; (split; [ reflexivity | ]); eexists;
    (split; [ reflexivity | ]);
    first [ left; reflexivity | right; reflexivity ].
Qed.

Theorem meet_with_weak_agrees (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (tenv : Typing_env.t)
    (t1 t2 : flambda_type)
    (answer : Or_bottom.t (flambda_type * Typing_env.t)) :
  join_keeps_two_scoped join ->
  weak_type t1 \/ weak_type t2 ->
  Meet.meet join choices fuel tenv t1 t2 = Some answer ->
  Meet.meet forgetful_join choices fuel tenv t1 t2 = Some answer.
Proof.
  intros Hjoin Hweak H. unfold Meet.meet in H |- *.
  destruct (Typing_env.is_bottom tenv); [ exact H | ].
  destruct (Meet_env.meet_type (Meet_env.create tenv) t1 t2
              (Meet.meet_expanded_head join choices fuel))
    as [met | ] eqn:Hmeet; [ | discriminate H ].
  pose proof (meet_type_weak _ _
                (meet_expanded_head_weak_left join choices fuel Hjoin)
                (meet_expanded_head_weak_right join choices fuel Hjoin)
                (Meet_env.create tenv) t1 t2 met Hweak Hmeet) as Hmeet2.
  run2 Hmeet2.
  destruct met as [r | r env1]; cbn [erase_result]; exact H.
Qed.

(* The model's meet, with the n-way join inside it. *)
Theorem model_meet_with_weak_agrees (join_choices : Join_env.choices)
    (choices : meet_choices) (join_depth : nat) (fuel : fuels)
    (tenv : Typing_env.t) (t1 t2 : flambda_type)
    (answer : Or_bottom.t (flambda_type * Typing_env.t)) :
  weak_type t1 \/ weak_type t2 ->
  model_meet join_choices choices join_depth fuel tenv t1 t2 = Some answer ->
  Meet.meet forgetful_join choices (fuel_of_meet fuel) tenv t1 t2
  = Some answer.
Proof.
  intros Hweak H.
  exact (meet_with_weak_agrees _ choices _ tenv t1 t2 answer
           (model_join_keeps_two_scoped join_choices join_depth fuel) Hweak
           H).
Qed.
