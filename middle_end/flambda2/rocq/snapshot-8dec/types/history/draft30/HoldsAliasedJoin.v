(* The model's join of environments keeps what the fork holds aliased.

   The join is [model_join_with] (FlambdaJoinMeetSpec.v), for any
   choices, depth, fuel, names to avoid and inputs, with any number of
   uses. Its answer is made from the source (the fork): the join
   defines variables in it, and its last phase adds equations to it by
   two calls of [Meet_env.add_env_extension], which is given a meet of
   expanded types. Where no use is joined the answer is the source
   made bottom.

   - [join_related]: for any relation between typing environments that
     holds from an environment to itself, goes through a middle
     environment, and is kept by the definition of a variable, by
     [make_bottom] and by [Meet_env.add_env_extension] with the meet
     given: the relation holds from the source to the answer.
   - [join_keeps_aliased_with]: the source has the invariant
     ([typing_env_invariant]) and every answer of the meet given is in
     [steady_aliased] (HoldsAliasedMeet.v). Then the answer holds
     aliased what the source holds aliased ([holds_aliased],
     HoldsAliased.v).
   - [join_keeps_aliased]: the same where the meet given is the
     model's, with a join inside it that answers the typing environment
     that it is given.
   - [alias_through_join]: an equation of an alias type, calls up to
     the fork, the join, and calls after it; every valuation that
     satisfies the last environment strictly gives the name the value
     of the simple, or gives neither a value.

   Nothing here is about what a use holds aliased. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinEnvSpec FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetSpec
  MeetSteadyInterface1 MeetEnvSteady MeetStepSteady HoldsAliased
  HoldsAliasedMeet.
Import ListNotations.

(* ======================================================================== *)
(* A relation that the steps of the join keep                               *)
(* ======================================================================== *)

(* A fold that stops at [None] relates what it is given to what it
   answers, if each step does. *)
Lemma fold_option_related {X Y : Type} (f : option X -> Y -> option X)
    (related : X -> X -> Prop) :
  (forall y : Y, f None y = None) ->
  (forall x : X, related x x) ->
  (forall x1 x2 x3 : X, related x1 x2 -> related x2 x3 -> related x1 x3) ->
  (forall (x x' : X) (y : Y), f (Some x) y = Some x' -> related x x') ->
  forall (l : list Y) (x x' : X),
    List.fold_left f l (Some x) = Some x' -> related x x'.
Proof.
  intros Hnone Hrefl Htrans Hstep.
  assert (Hnone_fold : forall l : list Y, List.fold_left f l None = None).
  { induction l as [ | y l IH]; [ reflexivity | ].
    cbn [List.fold_left]. rewrite Hnone. exact IH. }
  induction l as [ | y l IH]; intros x x' Hfold.
  - injection Hfold as <-. apply Hrefl.
  - cbn [List.fold_left] in Hfold.
    destruct (f (Some x) y) as [x1 | ] eqn:Hx1;
      [ | rewrite Hnone_fold in Hfold; discriminate Hfold ].
    exact (Htrans _ _ _ (Hstep _ _ _ Hx1) (IH _ _ Hfold)).
Qed.

Section Join_related.

Variable R : Typing_env.t -> Typing_env.t -> Prop.

Hypothesis R_refl : forall tenv : Typing_env.t, R tenv tenv.
Hypothesis R_trans :
  forall tenv1 tenv2 tenv3 : Typing_env.t,
    R tenv1 tenv2 -> R tenv2 tenv3 -> R tenv1 tenv3.
Hypothesis R_add_variable :
  forall (tenv : Typing_env.t) (var : variable) (kind : flambda_kind)
    (name_mode : Name_mode.t),
    R tenv (Typing_env.add_variable_definition tenv var kind name_mode).
Hypothesis R_make_bottom :
  forall tenv : Typing_env.t, R tenv (Typing_env.make_bottom tenv).

Variable mh : meet_expanded_head.

Hypothesis R_extension :
  forall (menv menv' : Meet_env.t) (extension : env_extension),
    Meet_env.add_env_extension menv extension mh = Some menv' ->
    R (Meet_env.typing_env menv) (Meet_env.typing_env menv').

(* The imported variables are defined. *)
Lemma imported_related (variables : list (variable * flambda_kind)) :
  forall menv : Meet_env.t,
    R (Meet_env.typing_env menv)
      (Meet_env.typing_env
         (List.fold_left
            (fun target_env binding =>
               Meet_env.add_variable_definition target_env (fst binding)
                 (snd binding) Name_mode.in_types)
            variables menv)).
Proof.
  induction variables as [ | [var kind] variables IH]; intros menv.
  - apply R_refl.
  - cbn [List.fold_left fst snd].
    apply (R_trans _
             (Meet_env.typing_env
                (Meet_env.add_variable_definition menv var kind
                   Name_mode.in_types)));
      [ | apply IH ].
    exact (R_add_variable _ var kind Name_mode.in_types).
Qed.

(* In a hypothesis that says that a match on an option is some answer,
   the option is an answer too. *)
Ltac answered H x Hx :=
  match type of H with
  | match ?scrutinee with _ => _ end = _ =>
    destruct scrutinee as [x | ] eqn:Hx; [ | discriminate H ]
  end;
  cbv beta iota in H.

(* The last phase of the join: the variables are defined in the target,
   and the equations are added to it. *)
Lemma define_related (fuel : nat) (s : Join_env.t)
    (source_env target_env : Meet_env.t)
    (relations : Join_env.inverse_relations)
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)) :
  Join_env.define_or_eliminate_variables_and_add_equations meet_env_functions
    fuel mh s source_env relations
  = Some (target_env, definitions) ->
  R (Meet_env.typing_env source_env) (Meet_env.typing_env target_env).
Proof.
  intros Hdefine.
  unfold Join_env.define_or_eliminate_variables_and_add_equations in Hdefine.
  cbv zeta in Hdefine.
  cbn [Join_env.add_variable_definition Join_env.add_env_extension
         Join_env.current_typing_env meet_env_functions] in Hdefine.
  pose proof (imported_related
                (Bindings_in_target_env.imported_variables_in_order
                   (Join_env.bindings s))
                source_env) as Himported.
  set (target0 :=
         List.fold_left
           (fun target_env binding =>
              Meet_env.add_variable_definition target_env (fst binding)
                (snd binding) Name_mode.in_types)
           (Bindings_in_target_env.imported_variables_in_order
              (Join_env.bindings s))
           source_env) in *.
  answered Hdefine a1 Hfold.
  destruct a1 as [[[[target1 to_expand] equations] relations1] definitions1].
  cbv beta iota in Hdefine.
  answered Hdefine equations' Hequations.
  answered Hdefine relation_equations Hrelations.
  answered Hdefine target2 Hextension1.
  answered Hdefine target3 Hextension2.
  injection Hdefine as <- _.
  apply (R_trans _ _ _ Himported).
  apply (R_trans _ (Meet_env.typing_env target1)).
  - (* The fold over the existential variables. *)
    apply (fold_option_related _
             (fun a a' =>
                R (Meet_env.typing_env (fst (fst (fst (fst a)))))
                  (Meet_env.typing_env (fst (fst (fst (fst a')))))))
      in Hfold; [ exact Hfold | .. ].
    + intros binding. reflexivity.
    + intros a. apply R_refl.
    + intros a1 a2 a3. apply R_trans.
    + intros
        [[[[target_a to_expand_a] equations_a] relations_a] definitions_a]
        [[[[target_b to_expand_b] equations_b] relations_b] definitions_b]
        [var kind] Hstep.
      cbn [fst snd] in Hstep |- *. cbv beta iota in Hstep.
      destruct (Join_env.choose_alias _ _) as [[canon_var | ] | ];
        [ | | discriminate Hstep ].
      * destruct (Join_env.move_equation equations_a var canon_var);
          [ | discriminate Hstep ].
        inversion Hstep. apply R_refl.
      * destruct (_ && _); inversion Hstep.
        -- apply R_refl.
        -- apply R_add_variable.
  - exact (R_trans _ _ _ (R_extension _ _ _ Hextension1)
             (R_extension _ _ _ Hextension2)).
Qed.

(* The join before the analysis is made. *)
Lemma join0_related (p : Join_env.parameters) (fuel : nat)
    (choices : Join_env.choices) (jt : Join_env.n_way_join_type)
    (avoid : list variable) (source_env target_env : Meet_env.t)
    (source_tenv : Typing_env.t) (envs : Joined_envs.t)
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (names : list variable) :
  Join_env.cut_and_n_way_join0 meet_env_functions p fuel choices jt mh avoid
    source_env source_tenv envs
  = Some (target_env, definitions, names) ->
  R (Meet_env.typing_env source_env) (Meet_env.typing_env target_env).
Proof.
  intros Hjoin. unfold Join_env.cut_and_n_way_join0 in Hjoin.
  destruct (Keyed.is_empty envs).
  { injection Hjoin as <- _ _. apply R_make_bottom. }
  cbv zeta in Hjoin.
  destruct (Join_env.join_aliases_into_bindings p fuel _ envs)
    as [s1 | ]; [ | discriminate Hjoin ].
  destruct (Join_env.n_way_join_delayed_equations fuel choices jt s1 [] _)
    as [[relations2 s2] | ]; [ | discriminate Hjoin ].
  destruct (Join_env.n_way_join_loop _ p fuel choices jt s2 relations2 _)
    as [[relations3 s3] | ]; [ | discriminate Hjoin ].
  destruct (Join_env.define_or_eliminate_variables_and_add_equations
              meet_env_functions fuel mh s3 _ relations3)
    as [[target0 definitions0] | ] eqn:Hdefine; [ | discriminate Hjoin ].
  injection Hjoin as <- _ _.
  exact (define_related fuel s3 _ _ relations3 _ Hdefine).
Qed.

(* The model's join: the relation holds from the source to the
   answer. *)
Theorem join_related (A : Type) (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) :
  model_join_with join_choices join_depth fuel mh avoid inputs
  = Some (target, analysis) ->
  R (source inputs) target.
Proof.
  intros Hjoin.
  unfold model_join_with, join_with, cut_and_n_way_join_with_analysis
    in Hjoin.
  cbv zeta in Hjoin.
  destruct (Join_env.cut_for_joins _ _) as [envs | ];
    [ | discriminate Hjoin ].
  destruct (Join_env.cut_and_n_way_join0 _ _ _ _ _ _ _ _ _ _)
    as [[[target_env definitions] names] | ] eqn:Hjoin0;
    [ | discriminate Hjoin ].
  destruct (Analysis.create _ _ _) as [analysis0 | ];
    [ | discriminate Hjoin ].
  injection Hjoin as <- _.
  exact (join0_related _ _ _ _ _ _ _ _ _ _ _ Hjoin0).
Qed.

End Join_related.

(* ======================================================================== *)
(* What the fork holds aliased                                              *)
(* ======================================================================== *)

Section Join_aliased.

(* The meet of expanded types that the last phase of the join is
   given. *)
Variable mh : meet_expanded_head.

Hypothesis mh_in : meet_in steady_aliased mh.

Lemma add_env_extension_carried (menv menv' : Meet_env.t)
    (extension : env_extension) :
  Meet_env.add_env_extension menv extension mh = Some menv' ->
  aliases_carried (Meet_env.typing_env menv) (Meet_env.typing_env menv').
Proof.
  intros H. apply steady_aliased_carried.
  apply (add_env_extension_in steady_aliased may_be_aliased) with (mh := mh)
    in H;
    [ exact H | at_steady_aliased mh_in .. ].
Qed.

(* The join keeps the invariant [defined_known] and the aliases, from
   the source to the answer. *)
Theorem join_aliases_carried (A : Type) (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) :
  model_join_with join_choices join_depth fuel mh avoid inputs
  = Some (target, analysis) ->
  aliases_carried (source inputs) target.
Proof.
  exact (join_related aliases_carried aliases_carried_refl
           aliases_carried_trans add_variable_definition_carried
           (fun tenv =>
              steady_aliased_carried _ _ (steady_aliased_make_bottom tenv))
           mh add_env_extension_carried A join_choices join_depth fuel avoid
           inputs target analysis).
Qed.

(* KEPT by the join: what the source holds aliased, the answer holds
   aliased, for any number of uses. *)
Theorem join_keeps_aliased_with (A : Type) (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) :
  typing_env_invariant (source inputs) ->
  model_join_with join_choices join_depth fuel mh avoid inputs
  = Some (target, analysis) ->
  keeps_aliased (source inputs) target.
Proof.
  intros Hinvariant Hjoin.
  destruct (join_aliases_carried A join_choices join_depth fuel avoid inputs
              target analysis Hjoin
              (invariant_defined_known _ Hinvariant)) as [_ Hkept].
  exact (proj2 (Hkept (proj1 (proj2 (proj2 (invariant_parts _
                                              Hinvariant)))))).
Qed.

End Join_aliased.

Section Join_and_calls.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variable fuel : nat.

Hypothesis join_answers : join_answers_its_env join.

(* The same, where the meet is the model's, with a join inside it that
   answers the environment that it is given. *)
Theorem join_keeps_aliased (A : Type) (join_choices : Join_env.choices)
    (join_depth : nat) (join_fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) :
  typing_env_invariant (source inputs) ->
  model_join_with join_choices join_depth join_fuel
    (Meet.meet_expanded_head join choices fuel) avoid inputs
  = Some (target, analysis) ->
  keeps_aliased (source inputs) target.
Proof.
  exact (join_keeps_aliased_with (Meet.meet_expanded_head join choices fuel)
           (meet_expanded_head_steady_aliased join choices fuel join_answers)
           A join_choices join_depth join_fuel avoid inputs target analysis).
Qed.

(* A path with a join. Calls come first, from an environment that has
   the invariant; a name is given the alias type of a simple; calls
   lead to the fork; the join answers; other calls follow. Every
   valuation that satisfies the last environment strictly gives the
   name the value of the simple, or gives neither a value. *)
Theorem alias_through_join (A : Type) (tenv0 tenv1 tenv2 tenv3 : Typing_env.t)
    (n : name) (k : flambda_kind) (a : simple)
    (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (statics : static_env) (valuation : env) :
  typing_env_invariant tenv0 ->
  calls join choices fuel tenv0 tenv1 ->
  Flambda2_types.add_equation join choices fuel tenv1 n (alias_type_of k a)
  = Some tenv2 ->
  calls join choices fuel tenv2 (source inputs) ->
  model_join_with join_choices join_depth join_fuel
    (Meet.meet_expanded_head join choices fuel) avoid inputs
  = Some (target, analysis) ->
  calls join choices fuel target tenv3 ->
  typing_env_satisfied_strictly statics valuation tenv3 ->
  eval_simple valuation (simple_of_name n) = eval_simple valuation a.
Proof.
  intros Hinvariant Hbefore Hequation Hto_fork Hjoin Hafter Hsatisfied.
  destruct (calls_carried join choices fuel join_answers _ _ Hbefore
              (invariant_defined_known tenv0 Hinvariant))
    as [Hknown1 Hkept1].
  destruct (Hkept1 (proj1 (proj2 (proj2 (invariant_parts tenv0
                                           Hinvariant)))))
    as [Hconsistent1 _].
  pose proof (add_equation_alias_made_from join choices fuel join_answers
                tenv1 tenv2 n k a Hknown1 Hconsistent1 Hequation) as Hmade.
  destruct (add_equation_steady_aliased join choices fuel join_answers _ _ _
              _ Hequation Hknown1) as [[Hknown2 _] Hkept2].
  destruct (Hkept2 Hconsistent1) as [Hconsistent2 _].
  destruct (calls_carried join choices fuel join_answers _ _ Hto_fork
              Hknown2) as [Hknown_fork Hkept_fork].
  destruct (Hkept_fork Hconsistent2) as [Hconsistent_fork Hkeeps_fork].
  destruct (join_aliases_carried (Meet.meet_expanded_head join choices fuel)
              (meet_expanded_head_steady_aliased join choices fuel
                 join_answers)
              A join_choices join_depth join_fuel avoid inputs target
              analysis Hjoin Hknown_fork) as [Hknown_target Hkept_target].
  destruct (Hkept_target Hconsistent_fork)
    as [Hconsistent_target Hkeeps_target].
  destruct (calls_carried join choices fuel join_answers _ _ Hafter
              Hknown_target) as [_ Hkept3].
  destruct (Hkept3 Hconsistent_target) as [_ Hkeeps3].
  exact (holds_aliased_forces statics valuation tenv3 (simple_of_name n) a
           (Hkeeps3 _ _ (Hkeeps_target _ _ (Hkeeps_fork _ _ Hmade)))
           Hsatisfied).
Qed.

End Join_and_calls.
