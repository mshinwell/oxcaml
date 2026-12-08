(* One step of the model's meet of expanded types keeps a relation
   between typing environments, for a join that keeps it.

   [meet_expanded_head_step_keeps_joined_where] is for any relation
   [R] between the typing environment that a call is given and the one
   that it answers. For a meet of expanded types [mh_rec] of which
   every answer has [R], and a join that has [join_within R] at
   [mh_rec], every answer of the step
   [meet_expanded_head_step join choices mh_rec] (FlambdaMeet.v) has
   [R]. It has eight premises about [R]; they are in words at the
   theorem. The sixth is about [define_in_types choices], the one
   function by which the step defines a variable: where it is given a
   variable that the environment knows, its answer has [R].

   [join_within R join mh]: where the first environment has the
   invariant [defined_known] and each environment joined has [R] from
   it, the answer of the join has [R] from it and knows every variable
   that it knows. A join that answers the typing environment of the
   environment that it is given has this ([join_answers_within]).
   [cut_define_add_within] is for a join that cuts the level out of
   the one environment that it is given, defines the variables of the
   level and adds something.

   [meet_expanded_head_step_keeps_joined_once] is the case of choices
   that do not define a known variable again ([define_again choices]
   is false). [meet_expanded_head_step_keeps_joined] is the case of a
   relation that the definition of a known variable has.

   The definitions [steady], [defined_known] and
   [join_answers_its_env] are in MeetSteadyInterface1.v. A call is
   steady from one typing environment to another if, where the first
   has the invariant [defined_known], the second has it and knows no
   variable that the first does not know.

   The proof is a walk over the functions of the section [Meet] of
   FlambdaMeet.v. A function that meets two things in an environment
   and answers an environment keeps the relation if the meets that it
   is made of do. Two functions call the join and define variables:
   [meet_disjunction] and [meet_row_like]. Each gives the join
   environments of alternatives, and defines only variables that a
   level cut out of such an environment defines. An alternative has
   the relation from the environment of the meet one scope further, and
   the relation gives [steady], so the environment of the meet knows
   those variables. The local functions of the two are written here
   once more as definitions, and a lemma by computation says that the
   model's function is made of them. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeEqualSpec FlambdaBindingTime
  FlambdaEnvAliasesProofs FlambdaCodeAgeRelation FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  MeetSteadyInterface1.
Import ListNotations.

(* ======================================================================== *)
(* Folds                                                                    *)
(* ======================================================================== *)

Lemma fold_invariant {X Y : Type} (invariant : X -> Prop) (f : X -> Y -> X) :
  (forall (x : X) (y : Y), invariant x -> invariant (f x y)) ->
  forall (l : list Y) (x : X), invariant x -> invariant (List.fold_left f l x).
Proof.
  intros Hstep. induction l as [ | y l IH]; intros x Hx; [ exact Hx | ].
  cbn [List.fold_left]. exact (IH (f x y) (Hstep x y Hx)).
Qed.

(* ======================================================================== *)
(* What a meet answers                                                      *)
(* ======================================================================== *)

Lemma map_result_ok {X Y : Type} (f : X -> Y) (result : Meet_result.t X)
    (r : meet_return_value Y) (env : Meet_env.t) :
  map_result f result = Meet_result.Ok r env ->
  exists r0 : meet_return_value X, result = Meet_result.Ok r0 env.
Proof.
  destruct result as [r0 | [ | | | x] env0]; cbn; intros H;
    try discriminate H; injection H as _ <-; eexists; reflexivity.
Qed.

Lemma option_map_result_ok {X Y : Type} (f : X -> Y)
    (result : option (Meet_result.t X)) (r : meet_return_value Y)
    (env : Meet_env.t) :
  option_map (map_result f) result = Some (Meet_result.Ok r env) ->
  exists r0 : meet_return_value X, result = Some (Meet_result.Ok r0 env).
Proof.
  destruct result as [result | ]; cbn; intros H; [ | discriminate H ].
  injection H as H. destruct (map_result_ok f result r env H) as [r0 ->].
  exists r0. reflexivity.
Qed.

Lemma set_meet_ok {K Y : Type} (eqb : K -> K -> bool) (of_set : list K -> Y)
    (env env' : Meet_env.t) (s1 s2 : list K) (r : meet_return_value Y) :
  set_meet eqb of_set env s1 s2 = Meet_result.Ok r env' -> env' = env.
Proof.
  unfold set_meet.
  destruct (Keyed.all_among eqb s1 s2), (Keyed.all_among eqb s2 s1);
    try (intros H; injection H as _ <-; reflexivity).
  destruct (Keyed.is_empty (Keyed.inter eqb s1 s2)); intros H;
    [ discriminate H | injection H as _ <-; reflexivity ].
Qed.

Lemma meet_alloc_mode_ok (env env' : Meet_env.t)
    (alloc_mode1 alloc_mode2 : Alloc_mode.t)
    (r : meet_return_value Alloc_mode.t) :
  meet_alloc_mode env alloc_mode1 alloc_mode2 = Meet_result.Ok r env' ->
  env' = env.
Proof.
  destruct alloc_mode1, alloc_mode2; cbn; intros H; injection H as _ <-;
    reflexivity.
Qed.

(* ======================================================================== *)
(* Meets that keep a relation                                               *)
(* ======================================================================== *)

(* What a step of the meet asks of the join, at the meet of expanded
   types [mh] that the step gives it: where the first environment has
   the invariant and each environment joined has the relation from it,
   the answer has the relation from it and knows every variable that
   it knows. *)
Definition join_within (R : Typing_env.t -> Typing_env.t -> Prop)
    (join : join_scoped_envs) (mh : meet_expanded_head) : Prop :=
  forall (cut_after : Scope.t) (initial_env result : Meet_env.t)
    (initial_tenv : Typing_env.t) (scoped_envs : list Typing_env.t),
    defined_known (Meet_env.typing_env initial_env) ->
    (forall scoped_env : Typing_env.t,
       In scoped_env scoped_envs ->
       R (Meet_env.typing_env initial_env) scoped_env) ->
    join mh cut_after initial_env initial_tenv scoped_envs = Some result ->
    R (Meet_env.typing_env initial_env) (Meet_env.typing_env result)
    /\ forall y : variable,
         Typing_env.mem None (Meet_env.typing_env initial_env) (Name_var y)
         = true ->
         Typing_env.mem None (Meet_env.typing_env result) (Name_var y) = true.

Section Kept.

(* A relation between the typing environment that a call is given and
   the one that it answers. *)
Variable R : Typing_env.t -> Typing_env.t -> Prop.

Hypothesis R_refl : forall tenv : Typing_env.t, R tenv tenv.
Hypothesis R_trans :
  forall tenv1 tenv2 tenv3 : Typing_env.t,
    R tenv1 tenv2 -> R tenv2 tenv3 -> R tenv1 tenv3.

(* The relation, from an environment of the meet to another. *)
Definition st (env env' : Meet_env.t) : Prop :=
  R (Meet_env.typing_env env) (Meet_env.typing_env env').

Lemma st_refl (env : Meet_env.t) : st env env.
Proof. apply R_refl. Qed.

Lemma st_trans (env1 env2 env3 : Meet_env.t) :
  st env1 env2 -> st env2 env3 -> st env1 env3.
Proof. apply R_trans. Qed.

(* A meet of two things keeps the relation: it holds from the
   environment given to that of every answer [Ok]. *)
Definition steady_meet {X Y : Type}
    (meet_x : Meet_env.t -> X -> X -> option (Meet_result.t Y)) : Prop :=
  forall (env env' : Meet_env.t) (x1 x2 : X) (r : meet_return_value Y),
    meet_x env x1 x2 = Some (Meet_result.Ok r env') -> st env env'.

Lemma mapped_steady {X Y Z : Type} (f : Y -> Z)
    (meet_x : Meet_env.t -> X -> X -> option (Meet_result.t Y)) :
  steady_meet meet_x ->
  steady_meet
    (fun env x1 x2 => option_map (map_result f) (meet_x env x1 x2)).
Proof.
  intros Hx env env' x1 x2 r H.
  destruct (option_map_result_ok f _ r env' H) as [r0 H0].
  exact (Hx env env' x1 x2 r0 H0).
Qed.

Lemma meet_code_id_steady : steady_meet meet_code_id.
Proof.
  intros env env' code_id1 code_id2 r H. unfold meet_code_id in H.
  destruct (Pos.eqb code_id1 code_id2);
    [ injection H as _ <-; apply st_refl | ].
  destruct (Code_age_relation.meet _ _ _ _ _ _ _ _ _) as [result | ];
    [ | discriminate H ].
  destruct result; try discriminate H;
    repeat match type of H with
           | (if ?c then _ else _) = _ => destruct c
           end;
    injection H as _ <-; apply st_refl.
Qed.

Lemma combine_results2_steady {X Y Z : Type}
    (meet_a : Meet_env.t -> X -> X -> option (Meet_result.t X))
    (meet_b : Meet_env.t -> Y -> Y -> option (Meet_result.t Y))
    (env env' : Meet_env.t) (left_a right_a : X) (left_b right_b : Y)
    (rebuild : X -> Y -> Z) (r : meet_return_value Z) :
  steady_meet meet_a ->
  steady_meet meet_b ->
  combine_results2 env meet_a meet_b left_a right_a left_b right_b rebuild
  = Some (Meet_result.Ok r env') ->
  st env env'.
Proof.
  intros Ha Hb H. unfold combine_results2 in H.
  destruct (meet_a env left_a right_a) as [[ra | ra env1] | ] eqn:Hmeet_a;
    try discriminate H.
  destruct (meet_b env1 left_b right_b) as [[rb | rb env2] | ] eqn:Hmeet_b;
    try discriminate H.
  injection H as _ <-.
  exact (st_trans _ _ _ (Ha _ _ _ _ _ Hmeet_a) (Hb _ _ _ _ _ Hmeet_b)).
Qed.

Lemma combine_results3_steady {X Y Z W : Type}
    (meet_a : Meet_env.t -> X -> X -> option (Meet_result.t X))
    (meet_b : Meet_env.t -> Y -> Y -> option (Meet_result.t Y))
    (meet_c : Meet_env.t -> Z -> Z -> option (Meet_result.t Z))
    (env env' : Meet_env.t) (left_a right_a : X) (left_b right_b : Y)
    (left_c right_c : Z) (rebuild : X -> Y -> Z -> W)
    (r : meet_return_value W) :
  steady_meet meet_a ->
  steady_meet meet_b ->
  steady_meet meet_c ->
  combine_results3 env meet_a meet_b meet_c left_a right_a left_b right_b
    left_c right_c rebuild
  = Some (Meet_result.Ok r env') ->
  st env env'.
Proof.
  intros Ha Hb Hc H. unfold combine_results3 in H.
  destruct (meet_a env left_a right_a) as [[ra | ra env1] | ] eqn:Hmeet_a;
    try discriminate H.
  destruct (meet_b env1 left_b right_b) as [[rb | rb env2] | ] eqn:Hmeet_b;
    try discriminate H.
  destruct (meet_c env2 left_c right_c) as [[rc | rc env3] | ] eqn:Hmeet_c;
    try discriminate H.
  injection H as _ <-.
  exact (st_trans _ _ _ (Ha _ _ _ _ _ Hmeet_a)
           (st_trans _ _ _ (Hb _ _ _ _ _ Hmeet_b) (Hc _ _ _ _ _ Hmeet_c))).
Qed.

Lemma meet_unknown_steady {X : Type}
    (meet_contents : Meet_env.t -> X -> X -> option (Meet_result.t X))
    (contents_is_bottom : X -> bool) :
  steady_meet meet_contents ->
  steady_meet (meet_unknown meet_contents contents_is_bottom).
Proof.
  intros Hcontents env env' or_unknown1 or_unknown2 r H.
  unfold meet_unknown in H.
  destruct or_unknown1 as [contents1 | ], or_unknown2 as [contents2 | ].
  - destruct (contents_is_bottom contents1 && contents_is_bottom contents2);
      [ discriminate H | ].
    destruct (contents_is_bottom contents1); [ discriminate H | ].
    destruct (contents_is_bottom contents2); [ discriminate H | ].
    destruct (option_map_result_ok _ _ r env' H) as [r0 H0].
    exact (Hcontents _ _ _ _ _ H0).
  - destruct (contents_is_bottom contents1); [ discriminate H | ].
    injection H as _ <-. apply st_refl.
  - destruct (contents_is_bottom contents2); [ discriminate H | ].
    injection H as _ <-. apply st_refl.
  - injection H as _ <-. apply st_refl.
Qed.

Lemma meet_or_unknown_or_bottom_steady {X Y : Type}
    (meet_elt : Meet_env.t -> X -> X -> option (Meet_result.t Y)) :
  steady_meet meet_elt ->
  steady_meet (meet_or_unknown_or_bottom meet_elt).
Proof.
  intros Helt env env' input1 input2 r H.
  unfold meet_or_unknown_or_bottom in H.
  destruct input1, input2;
    try discriminate H; try (injection H as _ <-; apply st_refl).
  exact (Helt _ _ _ _ _ H).
Qed.

(* A fold of [meet_mapping] keeps what each of its steps keeps. *)
Definition fold2_keeps {K X M : Type}
    (fold2 :
      (K -> option X -> option X -> mapping_state K X -> mapping_state K X) ->
      M -> M -> mapping_state K X -> mapping_state K X) : Prop :=
  forall (invariant : mapping_state K X -> Prop)
    (step :
      K -> option X -> option X -> mapping_state K X -> mapping_state K X),
    (forall (key : K) (left right : option X) (state : mapping_state K X),
       invariant state -> invariant (step key left right state)) ->
    forall (m1 m2 : M) (init : mapping_state K X),
      invariant init -> invariant (fold2 step m1 m2 init).

Lemma meet_mapping_steady {K X M : Type}
    (meet_data : Meet_env.t -> X -> X -> option (Meet_result.t X))
    (fold2 :
      (K -> option X -> option X -> mapping_state K X -> mapping_state K X) ->
      M -> M -> mapping_state K X -> mapping_state K X)
    (env env' : Meet_env.t) (left right : M) (rebuild : list (K * X) -> M)
    (r : meet_return_value M) :
  steady_meet meet_data ->
  fold2_keeps fold2 ->
  meet_mapping meet_data fold2 env left right rebuild
  = Some (Meet_result.Ok r env') ->
  st env env'.
Proof.
  intros Hdata Hfold2 H. unfold meet_mapping in H.
  match type of H with
  | match fold2 ?step _ _ ?init with _ => _ end = _ =>
    assert (Hfinal :
      match fold2 step left right init with
      | Some (Or_bottom.Ok acc) => st env (mapping_env acc)
      | Some Or_bottom.Bottom | None => True
      end)
  end.
  { apply (Hfold2
             (fun state =>
                match state with
                | Some (Or_bottom.Ok acc) => st env (mapping_env acc)
                | Some Or_bottom.Bottom | None => True
                end)).
    - intros key data_left data_right state Hstate.
      destruct state as [[acc | ] | ]; try exact I.
      destruct data_left as [data_left | ], data_right as [data_right | ];
        try exact I; try exact Hstate.
      destruct (meet_data (mapping_env acc) data_left data_right)
        as [[r0 | r0 env0] | ] eqn:Hmeet; try exact I.
      pose proof (st_trans _ _ _ Hstate (Hdata _ _ _ _ _ Hmeet)) as Hnew.
      destruct r0; exact Hnew.
    - cbn. apply st_refl. }
  destruct (fold2 _ left right _) as [[acc | ] | ]; try discriminate H.
  injection H as _ <-. exact Hfinal.
Qed.
Lemma map_meet_steady {K X : Type} (eqb : K -> K -> bool)
    (meet_data : Meet_env.t -> X -> X -> option (Meet_result.t X)) :
  steady_meet meet_data -> steady_meet (map_meet eqb meet_data).
Proof.
  intros Hdata env env' left right r H. unfold map_meet in H.
  refine (meet_mapping_steady meet_data _ env env' left right _ r Hdata _ H).
  intros invariant step Hstep m1 m2 init Hinit. cbv beta.
  unfold Keyed.fold2_on. apply fold_invariant; [ | exact Hinit ].
  intros state key Hstate. apply Hstep. exact Hstate.
Qed.

(* ======================================================================== *)
(* The meet of the model                                                    *)
(* ======================================================================== *)

(* What is assumed of the relation: it gives [steady]; to prove it from
   an environment, the invariant of that environment may be assumed;
   and a new scope has it. *)
Hypothesis R_steady :
  forall tenv tenv' : Typing_env.t, R tenv tenv' -> steady tenv tenv'.
Hypothesis R_assume :
  forall tenv tenv' : Typing_env.t,
    (defined_known tenv -> R tenv tenv') -> R tenv tenv'.
Hypothesis R_increment_scope :
  forall tenv : Typing_env.t, R tenv (Typing_env.increment_scope tenv).
Hypothesis cut_variables_known : cut_variables_known_statement.

(* Every answer [Ok] of a meet of expanded types has the relation from
   the environment given. *)
Definition meet_R (mh : meet_expanded_head) : Prop :=
  forall (menv menv' : Meet_env.t) (e1 e2 : Expanded_type.t)
    (r : meet_return_value Expanded_type.t),
    mh menv e1 e2 = Some (Meet_result.Ok r menv') -> st menv menv'.

(* What is assumed of the four functions of [Meet_env] that a step of
   the meet calls: under [meet_R] of the meet of expanded types that
   they are given, an answer that has an environment has the relation
   from the environment given. *)
Definition meet_env_functions_R : Prop :=
  forall mh : meet_expanded_head,
    meet_R mh ->
    (forall (env env' : Meet_env.t) (n : name) (ty : flambda_type),
       Meet_env.add_equation_strict env n ty mh = Some (Or_bottom.Ok env') ->
       st env env')
    /\ (forall (env env' : Meet_env.t) (extension : env_extension),
          Meet_env.add_env_extension_strict env extension mh
          = Some (Or_bottom.Ok env') ->
          st env env')
    /\ (forall (env env' : Meet_env.t) (s1 s2 : simple),
          Meet_env.add_alias env s1 s2 mh = Some (Or_bottom.Ok env') ->
          st env env')
    /\ forall (env env' : Meet_env.t) (t1 t2 : flambda_type)
         (r : meet_return_value flambda_type),
         Meet_env.meet_type env t1 t2 mh = Some (Meet_result.Ok r env') ->
         st env env'.

Hypothesis meet_env_functions_have_R : meet_env_functions_R.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variable mh_rec : meet_expanded_head.

Hypothesis join_keeps : join_within R join mh_rec.
Hypothesis mh_rec_has_R : meet_R mh_rec.

(* Where the step defines, in types, a variable that the environment
   knows, the answer has the relation. *)
Hypothesis R_define :
  forall (env env' : Meet_env.t) (x : variable) (kind : flambda_kind),
    define_in_types choices env x kind = Some env' ->
    Typing_env.mem None (Meet_env.typing_env env) (Name_var x) = true ->
    st env env'.

(* The functions of [Meet_env] that the meet calls. *)

Lemma add_equation_strict_steady (env env' : Meet_env.t) (n : name)
    (ty : flambda_type) :
  Meet_env.add_equation_strict env n ty mh_rec = Some (Or_bottom.Ok env') ->
  st env env'.
Proof.
  destruct (meet_env_functions_have_R mh_rec mh_rec_has_R) as (H1 & _).
  exact (H1 env env' n ty).
Qed.

Lemma add_env_extension_strict_steady (env env' : Meet_env.t)
    (extension : env_extension) :
  Meet_env.add_env_extension_strict env extension mh_rec
  = Some (Or_bottom.Ok env') ->
  st env env'.
Proof.
  destruct (meet_env_functions_have_R mh_rec mh_rec_has_R) as (_ & H2 & _).
  exact (H2 env env' extension).
Qed.

Lemma add_alias_steady (env env' : Meet_env.t) (s1 s2 : simple) :
  Meet_env.add_alias env s1 s2 mh_rec = Some (Or_bottom.Ok env') ->
  st env env'.
Proof.
  destruct (meet_env_functions_have_R mh_rec mh_rec_has_R)
    as (_ & _ & H3 & _).
  exact (H3 env env' s1 s2).
Qed.

Lemma meet_steady_of_types : steady_meet (meet mh_rec).
Proof.
  destruct (meet_env_functions_have_R mh_rec mh_rec_has_R)
    as (_ & _ & _ & H4).
  intros env env' t1 t2 r H. exact (H4 env env' t1 t2 r H).
Qed.

(* ---------------------------------------------------------------- *)
(* Variables that a level defines                                    *)
(* ---------------------------------------------------------------- *)

(* A variable that the environment knows is known after a
   definition. *)
Lemma add_definition_keeps_known (env env' : Meet_env.t) (n : name)
    (name_mode : Name_mode.t) (kind : flambda_kind) (y : variable) :
  Meet_env.add_definition env n name_mode kind = Some env' ->
  Typing_env.mem None (Meet_env.typing_env env) (Name_var y) = true ->
  Typing_env.mem None (Meet_env.typing_env env') (Name_var y) = true.
Proof.
  unfold Meet_env.add_definition, Typing_env.add_definition.
  intros Hadd Hy. destruct n as [x | sym].
  - injection Hadd as <-. cbn [Meet_env.typing_env Meet_env.with_typing_env].
    destruct (Pos.eq_dec y x) as [-> | Hne].
    + rewrite mem_var_is_bound. unfold Keyed.is_bound.
      rewrite add_variable_definition_lookup, name_eqb_refl. reflexivity.
    + rewrite (mem_add_variable_definition _ x kind name_mode y Hne).
      exact Hy.
  - destruct (Name_mode.equal name_mode Name_mode.normal);
      [ | discriminate Hadd ].
    injection Hadd as <-. exact Hy.
Qed.

(* The environment has the relation from [base], and knows every
   variable that [base] knows. *)
Definition within (base : Typing_env.t) (env : Meet_env.t) : Prop :=
  R base (Meet_env.typing_env env)
  /\ forall y : variable,
       Typing_env.mem None base (Name_var y) = true ->
       Typing_env.mem None (Meet_env.typing_env env) (Name_var y) = true.

Lemma within_itself (env : Meet_env.t) :
  within (Meet_env.typing_env env) env.
Proof. split; [ apply R_refl | intros y Hy; exact Hy ]. Qed.

Lemma define_in_types_within (base : Typing_env.t) (env env' : Meet_env.t)
    (x : variable) (kind : flambda_kind) :
  define_in_types choices env x kind = Some env' ->
  Typing_env.mem None base (Name_var x) = true ->
  within base env ->
  within base env'.
Proof.
  intros Hdefine Hx [Hbase Hknows]. split.
  - exact (R_trans _ _ _ Hbase
             (R_define env env' x kind Hdefine (Hknows x Hx))).
  - intros y Hy. unfold define_in_types in Hdefine.
    destruct (define_again choices
              || negb
                   (Typing_env.mem None (Meet_env.typing_env env)
                      (Name_var x)));
      [ | injection Hdefine as <-; exact (Hknows y Hy) ].
    exact (add_definition_keeps_known env env' (Name_var x)
             Name_mode.in_types kind y Hdefine (Hknows y Hy)).
Qed.

Lemma add_defined_vars_within (base : Typing_env.t) (env env' : Meet_env.t)
    (level : Typing_env_level.t) :
  add_defined_vars choices env level = Some env' ->
  (forall x : variable,
     is_bound x (Typing_env_level.defined_vars level) = true ->
     Typing_env.mem None base (Name_var x) = true) ->
  within base env ->
  within base env'.
Proof.
  unfold add_defined_vars, Typing_env_level.fold_on_defined_vars.
  intros Hadd Hlevel Hwithin.
  match type of Hadd with
  | match ?fold with _ => _ end = _ =>
    assert (Hfinal :
      match fold with
      | Some (Some env1) => within base env1
      | Some None | None => True
      end)
  end.
  { apply (fold_invariant
             (fun acc : option (option Meet_env.t) =>
                match acc with
                | Some (Some env1) => within base env1
                | Some None | None => True
                end)); [ | exact Hwithin ].
    intros acc x Hacc. unfold Typing_env_level.find_kind.
    destruct acc as [[env1 | ] | ];
      [ | destruct (lookup x (Typing_env_level.defined_vars level)); exact I
        | exact I ].
    destruct (lookup x (Typing_env_level.defined_vars level)) as [kind | ]
      eqn:Hlookup; [ | exact I ].
    destruct (define_in_types choices env1 x kind) as [env2 | ] eqn:Hdefine;
      [ | exact I ].
    refine (define_in_types_within base env1 env2 x kind Hdefine _ Hacc).
    apply Hlevel. unfold is_bound. rewrite Hlookup. reflexivity. }
  destruct (List.fold_left _ _ _) as [[env1 | ] | ]; try discriminate Hadd.
  injection Hadd as <-. exact Hfinal.
Qed.

(* A variable that the level cut out of an environment defines is known
   to [base], where the environment has the relation from [base] and
   [base] has the invariant. *)
Lemma cut_variables_known_to_base (base tenv : Typing_env.t)
    (cut_after : Scope.t) (level : Typing_env_level.t) (x : variable) :
  defined_known base ->
  R base tenv ->
  Typing_env.cut tenv cut_after = Some level ->
  is_bound x (Typing_env_level.defined_vars level) = true ->
  Typing_env.mem None base (Name_var x) = true.
Proof.
  intros Hbase HR Hcut Hx.
  destruct (R_steady base tenv HR Hbase) as [Hknown Hnone].
  exact (Hnone x (cut_variables_known tenv cut_after level x Hknown Hcut Hx)).
Qed.

(* A join that is given one environment, cuts the level out of it,
   defines the variables of the level and then adds something: the
   answer has the relation and knows what the first environment knows,
   if what is added does both. *)
Lemma cut_define_add_within (cut_after : Scope.t)
    (initial_env defined result : Meet_env.t) (scoped_env : Typing_env.t)
    (level : Typing_env_level.t) :
  defined_known (Meet_env.typing_env initial_env) ->
  R (Meet_env.typing_env initial_env) scoped_env ->
  Typing_env.cut scoped_env cut_after = Some level ->
  add_defined_vars choices initial_env level = Some defined ->
  st defined result ->
  (defined_known (Meet_env.typing_env defined) ->
   forall y : variable,
     Typing_env.mem None (Meet_env.typing_env defined) (Name_var y) = true ->
     Typing_env.mem None (Meet_env.typing_env result) (Name_var y) = true) ->
  within (Meet_env.typing_env initial_env) result.
Proof.
  intros Hknown HR Hcut Hadd Hst Hkept.
  assert (Hlevel :
    forall x : variable,
      is_bound x (Typing_env_level.defined_vars level) = true ->
      Typing_env.mem None (Meet_env.typing_env initial_env) (Name_var x)
      = true).
  { intros x Hx.
    exact (cut_variables_known_to_base _ _ cut_after level x Hknown HR Hcut
             Hx). }
  destruct (add_defined_vars_within (Meet_env.typing_env initial_env) _
              defined level Hadd Hlevel (within_itself initial_env))
    as [Hbase Hknows].
  split.
  - exact (R_trans _ _ _ Hbase Hst).
  - intros y Hy. apply Hkept; [ | exact (Hknows y Hy) ].
    exact (proj1 (R_steady _ _ Hbase Hknown)).
Qed.

(* ---------------------------------------------------------------- *)
(* [meet_disjunction]                                                *)
(* ---------------------------------------------------------------- *)

(* The local functions of [meet_disjunction]. *)

Definition extension_when_a (extensions : variant_extensions)
    : option env_extension :=
  match extensions with
  | No_extensions => None
  | Ext when_a _ => Some when_a
  end.

Definition extension_when_b (extensions : variant_extensions)
    : option env_extension :=
  match extensions with
  | No_extensions => None
  | Ext _ when_b => Some when_b
  end.

Definition add_extension (env : Or_bottom.t Meet_env.t)
    (extension : option env_extension) : option (Or_bottom.t Meet_env.t) :=
  match extension, env with
  | None, _ => Some env
  | Some _, Or_bottom.Bottom => Some Or_bottom.Bottom
  | Some extension, Or_bottom.Ok env =>
    Meet_env.add_env_extension_strict env extension mh_rec
  end.

Definition meet_side {C : Type}
    (meet_c : Meet_env.t -> C -> C -> option (Meet_result.t C))
    (env : Or_bottom.t Meet_env.t) (val1 val2 : C)
    : option (Meet_result.t C) :=
  match env with
  | Or_bottom.Bottom => Some (Meet_result.Bottom (New_result tt))
  | Or_bottom.Ok env =>
    let* result := meet_c env val1 val2 in
    match result with
    | Meet_result.Bottom r => Some (Meet_result.Bottom r)
    | Meet_result.Ok result env =>
      match Meet_env.final_typing_env_strict env with
      | Or_bottom.Bottom => Some (Meet_result.Bottom (New_result tt))
      | Or_bottom.Ok _ => Some (Meet_result.Ok result env)
      end
    end
  end.

Definition direct_return {R : Type} (join_scope : Scope.t)
    (initial_env : Meet_env.t) (result : meet_return_value R)
    (scoped_env : Meet_env.t) : option (Meet_result.t R) :=
  let* level := Typing_env.cut (Meet_env.typing_env scoped_env) join_scope in
  let* initial_env :=
    add_defined_vars choices
      (Meet_env.with_names_to_avoid initial_env
         (Meet_env.names_to_avoid scoped_env))
      level
  in
  let ext := extension_of_level level in
  let* added :=
    Meet_env.add_env_extension_strict initial_env ext mh_rec
  in
  match added with
  | Or_bottom.Bottom =>
    Some (Meet_result.Bottom (map_return_value (fun _ => tt) result))
  | Or_bottom.Ok env => Some (Meet_result.Ok result env)
  end.

(* [meet_disjunction] is made of them. *)
Lemma meet_disjunction_made {A B : Type}
    (meet_a : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (meet_b : Meet_env.t -> B -> B -> option (Meet_result.t B))
    (bottom_a : unit -> A) (bottom_b : unit -> B) (initial_env : Meet_env.t)
    (val_a1 : A) (val_b1 : B) (extensions1 : variant_extensions)
    (val_a2 : A) (val_b2 : B) (extensions2 : variant_extensions) :
  meet_disjunction join choices mh_rec meet_a meet_b bottom_a bottom_b
    initial_env val_a1 val_b1 extensions1 val_a2 val_b2 extensions2
  = let '(join_scope, initial_tenv, env) := Meet_env.enter_scope initial_env in
    let* env_a :=
      add_extension (Or_bottom.Ok env) (extension_when_a extensions1)
    in
    let* env_a := add_extension env_a (extension_when_a extensions2) in
    let* a_result := meet_side meet_a env_a val_a1 val_a2 in
    let env :=
      match a_result with
      | Meet_result.Bottom _ => env
      | Meet_result.Ok _ env_a =>
        Meet_env.with_names_to_avoid env (Meet_env.names_to_avoid env_a)
      end
    in
    let* env_b :=
      add_extension (Or_bottom.Ok env) (extension_when_b extensions1)
    in
    let* env_b := add_extension env_b (extension_when_b extensions2) in
    let* b_result := meet_side meet_b env_b val_b1 val_b2 in
    match a_result, b_result with
    | Meet_result.Bottom r1, Meet_result.Bottom r2 =>
      Some
        (Meet_result.Bottom (combine_meet_return_values r1 r2 (fun _ => tt)))
    | Meet_result.Ok a_result env, Meet_result.Bottom b =>
      direct_return join_scope initial_env
        (combine_meet_return_values a_result b
           (fun _ =>
              (extract_value a_result val_a1 val_a2, bottom_b tt,
               No_extensions)))
        env
    | Meet_result.Bottom a, Meet_result.Ok b_result env =>
      direct_return join_scope initial_env
        (combine_meet_return_values a b_result
           (fun _ =>
              (bottom_a tt, extract_value b_result val_b1 val_b2,
               No_extensions)))
        env
    | Meet_result.Ok a_result env_a, Meet_result.Ok b_result env_b =>
      let tenv_a := Meet_env.final_typing_env env_a in
      let tenv_b := Meet_env.final_typing_env env_b in
      let* result_env :=
        join mh_rec join_scope
          (Meet_env.with_names_to_avoid initial_env
             (Meet_env.names_to_avoid env_b))
          initial_tenv [tenv_a; tenv_b]
      in
      let* when_a_level := Typing_env.cut tenv_a join_scope in
      let* when_b_level := Typing_env.cut tenv_b join_scope in
      let* result_env := add_defined_vars choices result_env when_a_level in
      let* result_env := add_defined_vars choices result_env when_b_level in
      let extensions :=
        if Typing_env_level.is_empty when_a_level
           && Typing_env_level.is_empty when_b_level
        then No_extensions
        else
          Ext (extension_of_level when_a_level)
            (extension_of_level when_b_level)
      in
      let env_extension_result : meet_return_value unit :=
        match extensions, extensions1, extensions2 with
        | No_extensions, No_extensions, No_extensions => Both_inputs
        | No_extensions, No_extensions, Ext _ _ => Left_input
        | No_extensions, Ext _ _, No_extensions => Right_input
        | (No_extensions | Ext _ _), _, _ => New_result tt
        end
      in
      Some
        (Meet_result.Ok
           (combine_meet_return_values
              (combine_meet_return_values a_result b_result (fun _ => tt))
              env_extension_result
              (fun _ =>
                 (extract_value a_result val_a1 val_a2,
                  extract_value b_result val_b1 val_b2, extensions)))
           result_env)
    end.
Proof. reflexivity. Qed.

Lemma add_extension_ok (env : Or_bottom.t Meet_env.t)
    (extension : option env_extension) (env' : Meet_env.t) :
  add_extension env extension = Some (Or_bottom.Ok env') ->
  exists env0 : Meet_env.t, env = Or_bottom.Ok env0 /\ st env0 env'.
Proof.
  unfold add_extension. intros H. destruct extension as [extension | ].
  - destruct env as [env0 | ]; [ | discriminate H ].
    exists env0.
    split; [ reflexivity | exact (add_env_extension_strict_steady _ _ _ H) ].
  - injection H as ->. exists env'. split; [ reflexivity | apply st_refl ].
Qed.

Lemma meet_side_ok {C : Type}
    (meet_c : Meet_env.t -> C -> C -> option (Meet_result.t C))
    (env : Or_bottom.t Meet_env.t) (val1 val2 : C) (r : meet_return_value C)
    (env' : Meet_env.t) :
  steady_meet meet_c ->
  meet_side meet_c env val1 val2 = Some (Meet_result.Ok r env') ->
  exists env0 : Meet_env.t, env = Or_bottom.Ok env0 /\ st env0 env'.
Proof.
  intros Hc H. unfold meet_side in H.
  destruct env as [env0 | ]; [ | discriminate H ].
  destruct (meet_c env0 val1 val2) as [[r0 | r0 env1] | ] eqn:Hmeet;
    try discriminate H.
  unfold Meet_env.final_typing_env_strict in H. injection H as _ <-.
  exists env0. split; [ reflexivity | exact (Hc _ _ _ _ _ Hmeet) ].
Qed.

(* An alternative: the two extensions are added and the two parts are
   met. *)
Lemma alternative_keeps {C : Type}
    (meet_c : Meet_env.t -> C -> C -> option (Meet_result.t C))
    (env0 env' : Meet_env.t) (extension1 extension2 : option env_extension)
    (env1 env2 : Or_bottom.t Meet_env.t) (val1 val2 : C)
    (r : meet_return_value C) :
  steady_meet meet_c ->
  add_extension (Or_bottom.Ok env0) extension1 = Some env1 ->
  add_extension env1 extension2 = Some env2 ->
  meet_side meet_c env2 val1 val2 = Some (Meet_result.Ok r env') ->
  st env0 env'.
Proof.
  intros Hc H1 H2 H3.
  destruct (meet_side_ok meet_c env2 val1 val2 r env' Hc H3)
    as (e2 & -> & Hst3).
  destruct (add_extension_ok env1 extension2 e2 H2) as (e1 & -> & Hst2).
  destruct (add_extension_ok _ extension1 e1 H1) as (e0 & Heq & Hst1).
  injection Heq as <-.
  exact (st_trans _ _ _ Hst1 (st_trans _ _ _ Hst2 Hst3)).
Qed.

Lemma direct_return_keeps {X : Type} (join_scope : Scope.t)
    (initial_env scoped_env env' : Meet_env.t)
    (result r : meet_return_value X) :
  defined_known (Meet_env.typing_env initial_env) ->
  R (Meet_env.typing_env initial_env) (Meet_env.typing_env scoped_env) ->
  direct_return join_scope initial_env result scoped_env
  = Some (Meet_result.Ok r env') ->
  st initial_env env'.
Proof.
  intros Hknown Hscoped H. unfold direct_return in H.
  destruct (Typing_env.cut (Meet_env.typing_env scoped_env) join_scope)
    as [level | ] eqn:Hcut; [ | discriminate H ].
  destruct (add_defined_vars choices _ level) as [env1 | ] eqn:Hadd;
    [ | discriminate H ].
  cbv zeta in H.
  destruct (Meet_env.add_env_extension_strict env1 (extension_of_level level)
              mh_rec) as [[env2 | ] | ] eqn:Hext; try discriminate H.
  injection H as _ <-.
  assert (Hlevel :
    forall x : variable,
      is_bound x (Typing_env_level.defined_vars level) = true ->
      Typing_env.mem None (Meet_env.typing_env initial_env) (Name_var x)
      = true).
  { intros x Hx.
    exact (cut_variables_known_to_base _ _ join_scope level x Hknown Hscoped
             Hcut Hx). }
  destruct (add_defined_vars_within (Meet_env.typing_env initial_env) _ env1
              level Hadd Hlevel (within_itself initial_env)) as [Hbase _].
  exact (R_trans _ _ _ Hbase (add_env_extension_strict_steady _ _ _ Hext)).
Qed.

Lemma meet_disjunction_keeps {A B : Type}
    (meet_a : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (meet_b : Meet_env.t -> B -> B -> option (Meet_result.t B))
    (bottom_a : unit -> A) (bottom_b : unit -> B) :
  steady_meet meet_a ->
  steady_meet meet_b ->
  forall (initial_env env' : Meet_env.t) (val_a1 : A) (val_b1 : B)
    (extensions1 : variant_extensions) (val_a2 : A) (val_b2 : B)
    (extensions2 : variant_extensions)
    (r : meet_return_value (A * B * variant_extensions)),
    meet_disjunction join choices mh_rec meet_a meet_b bottom_a bottom_b
      initial_env val_a1 val_b1 extensions1 val_a2 val_b2 extensions2
    = Some (Meet_result.Ok r env') ->
    st initial_env env'.
Proof.
  intros Ha Hb initial_env env' val_a1 val_b1 extensions1 val_a2 val_b2
    extensions2 r H.
  unfold st. apply R_assume. intros Hknown.
  rewrite meet_disjunction_made in H. unfold Meet_env.enter_scope in H.
  cbv beta iota zeta in H.
  destruct (add_extension (Or_bottom.Ok _) (extension_when_a extensions1))
    as [env_a1 | ] eqn:Ha1; [ | discriminate H ].
  destruct (add_extension env_a1 (extension_when_a extensions2))
    as [env_a2 | ] eqn:Ha2; [ | discriminate H ].
  destruct (meet_side meet_a env_a2 val_a1 val_a2) as [a_result | ] eqn:Ha3;
    [ | discriminate H ].
  destruct (add_extension (Or_bottom.Ok _) (extension_when_b extensions1))
    as [env_b1 | ] eqn:Hb1; [ | discriminate H ].
  destruct (add_extension env_b1 (extension_when_b extensions2))
    as [env_b2 | ] eqn:Hb2; [ | discriminate H ].
  destruct (meet_side meet_b env_b2 val_b1 val_b2) as [b_result | ] eqn:Hb3;
    [ | discriminate H ].
  (* An alternative that is left has the relation from the first
     environment. *)
  assert (Hleft_a :
    forall (ra : meet_return_value A) (env_a : Meet_env.t),
      a_result = Meet_result.Ok ra env_a ->
      R (Meet_env.typing_env initial_env) (Meet_env.typing_env env_a)).
  { intros ra env_a ->.
    exact (R_trans _ _ _ (R_increment_scope _)
             (alternative_keeps meet_a _ env_a _ _ _ _ _ _ ra Ha Ha1 Ha2
                Ha3)). }
  assert (Hleft_b :
    forall (rb : meet_return_value B) (env_b : Meet_env.t),
      b_result = Meet_result.Ok rb env_b ->
      R (Meet_env.typing_env initial_env) (Meet_env.typing_env env_b)).
  { intros rb env_b ->.
    refine (R_trans _ _ _ (R_increment_scope _) _).
    pose proof (alternative_keeps meet_b _ env_b _ _ _ _ _ _ rb Hb Hb1 Hb2
                  Hb3) as Hst.
    destruct a_result as [ra | ra env_a]; exact Hst. }
  destruct a_result as [ra | ra env_a], b_result as [rb | rb env_b];
    cbv beta iota in H.
  - discriminate H.
  - exact (direct_return_keeps _ initial_env env_b env' _ r Hknown
             (Hleft_b rb env_b eq_refl) H).
  - exact (direct_return_keeps _ initial_env env_a env' _ r Hknown
             (Hleft_a ra env_a eq_refl) H).
  - destruct (join mh_rec _ _ _ _) as [result_env | ] eqn:Hjoin;
      [ | discriminate H ].
    destruct (Typing_env.cut (Meet_env.final_typing_env env_a) _)
      as [level_a | ] eqn:Hcut_a; [ | discriminate H ].
    destruct (Typing_env.cut (Meet_env.final_typing_env env_b) _)
      as [level_b | ] eqn:Hcut_b; [ | discriminate H ].
    destruct (add_defined_vars choices result_env level_a)
      as [result_env1 | ] eqn:Hadd_a; [ | discriminate H ].
    destruct (add_defined_vars choices result_env1 level_b)
      as [result_env2 | ] eqn:Hadd_b; [ | discriminate H ].
    injection H as _ <-.
    assert (Hwithin0 : within (Meet_env.typing_env initial_env) result_env).
    { apply (fun Hfirst Hjoined =>
               join_keeps _ _ _ _ _ Hfirst Hjoined Hjoin).
      - exact Hknown.
      - intros scoped_env [<- | [<- | []]].
        + exact (Hleft_a ra env_a eq_refl).
        + exact (Hleft_b rb env_b eq_refl). }
    assert (Hwithin1 : within (Meet_env.typing_env initial_env) result_env1).
    { refine (add_defined_vars_within _ _ _ level_a Hadd_a _ Hwithin0).
      intros x Hx.
      exact (cut_variables_known_to_base _ _ _ level_a x Hknown
               (Hleft_a ra env_a eq_refl) Hcut_a Hx). }
    refine (proj1 (add_defined_vars_within _ _ _ level_b Hadd_b _ Hwithin1)).
    intros x Hx.
    exact (cut_variables_known_to_base _ _ _ level_b x Hknown
             (Hleft_b rb env_b eq_refl) Hcut_b Hx).
Qed.

(* ---------------------------------------------------------------- *)
(* [meet_row_like]                                                   *)
(* ---------------------------------------------------------------- *)

Lemma in_bound {X : Type} (x : positive) (a : X) (m : finite_map X) :
  In (x, a) m -> is_bound x m = true.
Proof.
  induction m as [ | [y b] m IH]; intros Hin; [ destruct Hin | ].
  unfold is_bound. cbn [lookup]. destruct (Pos.eqb_spec x y) as [-> | Hne];
    [ reflexivity | ].
  destruct Hin as [Heq | Hin]; [ injection Heq as <- _; contradiction | ].
  exact (IH Hin).
Qed.

Lemma union_extra_variables_in :
  forall (vars extra extra' : list (variable * flambda_kind)) (x : variable)
    (k : flambda_kind),
    union_extra_variables extra vars = Some extra' ->
    In (x, k) extra' ->
    In (x, k) extra \/ In (x, k) vars.
Proof.
  induction vars as [ | [var kind] vars IH]; intros extra extra' x k Hunion Hin.
  - injection Hunion as <-. left. exact Hin.
  - cbn [union_extra_variables] in Hunion.
    destruct (lookup var extra) as [kind' | ].
    + destruct (kind_eqb kind kind'); [ | discriminate Hunion ].
      destruct (IH extra extra' x k Hunion Hin) as [H | H];
        [ left; exact H | right; right; exact H ].
    + destruct (IH _ extra' x k Hunion Hin) as [H | H];
        [ | right; right; exact H ].
      apply in_app_or in H. destruct H as [H | [H | []]];
        [ left; exact H | right; left; exact H ].
Qed.

(* [base] knows every extra variable of the state. *)
Definition extra_known (base : Typing_env.t) (state : row_like_state)
    : Prop :=
  forall (x : variable) (k : flambda_kind),
    In (x, k) (extra_variables state) ->
    Typing_env.mem None base (Name_var x) = true.

Lemma update_refs_extra {X : Type} (r : meet_return_value X)
    (state : row_like_state) :
  extra_variables (update_refs r state) = extra_variables state.
Proof. destruct r; reflexivity. Qed.

(* [base] has the relation to every environment that the state keeps
   for the join. *)
Definition envs_related (base : Typing_env.t) (state : row_like_state)
    : Prop :=
  forall (scoped_envs : list Typing_env.t) (scoped_env : Typing_env.t),
    result_env state = Some scoped_envs ->
    In scoped_env scoped_envs ->
    R base scoped_env.

(* What the walk over the rows keeps of its state. *)
Definition row_known (base : Typing_env.t) (state : row_like_state) : Prop :=
  extra_known base state /\ envs_related base state.

Lemma update_refs_known {X : Type} (base : Typing_env.t)
    (r : meet_return_value X) (state : row_like_state) :
  row_known base state -> row_known base (update_refs r state).
Proof. destruct r; intros H; exact H. Qed.

Section Row_like_kept.

Context {lattice shape maps_to row_tag known : Type}.

Let case : Type := row_like_case lattice shape maps_to env_extension.

Variable meet_maps_to :
  Meet_env.t -> maps_to -> maps_to -> option (Meet_result.t maps_to).
Variable equal_index : lattice -> lattice -> bool.
Variable subset_index : lattice -> lattice -> bool.
Variable union_index : lattice -> lattice -> lattice.
Variable meet_shape : shape -> shape -> Or_bottom.t shape.
Variable is_empty_map_known : known -> bool.
Variable get_singleton_map_known : known -> option (row_tag * case).
Variable merge_map_known :
  (row_tag -> option (Or_unknown.t case) -> option (Or_unknown.t case) ->
   row_like_state -> option (option (Or_unknown.t case) * row_like_state)) ->
  known -> known -> row_like_state -> option (known * row_like_state).

(* The local functions of [meet_row_like]. *)

Definition row_add_extra (common_scope : Scope.t) (scoped_env : Typing_env.t)
    (state : row_like_state) : option (env_extension * row_like_state) :=
  let* level := Typing_env.cut scoped_env common_scope in
  let* extra :=
    union_extra_variables (extra_variables state)
      (rev (Typing_env_level.defined_variables_with_kinds level))
  in
  Some
    (extension_of_level level,
     {| extra_variables := extra;
        result_env := result_env state;
        result_is_t1 := result_is_t1 state;
        result_is_t2 := result_is_t2 state;
        avoid := avoid state |}).

Definition row_extract_and_join (common_scope : Scope.t)
    (initial_env : Meet_env.t) (initial_tenv : Typing_env.t)
    (scoped_envs : list Typing_env.t) (state : row_like_state)
    : option Meet_env.t :=
  let* result_env :=
    join mh_rec common_scope
      (Meet_env.with_names_to_avoid initial_env (avoid state))
      initial_tenv scoped_envs
  in
  List.fold_left
    (fun env binding =>
       let* env := env in
       define_in_types choices env (fst binding) (snd binding))
    (extra_variables state) (Some result_env).

Definition row_need_join (known1 known2 : known)
    (other1 other2 : Or_bottom.t case) : bool :=
  match
    other1, get_singleton_map_known known1, other2,
    get_singleton_map_known known2
  with
  | Or_bottom.Bottom, Some _, _, _ | _, _, Or_bottom.Bottom, Some _ => false
  | (Or_bottom.Ok _ | Or_bottom.Bottom), _,
    (Or_bottom.Ok _ | Or_bottom.Bottom), _ =>
    if is_empty_map_known known1 && is_empty_map_known known2
    then false
    else true
  end.

Definition row_join_result_env (need_join : bool) (scoped_env : Typing_env.t)
    (names : list variable) (state : row_like_state)
    : option row_like_state :=
  let* new_result_env :=
    match result_env state with
    | None => Some [scoped_env]
    | Some other_envs =>
      if need_join then Some (scoped_env :: other_envs) else None
    end
  in
  Some
    {| extra_variables := extra_variables state;
       result_env := Some new_result_env;
       result_is_t1 := result_is_t1 state;
       result_is_t2 := result_is_t2 state;
       avoid := names |}.

Definition row_meet_index (env : Meet_env.t)
    (i1 i2 : row_like_index lattice shape)
    : Meet_result.t (row_like_index lattice shape) :=
  match meet_shape (index_shape i1) (index_shape i2) with
  | Or_bottom.Bottom => Meet_result.Bottom (New_result tt)
  | Or_bottom.Ok shape =>
    match index_domain i1, index_domain i2 with
    | Row_like_index_domain.Known i1', Row_like_index_domain.Known i2' =>
      if equal_index i1' i2'
      then Meet_result.Ok Both_inputs env
      else Meet_result.Bottom (New_result tt)
    | Row_like_index_domain.Known known,
      Row_like_index_domain.At_least at_least =>
      if subset_index at_least known
      then Meet_result.Ok Left_input env
      else Meet_result.Bottom (New_result tt)
    | Row_like_index_domain.At_least at_least,
      Row_like_index_domain.Known known =>
      if subset_index at_least known
      then Meet_result.Ok Right_input env
      else Meet_result.Bottom (New_result tt)
    | Row_like_index_domain.At_least i1',
      Row_like_index_domain.At_least i2' =>
      if subset_index i1' i2'
      then
        if subset_index i2' i1'
        then Meet_result.Ok Both_inputs env
        else Meet_result.Ok Right_input env
      else if subset_index i2' i1'
      then Meet_result.Ok Left_input env
      else
        let domain :=
          Row_like_index_domain.At_least (union_index i1' i2')
        in
        Meet_result.Ok (New_result (Row_like_index domain shape)) env
    end
  end.

Definition row_bottom_case {X : Type} (r : meet_return_value X)
    (state : row_like_state)
    : option (option (Or_unknown.t case) * row_like_state) :=
  Some (None, update_refs r state).

Definition row_add_case_extension (base_env : Meet_env.t)
    (extension : env_extension) (state : row_like_state)
    : option (Or_bottom.t Meet_env.t) :=
  let* added :=
    Meet_env.add_env_extension_strict
      (Meet_env.with_names_to_avoid base_env (avoid state))
      extension mh_rec
  in
  match added with
  | Or_bottom.Bottom => Some Or_bottom.Bottom
  | Or_bottom.Ok env =>
    match Meet_env.final_typing_env_strict env with
    | Or_bottom.Bottom => Some Or_bottom.Bottom
    | Or_bottom.Ok _ => Some (Or_bottom.Ok env)
    end
  end.

Definition row_meet_case (common_scope : Scope.t) (need_join : bool)
    (env : Meet_env.t) (case1 case2 : case) (state : row_like_state)
    : option (option (Or_unknown.t case) * row_like_state) :=
  let env := Meet_env.with_names_to_avoid env (avoid state) in
  match row_meet_index env (case_index case1) (case_index case2) with
  | Meet_result.Bottom r => row_bottom_case r state
  | Meet_result.Ok index_result env =>
    let* maps_to :=
      meet_maps_to env (case_maps_to case1) (case_maps_to case2)
    in
    match maps_to with
    | Meet_result.Bottom r => row_bottom_case r state
    | Meet_result.Ok maps_to_result env =>
      let* env :=
        Meet_env.add_env_extension_strict env (case_env_extension case1)
          mh_rec
      in
      let* env :=
        match env with
        | Or_bottom.Bottom => Some Or_bottom.Bottom
        | Or_bottom.Ok env =>
          Meet_env.add_env_extension_strict env (case_env_extension case2)
            mh_rec
        end
      in
      let env :=
        match env with
        | Or_bottom.Bottom => Or_bottom.Bottom
        | Or_bottom.Ok env =>
          match Meet_env.final_typing_env_strict env with
          | Or_bottom.Bottom => Or_bottom.Bottom
          | Or_bottom.Ok _ => Or_bottom.Ok env
          end
        end
      in
      match env with
      | Or_bottom.Bottom => row_bottom_case (@New_result unit tt) state
      | Or_bottom.Ok env =>
        let tenv := Meet_env.final_typing_env env in
        let* state :=
          row_join_result_env need_join tenv (Meet_env.names_to_avoid env)
            state
        in
        let state := update_refs index_result state in
        let state := update_refs maps_to_result state in
        let index :=
          extract_value index_result (case_index case1) (case_index case2)
        in
        let maps_to :=
          extract_value maps_to_result (case_maps_to case1)
            (case_maps_to case2)
        in
        let* '(env_extension, state) :=
          if need_join
          then row_add_extra common_scope tenv state
          else if lift_variables_of_single_case choices
          then
            let* '(_, state) := row_add_extra common_scope tenv state in
            Some (empty_env_extension, state)
          else Some (empty_env_extension, state)
        in
        let state :=
          match env_extension with
          | Env_extension [] => state
          | Env_extension (_ :: _) => not_t1 (not_t2 state)
          end
        in
        let case := Row_like_case maps_to index env_extension in
        Some (Some (Or_unknown.Known case), state)
      end
    end
  end.

Definition row_meet_case_with_unknown (base_env : Meet_env.t)
    (need_join : bool) (other_case : case)
    (change : row_like_state -> row_like_state) (state : row_like_state)
    : option (option (Or_unknown.t case) * row_like_state) :=
  let* env :=
    row_add_case_extension base_env (case_env_extension other_case) state
  in
  match env with
  | Or_bottom.Bottom => Some (None, state)
  | Or_bottom.Ok env =>
    let* state :=
      row_join_result_env need_join (Meet_env.final_typing_env env)
        (Meet_env.names_to_avoid env) state
    in
    Some (Some (Or_unknown.Known other_case), change state)
  end.

Definition row_meet_knowns (common_scope : Scope.t) (need_join : bool)
    (base_env : Meet_env.t) (base_tenv : Typing_env.t)
    (other1 other2 : Or_bottom.t case)
    (case1 case2 : option (Or_unknown.t case)) (state : row_like_state)
    : option (option (Or_unknown.t case) * row_like_state) :=
  match case1, case2 with
  | None, None => Some (None, state)
  | Some case1, None =>
    match other2 with
    | Or_bottom.Bottom => Some (None, not_t1 state)
    | Or_bottom.Ok other_case =>
      match case1 with
      | Or_unknown.Unknown =>
        row_meet_case_with_unknown base_env need_join other_case
          (fun state => not_t1 (not_t2 state))
          state
      | Or_unknown.Known case1 =>
        row_meet_case common_scope need_join base_env case1 other_case state
      end
    end
  | None, Some case2 =>
    match other1 with
    | Or_bottom.Bottom => Some (None, not_t2 state)
    | Or_bottom.Ok other_case =>
      match case2 with
      | Or_unknown.Unknown =>
        row_meet_case_with_unknown base_env need_join other_case
          (fun state => not_t1 (not_t2 state))
          state
      | Or_unknown.Known case2 =>
        row_meet_case common_scope need_join base_env other_case case2 state
      end
    end
  | Some case1, Some case2 =>
    match case1, case2 with
    | Or_unknown.Unknown, Or_unknown.Unknown =>
      let* state :=
        row_join_result_env need_join base_tenv (avoid state) state
      in
      Some (Some Or_unknown.Unknown, state)
    | Or_unknown.Known case, Or_unknown.Unknown =>
      row_meet_case_with_unknown base_env need_join case not_t2 state
    | Or_unknown.Unknown, Or_unknown.Known case =>
      row_meet_case_with_unknown base_env need_join case not_t1 state
    | Or_unknown.Known case1, Or_unknown.Known case2 =>
      row_meet_case common_scope need_join base_env case1 case2 state
    end
  end.

(* [meet_row_like] is made of them. *)
Lemma meet_row_like_made (initial_env : Meet_env.t) (known1 known2 : known)
    (other1 other2 : Or_bottom.t case) :
  meet_row_like join choices mh_rec meet_maps_to equal_index subset_index
    union_index meet_shape is_empty_map_known get_singleton_map_known
    merge_map_known initial_env known1 known2 other1 other2
  = let '(common_scope, initial_tenv, base_env) :=
      Meet_env.enter_scope initial_env
    in
    let base_tenv := Meet_env.final_typing_env base_env in
    let need_join := row_need_join known1 known2 other1 other2 in
    let state :=
      {| extra_variables := [];
         result_env := None;
         result_is_t1 := true;
         result_is_t2 := true;
         avoid := Meet_env.names_to_avoid base_env |}
    in
    let* '(known, state) :=
      merge_map_known
        (fun _tag case1 case2 =>
           row_meet_knowns common_scope need_join base_env base_tenv other1
             other2 case1 case2)
        known1 known2 state
    in
    let* '(other, state) :=
      match other1, other2 with
      | Or_bottom.Bottom, Or_bottom.Bottom => Some (Or_bottom.Bottom, state)
      | Or_bottom.Bottom, _ => Some (Or_bottom.Bottom, not_t2 state)
      | _, Or_bottom.Bottom => Some (Or_bottom.Bottom, not_t1 state)
      | Or_bottom.Ok other1, Or_bottom.Ok other2 =>
        let* '(other, state) :=
          row_meet_case common_scope need_join base_env other1 other2 state
        in
        match other with
        | None => Some (Or_bottom.Bottom, state)
        | Some Or_unknown.Unknown => None
        | Some (Or_unknown.Known r) => Some (Or_bottom.Ok r, state)
        end
      end
    in
    if is_empty_map_known known
       && match other with
          | Or_bottom.Bottom => true
          | Or_bottom.Ok _ => false
          end
    then Some (Meet_result.Bottom (New_result tt))
    else
      let* env :=
        match result_env state with
        | None => Some Or_bottom.Bottom
        | Some scoped_envs =>
          let* env :=
            row_extract_and_join common_scope initial_env initial_tenv
              scoped_envs state
          in
          Some (Or_bottom.Ok env)
        end
      in
      let match_with_input {X : Type} (v : X) : meet_return_value X :=
        match result_is_t1 state, result_is_t2 state with
        | true, true => Both_inputs
        | true, false => Left_input
        | false, true => Right_input
        | false, false => New_result v
        end
      in
      match env with
      | Or_bottom.Bottom => Some (Meet_result.Bottom (match_with_input tt))
      | Or_bottom.Ok env =>
        Some (Meet_result.Ok (match_with_input (known, other)) env)
      end.
Proof. reflexivity. Qed.

Hypothesis meet_maps_to_keeps : steady_meet meet_maps_to.

(* The merge of the cases keeps what the meet of each case keeps. *)
Hypothesis merge_keeps :
  forall (invariant : row_like_state -> Prop)
    (merge_case :
      row_tag -> option (Or_unknown.t case) -> option (Or_unknown.t case) ->
      row_like_state -> option (option (Or_unknown.t case) * row_like_state)),
    (forall (tag : row_tag) (case1 case2 : option (Or_unknown.t case))
       (state state' : row_like_state)
       (result : option (Or_unknown.t case)),
       invariant state ->
       merge_case tag case1 case2 state = Some (result, state') ->
       invariant state') ->
    forall (known1 known2 known' : known) (state state' : row_like_state),
      invariant state ->
      merge_map_known merge_case known1 known2 state = Some (known', state') ->
      invariant state'.

Lemma row_meet_index_ok (env env' : Meet_env.t)
    (i1 i2 : row_like_index lattice shape)
    (r : meet_return_value (row_like_index lattice shape)) :
  row_meet_index env i1 i2 = Meet_result.Ok r env' -> env' = env.
Proof.
  unfold row_meet_index. cbv zeta.
  destruct (meet_shape (index_shape i1) (index_shape i2));
    [ | intros H; discriminate H ].
  destruct (index_domain i1), (index_domain i2);
    repeat match goal with
           | |- (if ?c then _ else _) = _ -> _ => destruct c
           end;
    intros H; try discriminate H; injection H as _ <-; reflexivity.
Qed.

Lemma row_join_result_env_extra (need_join : bool) (tenv : Typing_env.t)
    (names : list variable) (state state' : row_like_state) :
  row_join_result_env need_join tenv names state = Some state' ->
  extra_variables state' = extra_variables state.
Proof.
  unfold row_join_result_env. intros H.
  destruct (result_env state) as [other_envs | ];
    [ destruct need_join; [ | discriminate H ] | ];
    injection H as <-; reflexivity.
Qed.

(* An environment that has the relation from [base] is kept for the
   join. *)
Lemma row_join_result_env_known (base : Typing_env.t) (need_join : bool)
    (tenv : Typing_env.t) (names : list variable)
    (state state' : row_like_state) :
  R base tenv ->
  row_known base state ->
  row_join_result_env need_join tenv names state = Some state' ->
  row_known base state'.
Proof.
  intros HR [Hextra Henvs] H. split.
  - unfold extra_known.
    rewrite (row_join_result_env_extra _ _ _ _ _ H). exact Hextra.
  - unfold row_join_result_env in H.
    intros scoped_envs scoped_env Hresult Hin.
    destruct (result_env state) as [other_envs | ] eqn:Hother;
      [ destruct need_join; [ | discriminate H ] | ];
      injection H as <-; cbn [result_env] in Hresult;
      injection Hresult as <-.
    + destruct Hin as [<- | Hin];
        [ exact HR | exact (Henvs other_envs scoped_env Hother Hin) ].
    + destruct Hin as [<- | []]. exact HR.
Qed.

Lemma row_add_extra_known (base tenv : Typing_env.t) (common_scope : Scope.t)
    (state state' : row_like_state) (extension : env_extension) :
  defined_known base ->
  R base tenv ->
  row_known base state ->
  row_add_extra common_scope tenv state = Some (extension, state') ->
  row_known base state'.
Proof.
  intros Hknown HR [Hstate Henvs] H. unfold row_add_extra in H.
  destruct (Typing_env.cut tenv common_scope) as [level | ] eqn:Hcut;
    [ | discriminate H ].
  destruct (union_extra_variables _ _) as [extra | ] eqn:Hunion;
    [ | discriminate H ].
  injection H as _ <-. split; [ | exact Henvs ].
  intros x k Hin. cbn [extra_variables] in Hin.
  destruct (union_extra_variables_in _ _ _ x k Hunion Hin) as [Hold | Hnew].
  - exact (Hstate x k Hold).
  - apply (proj2 (in_rev _ _)) in Hnew.
    exact (cut_variables_known_to_base base tenv common_scope level x Hknown
             HR Hcut (in_bound x k _ Hnew)).
Qed.

Ltac bottom_case H Hstate :=
  cbv beta iota in H; unfold row_bottom_case in H; injection H as _ <-;
  first [ exact Hstate | exact (update_refs_known _ _ _ Hstate) ].

Lemma row_meet_case_known (base : Typing_env.t) (common_scope : Scope.t)
    (need_join : bool) (env : Meet_env.t) (case1 case2 : case)
    (state state' : row_like_state) (result : option (Or_unknown.t case)) :
  defined_known base ->
  R base (Meet_env.typing_env env) ->
  row_known base state ->
  row_meet_case common_scope need_join env case1 case2 state
  = Some (result, state') ->
  row_known base state'.
Proof.
  intros Hknown HR Hstate H. unfold row_meet_case in H. cbv zeta in H.
  destruct (row_meet_index _ (case_index case1) (case_index case2))
    as [ri | ri env0] eqn:Hindex; [ bottom_case H Hstate | ].
  apply row_meet_index_ok in Hindex. subst env0.
  destruct (meet_maps_to _ (case_maps_to case1) (case_maps_to case2))
    as [[rm | rm env1] | ] eqn:Hmaps; try discriminate H;
    [ bottom_case H Hstate | ].
  pose proof (R_trans _ _ _ HR (meet_maps_to_keeps _ _ _ _ _ Hmaps)) as HR1.
  destruct (Meet_env.add_env_extension_strict env1 (case_env_extension case1)
              mh_rec) as [[env2 | ] | ] eqn:Hext1; try discriminate H;
    [ | bottom_case H Hstate ].
  pose proof (R_trans _ _ _ HR1 (add_env_extension_strict_steady _ _ _ Hext1))
    as HR2.
  destruct (Meet_env.add_env_extension_strict env2 (case_env_extension case2)
              mh_rec) as [[env3 | ] | ] eqn:Hext2; try discriminate H;
    [ | bottom_case H Hstate ].
  pose proof (R_trans _ _ _ HR2 (add_env_extension_strict_steady _ _ _ Hext2))
    as HR3.
  unfold Meet_env.final_typing_env_strict in H. cbv beta iota in H.
  destruct (row_join_result_env need_join _ _ state) as [state1 | ]
    eqn:Hjoined; [ | discriminate H ].
  assert (Hstate1 :
    row_known base (update_refs rm (update_refs ri state1))).
  { apply update_refs_known. apply update_refs_known.
    exact (row_join_result_env_known base _ _ _ _ _ HR3 Hstate Hjoined). }
  assert (Hextra :
    forall (extension : env_extension) (state2 : row_like_state),
      row_add_extra common_scope (Meet_env.final_typing_env env3)
        (update_refs rm (update_refs ri state1))
      = Some (extension, state2) ->
      row_known base state2).
  { intros extension state2 Hadd.
    exact (row_add_extra_known base _ common_scope _ state2 extension Hknown
             HR3 Hstate1 Hadd). }
  destruct need_join.
  - destruct (row_add_extra common_scope _ _) as [[extension state2] | ]
      eqn:Hadd; [ | discriminate H ].
    injection H as _ <-.
    destruct extension as [[ | equation equations]];
      exact (Hextra _ state2 eq_refl).
  - destruct (lift_variables_of_single_case choices).
    + destruct (row_add_extra common_scope _ _) as [[extension state2] | ]
        eqn:Hadd; [ | discriminate H ].
      injection H as _ <-. exact (Hextra _ state2 eq_refl).
    + injection H as _ <-. exact Hstate1.
Qed.

Lemma row_meet_case_with_unknown_known (base : Typing_env.t)
    (base_env : Meet_env.t) (need_join : bool) (other_case : case)
    (change : row_like_state -> row_like_state)
    (state state' : row_like_state) (result : option (Or_unknown.t case)) :
  (forall s : row_like_state, row_known base s -> row_known base (change s)) ->
  R base (Meet_env.typing_env base_env) ->
  row_known base state ->
  row_meet_case_with_unknown base_env need_join other_case change state
  = Some (result, state') ->
  row_known base state'.
Proof.
  intros Hchange HR Hstate H. unfold row_meet_case_with_unknown in H.
  destruct (row_add_case_extension base_env _ state) as [[env | ] | ]
    eqn:Hadded; try discriminate H.
  - destruct (row_join_result_env need_join _ _ state) as [state1 | ]
      eqn:Hjoined; [ | discriminate H ].
    injection H as _ <-. apply Hchange.
    refine (row_join_result_env_known base _ _ _ _ _ _ Hstate Hjoined).
    unfold row_add_case_extension in Hadded.
    destruct (Meet_env.add_env_extension_strict _ _ mh_rec)
      as [[env0 | ] | ] eqn:Hext; try discriminate Hadded.
    unfold Meet_env.final_typing_env_strict in Hadded.
    injection Hadded as <-.
    exact (R_trans _ _ _ HR (add_env_extension_strict_steady _ _ _ Hext)).
  - injection H as _ <-. exact Hstate.
Qed.

Lemma row_meet_knowns_known (base : Typing_env.t) (common_scope : Scope.t)
    (need_join : bool) (base_env : Meet_env.t) (base_tenv : Typing_env.t)
    (other1 other2 : Or_bottom.t case)
    (case1 case2 : option (Or_unknown.t case))
    (state state' : row_like_state) (result : option (Or_unknown.t case)) :
  defined_known base ->
  R base (Meet_env.typing_env base_env) ->
  R base base_tenv ->
  row_known base state ->
  row_meet_knowns common_scope need_join base_env base_tenv other1 other2
    case1 case2 state
  = Some (result, state') ->
  row_known base state'.
Proof.
  intros Hknown HR HRt Hstate H. unfold row_meet_knowns in H.
  assert (Hcase :
    forall (c1 c2 : case) (s' : row_like_state)
      (res : option (Or_unknown.t case)),
      row_meet_case common_scope need_join base_env c1 c2 state
      = Some (res, s') ->
      row_known base s').
  { intros c1 c2 s' res Hc.
    exact (row_meet_case_known base common_scope need_join base_env c1 c2
             state s' res Hknown HR Hstate Hc). }
  assert (Hunknown :
    forall (c : case) (change : row_like_state -> row_like_state)
      (s' : row_like_state) (res : option (Or_unknown.t case)),
      (forall s : row_like_state,
         row_known base s -> row_known base (change s)) ->
      row_meet_case_with_unknown base_env need_join c change state
      = Some (res, s') ->
      row_known base s').
  { intros c change s' res Hchange Hc.
    exact (row_meet_case_with_unknown_known base base_env need_join c change
             state s' res Hchange HR Hstate Hc). }
  destruct case1 as [[c1 | ] | ], case2 as [[c2 | ] | ].
  - exact (Hcase _ _ _ _ H).
  - refine (Hunknown _ _ _ _ _ H); intros s Hs; exact Hs.
  - destruct other2 as [other_case | ].
    + exact (Hcase _ _ _ _ H).
    + injection H as _ <-. exact Hstate.
  - refine (Hunknown _ _ _ _ _ H); intros s Hs; exact Hs.
  - destruct (row_join_result_env need_join base_tenv _ state)
      as [state1 | ] eqn:Hjoined; [ | discriminate H ].
    injection H as _ <-.
    exact (row_join_result_env_known base _ _ _ _ _ HRt Hstate Hjoined).
  - destruct other2 as [other_case | ].
    + refine (Hunknown _ _ _ _ _ H); intros s Hs; exact Hs.
    + injection H as _ <-. exact Hstate.
  - destruct other1 as [other_case | ].
    + exact (Hcase _ _ _ _ H).
    + injection H as _ <-. exact Hstate.
  - destruct other1 as [other_case | ].
    + refine (Hunknown _ _ _ _ _ H); intros s Hs; exact Hs.
    + injection H as _ <-. exact Hstate.
  - injection H as _ <-. exact Hstate.
Qed.

Lemma fold_invariant_in {X Y : Type} (invariant : X -> Prop)
    (f : X -> Y -> X) :
  forall (l : list Y) (x : X),
    invariant x ->
    (forall (x0 : X) (y : Y), In y l -> invariant x0 -> invariant (f x0 y)) ->
    invariant (List.fold_left f l x).
Proof.
  induction l as [ | y l IH]; intros x Hx Hstep; [ exact Hx | ].
  cbn [List.fold_left]. apply IH.
  - exact (Hstep x y (or_introl eq_refl) Hx).
  - intros x0 y0 Hin Hx0. exact (Hstep x0 y0 (or_intror Hin) Hx0).
Qed.

Lemma row_extract_and_join_keeps (common_scope : Scope.t)
    (initial_env env' : Meet_env.t) (initial_tenv : Typing_env.t)
    (scoped_envs : list Typing_env.t) (state : row_like_state) :
  defined_known (Meet_env.typing_env initial_env) ->
  row_known (Meet_env.typing_env initial_env) state ->
  result_env state = Some scoped_envs ->
  row_extract_and_join common_scope initial_env initial_tenv scoped_envs state
  = Some env' ->
  st initial_env env'.
Proof.
  intros Hknown [Hstate Henvs] Hresult H. unfold row_extract_and_join in H.
  destruct (join mh_rec _ _ _ _) as [result_env0 | ] eqn:Hjoin;
    [ | discriminate H ].
  assert (Hwithin0 : within (Meet_env.typing_env initial_env) result_env0).
  { apply (fun Hfirst Hjoined => join_keeps _ _ _ _ _ Hfirst Hjoined Hjoin).
    - exact Hknown.
    - intros scoped_env Hin.
      exact (Henvs scoped_envs scoped_env Hresult Hin). }
  assert (Hfinal :
    match
      List.fold_left
        (fun env binding =>
           let* env := env in
           define_in_types choices env (fst binding) (snd binding))
        (extra_variables state) (Some result_env0)
    with
    | Some env1 => within (Meet_env.typing_env initial_env) env1
    | None => True
    end).
  { apply (fold_invariant_in
             (fun acc : option Meet_env.t =>
                match acc with
                | Some env1 => within (Meet_env.typing_env initial_env) env1
                | None => True
                end)); [ exact Hwithin0 | ].
    intros acc [x k] Hin Hacc. destruct acc as [env1 | ]; [ | exact I ].
    cbn [fst snd].
    destruct (define_in_types choices env1 x k) as [env2 | ] eqn:Hdefine;
      [ | exact I ].
    exact (define_in_types_within _ env1 env2 x k Hdefine (Hstate x k Hin)
             Hacc). }
  rewrite H in Hfinal. exact (proj1 Hfinal).
Qed.

Ltac row_tail H Hknown Hstate :=
  match type of H with
  | (if ?c then _ else _) = _ => destruct c; [ discriminate H | ]
  end;
  let Hresult := fresh "Hresult" in
  match type of H with
  | context [result_env ?s] =>
    destruct (result_env s) as [scoped_envs | ] eqn:Hresult;
      cbv beta iota in H; [ | discriminate H ]
  end;
  let Hextract := fresh "Hextract" in
  match type of H with
  | context [row_extract_and_join ?a ?b ?c ?d ?e] =>
    destruct (row_extract_and_join a b c d e) as [env0 | ] eqn:Hextract;
      cbv beta iota in H; [ | discriminate H ]
  end;
  injection H as _ <-;
  exact (row_extract_and_join_keeps _ _ _ _ _ _ Hknown Hstate Hresult
           Hextract).

Lemma meet_row_like_keeps (initial_env env' : Meet_env.t)
    (known1 known2 : known) (other1 other2 : Or_bottom.t case)
    (r : meet_return_value (known * Or_bottom.t case)) :
  meet_row_like join choices mh_rec meet_maps_to equal_index subset_index
    union_index meet_shape is_empty_map_known get_singleton_map_known
    merge_map_known initial_env known1 known2 other1 other2
  = Some (Meet_result.Ok r env') ->
  st initial_env env'.
Proof.
  intros H. unfold st. apply R_assume. intros Hknown.
  rewrite meet_row_like_made in H. unfold Meet_env.enter_scope in H.
  cbv beta iota zeta in H.
  destruct (merge_map_known _ known1 known2 _) as [[known' state1] | ]
    eqn:Hmerge; [ | discriminate H ].
  cbv beta iota in H.
  assert (HR :
    R (Meet_env.typing_env initial_env)
      (Typing_env.increment_scope (Meet_env.typing_env initial_env)))
    by apply R_increment_scope.
  assert (Hstate1 : row_known (Meet_env.typing_env initial_env) state1).
  { refine (merge_keeps (row_known (Meet_env.typing_env initial_env)) _ _
              known1 known2 known' _ state1 _ Hmerge).
    - intros tag case1 case2 state state' result Hstate Hcase.
      refine (row_meet_knowns_known _ _ _ _ _ _ _ _ _ _ _ _ Hknown _ _ Hstate
                Hcase); exact HR.
    - split; [ intros x k [] | ].
      intros scoped_envs scoped_env Hresult. cbn [result_env] in Hresult.
      discriminate Hresult. }
  destruct other1 as [o1 | ], other2 as [o2 | ]; cbv beta iota in H.
  - destruct (row_meet_case _ _ _ o1 o2 state1) as [[other state2] | ]
      eqn:Hother; [ | discriminate H ].
    assert (Hstate2 : row_known (Meet_env.typing_env initial_env) state2).
    { refine (row_meet_case_known _ _ _ _ _ _ _ _ _ Hknown _ Hstate1 Hother).
      exact HR. }
    destruct other as [[c | ] | ]; cbv beta iota in H; try discriminate H.
    + row_tail H Hknown Hstate2.
    + row_tail H Hknown Hstate2.
  - row_tail H Hknown Hstate1.
  - row_tail H Hknown Hstate1.
  - row_tail H Hknown Hstate1.
Qed.

End Row_like_kept.

(* ---------------------------------------------------------------- *)
(* The other meets                                                   *)
(* ---------------------------------------------------------------- *)

Lemma merge_fold_failing_keeps {K A B C S : Type} (eqb : K -> K -> bool)
    (keys : list K)
    (f : K -> option A -> option B -> S -> option (option C * S))
    (invariant : S -> Prop) :
  (forall (key : K) (a : option A) (b : option B) (s s' : S)
     (c : option C),
     invariant s -> f key a b s = Some (c, s') -> invariant s') ->
  forall (m1 : Keyed.finite_map K A) (m2 : Keyed.finite_map K B) (init s' : S)
    (out : Keyed.finite_map K C),
    invariant init ->
    merge_fold_failing eqb keys f m1 m2 init = Some (out, s') ->
    invariant s'.
Proof.
  intros Hstep m1 m2 init s' out Hinit H. unfold merge_fold_failing in H.
  match type of H with
  | (let '(_, _) := Keyed.merge_fold_on _ _ ?g _ _ _ in _) = _ =>
    assert (Hfinal :
      match snd (Keyed.merge_fold_on eqb keys g m1 m2 (Some init)) with
      | Some s => invariant s
      | None => True
      end)
  end.
  { unfold Keyed.merge_fold_on.
    apply (fold_invariant
             (fun acc : Keyed.finite_map K C * option S =>
                match snd acc with
                | Some s => invariant s
                | None => True
                end)); [ | exact Hinit ].
    intros [out0 state] key Hacc. cbn [snd] in Hacc |- *.
    destruct state as [s | ]; [ | exact I ].
    destruct (f key (Keyed.lookup eqb key m1) (Keyed.lookup eqb key m2) s)
      as [[c s1] | ] eqn:Hf; [ | exact I ].
    exact (Hstep _ _ _ _ _ _ Hacc Hf). }
  destruct (Keyed.merge_fold_on eqb keys _ m1 m2 (Some init))
    as [out0 state].
  destruct state as [s | ]; [ | discriminate H ].
  injection H as _ <-. exact Hfinal.
Qed.

Lemma meet_relation_keeps : steady_meet (meet_relation mh_rec).
Proof.
  intros env env' var1 var2 r H. unfold meet_relation in H.
  destruct var1 as [var1 | ], var2 as [var2 | ];
    try (injection H as _ <-; apply st_refl).
  destruct (Meet_env.add_alias env (Var var1) (Var var2) mh_rec)
    as [[env1 | ] | ] eqn:Halias; try discriminate H.
  injection H as _ <-. exact (add_alias_steady _ _ _ _ Halias).
Qed.

Lemma meet_function_type_keeps : steady_meet meet_function_type.
Proof.
  intros env env' func_type1 func_type2 r H. unfold meet_function_type in H.
  destruct func_type1 as [func_type1 | ], func_type2 as [func_type2 | ];
    try (injection H as _ <-; apply st_refl).
  destruct (meet_code_id env _ _) as [result | ] eqn:Hcode;
    [ | discriminate H ].
  injection H as H. destruct (map_result_ok _ result r env' H) as [r0 ->].
  exact (meet_code_id_steady _ _ _ _ _ Hcode).
Qed.

Lemma meet_array_of_types_keeps (env env' : Meet_env.t)
    (fields1 fields2 : list flambda_type) (length : nat)
    (r : meet_return_value (list flambda_type)) :
  meet_array_of_types mh_rec env fields1 fields2 length
  = Some (Meet_result.Ok r env') ->
  st env env'.
Proof.
  intros H. unfold meet_array_of_types in H.
  refine (meet_mapping_steady (meet mh_rec) _ env env' fields1 fields2 _ r
            meet_steady_of_types _ H).
  intros invariant step Hstep m1 m2 init Hinit. cbv beta.
  apply fold_invariant; [ | exact Hinit ].
  intros state i Hstate. apply Hstep. exact Hstate.
Qed.

Lemma meet_int_indexed_product_keeps :
  steady_meet (meet_int_indexed_product mh_rec).
Proof.
  intros env env' fields1 fields2 r H.
  exact (meet_array_of_types_keeps _ _ _ _ _ _ H).
Qed.

Lemma meet_closures_entry_keeps : steady_meet (meet_closures_entry mh_rec).
Proof.
  intros env env' entry1 entry2 r H. unfold meet_closures_entry in H.
  destruct entry1 as [function_types1 closure_types1 value_slot_types1],
    entry2 as [function_types2 closure_types2 value_slot_types2].
  refine (combine_results3_steady _ _ _ env env' _ _ _ _ _ _ _ r _ _ _ H).
  - exact (map_meet_steady Pos.eqb _ meet_function_type_keeps).
  - exact (map_meet_steady Pos.eqb _ meet_steady_of_types).
  - exact (map_meet_steady Pos.eqb _ meet_steady_of_types).
Qed.

Lemma alloc_mode_keeps :
  steady_meet
    (fun env alloc_mode1 alloc_mode2 =>
       Some (meet_alloc_mode env alloc_mode1 alloc_mode2)).
Proof.
  intros env env' alloc_mode1 alloc_mode2 r H. injection H as H.
  rewrite (meet_alloc_mode_ok _ _ _ _ _ H). apply st_refl.
Qed.

Lemma meet_row_like_for_blocks_keeps :
  steady_meet (meet_row_like_for_blocks join choices mh_rec).
Proof.
  intros env env' blocks1 blocks2 r H. unfold meet_row_like_for_blocks in H.
  destruct blocks1 as [known1 other1 alloc_mode1],
    blocks2 as [known2 other2 alloc_mode2].
  cbv zeta in H.
  refine (combine_results2_steady _ _ env env' _ _ _ _ _ r _ alloc_mode_keeps
            H).
  intros env0 env0' left right r0 Hrow. cbv beta in Hrow.
  refine (meet_row_like_keeps _ _ _ _ _ _ _ _ meet_int_indexed_product_keeps
            _ env0 env0' _ _ _ _ r0 Hrow).
  intros invariant merge_case Hcase k1 k2 known' state state' Hstate Hmerge.
  exact (merge_fold_failing_keeps _ _ _ invariant
           (fun key a b s s' c => Hcase key a b s s' c) _ _ _ _ _ Hstate
           Hmerge).
Qed.

Lemma meet_row_like_for_closures_keeps :
  steady_meet (meet_row_like_for_closures join choices mh_rec).
Proof.
  intros env env' closures1 closures2 r H.
  unfold meet_row_like_for_closures in H.
  destruct closures1 as [known1], closures2 as [known2]. cbv zeta in H.
  match type of H with
  | match ?row with _ => _ end = _ =>
    destruct row as [[r0 | r0 env0] | ] eqn:Hrow; try discriminate H
  end.
  assert (Hst : st env env0).
  { refine (meet_row_like_keeps _ _ _ _ _ _ _ _ meet_closures_entry_keeps _
              env env0 _ _ _ _ r0 Hrow).
    intros invariant merge_case Hcase k1 k2 known' state state' Hstate
      Hmerge.
    refine (merge_fold_failing_keeps _ _ _ invariant _ _ _ _ _ _ Hstate
              Hmerge).
    intros key a b s s' c Hs Hf. cbv beta zeta in Hf.
    destruct (merge_case key (option_map Or_unknown.Known a)
                (option_map Or_unknown.Known b) s)
      as [[case0 s0] | ] eqn:Hcase0; [ | discriminate Hf ].
    pose proof (Hcase _ _ _ _ _ _ Hs Hcase0) as Hs0.
    destruct case0 as [[case0 | ] | ]; try discriminate Hf;
      injection Hf as _ <-; exact Hs0. }
  destruct r0 as [ | | | [known0 [other0 | ]]]; try discriminate H;
    injection H as _ <-; exact Hst.
Qed.

Lemma reduce_inverse_relations_keeps (env env' : Meet_env.t)
    (naked_immediates : Or_unknown.t (list Z))
    (inverse_relations : list (Relation.t * name)) :
  reduce_inverse_relations choices mh_rec env naked_immediates
    inverse_relations
  = Some (Or_bottom.Ok env') ->
  st env env'.
Proof.
  intros H. unfold reduce_inverse_relations in H.
  destruct naked_immediates as [imms | ];
    [ | injection H as <-; apply st_refl ].
  match type of H with
  | List.fold_left ?step _ ?init = _ =>
    assert (Hfinal :
      match List.fold_left step inverse_relations init with
      | Some (Or_bottom.Ok env1) => st env env1
      | Some Or_bottom.Bottom | None => True
      end)
  end.
  { apply (fold_invariant
             (fun state : option (Or_bottom.t Meet_env.t) =>
                match state with
                | Some (Or_bottom.Ok env1) => st env env1
                | Some Or_bottom.Bottom | None => True
                end)); [ | apply st_refl ].
    intros state inverse Hstate.
    destruct state as [[env1 | ] | ]; try exact I.
    cbv zeta.
    destruct (fst inverse);
      repeat match goal with
             | |- context [Keyed.among Z.eqb ?z imms] =>
               destruct (Keyed.among Z.eqb z imms)
             | |- context [type_of_get_tag_scrutinee_or_unknown ?c ?t ?a] =>
               destruct (type_of_get_tag_scrutinee_or_unknown c t a)
             end;
      try exact I; try exact Hstate;
      (destruct (Meet_env.add_equation_strict env1 _ _ mh_rec)
         as [[env2 | ] | ] eqn:Hadd;
       [ exact (st_trans _ _ _ Hstate
                  (add_equation_strict_steady _ _ _ _ Hadd))
       | exact I
       | exact I ]). }
  rewrite H in Hfinal. exact Hfinal.
Qed.

Lemma meet_head_of_kind_naked_immediate_keeps :
  steady_meet (meet_head_of_kind_naked_immediate choices mh_rec).
Proof.
  intros env env' t1 t2 r H. unfold meet_head_of_kind_naked_immediate in H.
  destruct (reduce_head_of_kind_naked_immediate _ t1) as [head1 | ],
    (reduce_head_of_kind_naked_immediate _ t2) as [head2 | ];
    try discriminate H.
  destruct (meet_unknown _ Keyed.is_empty env _ _) as [[ri | ri env1] | ]
    eqn:Himms; try discriminate H.
  assert (Hst : st env env1).
  { refine (meet_unknown_steady _ _ _ _ _ _ _ _ Himms).
    intros env0 env0' s1 s2 r0 Hset. injection Hset as Hset.
    rewrite (set_meet_ok _ _ _ _ _ _ _ Hset). apply st_refl. }
  cbv zeta in H.
  destruct (sequence_return_value _) as [head | ]; [ | discriminate H ].
  destruct ri;
    first
      [ injection H as _ <-; exact Hst
      | destruct (reduce_inverse_relations choices mh_rec env1 _ _)
          as [[env2 | ] | ] eqn:Hreduce; try discriminate H;
        injection H as _ <-;
        exact (st_trans _ _ _ Hst
                 (reduce_inverse_relations_keeps _ _ _ _ Hreduce)) ].
Qed.

Lemma meet_variant_keeps (env env' : Meet_env.t)
    (is_int1 get_tag1 : option variable)
    (blocks1 : Or_unknown.t row_like_for_blocks)
    (imms1 : Or_unknown.t flambda_type) (is_int2 get_tag2 : option variable)
    (blocks2 : Or_unknown.t row_like_for_blocks)
    (imms2 : Or_unknown.t flambda_type)
    (extensions1 extensions2 : variant_extensions)
    (r :
      meet_return_value
        (option variable * option variable
         * Or_unknown.t row_like_for_blocks * Or_unknown.t flambda_type
         * variant_extensions)) :
  meet_variant join choices mh_rec env is_int1 get_tag1 blocks1 imms1 is_int2
    get_tag2 blocks2 imms2 extensions1 extensions2
  = Some (Meet_result.Ok r env') ->
  st env env'.
Proof.
  intros H. unfold meet_variant in H. cbv zeta in H.
  refine (combine_results2_steady _ _ env env' _ _ _ _ _ r meet_relation_keeps
            _ H).
  intros env0 env0' [[[gt1 b1] i1] x1] [[[gt2 b2] i2] x2] r0 Hd.
  cbv beta iota in Hd.
  destruct (option_map_result_ok _ _ r0 env0' Hd) as [r1 Hd1].
  refine (meet_disjunction_keeps _ _ _ _ _ _ env0 env0' _ _ _ _ _ _ r1 Hd1).
  - exact (meet_unknown_steady _ _ meet_steady_of_types).
  - intros env1 env1' left right r2 Hb.
    refine (combine_results2_steady _ _ env1 env1' _ _ _ _ _ r2
              meet_relation_keeps _ Hb).
    exact (meet_unknown_steady _ _ meet_row_like_for_blocks_keeps).
Qed.

Lemma meet_head_of_kind_value_non_null_keeps :
  steady_meet (meet_head_of_kind_value_non_null join choices mh_rec).
Proof.
  intros env env' head1 head2 r H.
  unfold meet_head_of_kind_value_non_null in H.
  assert (Halloc :
    forall (env0 : Meet_env.t) (a1 a2 : Alloc_mode.t)
      (r0 : meet_return_value Alloc_mode.t),
      meet_alloc_mode env a1 a2 = Meet_result.Ok r0 env0 -> st env env0).
  { intros env0 a1 a2 r0 Hmode.
    rewrite (meet_alloc_mode_ok _ _ _ _ _ Hmode). apply st_refl. }
  destruct head1, head2; try discriminate H.
  - (* Two variants. *)
    destruct (option_map_result_ok _ _ r env' H) as [r0 H0].
    exact (meet_variant_keeps _ _ _ _ _ _ _ _ _ _ _ _ _ H0).
  - (* A variant and a mutable block. *)
    match type of H with
    | context [match ?b with _ => _ end] =>
      destruct b as [[known other alloc_mode_left] | ]
    end; [ | injection H as _ <-; apply st_refl ].
    destruct (meet_alloc_mode env _ _) as [r0 | [ | | | mode] env0]
      eqn:Hmode; try discriminate H; injection H as _ <-;
      exact (Halloc _ _ _ _ Hmode).
  - (* A mutable block and a variant. *)
    match type of H with
    | context [match ?b with _ => _ end] =>
      destruct b as [[known other alloc_mode_right] | ]
    end; [ | injection H as _ <-; apply st_refl ].
    destruct (meet_alloc_mode env _ _) as [r0 | [ | | | mode] env0]
      eqn:Hmode; try discriminate H; injection H as _ <-;
      exact (Halloc _ _ _ _ Hmode).
  - (* Two mutable blocks. *)
    injection H as H. destruct (map_result_ok _ _ r env' H) as [r0 H0].
    exact (Halloc _ _ _ _ H0).
  - (* Two boxed numbers. *)
    match type of H with
    | (if ?c then _ else _) = _ => destruct c; [ | discriminate H ]
    end.
    exact (combine_results2_steady _ _ env env' _ _ _ _ _ r
             meet_steady_of_types alloc_mode_keeps H).
  - (* Two sets of closures. *)
    exact (combine_results2_steady _ _ env env' _ _ _ _ _ r
             meet_row_like_for_closures_keeps alloc_mode_keeps H).
  - (* Two strings. *)
    injection H as H. destruct (map_result_ok _ _ r env' H) as [r0 H0].
    rewrite (set_meet_ok _ _ _ _ _ _ _ H0). apply st_refl.
Qed.

Lemma meet_head_of_kind_value_keeps :
  steady_meet (meet_head_of_kind_value join choices mh_rec).
Proof.
  intros env env' head1 head2 r H. unfold meet_head_of_kind_value in H.
  destruct head1 as [non_null1 is_null1], head2 as [non_null2 is_null2].
  cbv zeta in H.
  destruct (option_map_result_ok _ _ r env' H) as [r0 H0].
  refine (meet_disjunction_keeps _ _ _ _ _ _ env env' _ _ _ _ _ _ r0 H0).
  - apply meet_or_unknown_or_bottom_steady.
    exact (mapped_steady _ _ meet_head_of_kind_value_non_null_keeps).
  - intros env0 env0' n1 n2 r1 Hnull.
    destruct n1 as [ | n1], n2 as [ | n2]; try discriminate Hnull.
    destruct (option_map_result_ok _ _ r1 env0' Hnull) as [r2 H2].
    exact (meet_relation_keeps _ _ _ _ _ H2).
Qed.

Lemma meet_expanded_head0_keeps :
  steady_meet (meet_expanded_head0 join choices mh_rec).
Proof.
  intros env env' descr1 descr2 r H. unfold meet_expanded_head0 in H.
  destruct descr1, descr2; try discriminate H.
  - destruct (option_map_result_ok _ _ r env' H) as [r0 H0].
    exact (meet_head_of_kind_value_keeps _ _ _ _ _ H0).
  - destruct (option_map_result_ok _ _ r env' H) as [r0 H0].
    exact (meet_head_of_kind_naked_immediate_keeps _ _ _ _ _ H0).
  - match type of H with
    | (if ?c then _ else _) = _ => destruct c; [ | discriminate H ]
    end.
    injection H as H. destruct (map_result_ok _ _ r env' H) as [r0 H0].
    unfold meet_head_of_kind_naked_number in H0.
    rewrite (set_meet_ok _ _ _ _ _ _ _ H0). apply st_refl.
  - injection H as _ <-. apply st_refl.
  - injection H as _ <-. apply st_refl.
Qed.

(* One step of the meet of expanded types keeps the relation. *)
Lemma step_keeps : meet_R (meet_expanded_head_step join choices mh_rec).
Proof.
  intros menv menv' e1 e2 r H. unfold meet_expanded_head_step in H.
  exact (meet_or_unknown_or_bottom_steady _ meet_expanded_head0_keeps _ _ _ _
           _ H).
Qed.

End Kept.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* For any relation: one step of the meet of expanded types keeps it.
   The premises are, in order: the relation holds from an environment
   to itself; it goes through a middle environment; it gives [steady];
   to prove it from an environment, the invariant of that environment
   may be assumed; a new scope has it; where the step defines in types
   a variable that the environment knows, the answer has it; a
   variable that the level cut out of an environment defines is known
   to the environment; and the four functions of [Meet_env] keep it. *)
Theorem meet_expanded_head_step_keeps_joined_where
    (R : Typing_env.t -> Typing_env.t -> Prop) :
  (forall tenv : Typing_env.t, R tenv tenv) ->
  (forall tenv1 tenv2 tenv3 : Typing_env.t,
     R tenv1 tenv2 -> R tenv2 tenv3 -> R tenv1 tenv3) ->
  (forall tenv tenv' : Typing_env.t, R tenv tenv' -> steady tenv tenv') ->
  (forall tenv tenv' : Typing_env.t,
     (defined_known tenv -> R tenv tenv') -> R tenv tenv') ->
  (forall tenv : Typing_env.t, R tenv (Typing_env.increment_scope tenv)) ->
  forall choices : meet_choices,
    (forall (env env' : Meet_env.t) (x : variable) (kind : flambda_kind),
       define_in_types choices env x kind = Some env' ->
       Typing_env.mem None (Meet_env.typing_env env) (Name_var x) = true ->
       st R env env') ->
    cut_variables_known_statement ->
    meet_env_functions_R R ->
    forall (join : join_scoped_envs) (mh_rec : meet_expanded_head),
      join_within R join mh_rec ->
      meet_R R mh_rec ->
      meet_R R (meet_expanded_head_step join choices mh_rec).
Proof.
  intros Hrefl Htrans Hsteady Hassume Hscope choices Hdefine Hcut Hfunctions
    join mh_rec Hjoin Hrec.
  exact (step_keeps R Hrefl Htrans Hsteady Hassume Hscope Hcut Hfunctions
           join choices mh_rec Hjoin Hrec Hdefine).
Qed.

(* With choices that do not define a known variable again, the step
   leaves the environment as it is where it is to define such a
   variable. *)
Lemma define_in_types_once (choices : meet_choices) (env env' : Meet_env.t)
    (x : variable) (kind : flambda_kind) :
  define_again choices = false ->
  define_in_types choices env x kind = Some env' ->
  Typing_env.mem None (Meet_env.typing_env env) (Name_var x) = true ->
  env' = env.
Proof.
  intros Honce Hdefine Hknown. unfold define_in_types in Hdefine.
  rewrite Honce, Hknown in Hdefine. cbn in Hdefine.
  injection Hdefine as <-. reflexivity.
Qed.

(* So, for such choices, the step keeps a relation that has the seven
   other premises. *)
Theorem meet_expanded_head_step_keeps_joined_once
    (R : Typing_env.t -> Typing_env.t -> Prop) :
  (forall tenv : Typing_env.t, R tenv tenv) ->
  (forall tenv1 tenv2 tenv3 : Typing_env.t,
     R tenv1 tenv2 -> R tenv2 tenv3 -> R tenv1 tenv3) ->
  (forall tenv tenv' : Typing_env.t, R tenv tenv' -> steady tenv tenv') ->
  (forall tenv tenv' : Typing_env.t,
     (defined_known tenv -> R tenv tenv') -> R tenv tenv') ->
  (forall tenv : Typing_env.t, R tenv (Typing_env.increment_scope tenv)) ->
  cut_variables_known_statement ->
  meet_env_functions_R R ->
  forall (join : join_scoped_envs) (choices : meet_choices)
    (mh_rec : meet_expanded_head),
    define_again choices = false ->
    join_within R join mh_rec ->
    meet_R R mh_rec ->
    meet_R R (meet_expanded_head_step join choices mh_rec).
Proof.
  intros Hrefl Htrans Hsteady Hassume Hscope Hcut Hfunctions join choices
    mh_rec Honce Hjoin Hrec.
  apply (meet_expanded_head_step_keeps_joined_where R Hrefl Htrans Hsteady
           Hassume Hscope choices); try assumption.
  intros env env' x kind Hdefine Hknown.
  rewrite (define_in_types_once choices env env' x kind Honce Hdefine Hknown).
  apply Hrefl.
Qed.

(* Where the step defines, in types, a variable that the environment
   knows, the answer has a relation that the definition of a known
   variable has. *)
Lemma define_in_types_known (R : Typing_env.t -> Typing_env.t -> Prop)
    (choices : meet_choices) :
  (forall tenv : Typing_env.t, R tenv tenv) ->
  (forall (env env' : Meet_env.t) (x : variable) (name_mode : Name_mode.t)
     (kind : flambda_kind),
     Meet_env.add_definition env (Name_var x) name_mode kind = Some env' ->
     Typing_env.mem None (Meet_env.typing_env env) (Name_var x) = true ->
     st R env env') ->
  forall (env env' : Meet_env.t) (x : variable) (kind : flambda_kind),
    define_in_types choices env x kind = Some env' ->
    Typing_env.mem None (Meet_env.typing_env env) (Name_var x) = true ->
    st R env env'.
Proof.
  intros Hrefl Hdefinition env env' x kind Hdefine Hknown.
  unfold define_in_types in Hdefine.
  destruct (define_again choices
            || negb
                 (Typing_env.mem None (Meet_env.typing_env env) (Name_var x))).
  - exact (Hdefinition env env' x Name_mode.in_types kind Hdefine Hknown).
  - injection Hdefine as <-. apply Hrefl.
Qed.

(* And for a relation that the definition of a known variable has,
   whatever the choices. *)
Theorem meet_expanded_head_step_keeps_joined
    (R : Typing_env.t -> Typing_env.t -> Prop) :
  (forall tenv : Typing_env.t, R tenv tenv) ->
  (forall tenv1 tenv2 tenv3 : Typing_env.t,
     R tenv1 tenv2 -> R tenv2 tenv3 -> R tenv1 tenv3) ->
  (forall tenv tenv' : Typing_env.t, R tenv tenv' -> steady tenv tenv') ->
  (forall tenv tenv' : Typing_env.t,
     (defined_known tenv -> R tenv tenv') -> R tenv tenv') ->
  (forall tenv : Typing_env.t, R tenv (Typing_env.increment_scope tenv)) ->
  (forall (env env' : Meet_env.t) (x : variable) (name_mode : Name_mode.t)
     (kind : flambda_kind),
     Meet_env.add_definition env (Name_var x) name_mode kind = Some env' ->
     Typing_env.mem None (Meet_env.typing_env env) (Name_var x) = true ->
     st R env env') ->
  cut_variables_known_statement ->
  meet_env_functions_R R ->
  forall (join : join_scoped_envs) (choices : meet_choices)
    (mh_rec : meet_expanded_head),
    join_within R join mh_rec ->
    meet_R R mh_rec ->
    meet_R R (meet_expanded_head_step join choices mh_rec).
Proof.
  intros Hrefl Htrans Hsteady Hassume Hscope Hdefinition Hcut Hfunctions join
    choices mh_rec Hjoin Hrec.
  apply (meet_expanded_head_step_keeps_joined_where R Hrefl Htrans Hsteady
           Hassume Hscope choices); try assumption.
  exact (define_in_types_known R choices Hrefl Hdefinition).
Qed.

(* A join that answers the typing environment of the environment that
   it is given has what the step asks, at every meet. *)
Lemma join_answers_within (R : Typing_env.t -> Typing_env.t -> Prop)
    (join : join_scoped_envs) (mh : meet_expanded_head) :
  (forall tenv : Typing_env.t, R tenv tenv) ->
  join_answers_its_env join ->
  join_within R join mh.
Proof.
  intros Hrefl Hanswers cut_after initial_env result initial_tenv scoped_envs
    _ _ Hjoin.
  rewrite (Hanswers _ _ _ _ _ _ Hjoin).
  split; [ apply Hrefl | intros y Hy; exact Hy ].
Qed.
