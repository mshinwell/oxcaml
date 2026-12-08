(* Every variable of the answer of the model's n-way join has an
   account, where the meets of the last phase bring in no variable.

   The join is [model_join_with] (FlambdaJoinMeetSpec.v), for any test
   for recovering relations, depth, fuel, names to avoid and inputs. A
   variable of the answer has an account if the source knows it, or a
   use knows it, or the analysis has a definition for it.

   The last phase of the join adds its equations to the target by two
   calls of [Meet_env.add_env_extension], which is given the meet of
   expanded types. The premise [extension_brings_no_variable] is about
   those calls: the environment answered knows no variable that the
   environment given does not know. The premise may assume an invariant
   [inv] of the environment given, and must then give it of the
   environment answered; [inv] holds of the source and
   [Typing_env.add_variable_definition] keeps it.

   - [join_answer_accounted_with]: the statement with the invariant.
   - [join_answer_accounted]: the statement with no invariant.

   The proof. Before the last phase the state of the join keeps
   [accounted_state]: a joined environment knows every variable that
   the join imported, and every existential variable (a variable that
   the join made) has a definition. The join of types keeps it by
   [n_way_join_keeps] (FlambdaJoinTypesKeepsProofs.v). The last phase
   defines the imported variables and some of the existential ones, and
   answers the definitions of those that it defines. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvInvariantProofs FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinEnvProofs FlambdaJoinTypes
  FlambdaJoinTypesKeepsSpec FlambdaJoinTypesKeepsProofs
  FlambdaJoinTypesWithEnvSpec FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetSpec ChecksPassOneUse.
Import ListNotations.

(* ======================================================================== *)
(* Maps                                                                     *)
(* ======================================================================== *)

Lemma bound_in_front {X : Type} (x y : positive) (a : X)
    (m : finite_map X) :
  is_bound x m = true -> is_bound x ((y, a) :: m) = true.
Proof.
  unfold is_bound. cbn [lookup]. destruct (Pos.eqb x y); [ reflexivity | ].
  intros H. exact H.
Qed.

Lemma bound_at_front {X : Type} (x : positive) (a : X) (m : finite_map X) :
  is_bound x ((x, a) :: m) = true.
Proof. unfold is_bound. cbn [lookup]. rewrite Pos.eqb_refl. reflexivity. Qed.

Lemma bound_in_front_inv {X : Type} (x y : positive) (a : X)
    (m : finite_map X) :
  is_bound x ((y, a) :: m) = true -> x = y \/ is_bound x m = true.
Proof.
  unfold is_bound. cbn [lookup]. destruct (Pos.eqb_spec x y) as [-> | Hne].
  - intros _. left. reflexivity.
  - intros H. right. exact H.
Qed.

Lemma unbind_keeps_bound {X : Type} (x removed : positive)
    (m : finite_map X) :
  x <> removed -> is_bound x (unbind removed m) = is_bound x m.
Proof.
  intros Hne. unfold is_bound. rewrite lookup_unbind.
  destruct (Pos.eqb_spec x removed) as [Heq | _];
    [ contradiction | reflexivity ].
Qed.

Lemma move_keeps_bound (x from to_ : variable)
    (m : finite_map (Simples_in_joined_envs.t * flambda_kind)) :
  x <> from ->
  is_bound x m = true ->
  is_bound x (Join_env.move_definition m from to_) = true.
Proof.
  intros Hne Hbound. unfold Join_env.move_definition.
  destruct (lookup from m) as [defn | ]; [ | exact Hbound ].
  destruct (Pos.eqb_spec x to_) as [-> | Hne'].
  - apply bound_at_front.
  - apply bound_in_front. rewrite (unbind_keeps_bound x from m Hne).
    exact Hbound.
Qed.

(* A key of the bindings that count is bound. *)
Lemma key_of_compact_bound {X : Type} (x : positive) (m : finite_map X) :
  In x (map fst (rev (compact m))) -> is_bound x m = true.
Proof.
  intros Hin. apply in_map_iff in Hin. destruct Hin as ([y a] & Heq & Hin).
  cbn [fst] in Heq. subst y. apply in_rev in Hin.
  apply (proj1 (in_compact x a m)) in Hin. unfold is_bound. rewrite Hin.
  reflexivity.
Qed.

Lemma keys_of_compact_distinct {X : Type} (m : finite_map X) :
  NoDup (map fst (rev (compact m))).
Proof.
  rewrite map_rev. apply NoDup_rev. apply distinct_NoDup.
  apply compact_distinct.
Qed.

(* ======================================================================== *)
(* The variables of an environment                                          *)
(* ======================================================================== *)

Lemma mem_add_variable (tenv : Typing_env.t) (var : variable)
    (kind : flambda_kind) (name_mode : Name_mode.t) (x : variable) :
  Typing_env.mem None
    (Typing_env.add_variable_definition tenv var kind name_mode) (Name_var x)
  = true ->
  x = var \/ Typing_env.mem None tenv (Name_var x) = true.
Proof.
  intros Hmem. destruct (Pos.eq_dec x var) as [Heq | Hne].
  - left. exact Heq.
  - right.
    rewrite <- (mem_add_variable_definition tenv var kind name_mode x Hne).
    exact Hmem.
Qed.

(* A variable is known to one of the environments joined. *)
Definition known_to_joined (envs : Joined_envs.t) (x : variable) : Prop :=
  exists (index : Index.t) (use : Typing_env.t)
    (equations : Keyed.finite_map name flambda_type),
    In (index, (use, equations)) envs
    /\ Typing_env.mem None use (Name_var x) = true.

(* A variable that has a kind as an imported variable is known to an
   environment joined. *)
Lemma kind_of_var_known :
  forall (envs :
            list
              (Index.t
               * (Typing_env.t * Keyed.finite_map name flambda_type)))
    (x : variable) (kind : flambda_kind),
    Joined_envs.kind_of_var_in envs x = Some kind -> known_to_joined envs x.
Proof.
  induction envs as [ | [index [env equations]] envs IH]; intros x kind H;
    [ discriminate | ].
  cbn [Joined_envs.kind_of_var_in] in H.
  assert (Hrest :
    Joined_envs.kind_of_var_in envs x = Some kind ->
    known_to_joined ((index, (env, equations)) :: envs) x).
  { intros Hkind.
    destruct (IH x kind Hkind) as (index' & use & equations' & Hin & Hmem).
    exists index', use, equations'.
    split; [ right; exact Hin | exact Hmem ]. }
  destruct (Typing_env.find env (Name_var x) None) as [ty | ];
    [ | exact (Hrest H) ].
  destruct (Typing_env.mem None env (Name_var x)) eqn:Hmem;
    [ | exact (Hrest H) ].
  exists index, env, equations. split; [ left; reflexivity | exact Hmem ].
Qed.

Lemma kind_of_imported_var_known (envs : Joined_envs.t) (x : variable)
    (kind : flambda_kind) :
  Joined_envs.kind_of_imported_var envs x = Some kind ->
  known_to_joined envs x.
Proof.
  intros Hkind.
  destruct (kind_of_var_known _ x kind Hkind)
    as (index & use & equations & Hin & Hmem).
  exists index, use, equations. split; [ | exact Hmem ].
  apply (keyed_lookup_in Index.equal index_equal_decides).
  exact (proj1 (keyed_in_compact Index.equal index_equal_decides index
                  (use, equations) envs) Hin).
Qed.

(* ======================================================================== *)
(* The state of the join before the last phase                              *)
(* ======================================================================== *)

(* A joined environment knows every variable that the join imported,
   and every existential variable has a definition. *)
Definition accounted_state (s : Join_env.t) : Prop :=
  (forall x : variable,
     is_bound x
       (Bindings_in_target_env.imported_variables (Join_env.bindings s))
     = true ->
     known_to_joined (Join_env.joined_envs s) x)
  /\ forall x : variable,
       is_bound x
         (Bindings_in_target_env.existential_variables (Join_env.bindings s))
       = true ->
       is_bound x (Join_env.definitions_of_existentials s) = true.

(* A step of the join keeps the environments joined and
   [accounted_state]. *)
Definition keeps (s s' : Join_env.t) : Prop :=
  Join_env.joined_envs s' = Join_env.joined_envs s
  /\ (accounted_state s -> accounted_state s').

Lemma keeps_refl (s : Join_env.t) : keeps s s.
Proof. split; [ reflexivity | intros H; exact H ]. Qed.

Lemma keeps_trans (s1 s2 s3 : Join_env.t) :
  keeps s1 s2 -> keeps s2 s3 -> keeps s1 s3.
Proof.
  intros [Henvs12 H12] [Henvs23 H23]. split.
  - rewrite Henvs23. exact Henvs12.
  - intros H1. exact (H23 (H12 H1)).
Qed.

Lemma same_fields_keeps (s s' : Join_env.t) :
  Join_env.joined_envs s' = Join_env.joined_envs s ->
  Join_env.bindings s' = Join_env.bindings s ->
  Join_env.definitions_of_existentials s'
  = Join_env.definitions_of_existentials s ->
  keeps s s'.
Proof.
  intros Henvs Hbindings Hdefs. split; [ exact Henvs | ].
  unfold accounted_state. rewrite Henvs, Hbindings, Hdefs.
  intros H. exact H.
Qed.

Section Parameters.

Variable p : Join_env.parameters.

(* Where the join makes a variable, the variable gets a definition. *)
Lemma existential_keeps (s s' : Join_env.t)
    (canonicals : Simples_in_joined_envs.t) (kind : flambda_kind)
    (x : variable) :
  Join_env.existential_for_these_canonicals p s canonicals kind = (x, s') ->
  keeps s s'.
Proof.
  unfold Join_env.existential_for_these_canonicals. intros Hmake.
  destruct (Bindings_in_target_env.existential_for_these_simples
              (Join_env.fresh p) (Join_env.bindings s) canonicals kind)
    as [x0 bindings0] eqn:Hbindings.
  injection Hmake as _ <-. split; [ reflexivity | ].
  intros [Himported Hexistential].
  unfold accounted_state.
  cbn [Join_env.bindings Join_env.joined_envs
         Join_env.definitions_of_existentials].
  unfold Bindings_in_target_env.existential_for_these_simples in Hbindings.
  assert (Hdefs :
    forall y : variable,
      is_bound y (Join_env.definitions_of_existentials s) = true ->
      is_bound y
        (if is_bound x0 (Join_env.definitions_of_existentials s)
         then Join_env.definitions_of_existentials s
         else (x0, (canonicals, kind))
              :: Join_env.definitions_of_existentials s)
      = true).
  { intros y Hy.
    destruct (is_bound x0 (Join_env.definitions_of_existentials s));
      [ exact Hy | apply bound_in_front; exact Hy ]. }
  destruct (Bindings_in_target_env.has_existential_for_these_simples
              (Join_env.bindings s) canonicals) as [existing | ].
  - injection Hbindings as _ <-. split; [ exact Himported | ].
    intros y Hy. exact (Hdefs y (Hexistential y Hy)).
  - injection Hbindings as <- <-.
    cbn [Bindings_in_target_env.imported_variables
           Bindings_in_target_env.existential_variables].
    split; [ exact Himported | ].
    intros y Hy. apply bound_in_front_inv in Hy.
    destruct Hy as [-> | Hy]; [ | exact (Hdefs y (Hexistential y Hy)) ].
    destruct (is_bound
                (Join_env.fresh p
                   (Bindings_in_target_env.names_to_avoid
                      (Join_env.bindings s)))
                (Join_env.definitions_of_existentials s)) eqn:Hbound;
      [ exact Hbound | apply bound_at_front ].
Qed.

Lemma add_alias_keeps (s : Join_env.t) (kind : flambda_kind)
    (var : variable) (canonicals : Simples_in_joined_envs.t) :
  keeps s (Join_env.add_alias_of_existential p s kind var canonicals).
Proof.
  unfold Join_env.add_alias_of_existential.
  destruct (Join_env.existential_for_these_canonicals p s canonicals kind)
    as [x s1] eqn:Hmake.
  exact (keeps_trans _ _ _ (existential_keeps _ _ _ _ _ Hmake)
           (same_fields_keeps _ _ eq_refl eq_refl eq_refl)).
Qed.

(* Where a variable is imported, a joined environment knows it. *)
Lemma imported_keeps (s : Join_env.t) (x : variable) (kind : flambda_kind) :
  Joined_envs.kind_of_imported_var (Join_env.joined_envs s) x = Some kind ->
  keeps s (imported s x kind).
Proof.
  intros Hkind. split; [ reflexivity | ].
  intros [Himported Hexistential]. unfold accounted_state, imported.
  cbn [Join_env.bindings Join_env.joined_envs
         Join_env.definitions_of_existentials].
  unfold Bindings_in_target_env.import_from_all_envs.
  destruct (is_bound x
              (Bindings_in_target_env.imported_variables
                 (Join_env.bindings s)));
    [ split; [ exact Himported | exact Hexistential ] | ].
  cbn [Bindings_in_target_env.imported_variables
         Bindings_in_target_env.existential_variables].
  split; [ | exact Hexistential ].
  intros y Hy. apply bound_in_front_inv in Hy.
  destruct Hy as [-> | Hy]; [ | exact (Himported y Hy) ].
  exact (kind_of_imported_var_known _ _ _ Hkind).
Qed.

Definition import_keeps
    (import_var : Join_env.t -> variable -> option Join_env.t) : Prop :=
  forall (s s' : Join_env.t) (x : variable),
    import_var s x = Some s' -> keeps s s'.

Lemma import_vars_keeps
    (import_var : Join_env.t -> variable -> option Join_env.t)
    (vars : list variable) :
  import_keeps import_var ->
  forall s s' : Join_env.t,
    List.fold_left
      (fun env var =>
         let* env := env in
         import_var env var)
      vars (Some s)
    = Some s' ->
    keeps s s'.
Proof.
  intros Himport s s' Hfold.
  refine (fold_some_invariant _ (fun s1 => keeps s s1) (fun _ => eq_refl) _
            vars s s' (keeps_refl s) Hfold).
  intros s1 s2 var H1 Hvar.
  exact (keeps_trans _ _ _ H1 (Himport _ _ _ Hvar)).
Qed.

Lemma add_equation_keeps (s s' : Join_env.t) (x : variable)
    (ty : flambda_type) :
  Join_env.add_equation_in_target_env s x ty = Some s' -> keeps s s'.
Proof.
  unfold Join_env.add_equation_in_target_env. intros Hadd.
  destruct (is_bound x (Join_env.types_in_target_env s)); [ discriminate | ].
  injection Hadd as <-. apply same_fields_keeps; reflexivity.
Qed.

Lemma add_equals_keeps
    (import_var : Join_env.t -> variable -> option Join_env.t)
    (s s' : Join_env.t) (kind : flambda_kind) (var : variable)
    (simples : Simples_in_joined_envs.t) :
  import_keeps import_var ->
  Join_env.add_equals_in_joined_envs_with p import_var s kind var simples
  = Some s' ->
  keeps s s'.
Proof.
  intros Himport Hadd.
  unfold Join_env.add_equals_in_joined_envs_with in Hadd.
  destruct (Join_env.n_way_join_canonical_simples s simples)
    as [[canonical | imported_var | canonicals] | ]; [ | | | discriminate ].
  - exact (add_equation_keeps _ _ _ _ Hadd).
  - destruct (import_var s imported_var) as [s1 | ] eqn:Hvar;
      [ | discriminate ].
    exact (keeps_trans _ _ _ (Himport _ _ _ Hvar)
             (add_equation_keeps _ _ _ _ Hadd)).
  - injection Hadd as <-. apply add_alias_keeps.
Qed.

Lemma concrete_keeps
    (import_var : Join_env.t -> variable -> option Join_env.t)
    (s s' : Join_env.t) (var : variable)
    (types : Keyed.finite_map Index.t flambda_type) :
  import_keeps import_var ->
  Join_env.import_or_delay_n_way_join_of_concrete_type_with p import_var s var
    types
  = Some s' ->
  keeps s s'.
Proof.
  intros Himport Hconcrete.
  unfold Join_env.import_or_delay_n_way_join_of_concrete_type_with
    in Hconcrete.
  destruct (Index.choose types) as [[index any_ty] | ]; [ | discriminate ].
  destruct (forallb _ _).
  - destruct (Join_env.add_equation_in_target_env s var any_ty)
      as [s1 | ] eqn:Hadd; [ | discriminate ].
    exact (keeps_trans _ _ _ (add_equation_keeps _ _ _ _ Hadd)
             (import_vars_keeps _ _ Himport _ _ Hconcrete)).
  - injection Hconcrete as <-. apply same_fields_keeps; reflexivity.
Qed.

Lemma import_body_keeps
    (import_var : Join_env.t -> variable -> option Join_env.t) :
  import_keeps import_var ->
  import_keeps (Join_env.import_var_transitive_body p import_var).
Proof.
  intros Himport s s' x Hbody.
  unfold Join_env.import_var_transitive_body in Hbody.
  destruct (Source_env.exists_in_source_env (Join_env.source_env s) x);
    [ injection Hbody as <-; apply keeps_refl | ].
  destruct (among x (Join_env.imported_vars s));
    [ injection Hbody as <-; apply keeps_refl | ].
  destruct (Joined_envs.kind_of_imported_var (Join_env.joined_envs s) x)
    as [kind | ] eqn:Hkind; [ | discriminate ].
  cbv zeta in Hbody. fold (imported s x kind) in Hbody.
  apply (keeps_trans s (imported s x kind) s');
    [ exact (imported_keeps s x kind Hkind) | ].
  destruct (Joined_envs.find_imported_var _ x kind) as [types | ];
    [ | discriminate ].
  destruct (existsb _ (Keyed.compact Index.equal types)).
  - destruct
      (Joined_envs.get_alias_then_canonical_simple_ignoring_name_mode_exn
         _ _) as [[canonical_simples | ] | ]; try discriminate.
    exact (add_equals_keeps _ _ _ _ _ _ Himport Hbody).
  - exact (concrete_keeps _ _ _ _ _ Himport Hbody).
Qed.

Lemma import_var_keeps (fuel : nat) :
  import_keeps (Join_env.import_var_transitive p fuel).
Proof.
  induction fuel as [ | fuel IH].
  - intros s s' x H. discriminate.
  - exact (import_body_keeps _ IH).
Qed.

Lemma import_or_delay_keeps (fuel : nat) (s s' : Join_env.t)
    (var : variable) (types : Keyed.finite_map Index.t flambda_type) :
  Join_env.import_or_delay_n_way_join_type p fuel s var types = Some s' ->
  keeps s s'.
Proof.
  intros Himport.
  unfold Join_env.import_or_delay_n_way_join_type,
    Join_env.import_or_delay_n_way_join_type_with in Himport.
  destruct (Index.choose types) as [[index0 any_ty] | ]; [ | discriminate ].
  destruct
    (Joined_envs.get_alias_then_canonical_simple_ignoring_name_mode_exn
       (Join_env.joined_envs s) types)
    as [[canonicals | ] | ]; [ | | discriminate ].
  - exact (add_equals_keeps _ _ _ _ _ _ (import_var_keeps fuel) Himport).
  - exact (concrete_keeps _ _ _ _ _ (import_var_keeps fuel) Himport).
Qed.

Lemma join_aliases_keeps (fuel : nat) (envs : Joined_envs.t)
    (exists0 : variable -> bool) :
  forall (names : list name) (s s' : Join_env.t),
    List.fold_left
      (fun env name =>
         let* env := env in
         match name with
         | Name_symbol _ => Some env
         | Name_var var =>
           if exists0 var
           then
             Join_env.import_or_delay_n_way_join_type p fuel env var
               (Join_env.types_of_name_in_levels envs name)
           else Some env
         end)
      names (Some s)
    = Some s' ->
    keeps s s'.
Proof.
  intros names s s' Hfold.
  refine (fold_some_invariant _ (fun s1 => keeps s s1) (fun _ => eq_refl) _
            names s s' (keeps_refl s) Hfold).
  intros s1 s2 n H1 Hstep.
  destruct n as [x | sym]; [ | injection Hstep as <-; exact H1 ].
  destruct (exists0 x); [ | injection Hstep as <-; exact H1 ].
  exact (keeps_trans _ _ _ H1 (import_or_delay_keeps _ _ _ _ _ Hstep)).
Qed.

(* The three functions that the join of types calls. *)

Lemma import_type_keeps (fuel : nat) (s s' : Join_env.t) (ty : flambda_type) :
  Join_env.import_type p fuel s ty = Some s' -> keeps s s'.
Proof.
  intros Himport.
  exact (import_vars_keeps _ (free_variables ty) (import_var_keeps fuel) s s'
           Himport).
Qed.

Lemma n_way_join_simples_keeps (fuel : nat) (s s' : Join_env.t)
    (kind : flambda_kind) (simples : list (Index.t * simple))
    (result : Or_bottom.t simple) :
  Join_env.n_way_join_simples p fuel s kind simples = Some (result, s') ->
  keeps s s'.
Proof.
  intros Hjoin.
  unfold Join_env.n_way_join_simples in Hjoin.
  destruct simples as [ | first rest].
  { injection Hjoin as _ <-. apply keeps_refl. }
  destruct (Joined_envs.get_canonical_simples_ignoring_name_mode _ _)
    as [canonicals | ]; [ | discriminate ].
  destruct (Join_env.n_way_join_canonical_simples s canonicals)
    as [[simple0 | var | canonicals'] | ]; [ | | | discriminate ].
  - injection Hjoin as _ <-. apply keeps_refl.
  - destruct (Join_env.import_var_transitive p fuel s var) as [s1 | ]
      eqn:Himport; [ | discriminate ].
    injection Hjoin as _ <-.
    exact (import_var_keeps fuel _ _ _ Himport).
  - destruct (Join_env.existential_for_these_canonicals p s canonicals' kind)
      as [x s1] eqn:Hmake.
    injection Hjoin as _ <-.
    exact (existential_keeps _ _ _ _ _ Hmake).
Qed.

Lemma n_way_join_env_extension_keeps (fuel : nat) (s s' : Join_env.t)
    (extensions : list (Index.t * env_extension)) (joined : env_extension) :
  Join_env.n_way_join_env_extension p fuel s extensions
  = Some (Or_bottom.Ok (joined, s')) ->
  keeps s s'.
Proof.
  intros Hjoin.
  unfold Join_env.n_way_join_env_extension in Hjoin.
  destruct extensions as [ | [index0 first] others]; [ discriminate | ].
  destruct (forallb _ others).
  - destruct (List.fold_left _ (Join_env.equations_of first) (Some s))
      as [s1 | ] eqn:Hfold; [ | discriminate ].
    injection Hjoin as _ <-.
    refine (fold_some_invariant _ (fun s1 => keeps s s1) (fun _ => eq_refl) _
              (Join_env.equations_of first) s s1 (keeps_refl s) Hfold).
    intros s2 s3 [n ty] H2 Hstep. cbn [fst snd] in Hstep.
    destruct (Join_env.import_name_transitive p fuel s2 n) as [s4 | ]
      eqn:Hname; [ | discriminate ].
    assert (H4 : keeps s2 s4).
    { destruct n as [x | sym].
      - exact (import_var_keeps fuel _ _ _ Hname).
      - injection Hname as <-. apply keeps_refl. }
    exact (keeps_trans _ _ _ H2
             (keeps_trans _ _ _ H4 (import_type_keeps fuel _ _ _ Hstep))).
  - injection Hjoin as _ <-. apply keeps_refl.
Qed.

(* The join of types of the model. *)
Lemma n_way_join_of_types_keeps (fuel_of_env fuel : nat)
    (expand_head : Typing_env.t -> flambda_type -> option Expanded_type.t)
    (reduce_head_of_kind_naked_immediate :
       Typing_env.t -> head_of_kind_naked_immediate
       -> Or_bottom.t head_of_kind_naked_immediate)
    (s s' : Join_env.t) (ts : list (Index.t * flambda_type))
    (joined : Or_unknown.t flambda_type) :
  n_way_join_of_types p fuel_of_env expand_head
    reduce_head_of_kind_naked_immediate fuel s ts
  = Some (joined, s') ->
  keeps s s'.
Proof.
  intros Hstep. unfold n_way_join_of_types in Hstep.
  refine
    (n_way_join_keeps Join_env.t keeps Join_env.joined_env
       (Join_env.n_way_join_simples p fuel_of_env)
       (Join_env.import_type p fuel_of_env)
       (Join_env.n_way_join_env_extension p fuel_of_env) expand_head
       reduce_head_of_kind_naked_immediate _ _ fuel
       keeps_refl keeps_trans _ _ _ s s' ts joined Hstep).
  - intros s0 s0' kind simples result Hsimples.
    exact (n_way_join_simples_keeps fuel_of_env s0 s0' kind simples result
             Hsimples).
  - intros s0 s0' ty Himport.
    exact (import_type_keeps fuel_of_env s0 s0' ty Himport).
  - intros s0 s0' extensions joined0 Hextension.
    exact (n_way_join_env_extension_keeps fuel_of_env s0 s0' extensions
             joined0 Hextension).
Qed.

End Parameters.

(* ======================================================================== *)
(* The rounds                                                               *)
(* ======================================================================== *)

Section Rounds.

Variable jt : Join_env.n_way_join_type.
Variable choices : Join_env.choices.

Hypothesis jt_keeps :
  forall (s s' : Join_env.t) (ts : list (Index.t * flambda_type))
    (joined : Or_unknown.t flambda_type),
    jt s ts = Some (joined, s') -> keeps s s'.

Lemma round_keeps (s s' : Join_env.t)
    (equations : finite_map (Keyed.finite_map Index.t flambda_type))
    (relations relations' : Join_env.inverse_relations) :
  Join_env.n_way_join_round choices jt s equations relations
  = Some (relations', s') ->
  keeps s s'.
Proof.
  intros Hround. unfold Join_env.n_way_join_round in Hround.
  refine (fold_some_invariant _
            (fun a : Join_env.inverse_relations * Join_env.t =>
               keeps s (snd a))
            (fun _ => eq_refl) _ (compact equations) (relations, s)
            (relations', s') (keeps_refl s) Hround).
  intros [relations0 s0] [relations1 s1] [var types] H0 Hstep.
  cbn [fst snd] in Hstep, H0 |- *.
  destruct (jt s0 (Index.bindings types)) as [[joined s2] | ] eqn:Hjoin;
    [ | discriminate ].
  pose proof (keeps_trans _ _ _ H0 (jt_keeps _ _ _ _ Hjoin)) as H2.
  destruct joined as [ty | ].
  - destruct (Join_env.recover_relations_on choices s2 var types).
    + destruct (Join_env.recover_inverse_relations relations0 (Name_var var)
                  ty) as [[ty' relations2] | ]; [ | discriminate ].
      destruct (Join_env.add_equation_in_target_env s2 var ty') as [s3 | ]
        eqn:Hadd; [ | discriminate ].
      injection Hstep as _ <-.
      exact (keeps_trans _ _ _ H2 (add_equation_keeps _ _ _ _ Hadd)).
    + destruct (Join_env.add_equation_in_target_env s2 var ty) as [s3 | ]
        eqn:Hadd; [ | discriminate ].
      injection Hstep as _ <-.
      exact (keeps_trans _ _ _ H2 (add_equation_keeps _ _ _ _ Hadd)).
  - injection Hstep as _ <-. exact H2.
Qed.

Lemma delayed_equations_keeps :
  forall (fuel : nat) (s s' : Join_env.t)
    (relations relations' : Join_env.inverse_relations)
    (equations : finite_map (Keyed.finite_map Index.t flambda_type)),
    Join_env.n_way_join_delayed_equations fuel choices jt s relations
      equations
    = Some (relations', s') ->
    keeps s s'.
Proof.
  induction fuel as [ | fuel IH];
    intros s s' relations relations' equations Hloop; [ discriminate | ].
  cbn [Join_env.n_way_join_delayed_equations] in Hloop.
  destruct (Keyed.is_empty equations).
  - injection Hloop as _ <-. apply keeps_refl.
  - destruct (Join_env.n_way_join_round choices jt s equations relations)
      as [[relations1 s1] | ] eqn:Hround; [ | discriminate ].
    exact (keeps_trans _ _ _ (round_keeps _ _ _ _ _ Hround)
             (IH s1 s' relations1 relations' _ Hloop)).
Qed.

Lemma loop_keeps (p : Join_env.parameters) :
  forall (depth fuel : nat) (s s' : Join_env.t)
    (relations relations' : Join_env.inverse_relations)
    (existentials : finite_map (Simples_in_joined_envs.t * flambda_kind)),
    Join_env.n_way_join_loop depth p fuel choices jt s relations existentials
    = Some (relations', s') ->
    keeps s s'.
Proof.
  induction depth as [ | depth IH];
    intros fuel s s' relations relations' existentials Hloop;
    cbn [Join_env.n_way_join_loop] in Hloop.
  - injection Hloop as _ <-. apply keeps_refl.
  - destruct (Keyed.is_empty existentials).
    + injection Hloop as _ <-. apply keeps_refl.
    + destruct (Join_env.equations_of_existentials p s (compact existentials))
        as [equations | ]; [ | discriminate ].
      destruct (Join_env.n_way_join_delayed_equations fuel choices jt s
                  relations equations) as [[relations1 s1] | ] eqn:Hdelayed;
        [ | discriminate ].
      exact (keeps_trans _ _ _
               (delayed_equations_keeps _ _ _ _ _ _ Hdelayed)
               (IH fuel s1 s' relations1 relations' _ Hloop)).
Qed.

End Rounds.

(* ======================================================================== *)
(* The last phase                                                           *)
(* ======================================================================== *)

(* The environment answered knows no variable that the environment given
   does not know. *)
Definition no_new_variable (tenv tenv' : Typing_env.t) : Prop :=
  forall x : variable,
    Typing_env.mem None tenv' (Name_var x) = true ->
    Typing_env.mem None tenv (Name_var x) = true.

(* What is assumed of the meet of expanded types, through the function
   that adds an environment extension: at an environment that has the
   invariant, the environment answered has it and knows no variable that
   the first does not know. *)
Definition extension_brings_no_variable (inv : Typing_env.t -> Prop)
    (mh : meet_expanded_head) : Prop :=
  forall (menv menv' : Meet_env.t) (extension : env_extension),
    inv (Meet_env.typing_env menv) ->
    Meet_env.add_env_extension menv extension mh = Some menv' ->
    inv (Meet_env.typing_env menv')
    /\ no_new_variable (Meet_env.typing_env menv) (Meet_env.typing_env menv').

Section Last_phase.

Variable inv : Typing_env.t -> Prop.

Hypothesis inv_add_variable :
  forall (tenv : Typing_env.t) (var : variable) (kind : flambda_kind)
    (name_mode : Name_mode.t),
    inv tenv ->
    inv (Typing_env.add_variable_definition tenv var kind name_mode).

Variable mh : meet_expanded_head.

Hypothesis mh_brings_no_variable : extension_brings_no_variable inv mh.

(* The imported variables are defined. *)
Lemma imported_defined :
  forall (variables : list (variable * flambda_kind)) (menv : Meet_env.t),
    inv (Meet_env.typing_env menv) ->
    let menv' :=
      List.fold_left
        (fun target_env binding =>
           Meet_env.add_variable_definition target_env (fst binding)
             (snd binding) Name_mode.in_types)
        variables menv
    in
    inv (Meet_env.typing_env menv')
    /\ forall x : variable,
         Typing_env.mem None (Meet_env.typing_env menv') (Name_var x) = true ->
         Typing_env.mem None (Meet_env.typing_env menv) (Name_var x) = true
         \/ In x (map fst variables).
Proof.
  induction variables as [ | [var kind] variables IH]; intros menv Hinv.
  - cbn. split; [ exact Hinv | ]. intros x Hx. left. exact Hx.
  - cbn [List.fold_left fst snd map].
    destruct (IH (Meet_env.add_variable_definition menv var kind
                    Name_mode.in_types)
                (inv_add_variable _ var kind Name_mode.in_types Hinv))
      as [Hinv' Hmem].
    split; [ exact Hinv' | ].
    intros x Hx. destruct (Hmem x Hx) as [Hx' | Hin].
    + destruct (mem_add_variable _ var kind Name_mode.in_types x Hx')
        as [-> | Hold].
      * right. left. reflexivity.
      * left. exact Hold.
    + right. right. exact Hin.
Qed.

(* What the fold over the existential variables carries: the target,
   the types to put for the variables removed, the equations, the
   inverse relations and the definitions. *)
Definition carried : Type :=
  Meet_env.t * list (variable * flambda_type) * finite_map flambda_type
  * Join_env.inverse_relations
  * finite_map (Simples_in_joined_envs.t * flambda_kind).

Definition target_of (a : carried) : Meet_env.t := fst (fst (fst (fst a))).

Definition definitions_of (a : carried)
    : finite_map (Simples_in_joined_envs.t * flambda_kind) :=
  snd a.

(* A step of that fold removes the definition of the variable, or
   defines the variable in the target, or moves its definition. *)
Definition step_of_last_phase
    (step : option carried -> variable * flambda_kind -> option carried)
    : Prop :=
  (forall binding : variable * flambda_kind, step None binding = None)
  /\ forall (a a' : carried) (var : variable) (kind : flambda_kind),
       step (Some a) (var, kind) = Some a' ->
       (target_of a' = target_of a
        /\ definitions_of a' = unbind var (definitions_of a))
       \/ (target_of a'
           = Meet_env.add_variable_definition (target_of a) var kind
               Name_mode.in_types
           /\ definitions_of a' = definitions_of a)
       \/ (target_of a' = target_of a
           /\ exists to_ : variable,
                definitions_of a'
                = Join_env.move_definition (definitions_of a) var to_).

(* After the fold, every variable that the target knows was known
   before the fold or has a definition. *)
Lemma existentials_defined
    (step : option carried -> variable * flambda_kind -> option carried)
    (before : Typing_env.t) :
  step_of_last_phase step ->
  forall (variables : list (variable * flambda_kind)) (a a' : carried),
    NoDup (map fst variables) ->
    List.fold_left step variables (Some a) = Some a' ->
    inv (Meet_env.typing_env (target_of a)) ->
    (forall x : variable,
       Typing_env.mem None (Meet_env.typing_env (target_of a)) (Name_var x)
       = true ->
       Typing_env.mem None before (Name_var x) = true
       \/ (is_bound x (definitions_of a) = true
           /\ ~ In x (map fst variables))) ->
    (forall y : variable,
       In y (map fst variables) -> is_bound y (definitions_of a) = true) ->
    inv (Meet_env.typing_env (target_of a'))
    /\ forall x : variable,
         Typing_env.mem None (Meet_env.typing_env (target_of a')) (Name_var x)
         = true ->
         Typing_env.mem None before (Name_var x) = true
         \/ is_bound x (definitions_of a') = true.
Proof.
  intros [Hnone Hstep].
  induction variables as [ | [var kind] variables IH];
    intros a a' Hnodup Hfold Hinv Hknown Hbound.
  - injection Hfold as <-. split; [ exact Hinv | ].
    intros x Hx. destruct (Hknown x Hx) as [Hbefore | [Hdefined _]];
      [ left; exact Hbefore | right; exact Hdefined ].
  - cbn [List.fold_left] in Hfold. cbn [map fst] in Hnodup, Hknown, Hbound.
    inversion Hnodup as [ | var0 rest Hfresh Hnodup' ]; subst var0 rest.
    destruct (step (Some a) (var, kind)) as [a1 | ] eqn:Ha1;
      [ | rewrite (fold_none step Hnone) in Hfold; discriminate ].
    assert (Hother :
      forall x : variable, ~ In x (var :: map fst variables) -> x <> var).
    { intros x Hx Heq. apply Hx. left. symmetry. exact Heq. }
    assert (Hlater :
      forall y : variable, In y (map fst variables) -> y <> var).
    { intros y Hy Heq. subst y. exact (Hfresh Hy). }
    destruct (Hstep a a1 var kind Ha1)
      as [[Htarget Hdefs] | [[Htarget Hdefs] | [Htarget [to_ Hdefs]]]].
    + (* The definition is removed. *)
      apply (IH a1 a' Hnodup' Hfold).
      * rewrite Htarget. exact Hinv.
      * intros x Hx. rewrite Htarget in Hx.
        destruct (Hknown x Hx) as [Hbefore | [Hdefined Hx']];
          [ left; exact Hbefore | ].
        right. split.
        -- rewrite Hdefs, (unbind_keeps_bound x var _ (Hother x Hx')).
           exact Hdefined.
        -- intros Hin. apply Hx'. right. exact Hin.
      * intros y Hy.
        rewrite Hdefs, (unbind_keeps_bound y var _ (Hlater y Hy)).
        apply Hbound. right. exact Hy.
    + (* The variable is defined. *)
      apply (IH a1 a' Hnodup' Hfold).
      * rewrite Htarget. cbn.
        exact (inv_add_variable _ var kind Name_mode.in_types Hinv).
      * intros x Hx. rewrite Htarget in Hx. rewrite Hdefs.
        destruct (mem_add_variable _ var kind Name_mode.in_types x Hx)
          as [-> | Hold].
        -- right. split; [ | exact Hfresh ]. apply Hbound. left. reflexivity.
        -- destruct (Hknown x Hold) as [Hbefore | [Hdefined Hx']];
             [ left; exact Hbefore | ].
           right. split; [ exact Hdefined | ].
           intros Hin. apply Hx'. right. exact Hin.
      * intros y Hy. rewrite Hdefs. apply Hbound. right. exact Hy.
    + (* The definition is moved. *)
      apply (IH a1 a' Hnodup' Hfold).
      * rewrite Htarget. exact Hinv.
      * intros x Hx. rewrite Htarget in Hx.
        destruct (Hknown x Hx) as [Hbefore | [Hdefined Hx']];
          [ left; exact Hbefore | ].
        right. split.
        -- rewrite Hdefs.
           exact (move_keeps_bound x var to_ _ (Hother x Hx') Hdefined).
        -- intros Hin. apply Hx'. right. exact Hin.
      * intros y Hy. rewrite Hdefs.
        apply (move_keeps_bound y var to_ _ (Hlater y Hy)).
        apply Hbound. right. exact Hy.
Qed.

(* In a hypothesis that says that a match on an option is some answer,
   the option is an answer too. *)
Ltac answered H x Hx :=
  match type of H with
  | match ?scrutinee with _ => _ end = _ =>
    destruct scrutinee as [x | ] eqn:Hx; [ | discriminate H ]
  end;
  cbv beta iota in H.

(* The last phase: every variable that the target answered knows is
   known to the environment of the meet given, or was imported, or has
   a definition among those answered. *)
Lemma define_accounted (fuel : nat) (s : Join_env.t)
    (source_env target_env : Meet_env.t)
    (relations : Join_env.inverse_relations)
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)) :
  accounted_state s ->
  inv (Meet_env.typing_env source_env) ->
  Join_env.define_or_eliminate_variables_and_add_equations meet_env_functions
    fuel mh s source_env relations
  = Some (target_env, definitions) ->
  forall x : variable,
    Typing_env.mem None (Meet_env.typing_env target_env) (Name_var x) = true ->
    Typing_env.mem None (Meet_env.typing_env source_env) (Name_var x) = true
    \/ is_bound x
         (Bindings_in_target_env.imported_variables (Join_env.bindings s))
       = true
    \/ is_bound x definitions = true.
Proof.
  intros [_ Hexistential] Hinv Hdefine.
  unfold Join_env.define_or_eliminate_variables_and_add_equations in Hdefine.
  cbv zeta in Hdefine.
  cbn [Join_env.add_variable_definition Join_env.add_env_extension
         Join_env.current_typing_env meet_env_functions] in Hdefine.
  destruct (imported_defined
              (Bindings_in_target_env.imported_variables_in_order
                 (Join_env.bindings s))
              source_env Hinv) as [Hinv0 Himported].
  cbv zeta in Hinv0, Himported.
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
  injection Hdefine as <- <-.
  (* The fold over the existential variables. *)
  match type of Hfold with
  | List.fold_left ?step _ _ = _ =>
    assert (Hstep : step_of_last_phase step)
  end.
  { split; [ intros binding; reflexivity | ].
    intros [[[[target_a to_expand_a] equations_a] relations_a] definitions_a]
      [[[[target_b to_expand_b] equations_b] relations_b] definitions_b]
      var kind Hstep.
    unfold target_of, definitions_of. cbn [fst snd] in Hstep |- *.
    cbv beta iota in Hstep.
    destruct (Join_env.choose_alias _ _) as [[canon_var | ] | ];
      [ | | discriminate ].
    - destruct (Join_env.move_equation equations_a var canon_var);
        [ | discriminate ].
      inversion Hstep. right. right.
      split; [ reflexivity | exists canon_var; reflexivity ].
    - destruct (_ && _); inversion Hstep.
      + left. split; reflexivity.
      + right. left. split; reflexivity. }
  destruct (existentials_defined _ (Meet_env.typing_env target0) Hstep
              (Bindings_in_target_env.existential_variables_in_order
                 (Join_env.bindings s))
              _ _ (keys_of_compact_distinct _) Hfold)
    as [Hinv1 Hdefined].
  { exact Hinv0. }
  { intros x Hx. left. exact Hx. }
  { intros y Hy. apply Hexistential.
    exact (key_of_compact_bound y _ Hy). }
  unfold target_of, definitions_of in Hinv1, Hdefined.
  cbn [fst snd] in Hinv1, Hdefined.
  (* The two extensions. *)
  destruct (mh_brings_no_variable _ _ _ Hinv1 Hextension1)
    as [Hinv2 Hnone2].
  destruct (mh_brings_no_variable _ _ _ Hinv2 Hextension2) as [_ Hnone3].
  intros x Hx.
  destruct (Hdefined x (Hnone2 x (Hnone3 x Hx))) as [Hx0 | Hx1];
    [ | right; right; exact Hx1 ].
  destruct (Himported x Hx0) as [Hsource | Hin].
  - left. exact Hsource.
  - right. left. exact (key_of_compact_bound x _ Hin).
Qed.

(* The join before the analysis is made: every variable that the target
   answered knows is known to the environment of the meet given or to a
   joined environment, or has a definition among those answered. *)
Lemma join0_accounted (p : Join_env.parameters) (fuel : nat)
    (choices : Join_env.choices) (jt : Join_env.n_way_join_type)
    (avoid : list variable) (source_env target_env : Meet_env.t)
    (source_tenv : Typing_env.t) (envs : Joined_envs.t)
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (names : list variable) :
  (forall (s s' : Join_env.t) (ts : list (Index.t * flambda_type))
     (joined : Or_unknown.t flambda_type),
     jt s ts = Some (joined, s') -> keeps s s') ->
  inv (Meet_env.typing_env source_env) ->
  Join_env.cut_and_n_way_join0 meet_env_functions p fuel choices jt mh avoid
    source_env source_tenv envs
  = Some (target_env, definitions, names) ->
  forall x : variable,
    Typing_env.mem None (Meet_env.typing_env target_env) (Name_var x) = true ->
    Typing_env.mem None (Meet_env.typing_env source_env) (Name_var x) = true
    \/ known_to_joined envs x
    \/ is_bound x definitions = true.
Proof.
  intros Hjt Hinv Hjoin. unfold Join_env.cut_and_n_way_join0 in Hjoin.
  destruct (Keyed.is_empty envs).
  { (* No environment is joined: the target is the source, made bottom. *)
    injection Hjoin as <- _ _. intros x Hx. left. exact Hx. }
  cbv zeta in Hjoin.
  set (s0 :=
         Join_env.create envs
           (Bindings_in_target_env.from_source_env avoid source_tenv)) in *.
  destruct (Join_env.join_aliases_into_bindings p fuel s0 envs)
    as [s1 | ] eqn:Haliases; [ | discriminate ].
  destruct (Join_env.n_way_join_delayed_equations fuel choices jt s1 [] _)
    as [[relations2 s2] | ] eqn:Hdelayed; [ | discriminate ].
  destruct (Join_env.n_way_join_loop _ p fuel choices jt s2 relations2 _)
    as [[relations3 s3] | ] eqn:Hloop; [ | discriminate ].
  destruct (Join_env.define_or_eliminate_variables_and_add_equations
              meet_env_functions fuel mh s3 _ relations3)
    as [[target0 definitions0] | ] eqn:Hdefine; [ | discriminate ].
  injection Hjoin as <- <- _.
  assert (H0 : accounted_state s0).
  { split; intros x Hx; discriminate Hx. }
  unfold Join_env.join_aliases_into_bindings in Haliases.
  pose proof (join_aliases_keeps p fuel _ _ _ s0 s1 Haliases) as H1.
  pose proof (delayed_equations_keeps jt choices Hjt _ _ _ _ _ _ Hdelayed)
    as H2.
  pose proof (loop_keeps jt choices Hjt p _ _ _ _ _ _ _ Hloop) as H3.
  destruct (keeps_trans _ _ _ (keeps_trans _ _ _ H1 H2) H3)
    as [Henvs Haccounted].
  specialize (Haccounted H0).
  intros x Hx.
  destruct (define_accounted fuel s3
              (Join_env.with_names_to_avoid meet_env_functions source_env
                 (Bindings_in_target_env.names_to_avoid (Join_env.bindings s3)))
              _ relations3 _ Haccounted Hinv Hdefine x Hx)
    as [Hsource | [Himported | Hdefined]].
  - left. exact Hsource.
  - right. left. pose proof (proj1 Haccounted x Himported) as Hknown.
    rewrite Henvs in Hknown. exact Hknown.
  - right. right. exact Hdefined.
Qed.

End Last_phase.

(* ======================================================================== *)
(* The join                                                                 *)
(* ======================================================================== *)

(* An environment that is joined is one of those given. *)
Lemma cut_for_joins_in (cut_after : Scope.t) :
  forall (envs : list (Index.t * Typing_env.t)) (joined : Joined_envs.t)
    (index : Index.t) (use : Typing_env.t)
    (equations : Keyed.finite_map name flambda_type),
    Join_env.cut_for_joins cut_after envs = Some joined ->
    In (index, (use, equations)) joined ->
    In (index, use) envs.
Proof.
  induction envs as [ | [index0 tenv] envs IH];
    intros joined index use equations Hcut Hin.
  - injection Hcut as <-. destruct Hin.
  - cbn [Join_env.cut_for_joins] in Hcut.
    destruct (Join_env.cut_for_joins cut_after envs) as [rest | ];
      [ | discriminate ].
    destruct (Typing_env.is_bottom tenv).
    + injection Hcut as <-. right. exact (IH rest _ _ _ eq_refl Hin).
    + destruct (Typing_env.cut tenv cut_after) as [level | ];
        [ | discriminate ].
      injection Hcut as <-. destruct Hin as [Heq | Hin].
      * injection Heq as <- <- _. left. reflexivity.
      * right. exact (IH rest _ _ _ eq_refl Hin).
Qed.

(* Where the two calls of [Meet_env.add_env_extension] of the last phase
   bring in no variable, every variable of the answer of the model's
   join is a variable of the source or of a use, or has a definition in
   the analysis. *)
Theorem join_answer_accounted_with :
  forall (inv : Typing_env.t -> Prop) (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    (forall (tenv : Typing_env.t) (var : variable) (kind : flambda_kind)
       (name_mode : Name_mode.t),
       inv tenv ->
       inv (Typing_env.add_variable_definition tenv var kind name_mode)) ->
    extension_brings_no_variable inv mh ->
    inv (source inputs) ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    forall x : variable,
      Typing_env.mem None target (Name_var x) = true ->
      Typing_env.mem None (source inputs) (Name_var x) = true
      \/ (exists (id : A) (use : Typing_env.t),
            In (id, use) (uses inputs)
            /\ Typing_env.mem None use (Name_var x) = true)
      \/ is_bound x (Analysis.definitions_in_joined_envs analysis) = true.
Proof.
  intros inv A join_choices join_depth fuel mh avoid inputs target analysis
    Hinv_add Hmh Hinv Hjoin x Hx.
  unfold model_join_with, join_with, cut_and_n_way_join_with_analysis
    in Hjoin.
  cbv zeta in Hjoin.
  destruct (Join_env.cut_for_joins _ _) as [envs | ] eqn:Hcut;
    [ | discriminate ].
  destruct (Join_env.cut_and_n_way_join0 _ _ _ _ _ _ _ _ _ _)
    as [[[target_env definitions] names] | ] eqn:Hjoin0; [ | discriminate ].
  destruct (Analysis.create _ _ _) as [analysis0 | ] eqn:Hcreate;
    [ | discriminate ].
  injection Hjoin as <- <-.
  rewrite (create_definitions _ _ _ _ Hcreate).
  assert (Hjt :
    forall (s s' : Join_env.t) (ts : list (Index.t * flambda_type))
      (joined : Or_unknown.t flambda_type),
      model_join_of_types join_depth fuel s ts = Some (joined, s') ->
      keeps s s').
  { intros s s' ts joined Hstep.
    exact (n_way_join_of_types_keeps (join_parameters join_depth)
             (fuel_of_env fuel) (fuel_of_types fuel) expand_head_for_join
             reduce_head_of_kind_naked_immediate s s' ts joined Hstep). }
  destruct (join0_accounted inv Hinv_add mh Hmh _ _ _ _ _
              (Join_env.create_meet_env meet_env_functions (source inputs))
              _ _ _ _ _ Hjt Hinv Hjoin0 x Hx)
    as [Hsource | [Hknown | Hdefined]].
  - left. exact Hsource.
  - right. left. destruct Hknown as (index & use & equations & Hin & Hmem).
    pose proof (cut_for_joins_in _ _ _ _ _ _ Hcut Hin) as Hgiven.
    apply in_map_iff in Hgiven.
    destruct Hgiven as ([index' [id use']] & Heq & Hnumbered).
    cbn [fst snd] in Heq. injection Heq as -> ->.
    exists id, use. split; [ | exact Hmem ].
    unfold Index.number in Hnumbered.
    exact (in_combine_r _ _ _ _ Hnumbered).
  - right. right. exact Hdefined.
Qed.

(* The same with no invariant. *)
Theorem join_answer_accounted :
  forall (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    (forall (menv menv' : Meet_env.t) (extension : env_extension),
       Meet_env.add_env_extension menv extension mh = Some menv' ->
       no_new_variable (Meet_env.typing_env menv) (Meet_env.typing_env menv'))
    ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    forall x : variable,
      Typing_env.mem None target (Name_var x) = true ->
      Typing_env.mem None (source inputs) (Name_var x) = true
      \/ (exists (id : A) (use : Typing_env.t),
            In (id, use) (uses inputs)
            /\ Typing_env.mem None use (Name_var x) = true)
      \/ is_bound x (Analysis.definitions_in_joined_envs analysis) = true.
Proof.
  intros A join_choices join_depth fuel mh avoid inputs target analysis Hmh.
  apply (join_answer_accounted_with (fun _ => True)).
  - intros tenv var kind name_mode _. exact I.
  - intros menv menv' extension _ Hextension.
    split; [ exact I | exact (Hmh menv menv' extension Hextension) ].
  - exact I.
Qed.
