(* The model's n-way join of one use defines no variable of its own, so
   the test of the analysis answers [true].

   The join is [model_join_with] (FlambdaJoinMeetSpec.v), for any test
   for recovering relations, depth, fuel, meet of expanded types and
   names to avoid. The statements have no premise on the inputs.

   - [join_of_one_use_has_no_definition]: where the inputs have one use
     and the join answers, the analysis has no definition.
   - [join_of_one_use_passes_the_test]: then [kept_defined_at_uses_b]
     (FlambdaJoinInTermsSpec.v) answers [true].

   The proof. A vector is a map from the indices of the environments
   joined to [Simple]s. The join makes a variable of its own, an
   existential variable, only where [Join_env.n_way_join_canonical_simples]
   answers [Existential_for_these_canonicals]. With one environment
   joined, of index [i0], every vector that the function is given has
   one binding that counts, at [i0], and for such a vector the function
   answers a [Simple] of the source or a variable to import. So the
   state of the join keeps [no_definition]: one environment is joined
   and no existential variable has a definition. The join of types
   keeps it by [n_way_join_keeps] (FlambdaJoinTypesKeepsProofs.v). The
   last phase answers the definitions of the state with some moved or
   removed, so it answers none. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinEnvSpec
  FlambdaJoinTypes FlambdaJoinTypesKeepsSpec FlambdaJoinTypesKeepsProofs
  FlambdaJoinTypesWithEnvSpec FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetSpec FlambdaJoinInTermsSpec.
Import ListNotations.

(* ======================================================================== *)
(* Lists and maps                                                           *)
(* ======================================================================== *)

Lemma fold_none {X Y : Type} (f : option X -> Y -> option X) :
  (forall y : Y, f None y = None) ->
  forall l : list Y, List.fold_left f l None = None.
Proof.
  intros Hnone. induction l as [ | y l IH]; [ reflexivity | ].
  cbn [List.fold_left]. rewrite Hnone. exact IH.
Qed.

(* A fold that stops at [None] keeps an invariant that each step keeps. *)
Lemma fold_some_invariant {X Y : Type} (f : option X -> Y -> option X)
    (invariant : X -> Prop) :
  (forall y : Y, f None y = None) ->
  (forall (x x' : X) (y : Y),
     invariant x -> f (Some x) y = Some x' -> invariant x') ->
  forall (l : list Y) (x x' : X),
    invariant x -> List.fold_left f l (Some x) = Some x' -> invariant x'.
Proof.
  intros Hnone Hstep. induction l as [ | y l IH]; intros x x' Hx Hfold.
  - injection Hfold as <-. exact Hx.
  - cbn [List.fold_left] in Hfold.
    destruct (f (Some x) y) as [x1 | ] eqn:Hy.
    + exact (IH x1 x' (Hstep x x1 y Hx Hy) Hfold).
    + rewrite (fold_none f Hnone) in Hfold. discriminate.
Qed.

Lemma filter_none {X : Type} (keep : X -> bool) (l : list X) :
  (forall x : X, In x l -> keep x = false) -> filter keep l = [].
Proof.
  induction l as [ | x l IH]; intros Hall; [ reflexivity | ].
  cbn [filter]. rewrite (Hall x (or_introl eq_refl)).
  apply IH. intros x' Hin. exact (Hall x' (or_intror Hin)).
Qed.

Lemma dedup_in (l : list Index.t) (k : Index.t) :
  In k (Keyed.dedup Index.equal l) -> In k l.
Proof.
  revert k. induction l as [ | k0 l IH]; intros k Hin; [ exact Hin | ].
  cbn [Keyed.dedup] in Hin. destruct Hin as [-> | Hin];
    [ left; reflexivity | ].
  right. apply IH. unfold Keyed.without in Hin.
  exact (proj1 (proj1 (filter_In _ _ _) Hin)).
Qed.

(* Every key of the map is [i]. *)
Definition keys_all {X : Type} (i : Index.t) (m : Keyed.finite_map Index.t X)
    : Prop :=
  forall (j : Index.t) (x : X), In (j, x) m -> j = i.

(* A map that is not empty, all of whose keys are [i], has one binding
   that counts. *)
Lemma compact_of_one_key {X : Type} (i : Index.t)
    (m : Keyed.finite_map Index.t X) :
  m <> [] ->
  keys_all i m ->
  exists x : X, Keyed.compact Index.equal m = [(i, x)].
Proof.
  intros Hne Hkeys. destruct m as [ | [j x] rest]; [ contradiction | ].
  assert (Hj : j = i) by exact (Hkeys j x (or_introl eq_refl)). subst j.
  exists x. unfold Keyed.compact, Keyed.domain.
  cbn [map fst Keyed.dedup].
  assert (Hrest :
    Keyed.without Index.equal [i] (Keyed.dedup Index.equal (map fst rest))
    = []).
  { unfold Keyed.without. apply filter_none. intros k Hk.
    apply dedup_in in Hk. apply in_map_iff in Hk.
    destruct Hk as ([k' x'] & Heq & Hin). cbn [fst] in Heq. subst k'.
    assert (Hk : k = i) by exact (Hkeys k x' (or_intror Hin)). subst k.
    unfold Keyed.among. cbn [existsb]. unfold Index.equal.
    rewrite Nat.eqb_refl. reflexivity. }
  rewrite Hrest. cbn [Keyed.tabulate flat_map Keyed.lookup].
  unfold Index.equal. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma compact_not_empty {X : Type} (m : Keyed.finite_map Index.t X) :
  m <> [] -> Keyed.compact Index.equal m <> [].
Proof.
  intros Hne. destruct m as [ | [j x] rest]; [ contradiction | ].
  unfold Keyed.compact, Keyed.domain.
  cbn [map fst Keyed.dedup Keyed.tabulate flat_map Keyed.lookup].
  unfold Index.equal. rewrite Nat.eqb_refl. cbv beta iota. cbn [app].
  discriminate.
Qed.

Lemma compact_empty {X : Type} (m : Keyed.finite_map Index.t X) :
  Keyed.compact Index.equal m <> [] -> m <> [].
Proof. intros Hne ->. apply Hne. reflexivity. Qed.

Lemma keys_all_of_compact {X : Type} (i : Index.t)
    (m : Keyed.finite_map Index.t X) :
  m <> [] -> keys_all i (Keyed.compact Index.equal m) -> keys_all i m.
Proof.
  intros Hne Hkeys j x Hin.
  (* The key [j] is in the domain, and is bound in the map. *)
  assert (Hbound :
    exists x' : X, In (j, x') (Keyed.compact Index.equal m)).
  { unfold Keyed.compact, Keyed.tabulate. clear Hkeys Hne.
    assert (Hdomain :
      exists k : Index.t,
        In k (Keyed.domain Index.equal m) /\ Index.equal j k = true).
    { unfold Keyed.domain.
      assert (Hj : In j (map fst m)) by exact (in_map fst m (j, x) Hin).
      revert Hj. generalize (map fst m) as keys. clear.
      induction keys as [ | k keys IH]; intros Hj; [ contradiction | ].
      cbn [Keyed.dedup]. destruct (Index.equal j k) eqn:Hjk.
      - exists k. split; [ left; reflexivity | exact Hjk ].
      - destruct Hj as [-> | Hj].
        { unfold Index.equal in Hjk. rewrite Nat.eqb_refl in Hjk.
          discriminate. }
        destruct (IH Hj) as (k' & Hk' & Heq). exists k'.
        split; [ | exact Heq ]. right. unfold Keyed.without.
        apply filter_In. split; [ exact Hk' | ].
        unfold Keyed.among. cbn [existsb].
        apply Nat.eqb_eq in Heq. subst k'. rewrite Hjk. reflexivity. }
    destruct Hdomain as (k & Hk & Heq). apply Nat.eqb_eq in Heq. subst k.
    assert (Hlookup : exists x' : X, Keyed.lookup Index.equal j m = Some x').
    { clear Hk. induction m as [ | [k0 x0] m IH]; [ contradiction | ].
      cbn [Keyed.lookup]. destruct (Index.equal j k0) eqn:Hjk0;
        [ exists x0; reflexivity | ].
      destruct Hin as [Heq | Hin]; [ | exact (IH Hin) ].
      injection Heq as -> _. unfold Index.equal in Hjk0.
      rewrite Nat.eqb_refl in Hjk0. discriminate. }
    destruct Hlookup as (x' & Hlookup). exists x'.
    apply in_flat_map. exists j. split; [ exact Hk | ].
    rewrite Hlookup. left. reflexivity. }
  destruct Hbound as (x' & Hx'). exact (Hkeys j x' Hx').
Qed.

Lemma keys_all_map_values {X Y : Type} (i : Index.t) (f : X -> Y)
    (m : Keyed.finite_map Index.t X) :
  keys_all i (Keyed.map_values f m) -> keys_all i m.
Proof.
  intros Hkeys j x Hin. apply (Hkeys j (f x)). unfold Keyed.map_values.
  apply in_map_iff. exists (j, x). split; [ reflexivity | exact Hin ].
Qed.

(* ======================================================================== *)
(* One environment joined                                                   *)
(* ======================================================================== *)

Section One_env.

(* The one environment joined, with the equations of its level, and its
   index. *)
Variable i0 : Index.t.
Variable e0 : Typing_env.t * Keyed.finite_map name flambda_type.

Lemma get_nth_one (j : Index.t) (tenv : Typing_env.t) :
  Joined_envs.get_nth_joined_env [(i0, e0)] j = Some tenv -> j = i0.
Proof.
  unfold Joined_envs.get_nth_joined_env. cbn [Keyed.lookup].
  destruct (Index.equal j i0) eqn:Heq; [ | discriminate ].
  intros _. apply Nat.eqb_eq. exact Heq.
Qed.

(* The canonical [Simple]s of types that are aliases: a vector with the
   keys of the types. *)
Lemma canonicals_of_alias_types_keys :
  forall (types : list (Index.t * flambda_type))
    (canonicals : Simples_in_joined_envs.t),
    Joined_envs.canonicals_of_alias_types [(i0, e0)] types
    = Some (Some canonicals) ->
    keys_all i0 canonicals /\ (types <> [] -> canonicals <> []).
Proof.
  induction types as [ | [index ty] types IH]; intros canonicals H.
  - cbn in H. injection H as <-.
    split; [ intros j x [] | intros Hne; contradiction ].
  - cbn [Joined_envs.canonicals_of_alias_types] in H.
    destruct (Joined_envs.get_nth_joined_env [(i0, e0)] index) as [env | ]
      eqn:Hnth; [ | discriminate ].
    destruct (Joined_envs.canonicals_of_alias_types [(i0, e0)] types)
      as [rest | ]; [ | discriminate ].
    destruct (get_alias_opt ty) as [alias | ]; [ | discriminate ].
    destruct rest as [rest | ]; [ | discriminate ].
    injection H as <-. destruct (IH rest eq_refl) as [Hkeys _].
    split; [ | intros _; discriminate ].
    intros j x [Heq | Hin].
    + injection Heq as <- _. exact (get_nth_one _ _ Hnth).
    + exact (Hkeys j x Hin).
Qed.

(* The vector of the canonical [Simple]s of a list of [Simple]s. *)
Lemma get_canonical_simples_keys :
  forall (simples : list (Index.t * simple))
    (acc canonicals : Simples_in_joined_envs.t),
    List.fold_left
      (fun acc binding =>
         let* acc := acc in
         let* env :=
           Joined_envs.get_nth_joined_env [(i0, e0)] (fst binding)
         in
         Some
           ((fst binding,
             Typing_env.get_canonical_simple_ignoring_name_mode env
               (snd binding))
            :: acc))
      simples (Some acc)
    = Some canonicals ->
    keys_all i0 acc ->
    keys_all i0 canonicals
    /\ (acc <> [] \/ simples <> [] -> canonicals <> []).
Proof.
  induction simples as [ | [index simple] simples IH];
    intros acc canonicals Hfold Hacc.
  - injection Hfold as <-. split; [ exact Hacc | ].
    intros [Hne | Hne]; [ exact Hne | contradiction ].
  - cbn [List.fold_left fst snd] in Hfold.
    destruct (Joined_envs.get_nth_joined_env [(i0, e0)] index) as [env | ]
      eqn:Hnth.
    + assert (Hacc' :
        keys_all i0
          ((index,
            Typing_env.get_canonical_simple_ignoring_name_mode env simple)
           :: acc)).
      { intros j x [Heq | Hin].
        - injection Heq as <- _. exact (get_nth_one _ _ Hnth).
        - exact (Hacc j x Hin). }
      destruct (IH _ canonicals Hfold Hacc') as [Hkeys Hne].
      split; [ exact Hkeys | ].
      intros _. apply Hne. left. discriminate.
    + rewrite fold_none in Hfold; [ discriminate | reflexivity ].
Qed.

(* One environment is joined, and no variable that the join made has a
   definition. *)
Definition no_definition (s : Join_env.t) : Prop :=
  Join_env.joined_envs s = [(i0, e0)]
  /\ Join_env.definitions_of_existentials s = [].

(* A step of the join keeps [no_definition]. *)
Definition keeps (s s' : Join_env.t) : Prop :=
  no_definition s -> no_definition s'.

Lemma keeps_refl (s : Join_env.t) : keeps s s.
Proof. intros H. exact H. Qed.

Lemma keeps_trans (s1 s2 s3 : Join_env.t) :
  keeps s1 s2 -> keeps s2 s3 -> keeps s1 s3.
Proof. intros H12 H23 H1. exact (H23 (H12 H1)). Qed.

Lemma same_fields_keeps (s s' : Join_env.t) :
  Join_env.joined_envs s' = Join_env.joined_envs s ->
  Join_env.definitions_of_existentials s'
  = Join_env.definitions_of_existentials s ->
  keeps s s'.
Proof.
  intros Henvs Hdefs [H1 H2]. split.
  - rewrite Henvs. exact H1.
  - rewrite Hdefs. exact H2.
Qed.

(* For a vector with one binding that counts, the join answers a
   [Simple] of the source or a variable to import. *)
Lemma canonical_of_one_key (s : Join_env.t)
    (canonicals canonicals' : Simples_in_joined_envs.t) :
  canonicals <> [] ->
  keys_all i0 canonicals ->
  Join_env.n_way_join_canonical_simples s canonicals
  <> Some (Join_env.Existential_for_these_canonicals canonicals').
Proof.
  intros Hne Hkeys.
  destruct (compact_of_one_key i0 canonicals Hne Hkeys) as [c Hcompact].
  unfold Join_env.n_way_join_canonical_simples,
    Source_env.candidate_canonical_in_source_env.
  rewrite Hcompact. cbn [List.fold_left snd Source_env.candidate_step].
  destruct c as [x | sym | const]; [ | discriminate | discriminate ].
  destruct (Source_env.exists_in_source_env (Join_env.source_env s) x);
    discriminate.
Qed.

Section Parameters.

Variable p : Join_env.parameters.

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

(* The vector given has one binding that counts, where one environment
   is joined. *)
Lemma add_equals_keeps
    (import_var : Join_env.t -> variable -> option Join_env.t)
    (s s' : Join_env.t) (kind : flambda_kind) (var : variable)
    (simples : Simples_in_joined_envs.t) :
  import_keeps import_var ->
  (no_definition s -> simples <> [] /\ keys_all i0 simples) ->
  Join_env.add_equals_in_joined_envs_with p import_var s kind var simples
  = Some s' ->
  keeps s s'.
Proof.
  intros Himport Hsimples Hadd.
  unfold Join_env.add_equals_in_joined_envs_with in Hadd.
  destruct (Join_env.n_way_join_canonical_simples s simples)
    as [[canonical | imported | canonicals] | ] eqn:Hcanonical;
    [ | | | discriminate ].
  - exact (add_equation_keeps _ _ _ _ Hadd).
  - destruct (import_var s imported) as [s1 | ] eqn:Hvar; [ | discriminate ].
    exact (keeps_trans _ _ _ (Himport _ _ _ Hvar)
             (add_equation_keeps _ _ _ _ Hadd)).
  - intros Hs. exfalso. destruct (Hsimples Hs) as [Hne Hkeys].
    exact (canonical_of_one_key s simples canonicals Hne Hkeys Hcanonical).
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

(* The state in which a variable has just been imported. *)
Definition imported (s : Join_env.t) (x : variable) (kind : flambda_kind)
    : Join_env.t :=
  {| Join_env.joined_envs := Join_env.joined_envs s;
     Join_env.types_in_target_env := Join_env.types_in_target_env s;
     Join_env.types_in_joined_envs := Join_env.types_in_joined_envs s;
     Join_env.aliases_of_existentials := Join_env.aliases_of_existentials s;
     Join_env.imported_vars := x :: Join_env.imported_vars s;
     Join_env.definitions_of_existentials :=
       Join_env.definitions_of_existentials s;
     Join_env.bindings :=
       Bindings_in_target_env.import_from_all_envs (Join_env.bindings s) x
         kind |}.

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
    as [kind | ]; [ | discriminate ].
  cbv zeta in Hbody. fold (imported s x kind) in Hbody.
  apply (keeps_trans s (imported s x kind) s');
    [ apply same_fields_keeps; reflexivity | ].
  destruct (Joined_envs.find_imported_var _ x kind) as [types | ];
    [ | discriminate ].
  destruct (existsb _ (Keyed.compact Index.equal types)) eqn:Halias.
  - destruct
      (Joined_envs.get_alias_then_canonical_simple_ignoring_name_mode_exn
         _ _) as [[canonical_simples | ] | ] eqn:Hcanonicals;
      try discriminate.
    refine (add_equals_keeps _ _ _ _ _ _ Himport _ Hbody).
    intros [Henvs _].
    unfold Joined_envs.get_alias_then_canonical_simple_ignoring_name_mode_exn
      in Hcanonicals.
    rewrite Henvs in Hcanonicals.
    destruct (canonicals_of_alias_types_keys _ _ Hcanonicals)
      as [Hkeys Hne].
    split; [ | exact Hkeys ]. apply Hne. apply compact_not_empty.
    unfold Keyed.map_values. destruct types as [ | binding types];
      [ discriminate Halias | discriminate ].
  - exact (concrete_keeps _ _ _ _ _ Himport Hbody).
Qed.

Lemma import_var_keeps (fuel : nat) :
  import_keeps (Join_env.import_var_transitive p fuel).
Proof.
  induction fuel as [ | fuel IH].
  - intros s s' x H. discriminate.
  - exact (import_body_keeps _ IH).
Qed.

Lemma choose_not_empty {X : Type} (m : Keyed.finite_map Index.t X)
    (binding : Index.t * X) :
  Index.choose m = Some binding -> Keyed.compact Index.equal m <> [].
Proof.
  unfold Index.choose, Index.bindings. intros Hchoose Hempty.
  rewrite Hempty in Hchoose. discriminate.
Qed.

Lemma import_or_delay_keeps (fuel : nat) (s s' : Join_env.t)
    (var : variable) (types : Keyed.finite_map Index.t flambda_type) :
  Join_env.import_or_delay_n_way_join_type p fuel s var types = Some s' ->
  keeps s s'.
Proof.
  intros Himport.
  unfold Join_env.import_or_delay_n_way_join_type,
    Join_env.import_or_delay_n_way_join_type_with in Himport.
  destruct (Index.choose types) as [[index0 any_ty] | ] eqn:Hchoose;
    [ | discriminate ].
  destruct
    (Joined_envs.get_alias_then_canonical_simple_ignoring_name_mode_exn
       (Join_env.joined_envs s) types)
    as [[canonicals | ] | ] eqn:Hcanonicals; [ | | discriminate ].
  - refine (add_equals_keeps _ _ _ _ _ _ (import_var_keeps fuel) _ Himport).
    intros [Henvs _].
    unfold Joined_envs.get_alias_then_canonical_simple_ignoring_name_mode_exn
      in Hcanonicals.
    rewrite Henvs in Hcanonicals.
    destruct (canonicals_of_alias_types_keys _ _ Hcanonicals)
      as [Hkeys Hne].
    split; [ | exact Hkeys ]. apply Hne.
    exact (choose_not_empty _ _ Hchoose).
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
    as [canonicals | ] eqn:Hcanonicals; [ | discriminate ].
  destruct (Join_env.n_way_join_canonical_simples s canonicals)
    as [[simple0 | var | canonicals'] | ] eqn:Hcanonical;
    [ | | | discriminate ].
  - injection Hjoin as _ <-. apply keeps_refl.
  - destruct (Join_env.import_var_transitive p fuel s var) as [s1 | ]
      eqn:Himport; [ | discriminate ].
    injection Hjoin as _ <-.
    exact (import_var_keeps fuel _ _ _ Himport).
  - intros [Henvs _]. exfalso.
    unfold Joined_envs.get_canonical_simples_ignoring_name_mode
      in Hcanonicals.
    rewrite Henvs in Hcanonicals.
    destruct (get_canonical_simples_keys _ _ _ Hcanonicals)
      as [Hkeys Hne]; [ intros j x [] | ].
    refine (canonical_of_one_key s canonicals canonicals' _ Hkeys
              Hcanonical).
    apply Hne. right. discriminate.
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

End One_env.

(* ======================================================================== *)
(* The last phase and the join                                              *)
(* ======================================================================== *)

(* The last phase answers no definition where the state has none. *)
Lemma define_answers_no_definition {meet_env meet_expanded_head : Type}
    (ops : Join_env.meet_env_functions meet_env meet_expanded_head)
    (fuel : nat) (mh : meet_expanded_head) (s : Join_env.t)
    (source_env target_env : meet_env)
    (relations : Join_env.inverse_relations)
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)) :
  Join_env.definitions_of_existentials s = [] ->
  Join_env.define_or_eliminate_variables_and_add_equations ops fuel mh s
    source_env relations
  = Some (target_env, definitions) ->
  definitions = [].
Proof.
  intros Hnone Hdefine.
  unfold Join_env.define_or_eliminate_variables_and_add_equations in Hdefine.
  cbv zeta in Hdefine. rewrite Hnone in Hdefine.
  match type of Hdefine with
  | match ?fold with _ => _ end = _ =>
    destruct fold
      as [[[[[target0 to_expand] equations] relations0] definitions0] | ]
      eqn:Hfold; [ | discriminate ]
  end.
  cbv beta iota in Hdefine.
  repeat (match type of Hdefine with
          | match ?scrutinee with _ => _ end = _ =>
            destruct scrutinee; [ | discriminate ]
          end; cbv beta iota in Hdefine).
  injection Hdefine as _ <-.
  change (snd (target0, to_expand, equations, relations0, definitions0)
          = []).
  refine (fold_some_invariant _ (fun acc => snd acc = []) (fun _ => eq_refl)
            _ _ _ _ _ Hfold); [ | reflexivity ].
  intros [[[[target1 to_expand1] equations1] relations1] definitions1]
    [[[[target2 to_expand2] equations2] relations2] definitions2]
    [var var_kind] Hinvariant Hstep.
  cbn [snd] in Hinvariant |- *. subst definitions1.
  cbv beta iota in Hstep. cbn [fst snd] in Hstep.
  destruct (Join_env.choose_alias _ _) as [[canon_var | ] | ];
    [ | | discriminate ].
  - destruct (Join_env.move_equation equations1 var canon_var);
      [ | discriminate ].
    inversion Hstep. reflexivity.
  - destruct (_ && _); inversion Hstep; reflexivity.
Qed.

Lemma create_definitions {A : Type}
    (external_ids : Keyed.finite_map Index.t A) (joined_envs : Joined_envs.t)
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (analysis : Analysis.t A) :
  Analysis.create external_ids joined_envs definitions = Some analysis ->
  Analysis.definitions_in_joined_envs analysis = definitions.
Proof.
  unfold Analysis.create. intros Hcreate.
  destruct (Analysis.definitions_at_normal_mode joined_envs
              (compact definitions)); [ | discriminate ].
  injection Hcreate as <-. reflexivity.
Qed.

(* The join of one environment answers no definition, given a join of
   types that keeps [no_definition]. *)
Lemma join0_answers_no_definition {meet_env meet_expanded_head : Type}
    (ops : Join_env.meet_env_functions meet_env meet_expanded_head)
    (p : Join_env.parameters) (fuel : nat) (choices : Join_env.choices)
    (jt : Join_env.n_way_join_type) (mh : meet_expanded_head)
    (avoid : list variable) (source_env target_env : meet_env)
    (source_tenv : Typing_env.t) (i0 : Index.t)
    (e0 : Typing_env.t * Keyed.finite_map name flambda_type)
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (names : list variable) :
  (forall (s s' : Join_env.t) (ts : list (Index.t * flambda_type))
     (joined : Or_unknown.t flambda_type),
     jt s ts = Some (joined, s') -> keeps i0 e0 s s') ->
  Join_env.cut_and_n_way_join0 ops p fuel choices jt mh avoid source_env
    source_tenv [(i0, e0)]
  = Some (target_env, definitions, names) ->
  definitions = [].
Proof.
  intros Hjt Hjoin. unfold Join_env.cut_and_n_way_join0 in Hjoin.
  cbn [Keyed.is_empty] in Hjoin. cbv zeta in Hjoin.
  set (s0 :=
         Join_env.create [(i0, e0)]
           (Bindings_in_target_env.from_source_env avoid source_tenv)) in *.
  destruct (Join_env.join_aliases_into_bindings p fuel s0 [(i0, e0)])
    as [s1 | ] eqn:Haliases; [ | discriminate ].
  destruct (Join_env.n_way_join_delayed_equations fuel choices jt s1 [] _)
    as [[relations2 s2] | ] eqn:Hdelayed; [ | discriminate ].
  destruct (Join_env.n_way_join_loop _ p fuel choices jt s2 relations2 _)
    as [[relations3 s3] | ] eqn:Hloop; [ | discriminate ].
  destruct (Join_env.define_or_eliminate_variables_and_add_equations ops fuel
              mh s3 _ relations3)
    as [[target0 definitions0] | ] eqn:Hdefine; [ | discriminate ].
  injection Hjoin as _ <- _.
  assert (H0 : no_definition i0 e0 s0) by (split; reflexivity).
  unfold Join_env.join_aliases_into_bindings in Haliases.
  pose proof (join_aliases_keeps i0 e0 p fuel _ _ _ s0 s1 Haliases H0) as H1.
  pose proof (delayed_equations_keeps i0 e0 jt choices Hjt _ _ _ _ _ _
                Hdelayed H1) as H2.
  pose proof (loop_keeps i0 e0 jt choices Hjt p _ _ _ _ _ _ _ Hloop H2)
    as H3.
  exact (define_answers_no_definition ops fuel mh s3 _ _ relations3 _
           (proj2 H3) Hdefine).
Qed.

(* ======================================================================== *)
(* The join of one use                                                      *)
(* ======================================================================== *)

(* Where the inputs have one use and the model's join answers, the
   analysis has no definition. *)
Theorem join_of_one_use_has_no_definition :
  forall (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (id : A) (use target : Typing_env.t)
    (analysis : Analysis.t A),
    uses inputs = [(id, use)] ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    Analysis.definitions_in_joined_envs analysis = [].
Proof.
  intros A join_choices join_depth fuel mh avoid inputs id use target
    analysis Huses Hjoin.
  unfold model_join_with, join_with, cut_and_n_way_join_with_analysis
    in Hjoin.
  rewrite Huses in Hjoin. unfold Index.number in Hjoin. cbv zeta in Hjoin.
  cbn [length seq combine map fst snd Join_env.cut_for_joins] in Hjoin.
  destruct (Typing_env.is_bottom use).
  - (* The use is bottom: no environment is joined. *)
    unfold Join_env.cut_and_n_way_join0 in Hjoin.
    cbn [Keyed.is_empty] in Hjoin. cbv beta iota in Hjoin.
    destruct (Analysis.create _ _ _) as [analysis0 | ] eqn:Hcreate;
      [ | discriminate ].
    injection Hjoin as _ <-. exact (create_definitions _ _ _ _ Hcreate).
  - destruct (Typing_env.cut use (cut_after inputs)) as [level | ];
      [ | discriminate ].
    cbv beta iota in Hjoin.
    destruct (Join_env.cut_and_n_way_join0 _ _ _ _ _ _ _ _ _ _)
      as [[[target_env definitions] names] | ] eqn:Hjoin0;
      [ | discriminate ].
    destruct (Analysis.create _ _ _) as [analysis0 | ] eqn:Hcreate;
      [ | discriminate ].
    injection Hjoin as _ <-.
    rewrite (create_definitions _ _ _ _ Hcreate).
    refine (join0_answers_no_definition _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              Hjoin0).
    intros s s' ts joined Hstep.
    exact (n_way_join_of_types_keeps _ _ (join_parameters join_depth)
             (fuel_of_env fuel) (fuel_of_types fuel) expand_head_for_join
             reduce_head_of_kind_naked_immediate s s' ts joined Hstep).
Qed.

(* Then the test of the analysis answers [true]. *)
Theorem join_of_one_use_passes_the_test :
  forall (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (id : A) (use target : Typing_env.t)
    (analysis : Analysis.t A),
    uses inputs = [(id, use)] ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    kept_defined_at_uses_b inputs analysis = true.
Proof.
  intros A join_choices join_depth fuel mh avoid inputs id use target
    analysis Huses Hjoin.
  unfold kept_defined_at_uses_b.
  rewrite (join_of_one_use_has_no_definition A join_choices join_depth fuel
             mh avoid inputs id use target analysis Huses Hjoin).
  reflexivity.
Qed.
