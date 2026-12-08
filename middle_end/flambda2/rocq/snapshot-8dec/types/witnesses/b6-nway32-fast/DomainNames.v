(* The domain of the meet, for any names to avoid.

   This file is written by make-domain-names.py from B2S's files of
   the domain: DomainSim.v, DomainWalk.v, DomainDisjunction.v,
   DomainHeads.v, and three theorems of DomainTheorem.v
   ([step_simulated], [meet_expanded_head_simulated],
   [model_join_keeps_two_scoped]). The definitions and the proofs are
   B2S's text.

   ONE THING IS CHANGED. B2S's files compare a meet with a join inside
   it, run on an environment of the meet, with the meet with the join
   that forgets, run on that environment with NO name to avoid
   ([erase]). Here the second meet is run on that environment with a
   GIVEN LIST of names to avoid ([names_given]), and [erase] puts that
   list in the place of the names of an environment. The list is a
   variable of the section that holds the whole file, so every
   definition and theorem that reads it takes it as its first
   argument, and holds for every list.

   What this gives that B2S's files do not: with the names to avoid of
   the environment itself for the list, the second meet is run on the
   environment itself. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetExamplesSpec FlambdaMeetEnvAliasOfBlockProofs FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinMeet.
From OxCamlFlambda2Types Require Import Domain DomainJoin.
Import ListNotations.

Section Names.

(* The names to avoid that the second meet is given. *)
Variable names_given : list variable.

(* ---- From DomainSim.v ---- *)

(* ======================================================================== *)
(* What is compared                                                         *)
(* ======================================================================== *)

(* The environment of a meet, with the names to avoid that are given. *)
Definition erase (env : Meet_env.t) : Meet_env.t :=
  Meet_env.with_names_to_avoid env names_given.

Definition erase_result {A : Type} (result : Meet_result.t A)
    : Meet_result.t A :=
  match result with
  | Meet_result.Bottom r => Meet_result.Bottom r
  | Meet_result.Ok r env => Meet_result.Ok r (erase env)
  end.

Definition erase_or_bottom (result : Or_bottom.t Meet_env.t)
    : Or_bottom.t Meet_env.t :=
  match result with
  | Or_bottom.Bottom => Or_bottom.Bottom
  | Or_bottom.Ok env => Or_bottom.Ok (erase env)
  end.

(* [flat] and [mild], of an expanded type. *)
Definition flat_head (head : Expanded_type.head) : bool :=
  match head with
  | Expanded_type.Head_value head => flat_head_of_kind_value head
  | Expanded_type.Head_naked_immediate head => no_relation head
  | Expanded_type.Head_naked_number _ _ | Expanded_type.Head_rec_info _
  | Expanded_type.Head_region _ => true
  end.

Definition flat_x (expanded : Expanded_type.t) : bool :=
  match Expanded_type.descr expanded with
  | Ok head => flat_head head
  | Unknown | Bottom => true
  end.

Definition mild_head (head : Expanded_type.head) : bool :=
  match head with
  | Expanded_type.Head_value head => mild_head_of_kind_value head
  | Expanded_type.Head_naked_immediate head => no_relation head
  | Expanded_type.Head_naked_number _ _ | Expanded_type.Head_rec_info _
  | Expanded_type.Head_region _ => true
  end.

Definition mild_x (expanded : Expanded_type.t) : bool :=
  match Expanded_type.descr expanded with
  | Ok head => mild_head head
  | Unknown | Bottom => true
  end.

(* The typing environment of the environment of a meet is plain. *)
Definition inv (env : Meet_env.t) : Prop :=
  plain_env (Meet_env.typing_env env) = true.

(* One expanded type is flat and the other is mild. *)
Definition in_domain (e1 e2 : Expanded_type.t) : Prop :=
  (flat_x e1 = true /\ mild_x e2 = true)
  \/ (mild_x e1 = true /\ flat_x e2 = true).

(* Two expanded types have heads of one sort: both of kind value, or
   both of naked immediates, and so on. *)
Definition same_sort (e e' : Expanded_type.t) : Prop :=
  match Expanded_type.descr e, Expanded_type.descr e' with
  | Ok (Expanded_type.Head_value _), Ok (Expanded_type.Head_value _)
  | Ok (Expanded_type.Head_naked_immediate _),
    Ok (Expanded_type.Head_naked_immediate _)
  | Ok (Expanded_type.Head_naked_number _ _),
    Ok (Expanded_type.Head_naked_number _ _)
  | Ok (Expanded_type.Head_rec_info _), Ok (Expanded_type.Head_rec_info _)
  | Ok (Expanded_type.Head_region _), Ok (Expanded_type.Head_region _) =>
    True
  | _, _ => False
  end.

(* What is said of an answer [Ok]: the environment is plain; the type
   answered is mild, and flat if both types are; a type that is
   neither input has a head of the sort of both. *)
Definition answer_in_domain (e1 e2 : Expanded_type.t)
    (r : meet_return_value Expanded_type.t) (env' : Meet_env.t) : Prop :=
  inv env'
  /\ mild_x (extract_value r e1 e2) = true
  /\ (flat_x e1 = true -> flat_x e2 = true ->
      flat_x (extract_value r e1 e2) = true)
  /\ forall e : Expanded_type.t,
       r = New_result e -> same_sort e1 e /\ same_sort e2 e.

(* The second meet answers as the first does, in the domain. *)
Definition simulated (mh1 mh2 : meet_expanded_head) : Prop :=
  forall (env : Meet_env.t) (e1 e2 : Expanded_type.t)
    (result : Meet_result.t Expanded_type.t),
    inv env ->
    in_domain e1 e2 ->
    mh1 env e1 e2 = Some result ->
    mh2 (erase env) e1 e2 = Some (erase_result result)
    /\ forall (r : meet_return_value Expanded_type.t) (env' : Meet_env.t),
         result = Meet_result.Ok r env' -> answer_in_domain e1 e2 r env'.

(* The join answers the environment of the meet, but for the names to
   avoid, where it joins two copies of it one scope further. The n-way
   join does (DomainJoin.v). *)
Definition join_keeps_two_scoped (join : join_scoped_envs) : Prop :=
  forall (mh : meet_expanded_head) (menv result : Meet_env.t),
    join mh (Typing_env.current_scope (Meet_env.typing_env menv)) menv
      (Meet_env.typing_env menv)
      [Typing_env.increment_scope (Meet_env.typing_env menv);
       Typing_env.increment_scope (Meet_env.typing_env menv)]
    = Some result ->
    erase result = erase menv.

(* ======================================================================== *)
(* Flat and mild types                                                      *)
(* ======================================================================== *)

Lemma bare_is_mild (t : flambda_type) :
  bare_naked_immediate t = true -> mild t = true.
Proof.
  destruct t as [ty | ty | k ty | ty | ty]; try discriminate.
  destruct ty as [ | [head | s] | ]; cbn; intros H;
    try reflexivity; exact H.
Qed.

Lemma unknown_is_mild (t : flambda_type) :
  is_obviously_unknown t = true -> mild t = true.
Proof.
  destruct t as [ty | ty | k ty | ty | ty];
    destruct ty as [ | [head | s] | ]; cbn; intros H;
    try reflexivity; discriminate H.
Qed.

(* A flat type is mild. *)
Lemma flat_head_of_kind_value_is_mild (head : head_of_kind_value) :
  flat_head_of_kind_value head = true -> mild_head_of_kind_value head = true.
Proof.
  destruct head as [non_null is_null].
  destruct non_null as [ | head | ]; [ reflexivity | | reflexivity ].
  destruct is_null as [ | is_null]; [ | discriminate ].
  cbn [flat_head_of_kind_value mild_head_of_kind_value].
  destruct head as [is_int immediates get_tag blocks extensions is_unique
                   | alloc_mode | k contents alloc_mode | closures alloc_mode
                   | strs];
    cbn [flat_non_null]; try discriminate.
  - destruct is_int; [ discriminate | ].
    destruct get_tag; [ discriminate | ].
    destruct blocks as [blocks | ]; [ | discriminate ].
    destruct extensions; [ | discriminate ].
    intros H. apply andb_true_iff in H. destruct H as [Hblocks Himmediates].
    cbn [mild_head_of_kind_value_non_null no_variable].
    destruct blocks as [known other mode].
    destruct known; [ | discriminate Hblocks ].
    destruct other; [ discriminate Hblocks | ].
    destruct immediates as [t | ].
    + rewrite (bare_is_mild t Himmediates). reflexivity.
    + reflexivity.
  - intros H. cbn [mild_head_of_kind_value_non_null].
    exact (unknown_is_mild contents H).
Qed.

Lemma flat_is_mild (t : flambda_type) : flat t = true -> mild t = true.
Proof.
  destruct t as [ty | ty | k ty | ty | ty]; try reflexivity.
  - destruct ty as [ | [head | s] | ]; try reflexivity.
    exact (flat_head_of_kind_value_is_mild head).
  - destruct ty as [ | [head | s] | ]; try reflexivity.
    cbn. intros H. exact H.
Qed.

Lemma flat_x_is_mild_x (e : Expanded_type.t) :
  flat_x e = true -> mild_x e = true.
Proof.
  unfold flat_x, mild_x. destruct (Expanded_type.descr e) as [ | head | ];
    try reflexivity.
  destruct head; try reflexivity; cbn.
  - apply flat_head_of_kind_value_is_mild.
  - intros H. exact H.
Qed.

Lemma in_domain_mild (e1 e2 : Expanded_type.t) :
  in_domain e1 e2 -> mild_x e1 = true /\ mild_x e2 = true.
Proof.
  intros [[H1 H2] | [H1 H2]]; split;
    try assumption; apply flat_x_is_mild_x; assumption.
Qed.

(* The expanded type of a type that is not an alias. *)
Lemma of_non_alias_flat (ty : flambda_type) (e : Expanded_type.t) :
  Expanded_type.of_non_alias_type ty = Some e ->
  flat ty = true -> flat_x e = true.
Proof.
  destruct ty as [ty | ty | k ty | ty | ty];
    destruct ty as [ | [head | s] | ]; cbn; intros H;
    try discriminate H; injection H as <-; cbn; intros Hflat;
    try reflexivity; exact Hflat.
Qed.

Lemma of_non_alias_mild (ty : flambda_type) (e : Expanded_type.t) :
  Expanded_type.of_non_alias_type ty = Some e ->
  mild ty = true -> mild_x e = true.
Proof.
  destruct ty as [ty | ty | k ty | ty | ty];
    destruct ty as [ | [head | s] | ]; cbn; intros H;
    try discriminate H; injection H as <-; cbn; intros Hmild;
    try reflexivity; exact Hmild.
Qed.

Lemma unknown_is_flat (k : flambda_kind) : flat (unknown k) = true.
Proof. destruct k as [ | [ ] | | ]; reflexivity. Qed.

Lemma bottom_is_flat (k : flambda_kind) : flat (bottom k) = true.
Proof. destruct k as [ | [ ] | | ]; reflexivity. Qed.

Lemma alias_is_flat (k : flambda_kind) (s : simple) :
  flat (alias_type_of k s) = true.
Proof. destruct k as [ | [ ] | | ]; reflexivity. Qed.

Lemma to_type_flat (e : Expanded_type.t) :
  flat_x e = true -> flat (Expanded_type.to_type e) = true.
Proof.
  unfold flat_x, Expanded_type.to_type.
  destruct (Expanded_type.descr e) as [ | head | ].
  - intros _. apply unknown_is_flat.
  - destruct head; cbn; intros H; try reflexivity; exact H.
  - intros _. apply bottom_is_flat.
Qed.

Lemma create_const_flat (c : const) :
  flat_x (Expanded_type.create_const c) = true.
Proof. destruct c; reflexivity. Qed.

(* ======================================================================== *)
(* Plain environments                                                       *)
(* ======================================================================== *)

Lemma forallb_filter_keeps {A : Type} (test keep : A -> bool) (l : list A) :
  forallb test l = true -> forallb test (filter keep l) = true.
Proof.
  induction l as [ | a l IH]; [ reflexivity | ].
  cbn. intros H. apply andb_true_iff in H. destruct H as [Ha Hl].
  destruct (keep a); cbn; [ rewrite Ha | ]; exact (IH Hl).
Qed.

Lemma lookup_in {K A : Type} (eqb : K -> K -> bool) (key : K)
    (bindings : list (K * A)) (a : A) :
  Keyed.lookup eqb key bindings = Some a ->
  exists key' : K, In (key', a) bindings.
Proof.
  induction bindings as [ | [bound a'] bindings IH]; [ discriminate | ].
  cbn. destruct (eqb key bound).
  - intros H. injection H as <-. exists bound. left. reflexivity.
  - intros H. destruct (IH H) as [key' Hin]. exists key'. right. exact Hin.
Qed.

(* The latest binding of each key: each is a binding of the list. *)
Lemma forallb_compact {K A : Type} (eqb : K -> K -> bool)
    (test : K * A -> bool) (bindings : list (K * A)) :
  (forall (key key' : K) (a : A), test (key, a) = test (key', a)) ->
  forallb test bindings = true ->
  forallb test (Keyed.compact eqb bindings) = true.
Proof.
  intros Hkey Hall. unfold Keyed.compact, Keyed.tabulate.
  apply forallb_forall. intros [key a] Hin.
  apply in_flat_map in Hin. destruct Hin as [key0 [_ Hin]].
  destruct (Keyed.lookup eqb key0 bindings) as [a0 | ] eqn:Hlookup;
    [ | destruct Hin ].
  destruct Hin as [Heq | [ ]]. injection Heq as <- <-.
  destruct (lookup_in eqb key0 bindings a0 Hlookup) as [key' Hin].
  rewrite (Hkey key0 key' a0).
  exact (proj1 (forallb_forall test bindings) Hall (key', a0) Hin).
Qed.

Definition flat_equation (equation : name * flambda_type) : bool :=
  flat (snd equation).

Definition flat_equations (equations : list (name * flambda_type)) : bool :=
  forallb flat_equation equations.

Definition flat_extension (extension : env_extension) : bool :=
  match extension with
  | Env_extension equations => flat_equations equations
  end.

Lemma flat_equations_compact (equations : list (name * flambda_type)) :
  flat_equations equations = true ->
  flat_equations (Keyed.compact name_eqb equations) = true.
Proof.
  apply forallb_compact. intros key key' a. reflexivity.
Qed.

(* The type that a plain environment has for a name is flat. *)
Lemma find_flat (tenv : Typing_env.t) (n : name) (k : option flambda_kind)
    (ty : flambda_type) :
  plain_env tenv = true -> Typing_env.find tenv n k = Some ty ->
  flat ty = true.
Proof.
  unfold plain_env, Typing_env.find,
    Typing_env.find_with_binding_time_and_mode'.
  intros Hplain H. apply andb_true_iff in Hplain. destruct Hplain as [Hnames _].
  destruct (Keyed.lookup name_eqb n (Typing_env.names_to_types tenv))
    as [[ty' mode] | ] eqn:Hlookup.
  - destruct (Typing_env.check_optional_kind_matches ty' k);
      [ | discriminate H ].
    destruct (Typing_env.is_bottom tenv); cbn in H; injection H as <-.
    + apply bottom_is_flat.
    + destruct (lookup_in _ _ _ _ Hlookup) as [n' Hin].
      exact (proj1 (forallb_forall _ _) Hnames (n', (ty', mode)) Hin).
  - destruct n as [x | sym]; [ discriminate H | ].
    destruct (_ && _); [ | discriminate H ].
    cbn in H. injection H as <-. reflexivity.
Qed.

(* An equation of a flat type keeps an environment plain. *)
Lemma plain_replace_equation (tenv : Typing_env.t) (n : name)
    (ty : flambda_type) :
  plain_env tenv = true -> flat ty = true ->
  plain_env (Typing_env.replace_equation tenv n ty) = true.
Proof.
  unfold plain_env. intros Hplain Hflat.
  apply andb_true_iff in Hplain. destruct Hplain as [Hnames Hlevels].
  cbn [forallb] in Hlevels. apply andb_true_iff in Hlevels.
  destruct Hlevels as [Hcurrent Hprev].
  apply andb_true_iff. split.
  - unfold Typing_env.replace_equation, Typing_env.names_to_types.
    cbn [Typing_env.with_current_level Typing_env.just_after_level].
    destruct n as [x | sym].
    + unfold Cached_level.replace_variable_binding.
      destruct (Keyed.lookup name_eqb (Name_var x) _) as [[ty' mode] | ];
        [ | exact Hnames ].
      cbn [Cached_level.names_to_types forallb fst snd].
      rewrite Hflat. exact Hnames.
    + cbn [Cached_level.add_or_replace_binding Cached_level.names_to_types
             forallb fst snd].
      rewrite Hflat. exact Hnames.
  - unfold Typing_env.replace_equation.
    cbn [Typing_env.with_current_level Typing_env.current_level
           Typing_env.prev_levels forallb].
    rewrite Hprev, andb_true_r.
    unfold flat_level in *.
    cbn [Typing_env.One_level.level].
    unfold Typing_env_level.add_or_replace_equation.
    destruct (is_obviously_unknown ty);
      cbn [Typing_env_level.equations].
    + unfold Keyed.unbind. apply forallb_filter_keeps. exact Hcurrent.
    + cbn [forallb snd]. rewrite Hflat. exact Hcurrent.
Qed.

Lemma plain_make_bottom (tenv : Typing_env.t) :
  plain_env (Typing_env.make_bottom tenv) = plain_env tenv.
Proof. reflexivity. Qed.

Lemma plain_add_alias (tenv : Typing_env.t) (c1 c2 : simple)
    (result : Typing_env.add_alias_result) :
  Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
  plain_env (Typing_env.add_alias_result_t result) = plain_env tenv.
Proof.
  unfold Typing_env.add_alias.
  destruct (Typing_env.aliases_add tenv c1 c2) as [[added | ] | ];
    try discriminate.
  intros H. injection H as <-. reflexivity.
Qed.

Lemma plain_increment_scope (tenv : Typing_env.t) :
  plain_env (Typing_env.increment_scope tenv) = plain_env tenv.
Proof. reflexivity. Qed.

Lemma plain_add_variable_definition (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (mode : Name_mode.t) :
  plain_env tenv = true ->
  plain_env (Typing_env.add_variable_definition tenv x k mode) = true.
Proof.
  unfold plain_env. intros Hplain.
  apply andb_true_iff in Hplain. destruct Hplain as [Hnames Hlevels].
  apply andb_true_iff. split.
  - unfold Typing_env.add_variable_definition, Typing_env.names_to_types.
    cbn [Typing_env.with_current_level_and_next_binding_time
           Typing_env.just_after_level Cached_level.add_or_replace_binding
           Cached_level.names_to_types forallb fst snd].
    rewrite unknown_is_flat. exact Hnames.
  - exact Hlevels.
Qed.

(* The equations of the level that a cut answers are flat. *)
Lemma cut_loop_flat (cut_after : Scope.t) (levels : list Typing_env.One_level.t)
    (result level : Typing_env_level.t) :
  forallb flat_level levels = true ->
  flat_equations (Typing_env_level.equations result) = true ->
  Typing_env.cut_loop cut_after result levels = Some level ->
  flat_equations (Typing_env_level.equations level) = true.
Proof.
  revert result. induction levels as [ | one_level levels IH];
    intros result Hlevels Hresult H.
  - cbn in H. injection H as <-. exact Hresult.
  - cbn [Typing_env.cut_loop] in H.
    cbn [forallb] in Hlevels. apply andb_true_iff in Hlevels.
    destruct Hlevels as [Hone Hlevels].
    destruct (Z.ltb cut_after (Typing_env.One_level.scope one_level));
      [ | injection H as <-; exact Hresult ].
    destruct (Typing_env_level.concat (Typing_env.One_level.level one_level)
                result) as [result' | ] eqn:Hconcat; [ | discriminate H ].
    apply (IH result' Hlevels); [ | exact H ].
    unfold Typing_env_level.concat in Hconcat.
    destruct (_ && _); [ | discriminate Hconcat ].
    injection Hconcat as <-. cbn [Typing_env_level.equations].
    unfold flat_equations. rewrite forallb_app.
    apply andb_true_iff. split; [ exact Hresult | exact Hone ].
Qed.

Lemma cut_flat (tenv : Typing_env.t) (cut_after : Scope.t)
    (level : Typing_env_level.t) :
  plain_env tenv = true ->
  Typing_env.cut tenv cut_after = Some level ->
  flat_equations (Typing_env_level.equations level) = true.
Proof.
  unfold plain_env, Typing_env.cut. intros Hplain H.
  apply andb_true_iff in Hplain. destruct Hplain as [_ Hlevels].
  cbn [forallb] in Hlevels. apply andb_true_iff in Hlevels.
  destruct Hlevels as [Hcurrent Hprev].
  destruct (Z.leb (Typing_env.current_scope tenv) cut_after).
  - injection H as <-. reflexivity.
  - exact (cut_loop_flat _ _ _ _ Hprev Hcurrent H).
Qed.

(* ======================================================================== *)
(* The head of a type                                                       *)
(* ======================================================================== *)

Lemma typing_env_erase (env : Meet_env.t) :
  Meet_env.typing_env (erase env) = Meet_env.typing_env env.
Proof. reflexivity. Qed.

Lemma adding_erase (env : Meet_env.t) :
  Meet_env.adding_equations_for_names (erase env)
  = Meet_env.adding_equations_for_names env.
Proof. reflexivity. Qed.

(* The head of a flat type in a plain environment is flat. *)
Lemma expand_head0_flat (tenv : Typing_env.t) (ty : flambda_type)
    (known : option simple) (e : Expanded_type.t) :
  plain_env tenv = true -> flat ty = true ->
  expand_head0 tenv ty known = Some e -> flat_x e = true.
Proof.
  unfold expand_head0. intros Hplain Hflat H.
  destruct (get_alias_opt ty) as [alias | ].
  - destruct known as [s | ].
    + unfold expand_head_of_alias_type in H.
      destruct s as [x | sym | c].
      * destruct (Typing_env.find tenv (Name_var x) (Some (kind ty)))
          as [ty' | ] eqn:Hfind; [ | discriminate H ].
        exact (of_non_alias_flat _ _ H (find_flat _ _ _ _ Hplain Hfind)).
      * destruct (Typing_env.find tenv (Name_symbol sym) (Some (kind ty)))
          as [ty' | ] eqn:Hfind; [ | discriminate H ].
        exact (of_non_alias_flat _ _ H (find_flat _ _ _ _ Hplain Hfind)).
      * injection H as <-. apply create_const_flat.
    + exact (of_non_alias_flat _ _ H (unknown_is_flat _)).
  - exact (of_non_alias_flat _ _ H Hflat).
Qed.

(* The head of a mild type in a plain environment is mild. *)
Lemma expand_head0_mild (tenv : Typing_env.t) (ty : flambda_type)
    (known : option simple) (e : Expanded_type.t) :
  plain_env tenv = true -> mild ty = true ->
  expand_head0 tenv ty known = Some e -> mild_x e = true.
Proof.
  intros Hplain Hmild H.
  destruct (get_alias_opt ty) as [alias | ] eqn:Halias.
  - apply flat_x_is_mild_x.
    apply (expand_head0_flat tenv ty known e Hplain); [ | exact H ].
    destruct ty as [ty | ty | k ty | ty | ty];
      destruct ty as [ | [head | s] | ]; try reflexivity;
      discriminate Halias.
  - unfold expand_head0 in H. rewrite Halias in H.
    exact (of_non_alias_mild _ _ H Hmild).
Qed.

(* ---- From DomainWalk.v ---- *)

(* The goal says what a computation answers, and [H] what its first
   step answers. *)
Ltac run2 H :=
  cbv beta iota;
  match type of H with
  | ?lhs = _ =>
    match goal with
    | |- context [match ?scrut with _ => _ end] => change scrut with lhs
    end
  end;
  rewrite H; cbv beta iota.

(* An environment that is answered [Ok] is plain, if [keeps] holds. *)
Definition plain_after (keeps : Prop) (result : Or_bottom.t Meet_env.t)
    : Prop :=
  keeps -> forall env' : Meet_env.t, result = Or_bottom.Ok env' -> inv env'.

Lemma plain_after_bottom (keeps : Prop) : plain_after keeps Or_bottom.Bottom.
Proof. intros _ env' H. discriminate H. Qed.

Lemma plain_after_ok (keeps : Prop) (env : Meet_env.t) :
  inv env -> plain_after keeps (Or_bottom.Ok env).
Proof. intros Hinv _ env' H. injection H as <-. exact Hinv. Qed.

(* A type that is not an alias becomes the type of a name. *)
Lemma replace_concrete_equation_plain (tenv tenv' : Typing_env.t) (n : name)
    (ty : flambda_type) :
  plain_env tenv = true -> flat ty = true ->
  Meet_env.replace_concrete_equation tenv n ty = Some tenv' ->
  plain_env tenv' = true.
Proof.
  unfold Meet_env.replace_concrete_equation. intros Hplain Hflat H.
  destruct (must_be_singleton ty) as [[const | ] | ]; [ | | discriminate H ].
  - destruct (Typing_env.add_alias tenv (simple_of_name n) (Const const))
      as [[ | added | ] | ] eqn:Hadd; try discriminate H.
    destruct (_ && _); [ | discriminate H ]. injection H as <-.
    apply plain_replace_equation; [ | apply alias_is_flat ].
    rewrite (plain_add_alias _ _ _ _ Hadd). exact Hplain.
  - destruct (get_alias_opt ty); [ discriminate H | ].
    injection H as <-. apply plain_replace_equation; assumption.
Qed.

Section Walk.

Variables mh1 mh2 : meet_expanded_head.
Hypothesis Hmh : simulated mh1 mh2.

(* What is asked of the recursive call. *)
Definition again_simulated (again1 again2 : Meet_env.add_to_canonical)
    : Prop :=
  forall (env : Meet_env.t) (s : simple) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t),
    inv env -> mild_x ty = true ->
    again1 env s ty = Some result ->
    again2 (erase env) s ty = Some (erase_or_bottom result)
    /\ plain_after (flat_x ty = true) result.

Lemma record_result_simulated (again1 again2 : Meet_env.add_to_canonical)
    (env : Meet_env.t) (n : name) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t) :
  again_simulated again1 again2 -> inv env -> mild_x ty = true ->
  Meet_env.record_result again1 env n ty = Some result ->
  Meet_env.record_result again2 (erase env) n ty
  = Some (erase_or_bottom result)
  /\ plain_after (flat_x ty = true) result.
Proof.
  unfold Meet_env.record_result. intros Hagain Hinv Hmild H. cbv zeta in *.
  rewrite typing_env_erase.
  destruct (simple_equal _ _).
  - destruct (Meet_env.replace_concrete_equation (Meet_env.typing_env env) n
                (Expanded_type.to_type ty)) as [tenv | ] eqn:Hreplace;
      [ | discriminate H ].
    injection H as <-. split; [ reflexivity | ].
    intros Hflat env' Henv'. injection Henv' as <-.
    exact (replace_concrete_equation_plain _ _ _ _ Hinv
             (to_type_flat _ Hflat) Hreplace).
  - exact (Hagain _ _ _ _ Hinv Hmild H).
Qed.

Lemma add_concrete_equation_on_canonical_name_with_simulated
    (again1 again2 : Meet_env.add_to_canonical) (raise_on_bottom : bool)
    (env : Meet_env.t) (n : name) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t) :
  again_simulated again1 again2 -> inv env -> mild_x ty = true ->
  Meet_env.add_concrete_equation_on_canonical_name_with again1
    raise_on_bottom env n ty mh1
  = Some result ->
  Meet_env.add_concrete_equation_on_canonical_name_with again2
    raise_on_bottom (erase env) n ty mh2
  = Some (erase_or_bottom result)
  /\ plain_after (flat_x ty = true) result.
Proof.
  unfold Meet_env.add_concrete_equation_on_canonical_name_with.
  intros Hagain Hinv Hmild H. cbv zeta in *.
  rewrite typing_env_erase.
  destruct (Typing_env.find (Meet_env.typing_env env) n
              (Some (Expanded_type.kind ty)))
    as [existing_ty_of_name | ] eqn:Hfind; [ | discriminate H ].
  destruct (Expanded_type.of_non_alias_type existing_ty_of_name)
    as [existing | ] eqn:Hexisting; [ | discriminate H ].
  destruct (mh1 env ty existing) as [met | ] eqn:Hmeet; [ | discriminate H ].
  assert (Hflat_existing : flat_x existing = true)
    by exact (of_non_alias_flat _ _ Hexisting
                (find_flat _ _ _ _ Hinv Hfind)).
  destruct (Hmh env ty existing met Hinv
              (or_intror (conj Hmild Hflat_existing)) Hmeet)
    as [Hmeet2 Hpost].
  rewrite Hmeet2.
  destruct met as [r | r env1]; cbn [erase_result].
  - destruct raise_on_bottom; injection H as <-; (split; [ reflexivity | ]).
    + apply plain_after_bottom.
    + apply plain_after_ok. unfold inv. cbn.
      apply plain_replace_equation; [ exact Hinv | apply bottom_is_flat ].
  - destruct (Hpost r env1 eq_refl) as [Hinv1 [Hmild1 [Hflat1 _]]].
    destruct r as [ | | | ty'].
    + exact (record_result_simulated _ _ _ _ _ _ Hagain Hinv1 Hmild H).
    + injection H as <-. split; [ reflexivity | ].
      apply plain_after_ok. exact Hinv1.
    + injection H as <-. split; [ reflexivity | ].
      apply plain_after_ok. exact Hinv1.
    + cbn [extract_value] in Hmild1, Hflat1.
      destruct (record_result_simulated _ _ _ _ _ _ Hagain Hinv1 Hmild1 H)
        as [H2 Hpost2].
      split; [ exact H2 | ].
      intros Hflat. exact (Hpost2 (Hflat1 Hflat Hflat_existing)).
Qed.

Lemma adding_equation_for_name_simulated (keeps : Prop) (env : Meet_env.t)
    (n : name) (f1 f2 : Meet_env.t -> option (Or_bottom.t Meet_env.t))
    (result : Or_bottom.t Meet_env.t) :
  (forall (e : Meet_env.t) (answer : Or_bottom.t Meet_env.t),
     inv e -> f1 e = Some answer ->
     f2 (erase e) = Some (erase_or_bottom answer)
     /\ plain_after keeps answer) ->
  inv env ->
  Meet_env.adding_equation_for_name env n f1 = Some result ->
  Meet_env.adding_equation_for_name (erase env) n f2
  = Some (erase_or_bottom result)
  /\ plain_after keeps result.
Proof.
  unfold Meet_env.adding_equation_for_name. intros Hf Hinv H. cbv zeta in *.
  destruct (f1 _) as [answer | ] eqn:Hf1; [ | discriminate H ].
  match type of Hf1 with
  | f1 ?e = _ => destruct (Hf e answer Hinv Hf1) as [Hf2 Hpost]
  end.
  run2 Hf2.
  destruct answer as [env1 | ]; injection H as <-;
    (split; [ reflexivity | ]).
  - intros Hkeeps env' Henv'. injection Henv' as <-.
    exact (Hpost Hkeeps env1 eq_refl).
  - apply plain_after_bottom.
Qed.

Lemma add_or_delay_concrete_equation_on_canonical_name_with_simulated
    (again1 again2 : Meet_env.add_to_canonical) (raise_on_bottom : bool)
    (env : Meet_env.t) (n : name) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t) :
  again_simulated again1 again2 -> inv env -> mild_x ty = true ->
  Meet_env.add_or_delay_concrete_equation_on_canonical_name_with again1
    raise_on_bottom env n ty mh1
  = Some result ->
  Meet_env.add_or_delay_concrete_equation_on_canonical_name_with again2
    raise_on_bottom (erase env) n ty mh2
  = Some (erase_or_bottom result)
  /\ plain_after (flat_x ty = true) result.
Proof.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name_with.
  intros Hagain Hinv Hmild H. rewrite adding_erase.
  destruct (Keyed.among name_eqb n (Meet_env.adding_equations_for_names env)).
  - injection H as <-. split; [ reflexivity | ].
    apply plain_after_ok. exact Hinv.
  - apply (adding_equation_for_name_simulated (flat_x ty = true) env n
             (fun e =>
                Meet_env.add_concrete_equation_on_canonical_name_with again1
                  raise_on_bottom e n ty mh1)
             (fun e =>
                Meet_env.add_concrete_equation_on_canonical_name_with again2
                  raise_on_bottom e n ty mh2)
             result); [ | exact Hinv | exact H ].
    intros e answer He Hanswer.
    exact (add_concrete_equation_on_canonical_name_with_simulated _ _ _ _ _
             _ _ Hagain He Hmild Hanswer).
Qed.

Lemma add_concrete_equation_on_const_simulated (raise_on_bottom : bool)
    (env : Meet_env.t) (c : const) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t) :
  inv env -> mild_x ty = true ->
  Meet_env.add_concrete_equation_on_const raise_on_bottom env c ty mh1
  = Some result ->
  Meet_env.add_concrete_equation_on_const raise_on_bottom (erase env) c ty
    mh2
  = Some (erase_or_bottom result)
  /\ plain_after True result.
Proof.
  unfold Meet_env.add_concrete_equation_on_const. intros Hinv Hmild H.
  destruct (mh1 env ty (Expanded_type.create_const c)) as [met | ] eqn:Hmeet;
    [ | discriminate H ].
  destruct (Hmh _ _ _ _ Hinv
              (or_intror (conj Hmild (create_const_flat c))) Hmeet)
    as [Hmeet2 Hpost].
  rewrite Hmeet2. destruct met as [r | r env1]; cbn [erase_result].
  - destruct raise_on_bottom; injection H as <-; (split; [ reflexivity | ]).
    + apply plain_after_bottom.
    + apply plain_after_ok. exact Hinv.
  - injection H as <-. split; [ reflexivity | ].
    apply plain_after_ok. exact (proj1 (Hpost r env1 eq_refl)).
Qed.

Lemma add_or_delay_concrete_equation_on_canonical_fuel_simulated (fuel : nat)
    (raise_on_bottom : bool) :
  again_simulated
    (fun e s ty =>
       Meet_env.add_or_delay_concrete_equation_on_canonical_fuel fuel
         raise_on_bottom e s ty mh1)
    (fun e s ty =>
       Meet_env.add_or_delay_concrete_equation_on_canonical_fuel fuel
         raise_on_bottom e s ty mh2).
Proof.
  induction fuel as [ | fuel IH]; intros env s ty result Hinv Hmild H;
    [ discriminate H | ].
  cbv beta in *.
  cbn [Meet_env.add_or_delay_concrete_equation_on_canonical_fuel] in *.
  cbv zeta in *.
  destruct s as [x | sym | c].
  - exact (add_or_delay_concrete_equation_on_canonical_name_with_simulated _
             _ _ _ _ _ _ IH Hinv Hmild H).
  - exact (add_or_delay_concrete_equation_on_canonical_name_with_simulated _
             _ _ _ _ _ _ IH Hinv Hmild H).
  - destruct (add_concrete_equation_on_const_simulated _ _ _ _ _ Hinv Hmild H)
      as [H2 Hpost].
    split; [ exact H2 | ]. intros _. exact (Hpost I).
Qed.

Lemma add_or_delay_concrete_equation_on_canonical_simulated
    (raise_on_bottom : bool) (env : Meet_env.t) (s : simple)
    (ty : Expanded_type.t) (result : Or_bottom.t Meet_env.t) :
  inv env -> mild_x ty = true ->
  Meet_env.add_or_delay_concrete_equation_on_canonical raise_on_bottom env s
    ty mh1
  = Some result ->
  Meet_env.add_or_delay_concrete_equation_on_canonical raise_on_bottom
    (erase env) s ty mh2
  = Some (erase_or_bottom result)
  /\ plain_after (flat_x ty = true) result.
Proof.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical.
  intros Hinv Hmild H.
  exact (add_or_delay_concrete_equation_on_canonical_fuel_simulated _ _ _ _ _
           _ Hinv Hmild H).
Qed.

Lemma add_concrete_equation_on_simple_simulated (raise_on_bottom : bool)
    (env : Meet_env.t) (s : simple) (ty : Expanded_type.t)
    (result : Or_bottom.t Meet_env.t) :
  inv env -> mild_x ty = true ->
  Meet_env.add_concrete_equation_on_simple raise_on_bottom env s ty mh1
  = Some result ->
  Meet_env.add_concrete_equation_on_simple raise_on_bottom (erase env) s ty
    mh2
  = Some (erase_or_bottom result)
  /\ plain_after (flat_x ty = true) result.
Proof.
  unfold Meet_env.add_concrete_equation_on_simple. intros Hinv Hmild H.
  exact (add_or_delay_concrete_equation_on_canonical_simulated _ _ _ _ _ Hinv
           Hmild H).
Qed.

Lemma record_demotion_simulated (raise_on_bottom : bool) (env : Meet_env.t)
    (k : flambda_kind) (demoted : name) (canonical : simple)
    (result : Or_bottom.t Meet_env.t) :
  inv env ->
  Meet_env.record_demotion raise_on_bottom env k demoted canonical mh1
  = Some result ->
  Meet_env.record_demotion raise_on_bottom (erase env) k demoted canonical
    mh2
  = Some (erase_or_bottom result)
  /\ plain_after True result.
Proof.
  unfold Meet_env.record_demotion. intros Hinv H. cbv zeta in *.
  rewrite typing_env_erase.
  destruct (Typing_env.find (Meet_env.typing_env env) demoted (Some k))
    as [ty_of_demoted | ] eqn:Hfind; [ | discriminate H ].
  destruct (expand_head0 _ ty_of_demoted _) as [expanded | ] eqn:Hexpand
    in H; [ | discriminate H ].
  assert (Hinv1 :
            inv (Meet_env.map_typing_env env
                   (fun tenv =>
                      Typing_env.replace_equation tenv demoted
                        (alias_type_of k canonical)))).
  { unfold inv. cbn.
    apply plain_replace_equation; [ exact Hinv | apply alias_is_flat ]. }
  assert (Hflat : flat_x expanded = true)
    by exact (expand_head0_flat _ _ _ _ Hinv1
                (find_flat _ _ _ _ Hinv Hfind) Hexpand).
  run2 Hexpand.
  destruct (add_or_delay_concrete_equation_on_canonical_simulated _ _ _ _ _
              Hinv1 (flat_x_is_mild_x _ Hflat) H) as [H2 Hpost].
  split; [ exact H2 | ]. intros _. exact (Hpost Hflat).
Qed.

Lemma add_alias_between_canonicals_simulated (raise_on_bottom : bool)
    (env : Meet_env.t) (k : flambda_kind) (c1 c2 : simple)
    (result : Or_bottom.t Meet_env.t) :
  inv env ->
  Meet_env.add_alias_between_canonicals raise_on_bottom env k c1 c2 mh1
  = Some result ->
  Meet_env.add_alias_between_canonicals raise_on_bottom (erase env) k c1 c2
    mh2
  = Some (erase_or_bottom result)
  /\ plain_after True result.
Proof.
  unfold Meet_env.add_alias_between_canonicals. intros Hinv H.
  rewrite typing_env_erase.
  destruct (simple_equal c1 c2).
  - injection H as <-. split; [ reflexivity | ].
    apply plain_after_ok. exact Hinv.
  - destruct (Typing_env.add_alias (Meet_env.typing_env env) c1 c2)
      as [[ | added | ] | ] eqn:Hadd; [ | | | discriminate H ].
    + injection H as <-. split; [ reflexivity | ].
      apply plain_after_ok. exact Hinv.
    + assert (Hinv1 :
                inv (Meet_env.with_typing_env env
                       (Typing_env.add_alias_result_t added))).
      { unfold inv. cbn. rewrite (plain_add_alias _ _ _ _ Hadd). exact Hinv. }
      exact (record_demotion_simulated _ _ _ _ _ _ Hinv1 H).
    + destruct raise_on_bottom; injection H as <-;
        (split; [ reflexivity | ]).
      * apply plain_after_bottom.
      * apply plain_after_ok. exact Hinv.
Qed.

Lemma add_equation_on_simple0_simulated (raise_on_bottom : bool)
    (env : Meet_env.t) (s : simple) (ty : flambda_type)
    (result : Or_bottom.t Meet_env.t) :
  inv env -> mild ty = true ->
  Meet_env.add_equation_on_simple0 raise_on_bottom env s ty mh1
  = Some result ->
  Meet_env.add_equation_on_simple0 raise_on_bottom (erase env) s ty mh2
  = Some (erase_or_bottom result)
  /\ plain_after (flat ty = true) result.
Proof.
  unfold Meet_env.add_equation_on_simple0. intros Hinv Hmild H.
  cbv zeta in *.
  destruct (get_alias_opt ty) as [alias | ].
  - destruct (add_alias_between_canonicals_simulated _ _ _ _ _ _ Hinv H)
      as [H2 Hpost].
    split; [ exact H2 | ]. intros _. exact (Hpost I).
  - destruct (Expanded_type.of_non_alias_type ty) as [e | ] eqn:He;
      [ | discriminate H ].
    destruct (add_concrete_equation_on_simple_simulated _ _ _ _ _ Hinv
                (of_non_alias_mild _ _ He Hmild) H) as [H2 Hpost].
    split; [ exact H2 | ].
    intros Hflat. exact (Hpost (of_non_alias_flat _ _ He Hflat)).
Qed.

Lemma add_equation0_simulated (raise_on_bottom : bool) (env : Meet_env.t)
    (n : name) (ty : flambda_type) (result : Or_bottom.t Meet_env.t) :
  inv env -> mild ty = true ->
  Meet_env.add_equation0 raise_on_bottom env n ty mh1 = Some result ->
  Meet_env.add_equation0 raise_on_bottom (erase env) n ty mh2
  = Some (erase_or_bottom result)
  /\ plain_after (flat ty = true) result.
Proof.
  unfold Meet_env.add_equation0.
  apply add_equation_on_simple0_simulated.
Qed.

Lemma add_equations0_simulated (raise_on_bottom : bool)
    (equations : list (name * flambda_type)) :
  forall (env : Meet_env.t) (result : Or_bottom.t Meet_env.t),
    inv env -> flat_equations equations = true ->
    Meet_env.add_equations0 raise_on_bottom env equations mh1 = Some result ->
    Meet_env.add_equations0 raise_on_bottom (erase env) equations mh2
    = Some (erase_or_bottom result)
    /\ plain_after True result.
Proof.
  induction equations as [ | [n ty] equations IH];
    intros env result Hinv Hflat H.
  - cbn in *. injection H as <-. split; [ reflexivity | ].
    apply plain_after_ok. exact Hinv.
  - cbn [Meet_env.add_equations0] in *.
    unfold flat_equations in Hflat. cbn [forallb] in Hflat.
    apply andb_true_iff in Hflat. destruct Hflat as [Hty Hrest].
    unfold flat_equation in Hty. cbn [snd] in Hty.
    destruct (Meet_env.add_equation0 raise_on_bottom env n ty mh1)
      as [added | ] eqn:Hadd; [ | discriminate H ].
    destruct (add_equation0_simulated _ _ _ _ _ Hinv (flat_is_mild _ Hty)
                Hadd) as [Hadd2 Hpost].
    rewrite Hadd2.
    destruct added as [env1 | ]; cbn [erase_or_bottom].
    + exact (IH env1 result (Hpost Hty env1 eq_refl) Hrest H).
    + injection H as <-. split; [ reflexivity | ].
      apply plain_after_bottom.
Qed.

Lemma add_env_extension_strict_simulated (env : Meet_env.t)
    (extension : env_extension) (result : Or_bottom.t Meet_env.t) :
  inv env -> flat_extension extension = true ->
  Meet_env.add_env_extension_strict env extension mh1 = Some result ->
  Meet_env.add_env_extension_strict (erase env) extension mh2
  = Some (erase_or_bottom result)
  /\ plain_after True result.
Proof.
  unfold Meet_env.add_env_extension_strict, Meet_env.add_env_extension0.
  intros Hinv Hflat H. rewrite typing_env_erase.
  destruct (Typing_env.is_bottom (Meet_env.typing_env env)).
  - injection H as <-. split; [ reflexivity | ]. apply plain_after_bottom.
  - destruct extension as [equations].
    exact (add_equations0_simulated _ _ _ _ Hinv
             (flat_equations_compact _ Hflat) H).
Qed.

(* ----- The meet of two types, of which either may be an alias. ---------- *)

(* What is said of a type answered that is neither input: it is mild;
   it is flat if both inputs are; neither input is an alias, and its
   head is of the sort of the head of each. *)
Definition new_in_domain (t1 t2 : flambda_type) (e : Expanded_type.t) : Prop :=
  mild_x e = true
  /\ (flat t1 = true -> flat t2 = true -> flat_x e = true)
  /\ exists e1 e2 : Expanded_type.t,
       Expanded_type.of_non_alias_type t1 = Some e1
       /\ Expanded_type.of_non_alias_type t2 = Some e2
       /\ same_sort e1 e
       /\ same_sort e2 e.

(* Where the environment answered is plain: each input that is the
   type of an equation that the meet may add is flat. *)
Definition adds_flat (t1 t2 : flambda_type) : Prop :=
  (get_alias_opt t1 = None \/ flat t2 = true)
  /\ (get_alias_opt t2 = None \/ flat t1 = true).

Lemma alias_is_no_expanded (t : flambda_type) (s : simple) :
  get_alias_opt t = Some s -> Expanded_type.of_non_alias_type t = None.
Proof.
  destruct t as [ty | ty | k ty | ty | ty];
    destruct ty as [ | [head | s'] | ]; cbn; intros H;
    try discriminate H; reflexivity.
Qed.

Lemma canonical_of_alias (tenv : Typing_env.t) (min mode : option Name_mode.t)
    (t : flambda_type) (s : simple) :
  Typing_env.get_alias_then_canonical_simple_exn tenv min mode t
  = Some (Some s) ->
  exists alias : simple, get_alias_opt t = Some alias.
Proof.
  unfold Typing_env.get_alias_then_canonical_simple_exn.
  destruct (get_alias_opt t) as [alias | ]; [ | discriminate ].
  intros _. exists alias. reflexivity.
Qed.

Lemma unknown_expanded (k : flambda_kind) (e : Expanded_type.t) :
  Expanded_type.of_non_alias_type (unknown k) = Some e ->
  Expanded_type.descr e = Unknown.
Proof.
  destruct k as [ | [ ] | | ]; cbn; intros H; injection H as <-;
    reflexivity.
Qed.

(* The head of a type with no canonical element given: if it is of
   the sort of another head, the type is not an alias. *)
Lemma expand_head0_same_sort (tenv : Typing_env.t) (t : flambda_type)
    (e e' : Expanded_type.t) :
  expand_head0 tenv t None = Some e -> same_sort e e' ->
  Expanded_type.of_non_alias_type t = Some e.
Proof.
  unfold expand_head0. intros H Hsort.
  destruct (get_alias_opt t) as [alias | ]; [ | exact H ].
  exfalso. unfold same_sort in Hsort.
  rewrite (unknown_expanded _ _ H) in Hsort. exact Hsort.
Qed.

Definition types_in_domain (t1 t2 : flambda_type) : Prop :=
  (flat t1 = true /\ mild t2 = true) \/ (mild t1 = true /\ flat t2 = true).

Lemma types_in_domain_mild (t1 t2 : flambda_type) :
  types_in_domain t1 t2 -> mild t1 = true /\ mild t2 = true.
Proof.
  intros [[H1 H2] | [H1 H2]]; split;
    try assumption; apply flat_is_mild; assumption.
Qed.

Lemma meet_simulated (env : Meet_env.t) (t1 t2 : flambda_type)
    (result : Meet_result.t Expanded_type.t) :
  inv env -> types_in_domain t1 t2 ->
  Meet_env.meet env t1 t2 mh1 = Some result ->
  Meet_env.meet (erase env) t1 t2 mh2 = Some (erase_result result)
  /\ forall (r : meet_return_value Expanded_type.t) (env' : Meet_env.t),
       result = Meet_result.Ok r env' ->
       (adds_flat t1 t2 -> inv env')
       /\ forall e : Expanded_type.t,
            r = New_result e -> new_in_domain t1 t2 e.
Proof.
  unfold Meet_env.meet. intros Hinv Hdom H. cbv zeta in *.
  rewrite typing_env_erase.
  destruct (types_in_domain_mild _ _ Hdom) as [Hmild1 Hmild2].
  destruct (negb (kind_eqb (kind t1) (kind t2))); [ discriminate H | ].
  destruct (Typing_env.get_alias_then_canonical_simple_exn
              (Meet_env.typing_env env) (Some Name_mode.in_types) None t1)
    as [simple1 | ] eqn:Hs1; [ | discriminate H ].
  destruct (Typing_env.get_alias_then_canonical_simple_exn
              (Meet_env.typing_env env) (Some Name_mode.in_types) None t2)
    as [simple2 | ] eqn:Hs2; [ | discriminate H ].
  destruct simple1 as [s1 | ]; destruct simple2 as [s2 | ].
  - (* Two aliases. *)
    destruct (Meet_env.add_alias_between_canonicals true env (kind t1) s1 s2
                mh1) as [added | ] eqn:Hadd; [ | discriminate H ].
    destruct (add_alias_between_canonicals_simulated _ _ _ _ _ _ Hinv Hadd)
      as [H2 Hpost].
    rewrite H2. injection H as <-.
    split; [ destruct added; reflexivity | ].
    intros r env' Hresult.
    destruct added as [env1 | ]; [ | discriminate Hresult ].
    injection Hresult as <- <-.
    split; [ intros _; exact (Hpost I env1 eq_refl) | ].
    intros e He. discriminate He.
  - (* The first is an alias. *)
    destruct (expand_head0 (Meet_env.typing_env env) t2 None)
      as [expanded2 | ] eqn:Hexpand2; [ | discriminate H ].
    destruct (Meet_env.add_or_delay_concrete_equation_on_canonical true env
                s1 expanded2 mh1) as [added | ] eqn:Hadd;
      [ | discriminate H ].
    destruct (add_or_delay_concrete_equation_on_canonical_simulated _ _ _ _ _
                Hinv (expand_head0_mild _ _ _ _ Hinv Hmild2 Hexpand2) Hadd)
      as [H2 Hpost].
    rewrite H2. injection H as <-.
    split; [ destruct added; reflexivity | ].
    intros r env' Hresult.
    destruct added as [env1 | ]; [ | discriminate Hresult ].
    injection Hresult as <- <-.
    split; [ | intros e He; discriminate He ].
    intros [Hfirst _].
    destruct (canonical_of_alias _ _ _ _ _ Hs1) as [alias Halias].
    destruct Hfirst as [Hnone | Hflat2];
      [ rewrite Halias in Hnone; discriminate Hnone | ].
    exact (Hpost (expand_head0_flat _ _ _ _ Hinv Hflat2 Hexpand2) env1
             eq_refl).
  - (* The second is an alias. *)
    destruct (expand_head0 (Meet_env.typing_env env) t1 None)
      as [expanded1 | ] eqn:Hexpand1; [ | discriminate H ].
    destruct (Meet_env.add_or_delay_concrete_equation_on_canonical true env
                s2 expanded1 mh1) as [added | ] eqn:Hadd;
      [ | discriminate H ].
    destruct (add_or_delay_concrete_equation_on_canonical_simulated _ _ _ _ _
                Hinv (expand_head0_mild _ _ _ _ Hinv Hmild1 Hexpand1) Hadd)
      as [H2 Hpost].
    rewrite H2. injection H as <-.
    split; [ destruct added; reflexivity | ].
    intros r env' Hresult.
    destruct added as [env1 | ]; [ | discriminate Hresult ].
    injection Hresult as <- <-.
    split; [ | intros e He; discriminate He ].
    intros [_ Hsecond].
    destruct (canonical_of_alias _ _ _ _ _ Hs2) as [alias Halias].
    destruct Hsecond as [Hnone | Hflat1];
      [ rewrite Halias in Hnone; discriminate Hnone | ].
    exact (Hpost (expand_head0_flat _ _ _ _ Hinv Hflat1 Hexpand1) env1
             eq_refl).
  - (* Neither is an alias with a canonical element. *)
    destruct (expand_head0 (Meet_env.typing_env env) t1 None)
      as [expanded1 | ] eqn:Hexpand1; [ | discriminate H ].
    destruct (expand_head0 (Meet_env.typing_env env) t2 None)
      as [expanded2 | ] eqn:Hexpand2; [ | discriminate H ].
    assert (Hdomx : in_domain expanded1 expanded2).
    { destruct Hdom as [[Hflat1 _] | [_ Hflat2]].
      - left. split.
        + exact (expand_head0_flat _ _ _ _ Hinv Hflat1 Hexpand1).
        + exact (expand_head0_mild _ _ _ _ Hinv Hmild2 Hexpand2).
      - right. split.
        + exact (expand_head0_mild _ _ _ _ Hinv Hmild1 Hexpand1).
        + exact (expand_head0_flat _ _ _ _ Hinv Hflat2 Hexpand2). }
    destruct (Hmh _ _ _ _ Hinv Hdomx H) as [H2 Hpost].
    split; [ exact H2 | ].
    intros r env' Hresult.
    destruct (Hpost r env' Hresult) as [Hinv' [Hmild' [Hflat' Hsort]]].
    split; [ intros _; exact Hinv' | ].
    intros e He. subst r. cbn [extract_value] in Hmild', Hflat'.
    destruct (Hsort e eq_refl) as [Hsort1 Hsort2].
    split; [ exact Hmild' | ]. split.
    + intros Hflat1 Hflat2.
      exact (Hflat' (expand_head0_flat _ _ _ _ Hinv Hflat1 Hexpand1)
               (expand_head0_flat _ _ _ _ Hinv Hflat2 Hexpand2)).
    + exists expanded1, expanded2.
      split; [ exact (expand_head0_same_sort _ _ _ _ Hexpand1 Hsort1) | ].
      split; [ exact (expand_head0_same_sort _ _ _ _ Hexpand2 Hsort2) | ].
      split; assumption.
Qed.

Lemma meet_type_simulated (env : Meet_env.t) (t1 t2 : flambda_type)
    (result : Meet_result.t flambda_type) :
  inv env -> types_in_domain t1 t2 ->
  Meet_env.meet_type env t1 t2 mh1 = Some result ->
  Meet_env.meet_type (erase env) t1 t2 mh2 = Some (erase_result result)
  /\ forall (r : meet_return_value flambda_type) (env' : Meet_env.t),
       result = Meet_result.Ok r env' ->
       (adds_flat t1 t2 -> inv env')
       /\ forall t : flambda_type,
            r = New_result t ->
            exists e : Expanded_type.t,
              t = Expanded_type.to_type e /\ new_in_domain t1 t2 e.
Proof.
  unfold Meet_env.meet_type. intros Hinv Hdom H.
  destruct (Meet_env.meet env t1 t2 mh1) as [met | ] eqn:Hmeet;
    [ | discriminate H ].
  destruct (meet_simulated _ _ _ _ Hinv Hdom Hmeet) as [H2 Hpost].
  rewrite H2. cbn [option_map] in *. injection H as <-.
  split.
  - destruct met as [r | [ | | | e] env1]; reflexivity.
  - intros r env' Hresult.
    destruct met as [r0 | r0 env1]; [ discriminate Hresult | ].
    destruct (Hpost r0 env1 eq_refl) as [Hinv' Hnew].
    destruct r0 as [ | | | e]; cbn [map_result] in Hresult;
      injection Hresult as <- <-;
      (split; [ exact Hinv' | ]); intros t Ht; try discriminate Ht.
    injection Ht as <-. exists e. split; [ reflexivity | ].
    exact (Hnew e eq_refl).
Qed.

End Walk.

(* ---- From DomainDisjunction.v ---- *)

(* ----- The variables that a level defines. ------------------------------ *)

Lemma define_in_types_erase (choices : meet_choices) (env : Meet_env.t)
    (var : variable) (k : flambda_kind) :
  define_in_types choices (erase env) var k
  = option_map erase (define_in_types choices env var k).
Proof.
  unfold define_in_types, Meet_env.add_definition.
  rewrite typing_env_erase.
  destruct (define_again choices || _); reflexivity.
Qed.

Lemma define_in_types_plain (choices : meet_choices) (env env' : Meet_env.t)
    (var : variable) (k : flambda_kind) :
  inv env -> define_in_types choices env var k = Some env' -> inv env'.
Proof.
  unfold define_in_types, Meet_env.add_definition. intros Hinv H.
  destruct (define_again choices || _).
  - cbn in H. injection H as <-. unfold inv. cbn.
    apply plain_add_variable_definition. exact Hinv.
  - injection H as <-. exact Hinv.
Qed.

Lemma add_defined_vars_erase (choices : meet_choices) (env : Meet_env.t)
    (level : Typing_env_level.t) :
  add_defined_vars choices (erase env) level
  = option_map erase (add_defined_vars choices env level).
Proof.
  unfold add_defined_vars, Typing_env_level.fold_on_defined_vars.
  change (Some (Some (erase env)))
    with (option_map (option_map erase) (Some (Some env))).
  generalize (Some (Some env)) as acc.
  generalize (Typing_env_level.variables_in_order level) as vars.
  match goal with
  | |- context [List.fold_left ?f _ _] => set (step := f)
  end.
  induction vars as [ | var vars IH]; intros acc.
  - destruct acc as [[env0 | ] | ]; reflexivity.
  - cbn [List.fold_left].
    replace (step (option_map (option_map erase) acc) var)
      with (option_map (option_map erase) (step acc var)); [ apply IH | ].
    unfold step. destruct acc as [[env0 | ] | ]; cbn; try reflexivity;
      destruct (Typing_env_level.find_kind level var); cbn;
      rewrite ?define_in_types_erase; reflexivity.
Qed.

Lemma add_defined_vars_plain (choices : meet_choices) (env env' : Meet_env.t)
    (level : Typing_env_level.t) :
  inv env -> add_defined_vars choices env level = Some env' -> inv env'.
Proof.
  unfold add_defined_vars, Typing_env_level.fold_on_defined_vars.
  intros Hinv.
  assert (Hacc : forall e : Meet_env.t, Some (Some env) = Some (Some e) ->
                                        inv e)
    by (intros e He; injection He as <-; exact Hinv).
  revert Hacc. generalize (Some (Some env)) as acc.
  generalize (Typing_env_level.variables_in_order level) as vars.
  match goal with
  | |- context [List.fold_left ?f _ _] => set (step := f)
  end.
  induction vars as [ | var vars IH]; intros acc Hacc H.
  - cbn in H. destruct acc as [[env0 | ] | ]; try discriminate H.
    injection H as <-. exact (Hacc env0 eq_refl).
  - cbn [List.fold_left] in H. apply (IH (step acc var)); [ | exact H ].
    intros e He. unfold step in He.
    destruct acc as [[env0 | ] | ]; cbn in He; try discriminate He;
      destruct (Typing_env_level.find_kind level var); cbn in He;
      try discriminate He.
    injection He as He.
    exact (define_in_types_plain _ _ _ _ _ (Hacc env0 eq_refl) He).
Qed.

Lemma add_defined_vars_empty (choices : meet_choices) (env : Meet_env.t) :
  add_defined_vars choices env Typing_env_level.empty = Some env.
Proof. reflexivity. Qed.

(* ----- One alternative is left. ----------------------------------------- *)

(* What [meet_disjunction] answers where one alternative is bottom:
   what the other added, one scope further, goes to the environment of
   the meet. *)
Definition direct_return {A : Type} (choices : meet_choices)
    (mh : meet_expanded_head) (initial_env : Meet_env.t)
    (join_scope : Scope.t) (result : meet_return_value A)
    (scoped_env : Meet_env.t) : option (Meet_result.t A) :=
  let* level := Typing_env.cut (Meet_env.typing_env scoped_env) join_scope in
  let* initial_env :=
    add_defined_vars choices
      (Meet_env.with_names_to_avoid initial_env
         (Meet_env.names_to_avoid scoped_env))
      level
  in
  let* added :=
    Meet_env.add_env_extension_strict initial_env (extension_of_level level)
      mh
  in
  match added with
  | Or_bottom.Bottom =>
    Some (Meet_result.Bottom (map_return_value (fun _ => tt) result))
  | Or_bottom.Ok env => Some (Meet_result.Ok result env)
  end.

Lemma direct_return_simulated {A : Type} (choices : meet_choices)
    (mh1 mh2 : meet_expanded_head) (initial_env : Meet_env.t)
    (join_scope : Scope.t) (result : meet_return_value A)
    (scoped_env : Meet_env.t) (answer : Meet_result.t A) :
  simulated mh1 mh2 -> inv initial_env -> inv scoped_env ->
  direct_return choices mh1 initial_env join_scope result scoped_env
  = Some answer ->
  direct_return choices mh2 (erase initial_env) join_scope result
    (erase scoped_env)
  = Some (erase_result answer)
  /\ forall (r : meet_return_value A) (env' : Meet_env.t),
       answer = Meet_result.Ok r env' -> inv env' /\ r = result.
Proof.
  unfold direct_return. intros Hmh Hinv Hscoped H.
  rewrite typing_env_erase.
  destruct (Typing_env.cut (Meet_env.typing_env scoped_env) join_scope)
    as [level | ] eqn:Hcut; [ | discriminate H ].
  destruct (add_defined_vars choices
              (Meet_env.with_names_to_avoid initial_env
                 (Meet_env.names_to_avoid scoped_env))
              level) as [initial1 | ] eqn:Hdefined; [ | discriminate H ].
  assert (Hdefined2 :
            add_defined_vars choices
              (Meet_env.with_names_to_avoid (erase initial_env)
                 (Meet_env.names_to_avoid (erase scoped_env)))
              level
            = Some (erase initial1)).
  { change (Meet_env.with_names_to_avoid (erase initial_env)
              (Meet_env.names_to_avoid (erase scoped_env)))
      with (erase
              (Meet_env.with_names_to_avoid initial_env
                 (Meet_env.names_to_avoid scoped_env))).
    rewrite add_defined_vars_erase, Hdefined. reflexivity. }
  rewrite Hdefined2.
  assert (Hinv1 : inv initial1)
    by exact (add_defined_vars_plain choices
                (Meet_env.with_names_to_avoid initial_env
                   (Meet_env.names_to_avoid scoped_env))
                initial1 level Hinv Hdefined).
  assert (Hflat : flat_extension (extension_of_level level) = true)
    by exact (flat_equations_compact _ (cut_flat _ _ _ Hscoped Hcut)).
  destruct (Meet_env.add_env_extension_strict initial1
              (extension_of_level level) mh1) as [added | ] eqn:Hadded;
    [ | discriminate H ].
  destruct (add_env_extension_strict_simulated mh1 mh2 Hmh _ _ _ Hinv1 Hflat
              Hadded) as [Hadded2 Hpost].
  rewrite Hadded2.
  destruct added as [env1 | ]; injection H as <-; (split; [ reflexivity | ]).
  - intros r env' Hr. injection Hr as <- <-.
    split; [ exact (Hpost I env1 eq_refl) | reflexivity ].
  - intros r env' Hr. discriminate Hr.
Qed.

(* ----- The disjunction. ------------------------------------------------- *)

(* The meet of one side answers alike with the two meets, and what it
   answers has a property. *)
Definition side_simulated {A : Type}
    (meet1 meet2 : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (P : A -> Prop) (x1 x2 : A) : Prop :=
  forall (env : Meet_env.t) (answer : Meet_result.t A),
    inv env ->
    meet1 env x1 x2 = Some answer ->
    meet2 (erase env) x1 x2 = Some (erase_result answer)
    /\ forall (r : meet_return_value A) (env' : Meet_env.t),
         answer = Meet_result.Ok r env' ->
         inv env' /\ P (extract_value r x1 x2).

Lemma meet_disjunction_simulated {A B : Type} (join : join_scoped_envs)
    (choices : meet_choices) (mh1 mh2 : meet_expanded_head)
    (meet_a1 meet_a2 : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (meet_b1 meet_b2 : Meet_env.t -> B -> B -> option (Meet_result.t B))
    (bottom_a : unit -> A) (bottom_b : unit -> B) (Pa : A -> Prop)
    (Pb : B -> Prop) (Q : A -> B -> Prop) (initial_env : Meet_env.t)
    (a1 a2 : A) (b1 b2 : B)
    (result : Meet_result.t (A * B * variant_extensions)) :
  join_keeps_two_scoped join -> simulated mh1 mh2 -> inv initial_env ->
  side_simulated meet_a1 meet_a2 Pa a1 a2 ->
  side_simulated meet_b1 meet_b2 Pb b1 b2 ->
  (* Only the first side is left. *)
  (forall (env env_a : Meet_env.t) (ra : meet_return_value A),
     inv env ->
     meet_a1 env a1 a2 = Some (Meet_result.Ok ra env_a) ->
     Q (extract_value ra a1 a2) (bottom_b tt)) ->
  (* Only the second side is left. *)
  (forall (env env_b : Meet_env.t) (rb : meet_return_value B),
     inv env ->
     meet_b1 env b1 b2 = Some (Meet_result.Ok rb env_b) ->
     Q (bottom_a tt) (extract_value rb b1 b2)) ->
  (* Both sides are left: neither has changed its environment. *)
  (forall (env env_a env_b : Meet_env.t) (ra : meet_return_value A)
     (rb : meet_return_value B),
     inv env ->
     meet_a1 env a1 a2 = Some (Meet_result.Ok ra env_a) ->
     meet_b1
       (Meet_env.with_names_to_avoid env (Meet_env.names_to_avoid env_a))
       b1 b2
     = Some (Meet_result.Ok rb env_b) ->
     Meet_env.typing_env env_a = Meet_env.typing_env env
     /\ Meet_env.typing_env env_b = Meet_env.typing_env env
     /\ Q (extract_value ra a1 a2) (extract_value rb b1 b2)) ->
  meet_disjunction join choices mh1 meet_a1 meet_b1 bottom_a bottom_b
    initial_env a1 b1 No_extensions a2 b2 No_extensions
  = Some result ->
  meet_disjunction forgetful_join choices mh2 meet_a2 meet_b2 bottom_a
    bottom_b (erase initial_env) a1 b1 No_extensions a2 b2 No_extensions
  = Some (erase_result result)
  /\ forall (r : meet_return_value (A * B * variant_extensions))
       (env' : Meet_env.t),
       result = Meet_result.Ok r env' ->
       inv env'
       /\ forall (a : A) (b : B) (extensions : variant_extensions),
            r = New_result (a, b, extensions) ->
            Q a b /\ extensions = No_extensions.
Proof.
  intros Hjoin Hmh Hinv Ha Hb HQa HQb Hstill H.
  unfold meet_disjunction in H |- *.
  cbv beta iota zeta
    delta [Meet_env.enter_scope Meet_env.final_typing_env_strict
             Meet_env.final_typing_env] in H |- *.
  destruct (meet_a1 _ a1 a2) as [a_answer | ] eqn:Ha1 in H;
    [ | discriminate H ].
  match type of Ha1 with
  | meet_a1 ?sc _ _ = _ => set (scoped := sc) in *
  end.
  assert (Hscoped : inv scoped) by exact Hinv.
  destruct (Ha scoped a_answer Hscoped Ha1) as [Ha2 Hposta].
  run2 Ha2.
  destruct a_answer as [ra | ra env_a]; cbn [erase_result];
    cbv beta iota in H |- *.
  - (* The first side is bottom. *)
    destruct (meet_b1 _ b1 b2) as [b_answer | ] eqn:Hb1 in H;
      [ | discriminate H ].
    destruct (Hb scoped b_answer Hscoped Hb1) as [Hb2 Hpostb].
    run2 Hb2.
    destruct b_answer as [rb | rb env_b]; cbn [erase_result];
      cbv beta iota in H |- *.
    + injection H as <-. split; [ reflexivity | ].
      intros r env' Hr. discriminate Hr.
    + destruct (Hpostb rb env_b eq_refl) as [Hinvb _].
      pose proof (HQb scoped env_b rb Hscoped Hb1) as HQ.
      destruct (direct_return_simulated choices mh1 mh2 initial_env _ _ env_b
                  result Hmh Hinv Hinvb H) as [H2 Hpost].
      split; [ exact H2 | ].
      intros r env' Hr. destruct (Hpost r env' Hr) as [Hinv' ->].
      split; [ exact Hinv' | ].
      intros a b extensions Hnew.
      destruct ra, rb; cbn in Hnew; try discriminate Hnew;
        injection Hnew as <- <- <-; (split; [ exact HQ | reflexivity ]).
  - (* The first side is left. *)
    destruct (Hposta ra env_a eq_refl) as [Hinva _].
    destruct (meet_b1 _ b1 b2) as [b_answer | ] eqn:Hb1 in H;
      [ | discriminate H ].
    match type of Hb1 with
    | meet_b1 ?e _ _ = _ =>
      destruct (Hb e b_answer Hscoped Hb1) as [Hb2 Hpostb]
    end.
    run2 Hb2.
    destruct b_answer as [rb | rb env_b]; cbn [erase_result];
      cbv beta iota in H |- *.
    + pose proof (HQa scoped env_a ra Hscoped Ha1) as HQ.
      destruct (direct_return_simulated choices mh1 mh2 initial_env _ _ env_a
                  result Hmh Hinv Hinva H) as [H2 Hpost].
      split; [ exact H2 | ].
      intros r env' Hr. destruct (Hpost r env' Hr) as [Hinv' ->].
      split; [ exact Hinv' | ].
      intros a b extensions Hnew.
      destruct ra, rb; cbn in Hnew; try discriminate Hnew;
        injection Hnew as <- <- <-; (split; [ exact HQ | reflexivity ]).
    + (* Both sides are left. *)
      destruct (Hstill scoped env_a env_b ra rb Hscoped Ha1 Hb1)
        as [Hta [Htb HQ]].
      rewrite !typing_env_erase.
      rewrite Hta, Htb in H |- *.
      subst scoped. cbn [Meet_env.typing_env] in H |- *.
      destruct (join mh1 _ _ _ _) as [result_env | ] eqn:Hj in H;
        [ | discriminate H ].
      pose proof (Hjoin mh1
                    (Meet_env.with_names_to_avoid initial_env
                       (Meet_env.names_to_avoid env_b))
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
      * rewrite Herase. reflexivity.
      * intros r env' Hr. injection Hr as <- <-. split.
        -- apply (f_equal Meet_env.typing_env) in Herase. cbn in Herase.
           unfold inv. rewrite Herase. exact Hinv.
        -- intros a b extensions Hnew.
           destruct ra, rb; cbn in Hnew; try discriminate Hnew;
             injection Hnew as <- <- <-; (split; [ exact HQ | reflexivity ]).
Qed.

(* ---- From DomainHeads.v ---- *)

(* ======================================================================== *)
(* Naked immediates                                                         *)
(* ======================================================================== *)

(* The meet of two heads that name no relation calls no meet and no
   join, and answers the environment given. *)
Lemma naked_immediate_simulated (choices : meet_choices)
    (mh1 mh2 : meet_expanded_head) (env : Meet_env.t)
    (h1 h2 : head_of_kind_naked_immediate)
    (answer : Meet_result.t head_of_kind_naked_immediate) :
  no_relation h1 = true -> no_relation h2 = true ->
  meet_head_of_kind_naked_immediate choices mh1 env h1 h2 = Some answer ->
  meet_head_of_kind_naked_immediate choices mh2 (erase env) h1 h2
  = Some (erase_result answer)
  /\ forall (r : meet_return_value head_of_kind_naked_immediate)
       (env' : Meet_env.t),
       answer = Meet_result.Ok r env' ->
       env' = env /\ no_relation (extract_value r h1 h2) = true.
Proof.
  destruct h1 as [imms1 rels1], h2 as [imms2 rels2].
  unfold no_relation. cbn [inverse_relations].
  destruct rels1; [ | discriminate ]. destruct rels2; [ | discriminate ].
  intros _ _ H.
  unfold meet_head_of_kind_naked_immediate in H |- *.
  destruct imms1 as [l1 | ], imms2 as [l2 | ]; cbn in H |- *;
    repeat match type of H with
           | context [Keyed.is_empty (Keyed.inter ?f ?a ?b)] =>
             destruct (Keyed.inter f a b) eqn:?; cbn in H |- *
           | context [Keyed.is_empty ?l] =>
             destruct (Keyed.is_empty l) eqn:?; cbn in H |- *
           | context [set_meet] => unfold set_meet in H |- *; cbn in H |- *
           | context [Keyed.all_among ?f ?a ?b] =>
             destruct (Keyed.all_among f a b) eqn:?; cbn in H |- *
           end;
    (injection H as <-; split; [ reflexivity | ]; intros r env' Hr;
     first [ discriminate Hr
           | injection Hr as <- <-; split; reflexivity ]).
Qed.

(* ======================================================================== *)
(* The immediates and the blocks of a variant                               *)
(* ======================================================================== *)

Lemma bare_is_flat (t : flambda_type) :
  bare_naked_immediate t = true -> flat t = true.
Proof.
  destruct t as [ty | ty | k ty | ty | ty]; try discriminate.
  destruct ty as [ | [head | s] | ]; cbn; intros H;
    try reflexivity; exact H.
Qed.

Lemma to_type_mild (e : Expanded_type.t) :
  mild_x e = true -> mild (Expanded_type.to_type e) = true.
Proof.
  unfold mild_x, Expanded_type.to_type.
  destruct (Expanded_type.descr e) as [ | head | ].
  - intros _. apply flat_is_mild. apply unknown_is_flat.
  - destruct head; cbn; intros H; try reflexivity; exact H.
  - intros _. apply flat_is_mild. apply bottom_is_flat.
Qed.

(* A meet of two types answers only if they are of one kind. *)
Lemma meet_type_kinds (mh : meet_expanded_head) (env : Meet_env.t)
    (t1 t2 : flambda_type) (answer : Meet_result.t flambda_type) :
  Meet_env.meet_type env t1 t2 mh = Some answer ->
  kind_eqb (kind t1) (kind t2) = true.
Proof.
  unfold Meet_env.meet_type, Meet_env.meet.
  destruct (kind_eqb (kind t1) (kind t2)); [ reflexivity | ].
  cbn. discriminate.
Qed.

(* A mild type of the kind of a type of naked immediates with no name
   is flat. *)
Lemma mild_beside_bare (t1 t2 : flambda_type) :
  bare_naked_immediate t1 = true -> mild t2 = true ->
  kind_eqb (kind t1) (kind t2) = true \/ kind_eqb (kind t2) (kind t1) = true ->
  flat t2 = true.
Proof.
  destruct t1 as [ty1 | ty1 | k1 ty1 | ty1 | ty1]; try discriminate.
  intros _ Hmild Hkind.
  destruct t2 as [ty2 | ty2 | k2 ty2 | ty2 | ty2]; try reflexivity.
  - destruct Hkind as [Hkind | Hkind]; cbn in Hkind; discriminate Hkind.
  - destruct ty2 as [ | [head | s] | ]; try reflexivity. exact Hmild.
Qed.

(* A type that is neither input of a meet with a type of naked
   immediates with no name has no name. *)
Lemma new_beside_bare (t : flambda_type) (x1 e : Expanded_type.t) :
  bare_naked_immediate t = true ->
  Expanded_type.of_non_alias_type t = Some x1 ->
  same_sort x1 e -> flat_x e = true ->
  bare_naked_immediate (Expanded_type.to_type e) = true.
Proof.
  destruct t as [ty | ty | k ty | ty | ty]; try discriminate.
  unfold same_sort, flat_x, Expanded_type.to_type.
  destruct ty as [ | [head | s] | ]; cbn; intros _ Hx1;
    try discriminate Hx1; injection Hx1 as <-; cbn;
    destruct (Expanded_type.descr e) as [ | head' | ]; cbn;
    try (intros Hsort; exact (False_ind _ Hsort));
    destruct head'; cbn; try (intros Hsort; exact (False_ind _ Hsort)).
  intros _ Hflat. exact Hflat.
Qed.

(* What is said of the immediates of a variant: the type is mild, and
   has no name if [strict] holds. *)
Definition immediates_fine (strict : Prop)
    (immediates : Or_unknown.t flambda_type) : Prop :=
  match immediates with
  | Or_unknown.Known t =>
    mild t = true /\ (strict -> bare_naked_immediate t = true)
  | Or_unknown.Unknown => True
  end.

Definition bare_or_unknown (immediates : Or_unknown.t flambda_type) : Prop :=
  match immediates with
  | Or_unknown.Known t => bare_naked_immediate t = true
  | Or_unknown.Unknown => True
  end.

Lemma bare_or_unknown_fine (strict : Prop)
    (immediates : Or_unknown.t flambda_type) :
  bare_or_unknown immediates -> immediates_fine strict immediates.
Proof.
  destruct immediates as [t | ]; [ | intros _; exact I ].
  cbn. intros H. split; [ exact (bare_is_mild t H) | intros _; exact H ].
Qed.

Section Heads.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variables mh1 mh2 : meet_expanded_head.
Hypothesis Hjoin : join_keeps_two_scoped join.
Hypothesis Hmh : simulated mh1 mh2.

(* The immediates: those of one side have no name, and those of the
   other are mild. *)
Lemma immediates_simulated (strict : Prop)
    (imms1 imms2 : Or_unknown.t flambda_type) :
  (bare_or_unknown imms1 /\ immediates_fine strict imms2)
  \/ (immediates_fine strict imms1 /\ bare_or_unknown imms2) ->
  side_simulated (meet_unknown (meet mh1) is_obviously_bottom)
    (meet_unknown (meet mh2) is_obviously_bottom) (immediates_fine strict)
    imms1 imms2.
Proof.
  intros Hdom env answer Hinv H.
  assert (Hfine1 : immediates_fine strict imms1)
    by (destruct Hdom as [[H1 _] | [H1 _]];
        [ exact (bare_or_unknown_fine _ _ H1) | exact H1 ]).
  assert (Hfine2 : immediates_fine strict imms2)
    by (destruct Hdom as [[_ H2] | [_ H2]];
        [ exact H2 | exact (bare_or_unknown_fine _ _ H2) ]).
  unfold meet_unknown in H |- *.
  destruct imms1 as [t1 | ], imms2 as [t2 | ].
  - destruct (is_obviously_bottom t1), (is_obviously_bottom t2);
      cbn [andb] in H |- *; cbv beta iota in H |- *;
      try (injection H as <-; split; [ reflexivity | ];
           intros r env' Hr; discriminate Hr).
    unfold meet in H |- *.
    destruct (Meet_env.meet_type env t1 t2 mh1) as [met | ] eqn:Hmeet;
      [ | discriminate H ].
    pose proof (meet_type_kinds _ _ _ _ _ Hmeet) as Hkind.
    assert (Hflat : flat t1 = true /\ flat t2 = true).
    { destruct Hdom as [[Hbare [Hmild _]] | [[Hmild _] Hbare]];
        cbn in Hbare.
      - split; [ exact (bare_is_flat _ Hbare) | ].
        exact (mild_beside_bare _ _ Hbare Hmild (or_introl Hkind)).
      - split; [ | exact (bare_is_flat _ Hbare) ].
        exact (mild_beside_bare _ _ Hbare Hmild (or_intror Hkind)). }
    destruct Hflat as [Hflat1 Hflat2].
    destruct (meet_type_simulated mh1 mh2 Hmh env t1 t2 met Hinv
                (or_introl (conj Hflat1 (flat_is_mild _ Hflat2))) Hmeet)
      as [Hmeet2 Hpost].
    rewrite Hmeet2. cbn [option_map] in H |- *. injection H as <-.
    split; [ destruct met as [r | [ | | | t] env1]; reflexivity | ].
    intros r env' Hr.
    destruct met as [r0 | r0 env1]; [ discriminate Hr | ].
    destruct (Hpost r0 env1 eq_refl) as [Hinv' Hnew].
    assert (Hinv1 : inv env1)
      by exact (Hinv' (conj (or_intror Hflat2) (or_intror Hflat1))).
    destruct r0 as [ | | | t]; cbn [map_result] in Hr;
      injection Hr as <- <-; (split; [ exact Hinv1 | ]);
      cbn [extract_value]; try assumption.
    destruct (Hnew t eq_refl) as [e [-> [Hmild [Hflat [x1 [x2 Hsort]]]]]].
    destruct Hsort as [Hx1 [Hx2 [Hsort1 Hsort2]]].
    cbn. split; [ exact (to_type_mild _ Hmild) | ].
    intros Hstrict.
    destruct Hfine1 as [_ Hbare1].
    exact (new_beside_bare t1 x1 e (Hbare1 Hstrict) Hx1 Hsort1
             (Hflat Hflat1 Hflat2)).
  - destruct (is_obviously_bottom t1); injection H as <-;
      (split; [ reflexivity | ]); intros r env' Hr;
      [ discriminate Hr | ].
    injection Hr as <- <-. split; [ exact Hinv | exact Hfine1 ].
  - destruct (is_obviously_bottom t2); injection H as <-;
      (split; [ reflexivity | ]); intros r env' Hr;
      [ discriminate Hr | ].
    injection Hr as <- <-. split; [ exact Hinv | exact Hfine2 ].
  - injection H as <-. split; [ reflexivity | ].
    intros r env' Hr. injection Hr as <- <-. split; [ exact Hinv | exact I ].
Qed.

(* The blocks, with the variable of the tag: where the blocks of one
   side are bottom the meet is bottom, and the meet of the rows is not
   called. *)
Definition blocks_side (j : join_scoped_envs) (mh : meet_expanded_head)
    (env : Meet_env.t)
    (left right : option variable * Or_unknown.t row_like_for_blocks)
    : option
        (Meet_result.t (option variable * Or_unknown.t row_like_for_blocks))
    :=
  combine_results2 env (meet_relation mh)
    (meet_unknown (meet_row_like_for_blocks j choices mh)
       row_like_for_blocks_is_bottom)
    (fst left) (fst right) (snd left) (snd right)
    (fun get_tag blocks => (get_tag, blocks)).

Definition bottom_blocks (blocks : Or_unknown.t row_like_for_blocks) : Prop :=
  exists b : row_like_for_blocks,
    blocks = Or_unknown.Known b /\ row_like_for_blocks_is_bottom b = true.

Lemma blocks_side_bottom
    (P : option variable * Or_unknown.t row_like_for_blocks -> Prop)
    (blocks1 blocks2 : Or_unknown.t row_like_for_blocks) :
  bottom_blocks blocks1 \/ bottom_blocks blocks2 ->
  side_simulated (blocks_side join mh1) (blocks_side forgetful_join mh2) P
    (None, blocks1) (None, blocks2)
  /\ forall (env env' : Meet_env.t)
       (r : meet_return_value
              (option variable * Or_unknown.t row_like_for_blocks)),
       blocks_side join mh1 env (None, blocks1) (None, blocks2)
       <> Some (Meet_result.Ok r env').
Proof.
  intros Hbottom.
  unfold side_simulated, blocks_side, combine_results2, meet_relation,
    meet_unknown.
  cbn [fst snd]. cbv beta iota.
  destruct Hbottom as [[b [-> Hb]] | [b [-> Hb]]].
  - destruct blocks2 as [b2 | ]; rewrite Hb; cbn [andb];
      [ destruct (row_like_for_blocks_is_bottom b2) | ];
      (split;
       [ intros env answer Hinv H; injection H as <-;
         split; [ reflexivity | intros r env' Hr; discriminate Hr ]
       | intros env env' r H; discriminate H ]).
  - destruct blocks1 as [b1 | ]; rewrite Hb;
      [ destruct (row_like_for_blocks_is_bottom b1); cbn [andb] | ];
      (split;
       [ intros env answer Hinv H; injection H as <-;
         split; [ reflexivity | intros r env' Hr; discriminate Hr ]
       | intros env env' r H; discriminate H ]).
Qed.

(* ----- Variants. --------------------------------------------------------- *)

(* What is said of the blocks of a variant: they are mild, and bottom
   if [strict] holds. *)
Definition blocks_fine (strict : Prop)
    (blocks : Or_unknown.t row_like_for_blocks) : Prop :=
  match blocks with
  | Or_unknown.Known b =>
    mild_row_like_for_blocks b = true
    /\ (strict -> row_like_for_blocks_is_bottom b = true)
  | Or_unknown.Unknown => ~ strict
  end.

Definition blocks_part_fine (strict : Prop)
    (part : option variable * Or_unknown.t row_like_for_blocks) : Prop :=
  fst part = None /\ blocks_fine strict (snd part).

Definition variant_parts : Type :=
  option variable * option variable * Or_unknown.t row_like_for_blocks
  * Or_unknown.t flambda_type * variant_extensions.

(* The parts of a variant that is mild, and flat if [strict] holds. *)
Definition parts_fine (strict : Prop) (parts : variant_parts) : Prop :=
  let '(is_int, get_tag, blocks, immediates, extensions) := parts in
  is_int = None /\ get_tag = None /\ blocks_fine strict blocks
  /\ immediates_fine strict immediates /\ extensions = No_extensions.

(* The parts of a flat variant. *)
Definition flat_parts (immediates : Or_unknown.t flambda_type)
    (blocks : Or_unknown.t row_like_for_blocks) : Prop :=
  bare_or_unknown immediates /\ bottom_blocks blocks.

Lemma bottom_blocks_fine (strict : Prop)
    (blocks : Or_unknown.t row_like_for_blocks) :
  bottom_blocks blocks -> blocks_fine strict blocks.
Proof.
  intros [b [-> Hb]]. cbn. split; [ | intros _; exact Hb ].
  destruct b as [known other mode].
  destruct known; [ | discriminate Hb ].
  destruct other; [ discriminate Hb | ]. reflexivity.
Qed.

Lemma flat_parts_fine (strict : Prop)
    (immediates : Or_unknown.t flambda_type)
    (blocks : Or_unknown.t row_like_for_blocks) :
  flat_parts immediates blocks ->
  parts_fine strict (None, None, blocks, immediates, No_extensions).
Proof.
  intros [Himmediates Hblocks]. cbn.
  split; [ reflexivity | ]. split; [ reflexivity | ].
  split; [ exact (bottom_blocks_fine _ _ Hblocks) | ].
  split; [ exact (bare_or_unknown_fine _ _ Himmediates) | reflexivity ].
Qed.

Lemma variant_simulated (strict : Prop) (env : Meet_env.t)
    (blocks1 blocks2 : Or_unknown.t row_like_for_blocks)
    (imms1 imms2 : Or_unknown.t flambda_type)
    (answer : Meet_result.t variant_parts) :
  inv env ->
  (flat_parts imms1 blocks1
   /\ parts_fine strict (None, None, blocks2, imms2, No_extensions))
  \/ (parts_fine strict (None, None, blocks1, imms1, No_extensions)
      /\ flat_parts imms2 blocks2) ->
  meet_variant join choices mh1 env None None blocks1 imms1 None None blocks2
    imms2 No_extensions No_extensions
  = Some answer ->
  meet_variant forgetful_join choices mh2 (erase env) None None blocks1 imms1
    None None blocks2 imms2 No_extensions No_extensions
  = Some (erase_result answer)
  /\ forall (r : meet_return_value variant_parts) (env' : Meet_env.t),
       answer = Meet_result.Ok r env' ->
       inv env'
       /\ parts_fine strict
            (extract_value r (None, None, blocks1, imms1, No_extensions)
               (None, None, blocks2, imms2, No_extensions)).
Proof.
  intros Hinv Hdom H.
  assert (Hfine1 :
            parts_fine strict (None, None, blocks1, imms1, No_extensions))
    by (destruct Hdom as [[H1 _] | [H1 _]];
        [ exact (flat_parts_fine _ _ _ H1) | exact H1 ]).
  assert (Hfine2 :
            parts_fine strict (None, None, blocks2, imms2, No_extensions))
    by (destruct Hdom as [[_ H2] | [_ H2]];
        [ exact H2 | exact (flat_parts_fine _ _ _ H2) ]).
  assert (Himms :
            (bare_or_unknown imms1 /\ immediates_fine strict imms2)
            \/ (immediates_fine strict imms1 /\ bare_or_unknown imms2)).
  { destruct Hdom as [[[Hbare _] Hfine] | [Hfine [Hbare _]]].
    - left. split; [ exact Hbare | ].
      exact (proj1 (proj2 (proj2 (proj2 Hfine)))).
    - right. split; [ | exact Hbare ].
      exact (proj1 (proj2 (proj2 (proj2 Hfine)))). }
  assert (Hbottom : bottom_blocks blocks1 \/ bottom_blocks blocks2)
    by (destruct Hdom as [[[_ Hb] _] | [_ [_ Hb]]];
        [ left | right ]; exact Hb).
  destruct (blocks_side_bottom (blocks_part_fine strict) blocks1 blocks2
              Hbottom) as [Hblocks Hnever].
  unfold meet_variant, combine_results2, option_map in H |- *.
  cbn [meet_relation] in H |- *. cbv beta iota zeta in H |- *.
  destruct (meet_disjunction join choices mh1 _ _ _ _ env imms1
              (None, blocks1) No_extensions imms2 (None, blocks2)
              No_extensions) as [d | ] eqn:Hd in H; [ | discriminate H ].
  destruct (meet_disjunction_simulated join choices mh1 mh2
              (meet_unknown (meet mh1) is_obviously_bottom)
              (meet_unknown (meet mh2) is_obviously_bottom)
              (blocks_side join mh1) (blocks_side forgetful_join mh2)
              (fun _ =>
                 Or_unknown.Known (bottom (Naked_number Kind_naked_immediate)))
              (fun _ => (None, Or_unknown.Known row_like_for_blocks_bottom))
              (immediates_fine strict) (blocks_part_fine strict)
              (fun immediates part =>
                 immediates_fine strict immediates
                 /\ blocks_part_fine strict part)
              env imms1 imms2 (None, blocks1) (None, blocks2) d Hjoin Hmh Hinv
              (immediates_simulated strict imms1 imms2 Himms) Hblocks)
    as [Hd2 Hpost].
  - intros env0 env_a ra Hinv0 Ha1.
    destruct (immediates_simulated strict imms1 imms2 Himms env0 _ Hinv0 Ha1)
      as [_ Hposta].
    split; [ exact (proj2 (Hposta ra env_a eq_refl)) | ].
    split; [ reflexivity | ]. cbn.
    split; [ reflexivity | intros _; reflexivity ].
  - intros env0 env_b rb _ Hb1. exfalso. exact (Hnever _ _ _ Hb1).
  - intros env0 env_a env_b ra rb _ _ Hb1. exfalso.
    exact (Hnever _ _ _ Hb1).
  - exact Hd.
  - run2 Hd2.
    destruct d as [rd | rd envd]; cbn [erase_result map_result];
      cbv beta iota in H |- *.
    + injection H as <-. split; [ reflexivity | ].
      intros r env' Hr. discriminate Hr.
    + destruct (Hpost rd envd eq_refl) as [Hinvd Hnewd].
      destruct rd as [ | | | [[imms [get_tag blocks]] extensions]];
        cbn [map_result combine_meet_return_values extract_value] in H |- *;
        injection H as <-; (split; [ reflexivity | ]);
        intros r env' Hr; injection Hr as <- <-;
        (split; [ exact Hinvd | ]); cbn [extract_value];
        try assumption.
      destruct (Hnewd imms (get_tag, blocks) extensions eq_refl)
        as [[Himmsd [Hget_tag Hblocksd]] ->].
      cbn [fst snd] in Hget_tag, Hblocksd. subst get_tag.
      cbn. repeat split; assumption.
Qed.

(* ----- Values that are not null. ---------------------------------------- *)

(* What is said of a head that is not null: it is mild, and flat if
   [strict] holds. *)
Definition non_null_fine (strict : Prop) (head : head_of_kind_value_non_null)
    : Prop :=
  mild_head_of_kind_value_non_null head = true
  /\ (strict -> flat_non_null head = true).

Lemma flat_non_null_is_mild (head : head_of_kind_value_non_null) :
  flat_non_null head = true -> mild_head_of_kind_value_non_null head = true.
Proof.
  intros H.
  exact (flat_head_of_kind_value_is_mild
           (Head_of_kind_value (Ok head) Not_null) H).
Qed.

Lemma flat_non_null_fine (strict : Prop) (head : head_of_kind_value_non_null) :
  flat_non_null head = true -> non_null_fine strict head.
Proof.
  intros H. split; [ exact (flat_non_null_is_mild _ H) | intros _; exact H ].
Qed.

Lemma flat_variant_parts (is_int get_tag : option variable)
    (immediates : Or_unknown.t flambda_type)
    (blocks : Or_unknown.t row_like_for_blocks)
    (extensions : variant_extensions) (is_unique : bool) :
  flat_non_null
    (Variant is_int immediates get_tag blocks extensions is_unique)
  = true ->
  is_int = None /\ get_tag = None /\ extensions = No_extensions
  /\ flat_parts immediates blocks.
Proof.
  cbn [flat_non_null].
  destruct is_int; [ discriminate | ].
  destruct get_tag; [ discriminate | ].
  destruct blocks as [b | ]; [ | discriminate ].
  destruct extensions; [ | discriminate ].
  intros H. apply andb_true_iff in H. destruct H as [Hb Hi].
  split; [ reflexivity | ]. split; [ reflexivity | ].
  split; [ reflexivity | ]. split.
  - destruct immediates; [ exact Hi | exact I ].
  - exists b. split; [ reflexivity | exact Hb ].
Qed.

Lemma variant_fine_parts (strict : Prop) (is_int get_tag : option variable)
    (immediates : Or_unknown.t flambda_type)
    (blocks : Or_unknown.t row_like_for_blocks)
    (extensions : variant_extensions) (is_unique : bool) :
  non_null_fine strict
    (Variant is_int immediates get_tag blocks extensions is_unique)
  <-> parts_fine strict (is_int, get_tag, blocks, immediates, extensions).
Proof.
  split.
  - intros [Hmild Hflat].
    cbn [mild_head_of_kind_value_non_null] in Hmild.
    apply andb_true_iff in Hmild. destruct Hmild as [Hmild Hextensions].
    apply andb_true_iff in Hmild. destruct Hmild as [Hmild Hblocks].
    apply andb_true_iff in Hmild. destruct Hmild as [Hmild Hget_tag].
    apply andb_true_iff in Hmild. destruct Hmild as [His_int Himmediates].
    destruct is_int; [ discriminate His_int | ].
    destruct get_tag; [ discriminate Hget_tag | ].
    destruct extensions; [ | discriminate Hextensions ].
    cbn [parts_fine].
    split; [ reflexivity | ]. split; [ reflexivity | ]. split.
    + destruct blocks as [b | ].
      * split; [ exact Hblocks | ]. intros Hs.
        destruct (flat_variant_parts _ _ _ _ _ _ (Hflat Hs))
          as [_ [_ [_ [_ [b' [Hb' Hbottom]]]]]].
        injection Hb' as <-. exact Hbottom.
      * intros Hs.
        destruct (flat_variant_parts _ _ _ _ _ _ (Hflat Hs))
          as [_ [_ [_ [_ [b' [Hb' _]]]]]].
        discriminate Hb'.
    + split; [ | reflexivity ].
      destruct immediates as [t | ]; [ | exact I ].
      split; [ exact Himmediates | ]. intros Hs.
      destruct (flat_variant_parts _ _ _ _ _ _ (Hflat Hs))
        as [_ [_ [_ [Hbare _]]]].
      exact Hbare.
  - cbn [parts_fine]. intros [-> [-> [Hblocks [Himmediates ->]]]]. split.
    + cbn [mild_head_of_kind_value_non_null no_variable].
      destruct immediates as [t | ], blocks as [b | ];
        cbn in Himmediates, Hblocks.
      * destruct Himmediates as [Ht _]. destruct Hblocks as [Hb _].
        rewrite Ht, Hb. reflexivity.
      * destruct Himmediates as [Ht _]. rewrite Ht. reflexivity.
      * destruct Hblocks as [Hb _]. rewrite Hb. reflexivity.
      * reflexivity.
    + intros Hs. cbn [flat_non_null].
      destruct blocks as [b | ]; [ | exfalso; exact (Hblocks Hs) ].
      destruct Hblocks as [_ Hbottom]. rewrite (Hbottom Hs).
      destruct immediates as [t | ]; [ | reflexivity ].
      destruct Himmediates as [_ Hbare]. rewrite (Hbare Hs). reflexivity.
Qed.

Lemma unknown_type_flat (t : flambda_type) :
  is_obviously_unknown t = true -> flat t = true.
Proof.
  destruct t as [ty | ty | k ty | ty | ty];
    destruct ty as [ | [head | s] | ]; cbn; intros H;
    try reflexivity; discriminate H.
Qed.

Lemma unknown_type_no_alias (t : flambda_type) :
  is_obviously_unknown t = true -> get_alias_opt t = None.
Proof.
  destruct t as [ty | ty | k ty | ty | ty];
    destruct ty as [ | [head | s] | ]; cbn; intros H;
    try reflexivity; discriminate H.
Qed.

Lemma unknown_type_expanded (t : flambda_type) (x : Expanded_type.t) :
  is_obviously_unknown t = true ->
  Expanded_type.of_non_alias_type t = Some x ->
  Expanded_type.descr x = Unknown.
Proof.
  destruct t as [ty | ty | k ty | ty | ty];
    destruct ty as [ | [head | s] | ]; cbn; intros H Hx;
    try discriminate H; injection Hx as <-; reflexivity.
Qed.

Lemma non_null_simulated (strict : Prop)
    (hd1 hd2 : head_of_kind_value_non_null) :
  (flat_non_null hd1 = true /\ non_null_fine strict hd2)
  \/ (non_null_fine strict hd1 /\ flat_non_null hd2 = true) ->
  side_simulated (meet_head_of_kind_value_non_null join choices mh1)
    (meet_head_of_kind_value_non_null forgetful_join choices mh2)
    (non_null_fine strict) hd1 hd2.
Proof.
  intros Hdom env answer Hinv H.
  assert (Hfine1 : non_null_fine strict hd1)
    by (destruct Hdom as [[H1 _] | [H1 _]];
        [ exact (flat_non_null_fine _ _ H1) | exact H1 ]).
  assert (Hfine2 : non_null_fine strict hd2)
    by (destruct Hdom as [[_ H2] | [_ H2]];
        [ exact H2 | exact (flat_non_null_fine _ _ H2) ]).
  destruct hd1 as [is_int1 imms1 get_tag1 blocks1 ext1 u1 | mode1
                  | k1 n1 mode1 | closures1 mode1 | strs1];
    destruct hd2 as [is_int2 imms2 get_tag2 blocks2 ext2 u2 | mode2
                    | k2 n2 mode2 | closures2 mode2 | strs2];
    try (destruct Hdom as [[Hf _] | [_ Hf]]; discriminate Hf);
    cbn [meet_head_of_kind_value_non_null] in H |- *;
    try (injection H as <-; split; [ reflexivity | ];
         intros r env' Hr; discriminate Hr).
  - (* Two variants. *)
    pose proof (proj1 (variant_fine_parts strict _ _ _ _ _ _) Hfine1)
      as Hparts1.
    pose proof (proj1 (variant_fine_parts strict _ _ _ _ _ _) Hfine2)
      as Hparts2.
    assert (Hdomv :
              (flat_parts imms1 blocks1
               /\ parts_fine strict (is_int2, get_tag2, blocks2, imms2, ext2))
              \/ (parts_fine strict (is_int1, get_tag1, blocks1, imms1, ext1)
                  /\ flat_parts imms2 blocks2)).
    { destruct Hdom as [[Hflat _] | [_ Hflat]]; [ left | right ]; split;
        try assumption;
        exact (proj2 (proj2 (proj2 (flat_variant_parts _ _ _ _ _ _ Hflat)))). }
    cbn [parts_fine] in Hparts1, Hparts2.
    destruct Hparts1 as [-> [-> [_ [_ ->]]]].
    destruct Hparts2 as [-> [-> [_ [_ ->]]]].
    unfold option_map in H |- *.
    destruct (meet_variant join choices mh1 env None None blocks1 imms1 None
                None blocks2 imms2 No_extensions No_extensions)
      as [v | ] eqn:Hv; [ | discriminate H ].
    destruct (variant_simulated strict env blocks1 blocks2 imms1 imms2 v Hinv
                Hdomv Hv) as [Hv2 Hpost].
    rewrite Hv2. injection H as <-.
    destruct v as [rv | rv envv]; cbn [erase_result map_result].
    + split; [ reflexivity | ]. intros r env' Hr. discriminate Hr.
    + destruct (Hpost rv envv eq_refl) as [Hinvv Hpartsv].
      destruct rv as [ | | | [[[[is_int get_tag] blocks] imms] ext]];
        cbn [map_result]; (split; [ reflexivity | ]);
        intros r env' Hr; injection Hr as <- <-;
        (split; [ exact Hinvv | ]); cbn [extract_value]; try assumption.
      exact (proj2 (variant_fine_parts strict _ _ _ _ _ _) Hpartsv).
  - (* A variant and a mutable block. *)
    destruct blocks1 as [[known other mode_left] | ];
      unfold meet_alloc_mode in H |- *;
      [ destruct mode_left, mode2 | ]; cbv beta iota in H |- *;
      injection H as <-; (split; [ reflexivity | ]);
      intros r env' Hr; injection Hr as <- <-;
      (split; [ exact Hinv | ]); cbn [extract_value];
      first [ exact Hfine2
            | split; [ reflexivity | intros Hs; exact (proj2 Hfine2 Hs) ] ].
  - (* A mutable block and a variant. *)
    destruct blocks2 as [[known other mode_right] | ];
      unfold meet_alloc_mode in H |- *;
      [ destruct mode1, mode_right | ]; cbv beta iota in H |- *;
      injection H as <-; (split; [ reflexivity | ]);
      intros r env' Hr; injection Hr as <- <-;
      (split; [ exact Hinv | ]); cbn [extract_value];
      first [ exact Hfine1
            | split; [ reflexivity | intros Hs; exact (proj2 Hfine1 Hs) ] ].
  - (* Two boxed numbers. *)
    destruct (boxable_number_eqb k1 k2);
      [ | injection H as <-; split; [ reflexivity | ];
          intros r env' Hr; discriminate Hr ].
    unfold combine_results2, meet in H |- *.
    destruct (Meet_env.meet_type env n1 n2 mh1) as [met | ] eqn:Hmeet;
      [ | discriminate H ].
    assert (Hunknown :
              is_obviously_unknown n1 = true \/ is_obviously_unknown n2 = true)
      by (destruct Hdom as [[Hf _] | [_ Hf]]; [ left | right ]; exact Hf).
    assert (Hdomt : types_in_domain n1 n2).
    { destruct Hunknown as [Hu | Hu].
      - left. split; [ exact (unknown_type_flat _ Hu) | exact (proj1 Hfine2) ].
      - right.
        split; [ exact (proj1 Hfine1) | exact (unknown_type_flat _ Hu) ]. }
    destruct (meet_type_simulated mh1 mh2 Hmh env n1 n2 met Hinv Hdomt Hmeet)
      as [Hmeet2 Hpost].
    rewrite Hmeet2.
    destruct met as [rm | rm env1]; cbn [erase_result];
      cbv beta iota in H |- *.
    + injection H as <-. split; [ reflexivity | ].
      intros r env' Hr. discriminate Hr.
    + destruct (Hpost rm env1 eq_refl) as [Hinv' Hnew].
      assert (Hinv1 : inv env1).
      { apply Hinv'. destruct Hunknown as [Hu | Hu]; split.
        - left. exact (unknown_type_no_alias _ Hu).
        - right. exact (unknown_type_flat _ Hu).
        - right. exact (unknown_type_flat _ Hu).
        - left. exact (unknown_type_no_alias _ Hu). }
      assert (Hnot_new : forall t : flambda_type, rm <> New_result t).
      { intros t ->.
        destruct (Hnew t eq_refl)
          as [e [_ [_ [_ [x1 [x2 [Hx1 [Hx2 [Hsort1 Hsort2]]]]]]]]].
        destruct Hunknown as [Hu | Hu].
        - unfold same_sort in Hsort1.
          rewrite (unknown_type_expanded _ _ Hu Hx1) in Hsort1. exact Hsort1.
        - unfold same_sort in Hsort2.
          rewrite (unknown_type_expanded _ _ Hu Hx2) in Hsort2. exact Hsort2. }
      unfold meet_alloc_mode in H |- *.
      destruct mode1, mode2; cbv beta iota in H |- *;
        destruct rm as [ | | | t];
        try (exfalso; exact (Hnot_new t eq_refl));
        cbn [combine_meet_return_values extract_value] in H |- *;
        injection H as <-; (split; [ reflexivity | ]);
        intros r env' Hr; injection Hr as <- <-;
        (split; [ exact Hinv1 | ]); cbn [extract_value];
        first [ exact Hfine1 | exact Hfine2 ].
Qed.

(* ----- Values. ----------------------------------------------------------- *)

Definition non_null_part_fine (strict : Prop)
    (non_null : or_unknown_or_bottom head_of_kind_value_non_null) : Prop :=
  match non_null with
  | Ok head => non_null_fine strict head
  | Unknown | Bottom => True
  end.

(* What is said of a head of kind value: it is mild, and flat if
   [strict] holds. *)
Definition value_fine (strict : Prop) (head : head_of_kind_value) : Prop :=
  mild_head_of_kind_value head = true
  /\ (strict -> flat_head_of_kind_value head = true).

Definition no_null_variable (i : is_null) : bool :=
  match i with
  | Maybe_null (Some _) => false
  | Not_null | Maybe_null None => true
  end.

Definition is_null_fine (strict : Prop) (i : is_null) : Prop :=
  strict -> no_null_variable i = true.

(* The two sides of the meet of two heads of kind value. *)
Definition non_null_side (j : join_scoped_envs) (mh : meet_expanded_head)
    : Meet_env.t ->
      or_unknown_or_bottom head_of_kind_value_non_null ->
      or_unknown_or_bottom head_of_kind_value_non_null ->
      option
        (Meet_result.t (or_unknown_or_bottom head_of_kind_value_non_null)) :=
  meet_or_unknown_or_bottom
    (fun env elt1 elt2 =>
       option_map
         (map_result
            (fun x : head_of_kind_value_non_null =>
               @Ok head_of_kind_value_non_null x))
         (meet_head_of_kind_value_non_null j choices mh env elt1 elt2)).

Definition is_null_side (mh : meet_expanded_head) (env : Meet_env.t)
    (is_null1 is_null2 : is_null) : option (Meet_result.t is_null) :=
  match is_null1, is_null2 with
  | Not_null, Not_null => Some (Meet_result.Bottom Both_inputs)
  | Not_null, Maybe_null _ => Some (Meet_result.Bottom Left_input)
  | Maybe_null _, Not_null => Some (Meet_result.Bottom Right_input)
  | Maybe_null is_null1, Maybe_null is_null2 =>
    option_map (map_result Maybe_null)
      (meet_relation mh env is_null1 is_null2)
  end.

Lemma value_fine_non_null (strict : Prop)
    (non_null : or_unknown_or_bottom head_of_kind_value_non_null)
    (i : is_null) :
  value_fine strict (Head_of_kind_value non_null i) ->
  non_null_part_fine strict non_null.
Proof.
  intros [Hmild Hflat].
  destruct non_null as [ | head | ]; [ exact I | | exact I ].
  split; [ exact Hmild | ].
  intros Hs. pose proof (Hflat Hs) as Hf.
  destruct i; [ exact Hf | discriminate Hf ].
Qed.

Lemma flat_no_null_variable
    (non_null : or_unknown_or_bottom head_of_kind_value_non_null)
    (i : is_null) :
  flat_head_of_kind_value (Head_of_kind_value non_null i) = true ->
  no_null_variable i = true.
Proof.
  destruct non_null as [ | head | ], i as [ | [x | ]]; cbn; intros H;
    try reflexivity; discriminate H.
Qed.

Lemma flat_value_fine (strict : Prop) (head : head_of_kind_value) :
  flat_head_of_kind_value head = true -> value_fine strict head.
Proof.
  intros H. split; [ | intros _; exact H ].
  exact (flat_head_of_kind_value_is_mild _ H).
Qed.

Lemma non_null_side_simulated (strict : Prop)
    (nn1 nn2 : or_unknown_or_bottom head_of_kind_value_non_null) :
  match nn1, nn2 with
  | Ok hd1, Ok hd2 =>
    (flat_non_null hd1 = true /\ non_null_fine strict hd2)
    \/ (non_null_fine strict hd1 /\ flat_non_null hd2 = true)
  | _, _ => True
  end ->
  non_null_part_fine strict nn1 -> non_null_part_fine strict nn2 ->
  side_simulated (non_null_side join mh1) (non_null_side forgetful_join mh2)
    (non_null_part_fine strict) nn1 nn2.
Proof.
  intros Hdom Hf1 Hf2 env answer Hinv H.
  unfold non_null_side, meet_or_unknown_or_bottom in H |- *.
  destruct nn1 as [ | hd1 | ], nn2 as [ | hd2 | ];
    try (injection H as <-; split; [ reflexivity | ];
         intros r env' Hr;
         first [ discriminate Hr
               | injection Hr as <- <-; split;
                 [ exact Hinv | assumption ] ]).
  unfold option_map in H |- *.
  destruct (meet_head_of_kind_value_non_null join choices mh1 env hd1 hd2)
    as [met | ] eqn:Hmeet; [ | discriminate H ].
  destruct (non_null_simulated strict hd1 hd2 Hdom env met Hinv Hmeet)
    as [Hmeet2 Hpost].
  rewrite Hmeet2. injection H as <-.
  destruct met as [r0 | r0 env1]; cbn [erase_result map_result].
  - split; [ reflexivity | ]. intros r env' Hr. discriminate Hr.
  - destruct (Hpost r0 env1 eq_refl) as [Hinv1 Hfine].
    destruct r0 as [ | | | hd]; cbn [map_result]; (split; [ reflexivity | ]);
      intros r env' Hr; injection Hr as <- <-; (split; [ exact Hinv1 | ]);
      cbn [extract_value] in Hfine |- *; assumption.
Qed.

Lemma is_null_side_simulated (strict : Prop) (in1 in2 : is_null) :
  no_null_variable in1 = true \/ no_null_variable in2 = true ->
  is_null_fine strict in1 -> is_null_fine strict in2 ->
  side_simulated (is_null_side mh1) (is_null_side mh2) (is_null_fine strict)
    in1 in2
  /\ forall (env env' : Meet_env.t) (r : meet_return_value is_null),
       is_null_side mh1 env in1 in2 = Some (Meet_result.Ok r env') ->
       env' = env
       /\ exists x1 x2 : option variable,
            in1 = Maybe_null x1 /\ in2 = Maybe_null x2.
Proof.
  intros Hno Hf1 Hf2.
  destruct in1 as [ | [v1 | ]], in2 as [ | [v2 | ]];
    try (destruct Hno as [Hno | Hno]; discriminate Hno);
    (split;
     [ intros env answer Hinv H; cbn in H |- *; injection H as <-;
       split; [ reflexivity | ];
       intros r env' Hr;
       first [ discriminate Hr
             | injection Hr as <- <-; split; [ exact Hinv | assumption ] ]
     | intros env env' r H; cbn in H;
       first [ discriminate H
             | injection H as <- <-; split; [ reflexivity | ];
               eexists; eexists; split; reflexivity ] ]).
Qed.

Lemma value_simulated (strict : Prop) (h1 h2 : head_of_kind_value) :
  (flat_head_of_kind_value h1 = true /\ value_fine strict h2)
  \/ (value_fine strict h1 /\ flat_head_of_kind_value h2 = true) ->
  side_simulated (meet_head_of_kind_value join choices mh1)
    (meet_head_of_kind_value forgetful_join choices mh2) (value_fine strict)
    h1 h2.
Proof.
  intros Hdom env answer Hinv H.
  assert (Hfine1 : value_fine strict h1)
    by (destruct Hdom as [[H1 _] | [H1 _]];
        [ exact (flat_value_fine _ _ H1) | exact H1 ]).
  assert (Hfine2 : value_fine strict h2)
    by (destruct Hdom as [[_ H2] | [_ H2]];
        [ exact H2 | exact (flat_value_fine _ _ H2) ]).
  destruct h1 as [nn1 in1], h2 as [nn2 in2].
  assert (Hdom_nn :
            match nn1, nn2 with
            | Ok hd1, Ok hd2 =>
              (flat_non_null hd1 = true /\ non_null_fine strict hd2)
              \/ (non_null_fine strict hd1 /\ flat_non_null hd2 = true)
            | _, _ => True
            end).
  { destruct nn1 as [ | hd1 | ], nn2 as [ | hd2 | ]; try exact I.
    destruct Hdom as [[Hflat _] | [_ Hflat]]; [ left | right ].
    - split; [ | exact (value_fine_non_null _ _ _ Hfine2) ].
      destruct in1; [ exact Hflat | discriminate Hflat ].
    - split; [ exact (value_fine_non_null _ _ _ Hfine1) | ].
      destruct in2; [ exact Hflat | discriminate Hflat ]. }
  pose proof (non_null_side_simulated strict nn1 nn2 Hdom_nn
                (value_fine_non_null _ _ _ Hfine1)
                (value_fine_non_null _ _ _ Hfine2)) as Ha.
  assert (Hno : no_null_variable in1 = true \/ no_null_variable in2 = true)
    by (destruct Hdom as [[Hflat _] | [_ Hflat]]; [ left | right ];
        exact (flat_no_null_variable _ _ Hflat)).
  destruct (is_null_side_simulated strict in1 in2 Hno
              (fun Hs => flat_no_null_variable _ _ (proj2 Hfine1 Hs))
              (fun Hs => flat_no_null_variable _ _ (proj2 Hfine2 Hs)))
    as [Hb Hbstill].
  cbn [meet_head_of_kind_value] in H |- *. cbv zeta in H |- *.
  unfold option_map in H |- *.
  destruct (meet_disjunction join choices mh1 _ _ _ _ env nn1 in1
              No_extensions nn2 in2 No_extensions) as [d | ] eqn:Hd in H;
    [ | discriminate H ].
  destruct (meet_disjunction_simulated join choices mh1 mh2
              (non_null_side join mh1) (non_null_side forgetful_join mh2)
              (is_null_side mh1) (is_null_side mh2) (fun _ => Bottom)
              (fun _ => Not_null) (non_null_part_fine strict)
              (is_null_fine strict)
              (fun non_null i =>
                 value_fine strict (Head_of_kind_value non_null i))
              env nn1 nn2 in1 in2 d Hjoin Hmh Hinv Ha Hb) as [Hd2 Hpost].
  - (* Only the value that is not null is left. *)
    intros env0 env_a ra Hinv0 Ha1.
    destruct (Ha env0 _ Hinv0 Ha1) as [_ Hposta].
    destruct (Hposta ra env_a eq_refl) as [_ Hnn].
    destruct (extract_value ra nn1 nn2) as [ | hd | ].
    + split; [ reflexivity | intros _; reflexivity ].
    + exact Hnn.
    + split; [ reflexivity | intros _; reflexivity ].
  - (* Only null is left. *)
    intros env0 env_b rb Hinv0 Hb1.
    destruct (Hb env0 _ Hinv0 Hb1) as [_ Hpostb].
    destruct (Hpostb rb env_b eq_refl) as [_ Hin].
    split; [ reflexivity | ]. intros Hs. pose proof (Hin Hs) as Hno'.
    destruct (extract_value rb in1 in2) as [ | [x | ]];
      [ reflexivity | discriminate Hno' | reflexivity ].
  - (* Both are left: the flat head has, for the value that is not
       null, unknown or bottom. *)
    intros env0 env_a env_b ra rb Hinv0 Ha1 Hb1.
    destruct (Hbstill _ _ _ Hb1) as [-> [x1 [x2 [-> ->]]]].
    unfold non_null_side, meet_or_unknown_or_bottom in Ha1.
    destruct nn1 as [ | hd1 | ], nn2 as [ | hd2 | ]; try discriminate Ha1;
      try (exfalso; destruct Hdom as [[Hf _] | [_ Hf]]; discriminate Hf);
      injection Ha1 as <- <-;
      (split; [ reflexivity | ]); (split; [ reflexivity | ]);
      unfold is_null_side, meet_relation in Hb1;
      destruct x1 as [v1 | ], x2 as [v2 | ];
      try (exfalso; destruct Hdom as [[Hf _] | [_ Hf]]; discriminate Hf);
      cbn in Hb1; injection Hb1 as <-; cbn [extract_value];
      (split;
       [ first [ reflexivity | exact (proj1 Hfine1) | exact (proj1 Hfine2) ]
       | intros Hs;
         first [ reflexivity | exact (proj2 Hfine1 Hs)
               | exact (proj2 Hfine2 Hs) ] ]).
  - exact Hd.
  - run2 Hd2.
    destruct d as [rd | rd envd]; cbn [erase_result map_result];
      cbv beta iota in H |- *.
    + injection H as <-. split; [ reflexivity | ].
      intros r env' Hr. discriminate Hr.
    + destruct (Hpost rd envd eq_refl) as [Hinvd Hnewd].
      destruct rd as [ | | | [[nn i] extensions]]; cbn [map_result] in H |- *;
        injection H as <-; (split; [ reflexivity | ]);
        intros r env' Hr; injection Hr as <- <-;
        (split; [ exact Hinvd | ]); cbn [extract_value]; try assumption.
      exact (proj1 (Hnewd nn i extensions eq_refl)).
Qed.

End Heads.

(* ---- From DomainTheorem.v ---- *)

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

Theorem model_join_keeps_two_scoped (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) :
  join_keeps_two_scoped (model_join_scoped_envs join_choices join_depth fuel).
Proof.
  intros mh menv result H. unfold model_join_scoped_envs in H.
  destruct (nway_join_of_two_scoped _ _ _ _ _ _ _ H) as [Htenv Hadding].
  unfold erase, Meet_env.with_names_to_avoid.
  rewrite Htenv, Hadding. reflexivity.
Qed.

End Names.
