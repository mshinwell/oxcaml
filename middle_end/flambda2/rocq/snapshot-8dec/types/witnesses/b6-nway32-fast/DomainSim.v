(* The domain of the meet: what the proof compares, and the facts of
   flat types and plain environments that it uses.

   Two meets are compared: one with a join inside it that may be the
   n-way join, and one with the join that forgets. The n-way join
   answers an environment of the meet with more names to avoid, so the
   second meet is run on the environment of the first with no name to
   avoid ([erase]), and its answer is to be the answer of the first
   with no name to avoid ([erase_result]).

   [simulated] says this of two meets of expanded types, where the
   environment is plain and one type is flat and the other mild, in
   either order; and it says that the environment answered is plain,
   that the type answered is mild, and that it is flat if both types
   are. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetExamplesSpec.
From OxCamlFlambda2Types Require Import
  Domain.
Import ListNotations.

(* ======================================================================== *)
(* What is compared                                                         *)
(* ======================================================================== *)

(* The environment of a meet, with no name to avoid. *)
Definition erase (env : Meet_env.t) : Meet_env.t :=
  Meet_env.with_names_to_avoid env [].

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
