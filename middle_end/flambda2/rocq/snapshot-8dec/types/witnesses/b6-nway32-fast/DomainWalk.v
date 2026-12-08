(* The domain of the meet: the functions of the environment of the
   meet.

   Each function of [Meet_env] that takes the meet of expanded types
   is run with two such meets, of which the second answers as the first
   does in the domain ([simulated]): the function with the second, on
   the environment with no name to avoid, answers as the function with
   the first does, with no name to avoid. Where every type that the
   function is given is flat, the environment answered is plain. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetExamplesSpec.
From OxCamlFlambda2Types Require Import
  Domain DomainSim.
Import ListNotations.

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
