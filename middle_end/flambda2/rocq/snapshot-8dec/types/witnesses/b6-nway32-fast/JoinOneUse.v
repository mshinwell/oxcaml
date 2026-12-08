(* THE JOIN OF ONE PLAIN USE ANSWERS THE SAME FOR TWO MEETS, AND A
   PLAIN ENVIRONMENT.

   This file is in scratch, beside the files of the domain of the
   meet (Domain.v, DomainNames.v). It is not in the tree. It follows
   no file of the compiler.

   WHAT IS PROVED ([join_of_one_plain_use]). The model's join at a
   join point ([cut_and_n_way_join_with_analysis], FlambdaJoinEnv.v,
   with the functions of the environment of the meet) is given a plain
   fork and ONE plain use, and a meet of expanded types [mh1]. A
   second meet [mh2] answers as [mh1] does in the domain of the meet,
   for every list of names to avoid ([simulated], DomainNames.v).
   Where the join with [mh1] answers, its answer is plain, and the
   join with [mh2] answers the same environment and the same
   analysis.

   WHY IT HOLDS. With one use the join of types is never called:
   - a name that the level of the use has an alias type for gets, in
     the target, the alias type of the canonical element that the use
     has for it; a name that the level has another type for gets that
     type as it is; so every equation made for the target has a flat
     type, no type is kept to be joined, and no variable is made;
   - the rounds and the loop do nothing, and there is no relation;
   - no variable is removed, so each equation is added as it was made
     ([project_nothing_flat]);
   - the last phase defines the variables brought in from the use and
     adds the equations through the meet. This is the one place where
     the meet is called. The environment and the equations are in the
     domain of the meet, so [mh2] gives the same typing environment,
     and a plain one.

   Nothing is asked of the scope to cut after, of the names to avoid,
   of the test for recovering relations, of the join of types, of the
   depth or of the fuels. The invariant of the environments is not
   asked. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaTypeProject
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinMeet
  FlambdaJoinMeetSpec Domain.
From OxCamlFlambda2Types Require RangeJoinOneUse DomainNames.
Import ListNotations.

(* ======================================================================== *)
(* Lists                                                                    *)
(* ======================================================================== *)

(* [traverse] of a function that answers at every element of the
   list. *)
Lemma traverse_map {X Y : Type} (f : X -> option Y) (g : X -> Y)
    (xs : list X) :
  (forall x : X, In x xs -> f x = Some (g x)) ->
  traverse f xs = Some (map g xs).
Proof.
  induction xs as [ | x xs IH]; intros Hall; cbn [traverse map].
  - reflexivity.
  - rewrite (Hall x (or_introl eq_refl)).
    rewrite (IH (fun x' Hin => Hall x' (or_intror Hin))). reflexivity.
Qed.

(* ======================================================================== *)
(* A flat type has nothing to project                                       *)
(* ======================================================================== *)

Section Projection.

Variable expand : variable -> option flambda_type.

(* With no variable to remove, the projection answers the flat type
   that it is given. A flat type has at most one type inside it, the
   immediates of a variant or the contents of a boxed number, and that
   type has no type inside it: each form is computed. *)
Lemma project_nothing_flat (ty : flambda_type) :
  flat ty = true -> project_variables_out [] expand ty = Some ty.
Proof.
  destruct ty as [d | d | k d | d | d].
  - destruct d as [ | [head | [x | sym | c]] | ]; try reflexivity.
    destruct head as [non_null is_null]. cbn [flat flat_head_of_kind_value].
    destruct non_null as [ | non_null | ];
      destruct is_null as [ | [null_variable | ]];
      try discriminate; try reflexivity.
    destruct non_null
      as [is_int immediates get_tag blocks extensions is_unique | block
         | number_kind contents alloc_mode | closures alloc_mode | string];
      cbn [flat_non_null]; try discriminate.
    + destruct is_int as [is_int | ]; try discriminate.
      destruct get_tag as [get_tag | ]; try discriminate.
      destruct blocks as [blocks | ]; try discriminate.
      destruct extensions as [ | when_immediate when_block ];
        try discriminate.
      destruct blocks as [known_tags other_tags blocks_mode].
      destruct known_tags as [ | known_tag known_tags]; try discriminate.
      destruct other_tags as [other_tags | ]; try discriminate.
      cbn [row_like_for_blocks_is_bottom andb].
      destruct immediates as [immediates | ]; [ | reflexivity ].
      destruct immediates as [d | d | k d | d | d]; try discriminate.
      destruct d as [ | [[numbers relations] | [x | sym | c]] | ];
        cbn [bare_naked_immediate]; intros Hbare;
        try discriminate Hbare; try reflexivity.
      unfold no_relation in Hbare. cbn [inverse_relations] in Hbare.
      destruct relations; [ reflexivity | discriminate Hbare ].
    + destruct contents as [d | d | k d | d | d]; destruct d as [ | ok | ];
        try discriminate; reflexivity.
  - destruct d as [ | [[numbers relations] | [x | sym | c]] | ];
      try reflexivity.
    cbn [flat]. unfold no_relation. cbn [inverse_relations].
    destruct relations; [ reflexivity | discriminate ].
  - intros _. destruct d as [ | [head | [x | sym | c]] | ]; reflexivity.
  - intros _. destruct d as [ | [head | [x | sym | c]] | ]; reflexivity.
  - intros _. destruct d as [ | [head | [x | sym | c]] | ]; reflexivity.
Qed.

End Projection.

(* ======================================================================== *)
(* The first phase, with one plain use                                      *)
(* ======================================================================== *)

Section One_use.

(* The use, and the equations of the level cut from it. *)
Variable use : Typing_env.t.
Variable level : Keyed.finite_map name flambda_type.

(* The environments joined: the one use, with the index 0. *)
Local Abbreviation one_env := (RangeJoinOneUse.one_env use level).

Hypothesis Huse_found :
  forall (n : name) (k : option flambda_kind) (ty : flambda_type),
    Typing_env.find use n k = Some ty -> flat ty = true.
Hypothesis Hlevel :
  forall (n : name) (ty : flambda_type),
    Keyed.lookup name_eqb n level = Some ty -> flat ty = true.

(* The state of the join while the one use is read: no type is kept to
   be joined, no variable is made, and every equation made for the
   target has a flat type. *)
Record steady (env : Join_env.t) : Prop := {
  steady_envs : Join_env.joined_envs env = one_env;
  steady_kept : Join_env.types_in_joined_envs env = [];
  steady_aliases :
    Join_env.aliases_of_existentials env = Aliases_of_existentials.empty;
  steady_definitions : Join_env.definitions_of_existentials env = [];
  steady_existentials :
    Bindings_in_target_env.existential_variables (Join_env.bindings env)
    = [];
  steady_types :
    forall (x : variable) (ty : flambda_type),
      In (x, ty) (Join_env.types_in_target_env env) -> flat ty = true
}.

(* An equation of the target whose type is flat. *)
Lemma add_equation_in_target_env_steady (env env' : Join_env.t)
    (x : variable) (ty : flambda_type) :
  steady env ->
  flat ty = true ->
  Join_env.add_equation_in_target_env env x ty = Some env' ->
  steady env'.
Proof.
  intros [Henvs Hkept Haliases Hdefinitions Hexistentials Htypes] Hty.
  unfold Join_env.add_equation_in_target_env.
  destruct (is_bound x (Join_env.types_in_target_env env));
    [ discriminate | ].
  intros [= <-]. split; try assumption.
  cbn [Join_env.types_in_target_env In].
  intros y ty' [[= <- <-] | Hin]; [ exact Hty | exact (Htypes y ty' Hin) ].
Qed.

(* The function that brings a variable in keeps the state steady. *)
Definition import_keeps
    (import_var : Join_env.t -> variable -> option Join_env.t) : Prop :=
  forall (env env' : Join_env.t) (x : variable),
    steady env -> import_var env x = Some env' -> steady env'.

(* A variable is made equal to the one simple of a vector: the
   equation is an alias type, which is flat. *)
Lemma add_equals_steady (p : Join_env.parameters)
    (import_var : Join_env.t -> variable -> option Join_env.t)
    (env env' : Join_env.t) (kind : flambda_kind) (x : variable)
    (c : simple) :
  import_keeps import_var ->
  steady env ->
  Join_env.add_equals_in_joined_envs_with p import_var env kind x
    [(0%nat, c)]
  = Some env' ->
  steady env'.
Proof.
  intros Himport Hsteady.
  unfold Join_env.add_equals_in_joined_envs_with.
  destruct (Join_env.n_way_join_canonical_simples env [(0%nat, c)])
    as [r | ] eqn:Hr; [ | discriminate ].
  destruct (RangeJoinOneUse.canonical_of_one env c r Hr)
    as [-> | (y & -> & ->)]; cbv beta iota.
  - exact (add_equation_in_target_env_steady env env' x _ Hsteady
             (DomainNames.alias_is_flat kind c)).
  - destruct (import_var env y) as [env1 | ] eqn:Hone; [ | discriminate ].
    exact (add_equation_in_target_env_steady env1 env' x _
             (Himport env env1 y Hsteady Hone)
             (DomainNames.alias_is_flat kind (Var y))).
Qed.

(* The type of the one use that is not an alias: it is the equation of
   the target. *)
Lemma concrete_steady (p : Join_env.parameters)
    (import_var : Join_env.t -> variable -> option Join_env.t)
    (env env' : Join_env.t) (x : variable) (ty : flambda_type) :
  import_keeps import_var ->
  steady env ->
  flat ty = true ->
  Join_env.import_or_delay_n_way_join_of_concrete_type_with p import_var env
    x [(0%nat, ty)]
  = Some env' ->
  steady env'.
Proof.
  intros Himport Hsteady Hty.
  unfold Join_env.import_or_delay_n_way_join_of_concrete_type_with.
  change (Index.choose [(0%nat, ty)]) with (Some (0%nat, ty)).
  cbv beta iota.
  change (Keyed.compact Index.equal [(0%nat, ty)]) with [(0%nat, ty)].
  cbn [forallb fst snd]. change (Index.equal 0 0) with true.
  cbn [orb andb].
  destruct (Join_env.add_equation_in_target_env env x ty) as [env1 | ] eqn:Hone;
    [ | discriminate ].
  unfold Join_env.import_type_transitive_with.
  exact (RangeJoinOneUse.fold_keeps steady import_var (free_variables ty)
           (fun s s' y Hs Hy => Himport s s' y Hs Hy) env1 env'
           (add_equation_in_target_env_steady env env1 x ty Hsteady Hty Hone)).
Qed.

(* The canonical simples of the one type, in the one use. *)
Lemma canonicals_of_one (env : Join_env.t) (ty : flambda_type) :
  steady env ->
  Joined_envs.get_alias_then_canonical_simple_ignoring_name_mode_exn
    (Join_env.joined_envs env) [(0%nat, ty)]
  = Some
      match get_alias_opt ty with
      | Some alias =>
        Some
          [(0%nat,
            Typing_env.get_canonical_simple_ignoring_name_mode use alias)]
      | None => None
      end.
Proof.
  intros Hsteady. rewrite (steady_envs env Hsteady). reflexivity.
Qed.

(* The one type of a variable of the target: an alias goes to its
   canonical element, another type is the equation. *)
Lemma import_or_delay_steady (p : Join_env.parameters)
    (import_var : Join_env.t -> variable -> option Join_env.t)
    (env env' : Join_env.t) (x : variable) (ty : flambda_type) :
  import_keeps import_var ->
  steady env ->
  flat ty = true ->
  Join_env.import_or_delay_n_way_join_type_with p import_var env x
    [(0%nat, ty)]
  = Some env' ->
  steady env'.
Proof.
  intros Himport Hsteady Hty.
  unfold Join_env.import_or_delay_n_way_join_type_with.
  change (Index.choose [(0%nat, ty)]) with (Some (0%nat, ty)).
  cbv beta iota. rewrite (canonicals_of_one env ty Hsteady).
  destruct (get_alias_opt ty) as [alias | ] eqn:Halias.
  - exact (add_equals_steady p import_var env env' (kind ty) x _ Himport
             Hsteady).
  - exact (concrete_steady p import_var env env' x ty Himport Hsteady Hty).
Qed.

(* The types that the one use has for a variable that is brought
   in. *)
Lemma find_imported_var_of_one (env : Join_env.t) (x : variable)
    (kind : flambda_kind) :
  steady env ->
  Joined_envs.find_imported_var (Join_env.joined_envs env) x kind
  = if Typing_env.mem None use (Name_var x)
    then
      match Typing_env.find use (Name_var x) (Some kind) with
      | Some ty => Some [(0%nat, ty)]
      | None => None
      end
    else Some [].
Proof.
  intros Hsteady. rewrite (steady_envs env Hsteady). reflexivity.
Qed.

(* A variable is brought in from the use. *)
Lemma import_var_body_steady (p : Join_env.parameters)
    (import_var : Join_env.t -> variable -> option Join_env.t) :
  import_keeps import_var ->
  import_keeps (Join_env.import_var_transitive_body p import_var).
Proof.
  intros Himport env env' x Hsteady.
  unfold Join_env.import_var_transitive_body.
  destruct (Source_env.exists_in_source_env (Join_env.source_env env) x);
    [ intros [= <-]; exact Hsteady | ].
  destruct (among x (Join_env.imported_vars env));
    [ intros [= <-]; exact Hsteady | ].
  destruct (Joined_envs.kind_of_imported_var (Join_env.joined_envs env) x)
    as [kind | ]; [ | discriminate ].
  cbv zeta.
  set (env1 :=
         {| Join_env.joined_envs := Join_env.joined_envs env;
            Join_env.types_in_target_env := Join_env.types_in_target_env env;
            Join_env.types_in_joined_envs := Join_env.types_in_joined_envs env;
            Join_env.aliases_of_existentials :=
              Join_env.aliases_of_existentials env;
            Join_env.imported_vars := x :: Join_env.imported_vars env;
            Join_env.definitions_of_existentials :=
              Join_env.definitions_of_existentials env;
            Join_env.bindings :=
              Bindings_in_target_env.import_from_all_envs
                (Join_env.bindings env) x kind |}).
  assert (Hsteady1 : steady env1).
  { destruct Hsteady
      as [Henvs Hkept Haliases Hdefinitions Hexistentials Htypes].
    split; try assumption.
    unfold env1. cbn [Join_env.bindings].
    unfold Bindings_in_target_env.import_from_all_envs.
    destruct (is_bound x _); exact Hexistentials. }
  rewrite (find_imported_var_of_one env1 x kind Hsteady1).
  destruct (Typing_env.mem None use (Name_var x)).
  - destruct (Typing_env.find use (Name_var x) (Some kind)) as [ty | ]
      eqn:Hfind; [ | discriminate ].
    pose proof (Huse_found (Name_var x) (Some kind) ty Hfind) as Hty.
    cbv beta iota.
    change (Keyed.compact Index.equal [(0%nat, ty)]) with [(0%nat, ty)].
    cbn [existsb snd fst Keyed.map_values map].
    destruct (get_alias_opt ty) as [alias | ] eqn:Halias; cbn [is_some orb].
    + destruct
        (Joined_envs.get_alias_then_canonical_simple_ignoring_name_mode_exn
           _ _)
        as [[canonicals | ] | ] eqn:Hcanonicals;
        [ | discriminate | discriminate ].
      pose proof (canonicals_of_one env1 ty Hsteady1) as Hone.
      rewrite Halias in Hone.
      assert (Hsame :
                Some (Some canonicals)
                = Some
                    (Some
                       [(0%nat,
                         Typing_env.get_canonical_simple_ignoring_name_mode
                           use alias)]))
        by exact (eq_trans (eq_sym Hcanonicals) Hone).
      injection Hsame as ->.
      exact (add_equals_steady p import_var env1 env' kind x _ Himport
               Hsteady1).
    + exact (concrete_steady p import_var env1 env' x ty Himport Hsteady1
               Hty).
  - intros Hnone. discriminate Hnone.
Qed.

Lemma import_var_steady (p : Join_env.parameters) (fuel : nat) :
  import_keeps (Join_env.import_var_transitive p fuel).
Proof.
  induction fuel as [ | fuel IH].
  - intros env env' x _ Hnone. discriminate Hnone.
  - exact (import_var_body_steady p (Join_env.import_var_transitive p fuel)
             IH).
Qed.

(* The first phase leaves the state steady. *)
Lemma join_aliases_into_bindings_steady (p : Join_env.parameters)
    (fuel : nat) (env env' : Join_env.t) :
  steady env ->
  Join_env.join_aliases_into_bindings p fuel env one_env = Some env' ->
  steady env'.
Proof.
  intros Hsteady. unfold Join_env.join_aliases_into_bindings. cbv zeta.
  intros Hfold.
  refine (RangeJoinOneUse.fold_keeps steady
            (fun (s : Join_env.t) (n : name) =>
               match n with
               | Name_symbol _ => Some s
               | Name_var var =>
                 if Bindings_in_target_env.exists_in_target_env
                      (Join_env.bindings env) var
                 then
                   Join_env.import_or_delay_n_way_join_type p fuel s var
                     (Join_env.types_of_name_in_levels one_env n)
                 else Some s
               end) _ _ env env' Hsteady Hfold).
  intros s s' n Hs. destruct n as [x | sym]; cbv beta iota;
    [ | intros [= <-]; exact Hs ].
  destruct (Bindings_in_target_env.exists_in_target_env _ x);
    [ | intros [= <-]; exact Hs ].
  rewrite RangeJoinOneUse.types_of_name_of_one.
  destruct (Keyed.lookup name_eqb (Name_var x) level) as [ty | ] eqn:Hfound.
  - exact (import_or_delay_steady p (Join_env.import_var_transitive p fuel)
             s s' x ty (import_var_steady p fuel) Hs
             (Hlevel (Name_var x) ty Hfound)).
  - intros Hnone. discriminate Hnone.
Qed.

Lemma existentials_in_order_nil (env : Join_env.t) :
  steady env ->
  Bindings_in_target_env.existential_variables_in_order
    (Join_env.bindings env)
  = [].
Proof.
  intros Hsteady.
  unfold Bindings_in_target_env.existential_variables_in_order.
  rewrite (steady_existentials env Hsteady). reflexivity.
Qed.

End One_use.

(* ======================================================================== *)
(* The last phase, for two meets                                            *)
(* ======================================================================== *)

Section Two_meets.

(* The two meets of expanded types: the second answers as the first
   does in the domain of the meet, whatever names to avoid it is
   given. *)
Variables mh1 mh2 : meet_expanded_head.
Hypothesis Hsimulated :
  forall names : list variable, DomainNames.simulated names mh1 mh2.

(* An environment of the meet, with its own names to avoid. *)
Lemma erase_own (env : Meet_env.t) :
  DomainNames.erase (Meet_env.names_to_avoid env) env = env.
Proof. destruct env. reflexivity. Qed.

(* Flat equations are added to a plain environment: the two meets
   answer one typing environment, and it is plain. *)
Lemma add_env_extension_agrees (env env1 : Meet_env.t)
    (equations : list (name * flambda_type)) :
  plain_env (Meet_env.typing_env env) = true ->
  DomainNames.flat_equations equations = true ->
  Meet_env.add_env_extension env (Env_extension equations) mh1 = Some env1 ->
  plain_env (Meet_env.typing_env env1) = true
  /\ exists env2 : Meet_env.t,
       Meet_env.add_env_extension env (Env_extension equations) mh2
       = Some env2
       /\ Meet_env.typing_env env2 = Meet_env.typing_env env1.
Proof.
  intros Hplain Hflat.
  unfold Meet_env.add_env_extension, Meet_env.bottom_on_exception,
    Meet_env.add_env_extension0.
  destruct (Meet_env.add_equations0 true env _ mh1) as [result | ] eqn:Hfirst;
    [ | discriminate ].
  destruct (DomainNames.add_equations0_simulated
              (Meet_env.names_to_avoid env) mh1 mh2 (Hsimulated _) true _ env
              result Hplain (DomainNames.flat_equations_compact _ Hflat)
              Hfirst)
    as [Hsecond Hafter].
  rewrite erase_own in Hsecond. rewrite Hsecond.
  destruct result as [added | ]; cbn [DomainNames.erase_or_bottom];
    intros [= <-].
  - split; [ exact (Hafter I added eq_refl) | ].
    exists (DomainNames.erase (Meet_env.names_to_avoid env) added).
    split; reflexivity.
  - split; [ exact Hplain | ].
    exists (Meet_env.make_bottom env). split; reflexivity.
Qed.

(* The variables of a list are defined in a plain environment. *)
Lemma add_variable_definitions_plain
    (vars : list (variable * flambda_kind)) :
  forall env : Meet_env.t,
    plain_env (Meet_env.typing_env env) = true ->
    plain_env
      (Meet_env.typing_env
         (List.fold_left
            (fun target binding =>
               Meet_env.add_variable_definition target (fst binding)
                 (snd binding) Name_mode.in_types)
            vars env))
    = true.
Proof.
  induction vars as [ | [x kind] vars IH]; intros env Hplain;
    cbn [List.fold_left].
  - exact Hplain.
  - exact (IH (Meet_env.add_variable_definition env x kind Name_mode.in_types)
             (DomainNames.plain_add_variable_definition _ x kind
                Name_mode.in_types Hplain)).
Qed.

(* The use, and the equations of the level cut from it. *)
Variable use : Typing_env.t.
Variable level : Keyed.finite_map name flambda_type.

Local Abbreviation one_env := (RangeJoinOneUse.one_env use level).
Local Abbreviation steady := (steady use level).

(* The environment in which the last phase adds the equations: the
   source, with the variables brought in from the use. *)
Definition defined (env : Join_env.t) (source : Meet_env.t) : Meet_env.t :=
  List.fold_left
    (fun target binding =>
       Meet_env.add_variable_definition target (fst binding) (snd binding)
         Name_mode.in_types)
    (Bindings_in_target_env.imported_variables_in_order
       (Join_env.bindings env))
    source.

(* The equations that the last phase adds: those made for the target,
   one for each variable. *)
Definition equations_added (env : Join_env.t) : list (name * flambda_type) :=
  map (fun binding : variable * flambda_type =>
         (Name_var (fst binding), snd binding))
    (compact (Join_env.types_in_target_env env)).

Lemma equations_added_flat (env : Join_env.t) :
  steady env -> DomainNames.flat_equations (equations_added env) = true.
Proof.
  intros Hsteady. apply forallb_forall. intros [n ty] Hin.
  apply in_map_iff in Hin. destruct Hin as ([x ty0] & [= <- <-] & Hin).
  exact (RangeJoinOneUse.compact_values (fun ty => flat ty = true) _
           (steady_types use level env Hsteady) x ty0 Hin).
Qed.

(* The last phase, in a steady state and with no relation: the
   variables brought in are defined, and the equations are added as
   the first phase made them. *)
Lemma last_phase_of_one (mh : meet_expanded_head) (fuel : nat)
    (env : Join_env.t) (source : Meet_env.t) :
  steady env ->
  Join_env.define_or_eliminate_variables_and_add_equations
    meet_env_functions fuel mh env source []
  = let* target :=
      Meet_env.add_env_extension (defined env source)
        (Env_extension (equations_added env)) mh
    in
    Some (target, []).
Proof.
  intros Hsteady.
  unfold Join_env.define_or_eliminate_variables_and_add_equations.
  rewrite (existentials_in_order_nil use level env Hsteady).
  cbv zeta. cbn [List.fold_left domain map dedup].
  match goal with
  | |- context [traverse ?f (compact (Join_env.types_in_target_env env))] =>
    rewrite (traverse_map f
               (fun binding : variable * flambda_type =>
                  (Name_var (fst binding), snd binding))
               (compact (Join_env.types_in_target_env env)))
  end.
  - rewrite (steady_definitions use level env Hsteady).
    match goal with
    | |- context [traverse ?f (compact [])] =>
      change (traverse f (compact []))
        with (@Some (list (name * flambda_type)) [])
    end.
    cbv beta iota.
    change (Join_env.add_env_extension meet_env_functions)
      with Meet_env.add_env_extension.
    change (Join_env.add_variable_definition meet_env_functions)
      with Meet_env.add_variable_definition.
    fold (defined env source). fold (equations_added env).
    destruct (Meet_env.add_env_extension (defined env source)
                (Env_extension (equations_added env)) mh)
      as [target | ]; reflexivity.
  - intros [x ty] Hin. cbn [fst snd].
    rewrite (project_nothing_flat _ ty
               (RangeJoinOneUse.compact_values (fun ty => flat ty = true) _
                  (steady_types use level env Hsteady) x ty Hin)).
    reflexivity.
Qed.

(* So the two meets give the last phase one typing environment, which
   is plain, and the same definitions. *)
Lemma last_phase_agrees (fuel : nat) (env : Join_env.t)
    (source target : Meet_env.t)
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)) :
  steady env ->
  plain_env (Meet_env.typing_env source) = true ->
  Join_env.define_or_eliminate_variables_and_add_equations
    meet_env_functions fuel mh1 env source []
  = Some (target, definitions) ->
  plain_env (Meet_env.typing_env target) = true
  /\ exists target2 : Meet_env.t,
       Join_env.define_or_eliminate_variables_and_add_equations
         meet_env_functions fuel mh2 env source []
       = Some (target2, definitions)
       /\ Meet_env.typing_env target2 = Meet_env.typing_env target.
Proof.
  intros Hsteady Hsource.
  rewrite !(last_phase_of_one _ fuel env source Hsteady).
  destruct (Meet_env.add_env_extension (defined env source)
              (Env_extension (equations_added env)) mh1)
    as [target1 | ] eqn:Hfirst; [ | discriminate ].
  intros [= <- <-].
  destruct (add_env_extension_agrees (defined env source) target1
              (equations_added env)
              (add_variable_definitions_plain _ source Hsource)
              (equations_added_flat env Hsteady) Hfirst)
    as (Hplain & target2 & Hsecond & Htenv).
  split; [ exact Hplain | ].
  exists target2. rewrite Hsecond. split; [ reflexivity | exact Htenv ].
Qed.

Hypothesis Huse_found :
  forall (n : name) (k : option flambda_kind) (ty : flambda_type),
    Typing_env.find use n k = Some ty -> flat ty = true.
Hypothesis Hlevel :
  forall (n : name) (ty : flambda_type),
    Keyed.lookup name_eqb n level = Some ty -> flat ty = true.

(* The join of the one use, given the environment of the meet at the
   fork. *)
Lemma join0_agrees (p : Join_env.parameters) (fuel : nat)
    (choices : Join_env.choices) (jt : Join_env.n_way_join_type)
    (avoid : list variable) (source : Meet_env.t)
    (source_tenv : Typing_env.t) (target : Meet_env.t)
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (names : list variable) :
  plain_env (Meet_env.typing_env source) = true ->
  Join_env.cut_and_n_way_join0 meet_env_functions p fuel choices jt mh1 avoid
    source source_tenv one_env
  = Some (target, definitions, names) ->
  plain_env (Meet_env.typing_env target) = true
  /\ exists target2 : Meet_env.t,
       Join_env.cut_and_n_way_join0 meet_env_functions p fuel choices jt mh2
         avoid source source_tenv one_env
       = Some (target2, definitions, names)
       /\ Meet_env.typing_env target2 = Meet_env.typing_env target.
Proof.
  intros Hsource. unfold Join_env.cut_and_n_way_join0.
  change (Keyed.is_empty one_env) with false. cbv beta iota zeta.
  destruct (Join_env.join_aliases_into_bindings p fuel _ one_env)
    as [env1 | ] eqn:Hfirst; [ | discriminate ].
  assert (Hsteady : steady env1).
  { refine (join_aliases_into_bindings_steady use level Huse_found Hlevel p
              fuel _ env1 _ Hfirst).
    split; try reflexivity. intros x ty []. }
  rewrite (RangeJoinOneUse.new_equations_nil env1 _
             (steady_kept use level env1 Hsteady)).
  destruct (Join_env.n_way_join_delayed_equations fuel choices jt env1 _ _)
    as [[relations2 env2] | ] eqn:Hrounds; [ | discriminate ].
  destruct (RangeJoinOneUse.delayed_nothing fuel choices jt env1 env2
              relations2 Hrounds)
    as [-> ->].
  rewrite (RangeJoinOneUse.new_definitions_nil env1 _
             (steady_definitions use level env1 Hsteady)).
  destruct (Join_env.n_way_join_loop _ p fuel choices jt env1 _ _)
    as [[relations3 env3] | ] eqn:Hloop; [ | discriminate ].
  destruct (RangeJoinOneUse.loop_nothing (Join_env.join_depth p) p fuel
              choices jt env1 env3 relations3 Hloop)
    as [-> ->].
  destruct (Join_env.define_or_eliminate_variables_and_add_equations
              meet_env_functions fuel mh1 env1 _ _)
    as [[target0 definitions0] | ] eqn:Hlast; [ | discriminate ].
  intros [= <- <- <-].
  destruct (last_phase_agrees fuel env1
              (Join_env.with_names_to_avoid meet_env_functions source
                 (Bindings_in_target_env.names_to_avoid
                    (Join_env.bindings env1)))
              target0 definitions0 Hsteady Hsource Hlast)
    as (Hplain & target2 & Hsecond & Htenv).
  split; [ exact Hplain | ].
  exists target2. rewrite Hsecond. split; [ reflexivity | exact Htenv ].
Qed.

End Two_meets.

(* ======================================================================== *)
(* The join at a join point, of one plain use                               *)
(* ======================================================================== *)

(* An equation of the level cut from a plain environment has a flat
   type. *)
Lemma cut_equation_flat (use : Typing_env.t) (cut_after : Scope.t)
    (level : Typing_env_level.t) (n : name) (ty : flambda_type) :
  plain_env use = true ->
  Typing_env.cut use cut_after = Some level ->
  Keyed.lookup name_eqb n (Typing_env_level.equations level) = Some ty ->
  flat ty = true.
Proof.
  intros Hplain Hcut Hfound.
  destruct (DomainNames.lookup_in name_eqb n _ ty Hfound) as (n' & Hin).
  exact (proj1 (forallb_forall _ _)
           (DomainNames.cut_flat use cut_after level Hplain Hcut) (n', ty)
           Hin).
Qed.

(* [cut_and_n_way_join_with_analysis] with the functions of the
   environment of the meet, for any parameters, fuel, test for
   recovering relations and join of types, any names to avoid and any
   scope to cut after: given a plain fork and one plain use, the
   answer with the first meet is plain, and the second meet gives the
   same answer. *)
Theorem join_of_one_plain_use {A : Type} (mh1 mh2 : meet_expanded_head)
    (p : Join_env.parameters) (fuel : nat) (choices : Join_env.choices)
    (jt : Join_env.n_way_join_type) (avoid : list variable)
    (cut_after : Scope.t) (fork use te' : Typing_env.t) (id : A)
    (a : Analysis.t A) :
  (forall names : list variable, DomainNames.simulated names mh1 mh2) ->
  plain_env fork = true ->
  plain_env use = true ->
  cut_and_n_way_join_with_analysis meet_env_functions p fuel choices jt mh1
    avoid cut_after fork [(id, use)]
  = Some (te', a) ->
  plain_env te' = true
  /\ cut_and_n_way_join_with_analysis meet_env_functions p fuel choices jt
       mh2 avoid cut_after fork [(id, use)]
     = Some (te', a).
Proof.
  intros Hsimulated Hfork Huse.
  unfold cut_and_n_way_join_with_analysis.
  change (Index.number [(id, use)]) with [(0%nat, (id, use))].
  cbv zeta. cbn [map fst snd Join_env.cut_for_joins].
  destruct (Typing_env.is_bottom use) eqn:Hbottom; cbv beta iota.
  - (* The use is bottom: the answer is the fork made bottom, and no
       meet is called. *)
    unfold Join_env.cut_and_n_way_join0. cbn [Keyed.is_empty].
    cbv beta iota.
    destruct (Analysis.create _ _ _) as [analysis | ]; [ | discriminate ].
    intros [= <- <-]. split; [ exact Hfork | reflexivity ].
  - destruct (Typing_env.cut use cut_after) as [level | ] eqn:Hcut;
      [ | discriminate ].
    cbv beta iota.
    destruct (Join_env.cut_and_n_way_join0 meet_env_functions p fuel choices
                jt mh1 avoid _ fork _)
      as [[[target definitions] names] | ] eqn:Hjoin; [ | discriminate ].
    destruct (join0_agrees mh1 mh2 Hsimulated use
                (Typing_env_level.equations level)
                (fun n k ty => DomainNames.find_flat use n k ty Huse)
                (fun n ty => cut_equation_flat use cut_after level n ty Huse
                               Hcut)
                p fuel choices jt avoid
                (Join_env.create_meet_env meet_env_functions fork) fork
                target definitions names Hfork Hjoin)
      as (Hplain & target2 & Hsecond & Htenv).
    match goal with
    | |- context [Join_env.cut_and_n_way_join0 ?ops ?p' ?f ?c ?t mh2 ?av ?src
                    ?st ?envs] =>
      rewrite (Hsecond
               : Join_env.cut_and_n_way_join0 ops p' f c t mh2 av src st envs
                 = Some (target2, definitions, names))
    end.
    cbv beta iota.
    destruct (Analysis.create _ _ definitions) as [analysis | ];
      [ | discriminate ].
    intros [= <- <-]. split; [ exact Hplain | ].
    change (Some (Meet_env.typing_env target2, analysis)
            = Some (Meet_env.typing_env target, analysis)).
    rewrite Htenv. reflexivity.
Qed.
