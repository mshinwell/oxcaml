(* The range through the model's join of ONE use.

   This file is in scratch, beside draft 21 of the contract of the
   types (NumbersInRange.v of that draft gives the two predicates). It
   is not in the tree. It follows no file of the compiler.

   WHAT IS PROVED. The model's join at a join point
   ([cut_and_n_way_join_with_analysis], FlambdaJoinEnv.v), given one
   use: if the numbers of the fork and of the use are in range, the
   numbers of the answer are in range
   ([join_one_use_numbers_in_range], and for the join that the witness
   of the contract calls, [model_join_one_use_numbers_in_range]).

   WHY IT HOLDS. With one use the join of types is never called:
   - a name that the level of the use has an alias type for gets, in
     the target, the alias type of the canonical element that the use
     has for it: a vector of one element is "canonical in all joined
     environments", so the join makes no variable;
   - a name that the level has another type for gets that type as it
     is: the type is "the same in every environment", there being one;
   - so no type is kept to be joined, the rounds and the loop do
     nothing, no variable is eliminated, and the last phase defines
     the variables imported from the use and adds the equations to the
     fork through the meet. Each equation is one whose type has its
     numbers in range, and the lemmas of NumbersInRange.v say that such
     an equation keeps the range, in any environment of the meet.

   What is asked of the inputs: the aliases of the fork are
   consistent; the levels of the use agree with its types
   ([levels_agree], which gives that an equation of the level cut from
   the use is the type that the use answers); the two ranges; and, with
   the flag of the binder's type, [joins_two_of_nothing] of the join
   that the meet calls. Nothing is asked of the scope to cut after, of
   the names to avoid, of the choices or of the fuels. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs
  FlambdaPrimitiveLawsSpec FlambdaWellFormedSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvOperationsSpec FlambdaTypingEnvOperationsProofs
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetDepthProofs FlambdaMeetEnvProofs
  FlambdaMeetDepthSpec FlambdaCodeAgeRelation FlambdaTypeProject
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinMeet
  FlambdaJoinMeetSpec NumbersInRange.
Import ListNotations.

(* ======================================================================== *)
(* Lists and maps                                                           *)
(* ======================================================================== *)

(* What a lookup finds is the second component of a binding. *)
Lemma keyed_lookup_value {K A : Type} (eqb : K -> K -> bool) (key : K)
    (bindings : list (K * A)) (a : A) :
  Keyed.lookup eqb key bindings = Some a ->
  exists key' : K, In (key', a) bindings.
Proof.
  induction bindings as [ | [bound a'] bindings IH]; cbn; [ discriminate | ].
  destruct (eqb key bound).
  - intros [= <-]. exists bound. left. reflexivity.
  - intros Hfound. destruct (IH Hfound) as (key' & Hin).
    exists key'. right. exact Hin.
Qed.

(* A property of every value of a map is one of every value of the
   map with one binding for each key. *)
Lemma keyed_compact_values {K A : Type} (eqb : K -> K -> bool)
    (P : A -> Prop) (bindings : Keyed.finite_map K A) :
  (forall (key : K) (a : A), In (key, a) bindings -> P a) ->
  forall (key : K) (a : A),
    In (key, a) (Keyed.compact eqb bindings) -> P a.
Proof.
  intros Hall key a Hin. unfold Keyed.compact, Keyed.tabulate in Hin.
  apply in_flat_map in Hin. destruct Hin as (key' & _ & Hin).
  destruct (Keyed.lookup eqb key' bindings) as [a' | ] eqn:Hfound;
    [ | contradiction Hin ].
  destruct Hin as [[= <- <-] | []].
  destruct (keyed_lookup_value eqb key' bindings a' Hfound) as (key'' & Hin).
  exact (Hall key'' a' Hin).
Qed.

(* The same for a map whose keys are variables. *)
Lemma compact_values {A : Type} (P : A -> Prop) (bindings : finite_map A) :
  (forall (x : positive) (a : A), In (x, a) bindings -> P a) ->
  forall (x : positive) (a : A), In (x, a) (compact bindings) -> P a.
Proof. exact (keyed_compact_values Pos.eqb P bindings). Qed.

(* A fold that stops at the first step with no answer, from no
   answer. *)
Lemma fold_from_none {S X : Type} (step : S -> X -> option S)
    (xs : list X) :
  List.fold_left
    (fun acc x => match acc with Some s => step s x | None => None end)
    xs None
  = None.
Proof. induction xs as [ | x xs IH]; [ reflexivity | exact IH ]. Qed.

(* A property that every step of such a fold keeps, the fold keeps. *)
Lemma fold_keeps {S X : Type} (P : S -> Prop) (step : S -> X -> option S)
    (xs : list X) :
  (forall (s s' : S) (x : X), P s -> step s x = Some s' -> P s') ->
  forall s s' : S,
    P s ->
    List.fold_left
      (fun acc x => match acc with Some s => step s x | None => None end)
      xs (Some s)
    = Some s' ->
    P s'.
Proof.
  intros Hstep. induction xs as [ | x xs IH]; intros s s' Hs; cbn.
  - intros [= <-]. exact Hs.
  - destruct (step s x) as [s1 | ] eqn:Hone.
    + exact (IH s1 s' (Hstep s s1 x Hs Hone)).
    + rewrite fold_from_none. discriminate.
Qed.

(* ======================================================================== *)
(* A type whose numbers are in range has nothing to project                 *)
(* ======================================================================== *)

Section Range.

(* The flag of NumbersInRange.v: whether the type that the model's
   binder gives for a value may be stored. *)
Variable with_binder : bool.

Notation in_range := (type_numbers_in_range with_binder).

(* With no variable to remove, the projection answers the type that it
   is given, for a type whose numbers are in range. *)
Lemma project_nothing (expand : variable -> option flambda_type)
    (ty : flambda_type) :
  in_range ty -> project_variables_out [] expand ty = Some ty.
Proof.
  intros [Hstorable | (s & Halias & _)].
  - destruct Hstorable
      as [Hnone | [-> | [(imms & -> & _) | [(imms & -> & _) | (_ & ->)]]]];
      [ | reflexivity | reflexivity | reflexivity | reflexivity ].
    destruct ty as [d | d | k d | d | d]; destruct d as [ | [h | s] | ];
      cbn in Hnone |- *; try reflexivity;
      destruct Hnone as [Hnone | Hnone]; discriminate Hnone.
  - destruct ty as [d | d | k d | d | d]; destruct d as [ | [h | s'] | ];
      cbn in Halias; try discriminate Halias;
      injection Halias as ->; destruct s as [x | sym | c]; reflexivity.
Qed.


(* ======================================================================== *)
(* An equation of the meet, in any environment of the meet                  *)
(* ======================================================================== *)

Section Meet_steps.

(* The meet of expanded types, which keeps the shapes
   (NumbersInRange.v). *)
Variable mh : meet_expanded_head.
Hypothesis Hmh : keeps_shapes with_binder mh.

(* [add_equation_answer] of NumbersInRange.v, for an environment of the
   meet that is not a new one: the same proof. *)
Lemma add_equation0_ranged (env : Meet_env.t) (n : name) (t : flambda_type)
    (r : Or_bottom.t Meet_env.t) :
  ranged with_binder (Meet_env.typing_env env) ->
  in_range t ->
  Meet_env.add_equation0 true env n t mh = Some r ->
  ranged_or_bottom with_binder r.
Proof.
  intros Hranged Htype.
  pose proof Hranged as (Hconsistent & Hconstants & Hfound).
  unfold Meet_env.add_equation0, Meet_env.add_equation_on_simple0.
  destruct (get_alias_opt t) as [s | ] eqn:Halias.
  - assert (Hs : simple_in_range s = true).
    { destruct Htype as [Hstorable | (s' & Hs' & Hrange)].
      - rewrite (storable_no_alias with_binder t Hstorable) in Halias.
        discriminate Halias.
      - congruence. }
    rewrite !canonical_simple_eq. intros Hstep.
    exact (alias_between_canonicals_ranged with_binder mh Hmh env (kind t) _
             _ _ Hranged (canonical_element_canonical _ _ Hconsistent)
             (canonical_element_canonical _ _ Hconsistent)
             (canonical_in_range _ _ Hconstants (simple_of_name_in_range n))
             (canonical_in_range _ _ Hconstants Hs) Hstep).
  - assert (Hstorable : storable with_binder t).
    { destruct Htype as [Hstorable | (s' & Hs' & _)];
        [ exact Hstorable | congruence ]. }
    destruct (Expanded_type.of_non_alias_type t) as [e | ] eqn:He;
      cbv beta iota; [ | discriminate ].
    unfold Meet_env.add_concrete_equation_on_simple. cbv zeta.
    rewrite canonical_simple_eq. intros Hstep.
    exact (equation_on_canonical_ranged with_binder mh Hmh env _ e _ Hranged
             (canonical_element_canonical _ _ Hconsistent)
             (ex_intro _ t (conj Hstorable He)) Hstep).
Qed.

(* The equations of a list, one after the other. *)
Lemma add_equations0_ranged (equations : list (name * flambda_type)) :
  (forall (n : name) (t : flambda_type), In (n, t) equations -> in_range t) ->
  forall (env : Meet_env.t) (r : Or_bottom.t Meet_env.t),
    ranged with_binder (Meet_env.typing_env env) ->
    Meet_env.add_equations0 true env equations mh = Some r ->
    ranged_or_bottom with_binder r.
Proof.
  induction equations as [ | [n t] equations IH]; intros Hall env r Hranged;
    cbn [Meet_env.add_equations0].
  - intros [= <-]. exact Hranged.
  - destruct (Meet_env.add_equation0 true env n t mh) as [[env1 | ] | ]
      eqn:Hstep; [ | intros [= <-]; exact I | discriminate ].
    exact (IH (fun n' t' Hin => Hall n' t' (or_intror Hin)) env1 r
             (add_equation0_ranged env n t _ Hranged
                (Hall n t (or_introl eq_refl)) Hstep)).
Qed.

(* [Meet_env.add_env_extension] of equations whose types have their
   numbers in range. *)
Lemma add_env_extension_ranged (env env' : Meet_env.t)
    (equations : list (name * flambda_type)) :
  ranged with_binder (Meet_env.typing_env env) ->
  (forall (n : name) (t : flambda_type), In (n, t) equations -> in_range t) ->
  Meet_env.add_env_extension env (Env_extension equations) mh = Some env' ->
  ranged with_binder (Meet_env.typing_env env').
Proof.
  intros Hranged Hall.
  unfold Meet_env.add_env_extension, Meet_env.bottom_on_exception,
    Meet_env.add_env_extension0.
  destruct (Meet_env.add_equations0 true env _ mh)
    as [[env1 | ] | ] eqn:Hfold; [ | | discriminate ]; intros [= <-].
  - exact (add_equations0_ranged (Keyed.compact name_eqb equations)
             (fun n t Hin =>
                keyed_compact_values name_eqb (fun t => in_range t) equations
                  Hall n t Hin)
             env _ Hranged Hfold).
  - exact (make_bottom_ranged with_binder _ Hranged).
Qed.

(* The definition of a variable, in an environment of the meet. *)
Lemma add_variable_definition_ranged (env : Meet_env.t) (x : variable)
    (kind : flambda_kind) (mode : Name_mode.t) :
  ranged with_binder (Meet_env.typing_env env) ->
  ranged with_binder
    (Meet_env.typing_env (Meet_env.add_variable_definition env x kind mode)).
Proof.
  intros [Hconsistent Hrange]. split; [ exact Hconsistent | ].
  exact (add_variable_definition_numbers_in_range with_binder _ x kind mode
           Hrange).
Qed.

Lemma add_variable_definitions_ranged
    (vars : list (variable * flambda_kind)) :
  forall env : Meet_env.t,
    ranged with_binder (Meet_env.typing_env env) ->
    ranged with_binder
      (Meet_env.typing_env
         (List.fold_left
            (fun target binding =>
               Meet_env.add_variable_definition target (fst binding)
                 (snd binding) Name_mode.in_types)
            vars env)).
Proof.
  induction vars as [ | [x kind] vars IH]; intros env Hranged;
    cbn [List.fold_left].
  - exact Hranged.
  - exact (IH _ (add_variable_definition_ranged env x kind
                   Name_mode.in_types Hranged)).
Qed.

End Meet_steps.

(* What [traverse] answers is made of answers of the function. *)
Lemma traverse_values {X Y : Type} (P : Y -> Prop) (f : X -> option Y) :
  forall (xs : list X) (ys : list Y),
    (forall (x : X) (y : Y), In x xs -> f x = Some y -> P y) ->
    traverse f xs = Some ys ->
    forall y : Y, In y ys -> P y.
Proof.
  induction xs as [ | x xs IH]; cbn [traverse]; intros ys Hall.
  - intros [= <-] y [].
  - destruct (f x) as [y0 | ] eqn:Hx; [ | discriminate ].
    destruct (traverse f xs) as [ys0 | ] eqn:Hxs; [ | discriminate ].
    intros [= <-] y [<- | Hin].
    + exact (Hall x y0 (or_introl eq_refl) Hx).
    + exact (IH ys0 (fun x' y' Hin' => Hall x' y' (or_intror Hin')) eq_refl
               y Hin).
Qed.

(* Rounds with nothing to join, and a loop with no new variable. *)
Lemma delayed_nothing (fuel : nat) (choices : Join_env.choices)
    (jt : Join_env.n_way_join_type) (env env' : Join_env.t)
    (relations : Join_env.inverse_relations) :
  Join_env.n_way_join_delayed_equations fuel choices jt env [] []
  = Some (relations, env') ->
  relations = [] /\ env' = env.
Proof.
  destruct fuel as [ | fuel]; cbn; [ discriminate | ].
  intros [= <- <-]. split; reflexivity.
Qed.

Lemma loop_nothing (depth : nat) (p : Join_env.parameters) (fuel : nat)
    (choices : Join_env.choices) (jt : Join_env.n_way_join_type)
    (env env' : Join_env.t) (relations : Join_env.inverse_relations) :
  Join_env.n_way_join_loop depth p fuel choices jt env [] []
  = Some (relations, env') ->
  relations = [] /\ env' = env.
Proof.
  destruct depth as [ | depth]; cbn; intros [= <- <-]; split; reflexivity.
Qed.

Lemma new_equations_nil (env since : Join_env.t) :
  Join_env.types_in_joined_envs env = [] ->
  Join_env.new_equations_in_joined_envs env since = [].
Proof.
  intros Hnone. unfold Join_env.new_equations_in_joined_envs.
  rewrite Hnone. reflexivity.
Qed.

Lemma new_definitions_nil (env since : Join_env.t) :
  Join_env.definitions_of_existentials env = [] ->
  Join_env.new_definitions_of_existentials env since = [].
Proof.
  intros Hnone. unfold Join_env.new_definitions_of_existentials.
  rewrite Hnone. reflexivity.
Qed.

(* ======================================================================== *)
(* The first phase, with one use                                            *)
(* ======================================================================== *)

Section One_use.

(* The use, and the equations of the level cut from it. *)
Variable use : Typing_env.t.
Variable level : Keyed.finite_map name flambda_type.

(* The environments joined: the one use, with the index 0. *)
Definition one_env : Joined_envs.t := [(0%nat, (use, level))].

Hypothesis Huse_constants :
  canonical_constants_in_range (Typing_env.aliases use).
Hypothesis Huse_found :
  forall (n : name) (k : option flambda_kind) (ty : flambda_type),
    Typing_env.find use n k = Some ty -> in_range ty.
Hypothesis Hlevel :
  forall (n : name) (ty : flambda_type),
    Keyed.lookup name_eqb n level = Some ty -> in_range ty.

(* The state of the join while the one use is read: no type is kept to
   be joined, no variable is made, and every equation made for the
   target has a type whose numbers are in range. *)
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
      In (x, ty) (Join_env.types_in_target_env env) -> in_range ty
}.

(* An equation of the target whose type has its numbers in range. *)
Lemma add_equation_in_target_env_steady (env env' : Join_env.t)
    (x : variable) (ty : flambda_type) :
  steady env ->
  in_range ty ->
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

(* A vector of one simple is canonical in all the joined
   environments. *)
Lemma candidate_of_one (source : Source_env.t) (c : simple) :
  Source_env.candidate_canonical_in_source_env source [(0%nat, c)]
  = Some (Source_env.Canonical_in_all_joined_envs c).
Proof. reflexivity. Qed.

(* So what stands for it in the target is the simple, or the variable
   that it is, imported: not a new variable. *)
Lemma canonical_of_one (env : Join_env.t) (c : simple)
    (r : Join_env.canonical_in_target_env) :
  Join_env.n_way_join_canonical_simples env [(0%nat, c)] = Some r ->
  r = Join_env.Canonical_in_source_env c
  \/ exists x : variable,
       c = Var x /\ r = Join_env.Import_from_all_joined_envs x.
Proof.
  unfold Join_env.n_way_join_canonical_simples.
  rewrite candidate_of_one.
  destruct c as [x | sym | k]; cbv beta iota.
  - destruct (Source_env.exists_in_source_env (Join_env.source_env env) x);
      intros [= <-];
      [ left; reflexivity | right; exists x; split; reflexivity ].
  - intros [= <-]. left. reflexivity.
  - intros [= <-]. left. reflexivity.
Qed.

(* The function that imports a variable keeps the state steady. *)
Definition import_keeps
    (import_var : Join_env.t -> variable -> option Join_env.t) : Prop :=
  forall (env env' : Join_env.t) (x : variable),
    steady env -> import_var env x = Some env' -> steady env'.

(* A variable is made equal to the one simple of a vector, which is in
   range. *)
Lemma add_equals_steady (p : Join_env.parameters)
    (import_var : Join_env.t -> variable -> option Join_env.t)
    (env env' : Join_env.t) (kind : flambda_kind) (x : variable)
    (c : simple) :
  import_keeps import_var ->
  steady env ->
  simple_in_range c = true ->
  Join_env.add_equals_in_joined_envs_with p import_var env kind x
    [(0%nat, c)]
  = Some env' ->
  steady env'.
Proof.
  intros Himport Hsteady Hc.
  unfold Join_env.add_equals_in_joined_envs_with.
  destruct (Join_env.n_way_join_canonical_simples env [(0%nat, c)])
    as [r | ] eqn:Hr; [ | discriminate ].
  destruct (canonical_of_one env c r Hr) as [-> | (y & -> & ->)];
    cbv beta iota.
  - exact (add_equation_in_target_env_steady env env' x _ Hsteady
             (alias_in_range with_binder kind c Hc)).
  - destruct (import_var env y) as [env1 | ] eqn:Hone; [ | discriminate ].
    exact (add_equation_in_target_env_steady env1 env' x _
             (Himport env env1 y Hsteady Hone)
             (alias_in_range with_binder kind (Var y) Hc)).
Qed.

(* The type of the one use that is not an alias: it is the equation of
   the target. *)
Lemma concrete_steady (p : Join_env.parameters)
    (import_var : Join_env.t -> variable -> option Join_env.t)
    (env env' : Join_env.t) (x : variable) (ty : flambda_type) :
  import_keeps import_var ->
  steady env ->
  in_range ty ->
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
  exact (fold_keeps steady import_var (free_variables ty)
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

(* The canonical element, in the use, of the alias of a type in range
   is in range. *)
Lemma canonical_of_alias_in_range (ty : flambda_type) (alias : simple) :
  in_range ty ->
  get_alias_opt ty = Some alias ->
  simple_in_range
    (Typing_env.get_canonical_simple_ignoring_name_mode use alias)
  = true.
Proof.
  intros Hty Halias. rewrite canonical_simple_eq.
  apply (canonical_in_range _ _ Huse_constants).
  destruct Hty as [Hstorable | (s & Hs & Hrange)].
  - rewrite (storable_no_alias with_binder ty Hstorable) in Halias.
    discriminate Halias.
  - congruence.
Qed.

(* The one type of a variable of the target: an alias goes to its
   canonical element, another type is the equation. *)
Lemma import_or_delay_steady (p : Join_env.parameters)
    (import_var : Join_env.t -> variable -> option Join_env.t)
    (env env' : Join_env.t) (x : variable) (ty : flambda_type) :
  import_keeps import_var ->
  steady env ->
  in_range ty ->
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
             Hsteady (canonical_of_alias_in_range ty alias Hty Halias)).
  - exact (concrete_steady p import_var env env' x ty Himport Hsteady Hty).
Qed.

(* The types that the one use has for a variable that is imported. *)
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

(* A variable is imported from the use. *)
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
               Hsteady1 (canonical_of_alias_in_range ty alias Hty Halias)).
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

(* The types that the level of the one use has for a name. *)
Lemma types_of_name_of_one (n : name) :
  Join_env.types_of_name_in_levels one_env n
  = match Keyed.lookup name_eqb n level with
    | Some ty => [(0%nat, ty)]
    | None => []
    end.
Proof.
  unfold Join_env.types_of_name_in_levels, one_env. cbn.
  destruct (Keyed.lookup name_eqb n level); reflexivity.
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
  refine (fold_keeps steady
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
  rewrite types_of_name_of_one.
  destruct (Keyed.lookup name_eqb (Name_var x) level) as [ty | ] eqn:Hfound.
  - exact (import_or_delay_steady p (Join_env.import_var_transitive p fuel)
             s s' x ty (import_var_steady p fuel) Hs
             (Hlevel (Name_var x) ty Hfound)).
  - intros Hnone. discriminate Hnone.
Qed.


(* ---------------------------------------------------------------------- *)
(* The last phase, and the join of the one use                              *)
(* ---------------------------------------------------------------------- *)

Variable mh : meet_expanded_head.
Hypothesis Hmh : keeps_shapes with_binder mh.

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

(* The last phase: the imported variables are defined, and the
   equations, each as the first phase made it, are added through the
   meet. *)
Lemma last_phase_ranged (fuel : nat) (env : Join_env.t)
    (source target : Meet_env.t)
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)) :
  steady env ->
  ranged with_binder (Meet_env.typing_env source) ->
  Join_env.define_or_eliminate_variables_and_add_equations
    meet_env_functions fuel mh env source []
  = Some (target, definitions) ->
  ranged with_binder (Meet_env.typing_env target).
Proof.
  intros Hsteady Hsource.
  unfold Join_env.define_or_eliminate_variables_and_add_equations.
  rewrite (existentials_in_order_nil env Hsteady).
  cbv zeta. cbn [List.fold_left domain map dedup].
  match goal with
  | |- context [traverse ?f (compact (Join_env.types_in_target_env env))] =>
    destruct (traverse f (compact (Join_env.types_in_target_env env)))
      as [equations | ] eqn:Hequations; [ | discriminate ]
  end.
  match goal with
  | |- context [traverse ?f ?l] =>
    destruct (traverse f l) as [relation_equations | ] eqn:Hrelations;
      [ | discriminate ]
  end.
  assert (Hnone : Some relation_equations = Some (@nil (name * flambda_type)))
    by (rewrite <- Hrelations; reflexivity).
  injection Hnone as ->.
  destruct (Join_env.add_env_extension meet_env_functions _
              (Env_extension equations) mh)
    as [target1 | ] eqn:Hfirst; [ | discriminate ].
  destruct (Join_env.add_env_extension meet_env_functions target1 _ mh)
    as [target2 | ] eqn:Hsecond; [ | discriminate ].
  intros [= <- _].
  refine (add_env_extension_ranged mh Hmh target1 target2 [] _ _ Hsecond);
    [ | intros n t [] ].
  refine (add_env_extension_ranged mh Hmh _ target1 equations _ _ Hfirst).
  - exact (add_variable_definitions_ranged _ source Hsource).
  - intros n t Hin.
    refine (traverse_values (fun y : name * flambda_type => in_range (snd y))
              _ _ _ _ Hequations (n, t) Hin).
    intros [x ty0] y Hx.
    pose proof (compact_values (fun ty => in_range ty) _
                  (steady_types env Hsteady) x ty0 Hx) as Hty0.
    cbn [fst snd].
    rewrite (project_nothing _ ty0 Hty0). intros [= <-]. exact Hty0.
Qed.

(* The join of the one use, given the environment of the meet at the
   fork. *)
Lemma join0_ranged (p : Join_env.parameters) (fuel : nat)
    (choices : Join_env.choices) (jt : Join_env.n_way_join_type)
    (avoid : list variable) (source : Meet_env.t)
    (source_tenv : Typing_env.t) (target : Meet_env.t)
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (names : list variable) :
  ranged with_binder (Meet_env.typing_env source) ->
  Join_env.cut_and_n_way_join0 meet_env_functions p fuel choices jt mh avoid
    source source_tenv one_env
  = Some (target, definitions, names) ->
  ranged with_binder (Meet_env.typing_env target).
Proof.
  intros Hsource. unfold Join_env.cut_and_n_way_join0.
  change (Keyed.is_empty one_env) with false. cbv beta iota zeta.
  destruct (Join_env.join_aliases_into_bindings p fuel _ one_env)
    as [env1 | ] eqn:Hfirst; [ | discriminate ].
  assert (Hsteady : steady env1).
  { refine (join_aliases_into_bindings_steady p fuel _ env1 _ Hfirst).
    split; try reflexivity. intros x ty []. }
  rewrite (new_equations_nil env1 _ (steady_kept env1 Hsteady)).
  destruct (Join_env.n_way_join_delayed_equations fuel choices jt env1 _ _)
    as [[relations2 env2] | ] eqn:Hrounds; [ | discriminate ].
  destruct (delayed_nothing fuel choices jt env1 env2 relations2 Hrounds)
    as [-> ->].
  rewrite (new_definitions_nil env1 _ (steady_definitions env1 Hsteady)).
  destruct (Join_env.n_way_join_loop _ p fuel choices jt env1 _ _)
    as [[relations3 env3] | ] eqn:Hloop; [ | discriminate ].
  destruct (loop_nothing (Join_env.join_depth p) p fuel choices jt env1 env3
              relations3 Hloop)
    as [-> ->].
  destruct (Join_env.define_or_eliminate_variables_and_add_equations
              meet_env_functions fuel mh env1 _ _)
    as [[target0 definitions0] | ] eqn:Hlast; [ | discriminate ].
  intros [= <- _ _].
  refine (last_phase_ranged fuel env1 _ target0 definitions0 Hsteady _ Hlast).
  exact Hsource.
Qed.

End One_use.

(* ======================================================================== *)
(* The join at a join point, of one use                                     *)
(* ======================================================================== *)

(* [cut_and_n_way_join_with_analysis] with the functions of the
   environment of the meet, at any meet of expanded types that keeps
   the shapes, for any parameters, fuel, choices and join of types,
   any names to avoid and any scope to cut after: given one use, the
   answer has the invariant of NumbersInRange.v. *)
Theorem join_one_use_ranged {A : Type} (mh : meet_expanded_head)
    (p : Join_env.parameters) (fuel : nat) (choices : Join_env.choices)
    (jt : Join_env.n_way_join_type) (avoid : list variable)
    (cut_after : Scope.t) (fork use te' : Typing_env.t) (id : A)
    (a : Analysis.t A) :
  keeps_shapes with_binder mh ->
  ranged with_binder fork ->
  levels_agree use ->
  env_numbers_in_range with_binder use ->
  cut_and_n_way_join_with_analysis meet_env_functions p fuel choices jt mh
    avoid cut_after fork [(id, use)]
  = Some (te', a) ->
  ranged with_binder te'.
Proof.
  intros Hmh Hfork Hlevels [Hconstants Hfound].
  unfold cut_and_n_way_join_with_analysis.
  change (Index.number [(id, use)]) with [(0%nat, (id, use))].
  cbv zeta. cbn [map fst snd Join_env.cut_for_joins].
  destruct (Typing_env.is_bottom use) eqn:Hbottom; cbv beta iota.
  - (* The use is bottom: the answer is the fork made bottom. *)
    destruct (Join_env.cut_and_n_way_join0 meet_env_functions p fuel choices
                jt mh avoid _ fork _)
      as [[[target definitions] names] | ] eqn:Hjoin; [ | discriminate ].
    destruct (Analysis.create _ _ definitions) as [analysis | ];
      [ | discriminate ].
    intros [= <- _].
    unfold Join_env.cut_and_n_way_join0 in Hjoin.
    cbn [Keyed.is_empty] in Hjoin. injection Hjoin as <- _ _.
    exact (make_bottom_ranged with_binder fork Hfork).
  - destruct (Typing_env.cut use cut_after) as [level | ] eqn:Hcut;
      [ | discriminate ].
    cbv beta iota.
    destruct (Join_env.cut_and_n_way_join0 meet_env_functions p fuel choices
                jt mh avoid _ fork _)
      as [[[target definitions] names] | ] eqn:Hjoin; [ | discriminate ].
    destruct (Analysis.create _ _ definitions) as [analysis | ];
      [ | discriminate ].
    intros [= <- _].
    refine (join0_ranged use (Typing_env_level.equations level) Hconstants
              (fun n k ty Hfind => proj1 (Hfound n k ty Hfind)) _ mh Hmh p
              fuel choices jt avoid
              (Join_env.create_meet_env meet_env_functions fork) fork target
              definitions names Hfork Hjoin).
    intros n ty Hequation.
    destruct (cut_equations_found use cut_after level n ty Hlevels Hcut
                Hequation)
      as (binding_time_and_mode & Hnames).
    refine (proj1 (Hfound n None ty _)).
    unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
    rewrite Hnames, Hbottom. reflexivity.
Qed.

End Range.

(* The model's join ([model_join_with], FlambdaJoinMeetSpec.v) at the
   model's meet of expanded types, of ONE use: if the aliases of the
   fork are consistent, the levels of the use agree with its types, and
   the numbers of the fork and of the use are in range, the numbers of
   the answer are in range. With the flag, the join that the meet calls
   has [joins_two_of_nothing]. *)
Theorem model_join_one_use_numbers_in_range (with_binder : bool)
    (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (join_fuel : fuels) (avoid : list variable) (cut_after : Scope.t)
    (fork use te' : Typing_env.t) (id : A) (a : Analysis.t A) :
  (with_binder = true -> joins_two_of_nothing join) ->
  aliases_consistent (Typing_env.aliases fork) ->
  levels_agree use ->
  env_numbers_in_range with_binder fork ->
  env_numbers_in_range with_binder use ->
  model_join_with join_choices join_depth join_fuel
    (Meet.meet_expanded_head join choices fuel) avoid
    {| source := fork; cut_after := cut_after; uses := [(id, use)] |}
  = Some (te', a) ->
  env_numbers_in_range with_binder te'.
Proof.
  intros Hjoins Hconsistent Hlevels Hfork Huse Hjoin.
  exact (proj2
           (join_one_use_ranged with_binder
              (Meet.meet_expanded_head join choices fuel)
              (join_parameters join_depth) (fuel_of_env join_fuel)
              join_choices (model_join_of_types join_depth join_fuel) avoid
              cut_after fork use te' id a
              (meet_expanded_head_keeps_shapes with_binder join choices fuel
                 Hjoins)
              (conj Hconsistent Hfork) Hlevels Huse Hjoin)).
Qed.
