(* THE NUMBERS OF AN ENVIRONMENT OF THE MODEL, IN RANGE. A file in
   scratch, beside TypesContractDraft29Model.v. Nothing here is in the
   tree.

   The model's library of types has no notion "the numbers of a typing
   environment are in range". This file has one, for the laws of the
   range of TypesContractDraft29Spec.v ([range_laws]).

   THE TWO PREDICATES. A type may be stored ([storable]) if it is one
   of five: the unknown type of its kind, the bottom type,
   [any_tagged_immediate], a set of naked immediates in range that has
   no relation to a name ([naked_immediates_set]), or the tagged
   immediates of such a set ([tagged_immediates_set]). WITH THE FLAG
   [with_binder] there is a sixth: the type that the model's binder
   gives for a value ([binder_value]), a value of which nothing is
   known and which may be null. A type has its numbers in range
   ([type_numbers_in_range]) if it may be stored, or it is an alias
   type of a simple in range. An environment has its numbers in range
   ([env_numbers_in_range]) if two conditions hold. First, every
   constant that its aliases have for the canonical element of a name
   is in range. Second, each type that it answers for a name has its
   numbers in range, and may be stored if the name is canonical.

   THE SECOND CONDITION IS NARROW. It holds of the first environment,
   after the definition of a variable, and after an equation or a meet
   of types that have the first predicate. It does not hold after an
   equation of another type (a block, a boxed number), and not after
   the definition of a symbol: the model gives a symbol that has no
   equation a type that is not one of these.

   THE MEETS THAT ARE READ. With the second condition the model's meet
   of expanded types, where an equation or a meet of types calls it,
   has on each side a type that may be stored, or the type of a
   constant on its right. Where either is unknown or bottom the meet
   answers at once. One meet of two heads of naked immediates is read
   ([meet_naked_immediates_sets]): two sets with no relation, of which
   one may be the type of a constant. It calls no other meet. The
   meets of two heads of values are read in three lemmas, one for each
   head on the left: [meet_any_tagged_immediate_head],
   [meet_tagged_set_head] and [meet_binder_value_head]. On the right
   is one of the three, the type of one tagged immediate, or null.
   Where both sides have a set the meet of two heads of values goes to
   the meet of less fuel, for the two sets of naked immediates; that
   meet is the one above ([sets_meet]).

   THE JOIN. One of these meets calls the join: the type of a binder
   for a value with itself. Both alternatives of both sides are left
   (not null, and null), and the join is given two environments to
   which nothing was added. The premise for it is
   [joins_two_of_nothing]: such a join answers the typing environment
   that it was given. The join that forgets has it, and so has every
   join that answers its first environment where it is given two
   environments. No other meet here calls the join. So WITHOUT THE
   FLAG the laws here are for any join, choices and fuel of the meet,
   and WITH THE FLAG for a join that has the premise
   ([meet_expanded_head_keeps_shapes]).

   WHAT IS PROVED. The first environment has the predicate
   ([create_numbers_in_range]); the definition of a variable keeps it
   ([add_variable_definition_numbers_in_range]), and so do a new
   scope, the scope of the current level raised, and another code age
   relation; an equation of a type that has the first predicate keeps
   it, where the aliases are consistent
   ([add_equation_numbers_in_range]); a meet of two types that have
   the first predicate answers an environment and a type that have
   their predicates ([meet_numbers_in_range]); a type found has the
   first predicate ([find_numbers_in_range]); the simple answered for
   a simple in range is in range ([type_simple_in_term_in_range],
   [get_canonical_simple_in_range]); each number of a set that one of
   the two provers of the tagged immediates answers is in range
   ([meet_equals_tagged_immediates_in_range],
   [prove_equals_tagged_immediates_in_range]), for a type that has the
   first predicate in an environment that has the second; and the
   creators that are named at the end of this file make a type that
   has the first predicate.

   THE PROVERS. A prover expands the head of its type
   ([expand_head_in_range]): the expansion is that of a type that may
   be stored, or the head of a constant in range. So the set that it
   answers is the set of a type that may be stored, or the one number
   of a constant in range. The provers call no meet and no join, so
   these two results are for any flag.

   It rests on the model's statements of [Aliases.add]
   (FlambdaEnvAliasesProofs.v), of [Typing_env.replace_equation]
   (FlambdaTypingEnvInvariantProofs.v,
   FlambdaTypingEnvOperationsProofs.v), of a cut
   (FlambdaMeetDepthProofs.v) and of the canonical element at the name
   mode of types (FlambdaMeetEnvProofs.v).

   This file follows no file of the compiler. *)

(* This copy is B1's file with the places changed that the model with a
   number of turns in the meet's environment forces (the tree
   overnight-8dec/stream-b/b2/strict-trial/tree). There the functions
   that add a type to a canonical element are one function on a number
   of turns, and the test that a name is canonical still is in
   [record_result]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs
  FlambdaPrimitiveLawsSpec FlambdaWellFormedSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs FlambdaTypingEnv
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetDepthProofs
  FlambdaMeetEnvProofs FlambdaMeetDepthSpec FlambdaCodeAgeRelation
  FlambdaProvers.
Import ListNotations.

(* The join of two environments to which nothing was added answers the
   typing environment that it was given. *)
Definition joins_two_of_nothing (join : join_scoped_envs) : Prop :=
  forall (mh : meet_expanded_head) (env result : Meet_env.t),
    join mh (Typing_env.current_scope (Meet_env.typing_env env)) env
      (Meet_env.typing_env env)
      [Typing_env.increment_scope (Meet_env.typing_env env);
       Typing_env.increment_scope (Meet_env.typing_env env)]
    = Some result ->
    Meet_env.typing_env result = Meet_env.typing_env env.

(* A join that has the model's [join_of_nothing] has it. *)
Lemma join_of_nothing_joins_two (join : join_scoped_envs) :
  join_of_nothing join -> joins_two_of_nothing join.
Proof.
  intros Hnothing mh env result Hjoin.
  destruct (Hnothing env
              [Typing_env.increment_scope (Meet_env.typing_env env);
               Typing_env.increment_scope (Meet_env.typing_env env)]
              ltac:(discriminate)
              ltac:(intros scoped [<- | [<- | []]]; reflexivity))
    as (result' & Henv & Hall).
  rewrite (Hall mh) in Hjoin. injection Hjoin as <-. exact Henv.
Qed.

Section Shapes.

(* Whether the type that the model's binder gives for a value may be
   stored. *)
Variable with_binder : bool.

(* ======================================================================== *)
(* The two predicates                                                       *)
(* ======================================================================== *)

(* The type names no number: it is the unknown type or the bottom type
   of its kind. *)
Definition names_no_number (ty : flambda_type) : Prop :=
  is_obviously_unknown ty = true \/ is_obviously_bottom ty = true.

(* The type of a set of naked immediates that has no relation to a
   name. *)
Definition naked_immediates_set (imms : list Z) : flambda_type :=
  Type_naked_immediate
    (Ok (No_alias (Head_of_kind_naked_immediate (Or_unknown.Known imms) []))).

(* Each number of the list is an immediate in range. *)
Definition immediates_in_range (imms : list Z) : Prop :=
  forall i : Z, In i imms -> const_in_range (Naked_immediate i) = true.

(* The type of the tagged immediates whose numbers are in such a set.
   It is [these_tagged_immediates] of a list of two numbers or more. *)
Definition tagged_immediates_set (imms : list Z) : flambda_type :=
  tag_immediate (naked_immediates_set imms).

(* The type that the model's binder gives for a value: a value of
   which nothing is known, and which may be null. *)
Definition binder_value : flambda_type := unknown_with_subkind Value.

(* The types that a canonical name may have. *)
Definition storable (ty : flambda_type) : Prop :=
  names_no_number ty
  \/ ty = any_tagged_immediate
  \/ (exists imms : list Z,
        ty = naked_immediates_set imms /\ immediates_in_range imms)
  \/ (exists imms : list Z,
        ty = tagged_immediates_set imms /\ immediates_in_range imms)
  \/ (with_binder = true /\ ty = binder_value).

(* The numbers of a type are in range: it may be stored, or it is an
   alias type of a simple in range. *)
Definition type_numbers_in_range (ty : flambda_type) : Prop :=
  storable ty
  \/ exists s : simple, get_alias_opt ty = Some s /\ simple_in_range s = true.

(* Every constant that the aliases have for the canonical element of a
   name is in range. *)
Definition canonical_constants_in_range (aliases : Aliases.t) : Prop :=
  forall (n : name) (c : const),
    demoted_to aliases n (Const c) -> const_in_range c = true.

(* The numbers of an environment are in range: the constants of its
   aliases are, and each type that it answers for a name has its
   numbers in range, and may be stored if the name is canonical. *)
Definition env_numbers_in_range (te : Typing_env.t) : Prop :=
  canonical_constants_in_range (Typing_env.aliases te)
  /\ forall (n : name) (k : option flambda_kind) (ty : flambda_type),
       Typing_env.find te n k = Some ty ->
       type_numbers_in_range ty
       /\ (is_canonical (Typing_env.aliases te) (simple_of_name n) ->
           storable ty).

(* The invariant of the proofs: the aliases are consistent, and the
   numbers are in range. *)
Definition ranged (te : Typing_env.t) : Prop :=
  aliases_consistent (Typing_env.aliases te) /\ env_numbers_in_range te.

(* ======================================================================== *)
(* The types that may be stored                                             *)
(* ======================================================================== *)

Lemma obviously_unknown_unknown (k : flambda_kind) :
  is_obviously_unknown (unknown k) = true.
Proof. destruct k as [ | [] | | ]; reflexivity. Qed.

Lemma obviously_bottom_bottom (k : flambda_kind) :
  is_obviously_bottom (bottom k) = true.
Proof. destruct k as [ | [] | | ]; reflexivity. Qed.

Lemma no_number_no_alias (ty : flambda_type) :
  names_no_number ty -> get_alias_opt ty = None.
Proof.
  intros Hty.
  destruct ty as [d | d | k d | d | d]; destruct d as [ | [h | s] | ];
    cbn in Hty |- *; try reflexivity;
    destruct Hty as [Hty | Hty]; discriminate Hty.
Qed.

Lemma storable_no_alias (ty : flambda_type) :
  storable ty -> get_alias_opt ty = None.
Proof.
  intros [Hnone | [-> | [(imms & -> & _) | [(imms & -> & _) | (_ & ->)]]]];
    [ exact (no_number_no_alias ty Hnone) | reflexivity | reflexivity
    | reflexivity | reflexivity ].
Qed.

(* The alias type of a simple in range has its numbers in range. *)
Lemma alias_in_range (k : flambda_kind) (s : simple) :
  simple_in_range s = true -> type_numbers_in_range (alias_type_of k s).
Proof.
  intros Hs. right. exists s. split; [ | exact Hs ].
  destruct k as [ | [] | | ]; reflexivity.
Qed.

(* An expanded type that is the unknown one or the bottom one. *)
Definition settled (e : Expanded_type.t) : Prop :=
  Expanded_type.descr e = Unknown \/ Expanded_type.descr e = Bottom.

Lemma non_alias_settled (ty : flambda_type) (e : Expanded_type.t) :
  names_no_number ty ->
  Expanded_type.of_non_alias_type ty = Some e ->
  settled e.
Proof.
  unfold settled. intros Hty He.
  destruct ty as [d | d | k d | d | d]; destruct d as [ | [h | s] | ];
    cbn in Hty, He;
    try (destruct Hty as [Hty | Hty]; discriminate Hty);
    injection He as <-; cbn; auto.
Qed.

(* The head of [any_tagged_immediate]. *)
Definition any_tagged_immediate_head : head_of_kind_value :=
  Head_of_kind_value
    (Ok
       (Variant None Or_unknown.Unknown None
          (Or_unknown.Known row_like_for_blocks_bottom) No_extensions false))
    Not_null.

(* The head of a set of naked immediates that has no relation. *)
Definition naked_immediates_head (imms : list Z)
    : head_of_kind_naked_immediate :=
  Head_of_kind_naked_immediate (Or_unknown.Known imms) [].

(* The head of a set of tagged immediates. *)
Definition tagged_set_head (imms : list Z) : head_of_kind_value :=
  Head_of_kind_value
    (Ok
       (Variant None (Or_unknown.Known (naked_immediates_set imms)) None
          (Or_unknown.Known row_like_for_blocks_bottom) No_extensions false))
    Not_null.

(* The head of the type that the binder gives for a value. *)
Definition binder_value_head : head_of_kind_value :=
  Head_of_kind_value Unknown (Maybe_null None).

(* The expansion of a type that may be stored. *)
Definition shape (e : Expanded_type.t) : Prop :=
  exists ty : flambda_type,
    storable ty /\ Expanded_type.of_non_alias_type ty = Some e.

Lemma shape_cases (e : Expanded_type.t) :
  shape e ->
  settled e
  \/ e = Expanded_type.create_value any_tagged_immediate_head
  \/ (exists imms : list Z,
        e = Expanded_type.create_naked_immediate (naked_immediates_head imms)
        /\ immediates_in_range imms)
  \/ (exists imms : list Z,
        e = Expanded_type.create_value (tagged_set_head imms)
        /\ immediates_in_range imms)
  \/ (with_binder = true
      /\ e = Expanded_type.create_value binder_value_head).
Proof.
  intros (ty
          & [Hnone
            | [->
              | [(imms & -> & Hrange) | [(imms & -> & Hrange) | (Hb & ->)]]]]
          & He).
  - left. exact (non_alias_settled ty e Hnone He).
  - right. left. injection He as <-. reflexivity.
  - right. right. left. exists imms. injection He as <-.
    split; [ reflexivity | exact Hrange ].
  - right. right. right. left. exists imms. injection He as <-.
    split; [ reflexivity | exact Hrange ].
  - right. right. right. right. injection He as <-.
    split; [ exact Hb | reflexivity ].
Qed.

Lemma shape_of_set (imms : list Z) :
  immediates_in_range imms ->
  shape (Expanded_type.create_naked_immediate (naked_immediates_head imms)).
Proof.
  intros Hrange. exists (naked_immediates_set imms). split; [ | reflexivity ].
  right. right. left. exists imms. split; [ reflexivity | exact Hrange ].
Qed.

Lemma shape_of_tagged_set (imms : list Z) :
  immediates_in_range imms ->
  shape (Expanded_type.create_value (tagged_set_head imms)).
Proof.
  intros Hrange. exists (tagged_immediates_set imms).
  split; [ | reflexivity ].
  right. right. right. left. exists imms.
  split; [ reflexivity | exact Hrange ].
Qed.

(* The type of an expanded type that may be stored may be stored. *)
Lemma to_type_storable (e : Expanded_type.t) :
  shape e -> storable (Expanded_type.to_type e).
Proof.
  intros Hshape.
  destruct (shape_cases e Hshape)
    as [[Hdescr | Hdescr]
       | [-> | [(imms & -> & Hrange) | [(imms & -> & Hrange) | (Hb & ->)]]]].
  - left. left. unfold Expanded_type.to_type. rewrite Hdescr.
    apply obviously_unknown_unknown.
  - left. right. unfold Expanded_type.to_type. rewrite Hdescr.
    apply obviously_bottom_bottom.
  - right. left. reflexivity.
  - right. right. left. exists imms. split; [ reflexivity | exact Hrange ].
  - right. right. right. left. exists imms.
    split; [ reflexivity | exact Hrange ].
  - right. right. right. right. split; [ exact Hb | reflexivity ].
Qed.

(* The number that a set has for only number is in the set. *)
Lemma get_singleton_in (imms : list Z) (i : Z) :
  Keyed.get_singleton Z.eqb imms = Some i -> In i imms.
Proof.
  intros Hsingle.
  pose proof (proj1 (keyed_get_singleton Z Z.eqb Z.eqb_eq i imms) Hsingle i)
    as Hamong.
  rewrite Z.eqb_refl in Hamong.
  unfold Keyed.among in Hamong. apply existsb_exists in Hamong.
  destruct Hamong as (j & Hin & Heq). apply Z.eqb_eq in Heq. subst j.
  exact Hin.
Qed.

(* The constant that a type that may be stored has for only value is in
   range. *)
Lemma singleton_in_range (ty : flambda_type) (c : const) :
  storable ty ->
  must_be_singleton ty = Some (Some c) ->
  const_in_range c = true.
Proof.
  intros [Hnone
         | [-> | [(imms & -> & Hrange) | [(imms & -> & Hrange) | (_ & ->)]]]].
  - destruct ty as [d | d | k d | d | d]; try discriminate;
      destruct d as [ | [h | s] | ]; cbn in Hnone |- *; try discriminate;
      destruct Hnone as [Hnone | Hnone]; discriminate Hnone.
  - discriminate.
  - cbn. destruct (Keyed.get_singleton Z.eqb imms) as [i | ] eqn:Hsingle;
      [ | discriminate ].
    intros [= <-]. apply Hrange. exact (get_singleton_in imms i Hsingle).
  - cbn. destruct (Keyed.get_singleton Z.eqb imms) as [i | ] eqn:Hsingle;
      [ | discriminate ].
    cbn. intros [= <-].
    exact (Hrange i (get_singleton_in imms i Hsingle)).
  - discriminate.
Qed.

(* ======================================================================== *)
(* The aliases                                                              *)
(* ======================================================================== *)

Lemma simple_of_name_in_range (n : name) :
  simple_in_range (simple_of_name n) = true.
Proof. destruct n; reflexivity. Qed.

(* The canonical element of a simple in range is in range. *)
Lemma canonical_in_range (aliases : Aliases.t) (e : simple) :
  canonical_constants_in_range aliases ->
  simple_in_range e = true ->
  simple_in_range (canonical_element_of aliases e) = true.
Proof.
  intros Hconstants He.
  destruct (canonical_cases aliases e)
    as [[_ ->] | (n & canonical_element & -> & Hdemoted & _ & ->)];
    [ exact He | ].
  destruct canonical_element as [x | sym | c];
    [ reflexivity | reflexivity | exact (Hconstants n c Hdemoted) ].
Qed.

Lemma canonical_simple_eq (te : Typing_env.t) (s : simple) :
  Typing_env.get_canonical_simple_ignoring_name_mode te s
  = canonical_element_of (Typing_env.aliases te) s.
Proof. destruct s; reflexivity. Qed.

(* What [Typing_env.add_alias] answers is what [Aliases.add] answers. *)
Lemma add_alias_cases (tenv : Typing_env.t) (c1 c2 : simple)
    (result : Typing_env.add_alias_result) :
  Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
  exists added : Aliases.add_result,
    Aliases.add (Typing_env.binding_time_resolver tenv)
      (Typing_env.names_to_types tenv) (Typing_env.aliases tenv) c1 c2
    = Some (Or_bottom.Ok added)
    /\ result
       = {| Typing_env.canonical_element := Aliases.canonical_element added;
            Typing_env.demoted_name := Aliases.demoted_name added;
            Typing_env.add_alias_result_t :=
              Typing_env.with_aliases tenv (Aliases.add_result_t added) |}.
Proof.
  unfold Typing_env.add_alias, Typing_env.aliases_add.
  destruct (Aliases.add _ _ _ c1 c2) as [[added | ] | ]; try discriminate.
  intros [= <-]. exists added. split; reflexivity.
Qed.

(* ======================================================================== *)
(* The first environment and the definition of a variable                   *)
(* ======================================================================== *)

Theorem create_numbers_in_range : env_numbers_in_range Typing_env.create.
Proof.
  split.
  - intros n c Hdemoted. discriminate Hdemoted.
  - intros n k ty Hfind. destruct n; discriminate Hfind.
Qed.

Theorem add_variable_definition_numbers_in_range (te : Typing_env.t)
    (x : variable) (kind : flambda_kind) (mode : Name_mode.t) :
  env_numbers_in_range te ->
  env_numbers_in_range (Typing_env.add_variable_definition te x kind mode).
Proof.
  intros (Hconstants & Hfound). split; [ exact Hconstants | ].
  intros n k ty.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  change (Typing_env.names_to_types
            (Typing_env.add_variable_definition te x kind mode))
    with ((Name_var x,
           (unknown kind,
            Binding_time.With_name_mode.create
              (Typing_env.next_binding_time te) mode))
          :: Typing_env.names_to_types te).
  rewrite keyed_lookup_cons.
  destruct (name_eqb n (Name_var x)).
  - destruct (Typing_env.check_optional_kind_matches (unknown kind) k);
      [ | discriminate ].
    destruct (Typing_env.is_bottom _); intros [= <-].
    + split; [ left | intros _ ]; left; right; apply obviously_bottom_bottom.
    + split; [ left | intros _ ]; left; left;
        apply obviously_unknown_unknown.
  - exact (Hfound n k ty).
Qed.

(* A new scope, the scope of the current level raised, and another code
   age relation: the aliases and the types found are the same. *)
Theorem increment_scope_numbers_in_range (te : Typing_env.t) :
  env_numbers_in_range te ->
  env_numbers_in_range (Typing_env.increment_scope te).
Proof. intros Hrange. exact Hrange. Qed.

Theorem bump_current_level_scope_numbers_in_range (te : Typing_env.t) :
  env_numbers_in_range te ->
  env_numbers_in_range (Typing_env.bump_current_level_scope te).
Proof. intros Hrange. exact Hrange. Qed.

Theorem with_code_age_relation_numbers_in_range (te : Typing_env.t)
    (ages : Code_age_relation.t) :
  env_numbers_in_range te ->
  env_numbers_in_range (Typing_env.with_code_age_relation te ages).
Proof. intros Hrange. exact Hrange. Qed.

(* A type that the environment answers for a name has its numbers in
   range. *)
Theorem find_numbers_in_range (te : Typing_env.t) (n : name)
    (k : option flambda_kind) (ty : flambda_type) :
  env_numbers_in_range te ->
  Typing_env.find te n k = Some ty ->
  type_numbers_in_range ty.
Proof. intros (_ & Hfound) Hfind. exact (proj1 (Hfound n k ty Hfind)). Qed.

(* ======================================================================== *)
(* An environment made bottom, and one with an equation replaced            *)
(* ======================================================================== *)

Lemma make_bottom_ranged (te : Typing_env.t) :
  ranged te -> ranged (Typing_env.make_bottom te).
Proof.
  intros (Hconsistent & Hconstants & Hfound).
  split; [ exact Hconsistent | ]. split; [ exact Hconstants | ].
  intros n k ty.
  pose proof (Hfound n k) as Hold. revert Hold.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  change (Typing_env.names_to_types (Typing_env.make_bottom te))
    with (Typing_env.names_to_types te).
  change (Typing_env.defined_symbols (Typing_env.make_bottom te))
    with (Typing_env.defined_symbols te).
  change (Typing_env.is_bottom (Typing_env.make_bottom te)) with true.
  destruct (Keyed.lookup name_eqb n (Typing_env.names_to_types te))
    as [[ty0 binding_time_and_mode] | ].
  - intros _.
    destruct (Typing_env.check_optional_kind_matches ty0 k);
      [ | discriminate ].
    intros [= <-].
    split; [ left | intros _ ]; left; right; apply obviously_bottom_bottom.
  - intros Hold Hfind. exact (Hold ty Hfind).
Qed.

Lemma find_replace_other (tenv : Typing_env.t) (replaced n : name)
    (ty : flambda_type) (k : option flambda_kind) :
  n <> replaced ->
  Typing_env.find (Typing_env.replace_equation tenv replaced ty) n k
  = Typing_env.find tenv n k.
Proof.
  intros Hne.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  rewrite (replace_equation_lookup_other tenv replaced n ty Hne).
  reflexivity.
Qed.

(* The type found after a replacement is the new one, or the bottom
   one, or the one found before. *)
Lemma find_replace_cases (tenv : Typing_env.t) (replaced n : name)
    (ty ty' : flambda_type) (k : option flambda_kind) :
  Typing_env.find (Typing_env.replace_equation tenv replaced ty) n k
  = Some ty' ->
  ty' = ty \/ is_obviously_bottom ty' = true
  \/ Typing_env.find tenv n k = Some ty'.
Proof.
  destruct (keyed_eqb_spec name_eqb name_eqb_eq n replaced) as [-> | Hne].
  - unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
    destruct (Keyed.lookup name_eqb replaced
                (Typing_env.names_to_types
                   (Typing_env.replace_equation tenv replaced ty)))
      as [[ty1 binding_time_and_mode] | ] eqn:Hlookup.
    + destruct (replace_equation_lookup_cases tenv replaced ty replaced ty1
                  binding_time_and_mode Hlookup) as [[_ ->] | Hold].
      * destruct (Typing_env.check_optional_kind_matches ty k);
          [ | discriminate ].
        destruct (Typing_env.is_bottom _); intros [= <-];
          [ right; left; apply obviously_bottom_bottom | left; reflexivity ].
      * rewrite Hold.
        intros Hfind. right. right. exact Hfind.
    + rewrite replace_equation_names_to_types in Hlookup.
      destruct replaced as [x | sym].
      * destruct (Keyed.lookup name_eqb (Name_var x)
                    (Typing_env.names_to_types tenv))
          as [[ty0 binding_time_and_mode] | ] eqn:Hold.
        -- rewrite keyed_lookup_cons, name_eqb_refl in Hlookup.
           discriminate Hlookup.
        -- discriminate.
      * rewrite keyed_lookup_cons, name_eqb_refl in Hlookup.
        discriminate Hlookup.
  - rewrite (find_replace_other tenv replaced n ty k Hne).
    intros Hfind. right. right. exact Hfind.
Qed.

(* A name that is not canonical gets a type whose numbers are in
   range. *)
Lemma replace_demoted_ranged (te : Typing_env.t) (n : name)
    (ty : flambda_type) :
  ranged te ->
  ~ is_canonical (Typing_env.aliases te) (simple_of_name n) ->
  type_numbers_in_range ty ->
  ranged (Typing_env.replace_equation te n ty).
Proof.
  intros (Hconsistent & Hconstants & Hfound) Hdemoted Hty.
  unfold ranged, env_numbers_in_range. rewrite replace_equation_aliases.
  split; [ exact Hconsistent | ]. split; [ exact Hconstants | ].
  intros m k ty' Hfind.
  destruct (keyed_eqb_spec name_eqb name_eqb_eq m n) as [-> | Hne].
  - destruct (find_replace_cases te n n ty ty' k Hfind)
      as [-> | [Hbottom | Hold]].
    + split; [ exact Hty | ].
      intros Hcanonical. exfalso. exact (Hdemoted Hcanonical).
    + split; [ left | intros _ ]; left; right; exact Hbottom.
    + exact (Hfound n k ty' Hold).
  - rewrite find_replace_other in Hfind by exact Hne.
    exact (Hfound m k ty' Hfind).
Qed.

(* A name gets a type that may be stored. *)
Lemma replace_storable_ranged (te : Typing_env.t) (n : name)
    (ty : flambda_type) :
  ranged te -> storable ty -> ranged (Typing_env.replace_equation te n ty).
Proof.
  intros (Hconsistent & Hconstants & Hfound) Hty.
  unfold ranged, env_numbers_in_range. rewrite replace_equation_aliases.
  split; [ exact Hconsistent | ]. split; [ exact Hconstants | ].
  intros m k ty' Hfind.
  destruct (find_replace_cases te n m ty ty' k Hfind)
    as [-> | [Hbottom | Hold]].
  - split; [ left; exact Hty | intros _; exact Hty ].
  - split; [ left | intros _ ]; left; right; exact Hbottom.
  - exact (Hfound m k ty' Hold).
Qed.

(* Two canonical elements in range are made aliases. *)
Lemma add_alias_ranged (te : Typing_env.t) (c1 c2 : simple)
    (result : Typing_env.add_alias_result) :
  ranged te ->
  is_canonical (Typing_env.aliases te) c1 ->
  is_canonical (Typing_env.aliases te) c2 ->
  simple_in_range c1 = true ->
  simple_in_range c2 = true ->
  c1 <> c2 ->
  Typing_env.add_alias te c1 c2 = Some (Ok result) ->
  ranged (Typing_env.add_alias_result_t result)
  /\ ~ is_canonical (Typing_env.aliases (Typing_env.add_alias_result_t result))
         (simple_of_name (Typing_env.demoted_name result))
  /\ is_canonical (Typing_env.aliases (Typing_env.add_alias_result_t result))
       (Typing_env.canonical_element result)
  /\ (simple_of_name (Typing_env.demoted_name result) = c1
      \/ simple_of_name (Typing_env.demoted_name result) = c2)
  /\ simple_in_range (Typing_env.canonical_element result) = true.
Proof.
  intros (Hconsistent & Hconstants & Hfound) Hc1 Hc2 Hrange1 Hrange2 Hne Hadd.
  destruct (add_alias_cases te c1 c2 result Hadd) as (added & Hadded & ->).
  cbn [Typing_env.add_alias_result_t Typing_env.demoted_name
       Typing_env.canonical_element].
  change (Typing_env.aliases
            (Typing_env.with_aliases te (Aliases.add_result_t added)))
    with (Aliases.add_result_t added).
  assert (Hcanonical_after :
    forall e : simple,
      is_canonical (Aliases.add_result_t added) e
      <-> is_canonical (Typing_env.aliases te) e
          /\ e <> simple_of_name (Aliases.demoted_name added))
    by (intros e;
        exact (add_is_canonical _ _ _ _ _ _ added e Hconsistent Hc1 Hc2 Hne
                 Hadded)).
  assert (Harguments :
    (Aliases.canonical_element added = c1
     /\ simple_of_name (Aliases.demoted_name added) = c2)
    \/ (Aliases.canonical_element added = c2
        /\ simple_of_name (Aliases.demoted_name added) = c1))
    by exact (add_arguments _ _ _ _ _ _ Hadded).
  split; [ | split; [ | split; [ | split ] ] ].
  - split;
      [ exact (add_consistent _ _ _ _ _ _ added Hconsistent Hc1 Hc2 Hadded)
      | ].
    split.
    + intros n c Hdemoted.
      change (demoted_to (Aliases.add_result_t added) n (Const c))
        in Hdemoted.
      pose proof (canonical_element_of_demoted _ _ _ Hdemoted) as Hcanonical.
      rewrite (add_canonical_element _ _ _ _ _ _ added (simple_of_name n)
                 Hconsistent Hc1 Hc2 Hadded)
        in Hcanonical.
      destruct (simple_equal _ _).
      * destruct Harguments as [[Hkept _] | [Hkept _]];
          rewrite Hkept in Hcanonical.
        -- rewrite Hcanonical in Hrange1. exact Hrange1.
        -- rewrite Hcanonical in Hrange2. exact Hrange2.
      * pose proof (canonical_in_range _ (simple_of_name n) Hconstants
                      (simple_of_name_in_range n)) as Hrange.
        rewrite Hcanonical in Hrange. exact Hrange.
    + intros n k ty Hfind.
      destruct (Hfound n k ty Hfind) as [Hty Hstorable].
      split; [ exact Hty | ].
      intros Hcanonical.
      change (is_canonical (Aliases.add_result_t added) (simple_of_name n))
        in Hcanonical.
      apply Hcanonical_after in Hcanonical.
      exact (Hstorable (proj1 Hcanonical)).
  - intros Hcanonical. apply Hcanonical_after in Hcanonical.
    exact (proj2 Hcanonical eq_refl).
  - apply Hcanonical_after.
    destruct Harguments as [[Hkept Hname] | [Hkept Hname]];
      rewrite Hkept, Hname; split; congruence.
  - destruct Harguments as [[_ Hname] | [_ Hname]]; auto.
  - destruct Harguments as [[Hkept _] | [Hkept _]]; rewrite Hkept;
      assumption.
Qed.

(* ======================================================================== *)
(* The meets of two heads that are read                                     *)
(* ======================================================================== *)

(* The cut of an environment entered with nothing added, in an answer:
   it is the empty level. *)
Ltac cut_entered_in H :=
  repeat
    match type of H with
    | context [Typing_env.cut (Typing_env.increment_scope ?t) ?s] =>
      replace (Typing_env.cut (Typing_env.increment_scope t) s)
        with (Some Typing_env_level.empty) in H
        by (symmetry; apply cut_entered)
    end.

(* A head of naked immediates that has no relation is as it is after
   its relations are read. *)
Lemma reduce_no_relation (tenv : Typing_env.t)
    (imms : Or_unknown.t (list Z)) :
  reduce_head_of_kind_naked_immediate tenv
    (Head_of_kind_naked_immediate imms [])
  = Or_bottom.Ok (Head_of_kind_naked_immediate imms []).
Proof. reflexivity. Qed.

(* The meet of two sets of naked immediates that have no relation
   answers one of them, or the set of the numbers that both have, and
   the environment that it was given. *)
Lemma meet_naked_immediates_sets (choices : meet_choices)
    (mh : meet_expanded_head) (env : Meet_env.t) (a b : list Z)
    (result : Meet_result.t head_of_kind_naked_immediate) :
  meet_head_of_kind_naked_immediate choices mh env (naked_immediates_head a)
    (naked_immediates_head b)
  = Some result ->
  match result with
  | Meet_result.Bottom _ => True
  | Meet_result.Ok r env' =>
    env' = env
    /\ match r with
       | New_result head =>
         exists s : list Z,
           head = naked_immediates_head s /\ forall i : Z, In i s -> In i a
       | Left_input | Right_input | Both_inputs => True
       end
  end.
Proof.
  unfold meet_head_of_kind_naked_immediate, naked_immediates_head.
  rewrite !reduce_no_relation.
  cbn [naked_immediates inverse_relations meet_unknown].
  destruct (Keyed.is_empty a), (Keyed.is_empty b);
    cbn [andb option_map map_result];
    try (intros [= <-]; exact I).
  unfold set_meet.
  destruct (Keyed.all_among _ a b), (Keyed.all_among _ b a);
    cbn; try (intros [= <-]; split; [ reflexivity | exact I ]).
  destruct (Keyed.inter _ a b) as [ | i s] eqn:Hinter; cbn;
    [ intros [= <-]; exact I | ].
  intros [= <-]. split; [ reflexivity | ].
  exists (i :: s). split; [ reflexivity | ].
  intros j Hin. rewrite <- Hinter in Hin. unfold Keyed.inter in Hin.
  apply filter_In in Hin. exact (proj1 Hin).
Qed.

(* The meet of expanded types, on two sets of naked immediates that
   have no relation: it answers bottom, or the environment that it was
   given and one of the two sets or a set of numbers of the first. *)
Definition sets_meet (meet_head : meet_expanded_head) : Prop :=
  forall (env : Meet_env.t) (a b : list Z)
    (result : Meet_result.t Expanded_type.t),
    meet_head env
      (Expanded_type.create_naked_immediate (naked_immediates_head a))
      (Expanded_type.create_naked_immediate (naked_immediates_head b))
    = Some result ->
    match result with
    | Meet_result.Bottom _ => True
    | Meet_result.Ok r env' =>
      env' = env
      /\ match r with
         | New_result e =>
           exists s : list Z,
             e = Expanded_type.create_naked_immediate (naked_immediates_head s)
             /\ forall i : Z, In i s -> In i a
         | Left_input | Right_input | Both_inputs => True
         end
    end.

Lemma meet_expanded_head_sets_meet (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) :
  sets_meet (Meet.meet_expanded_head join choices fuel).
Proof.
  intros env a b result Hmeet.
  destruct fuel as [ | fuel]; [ discriminate Hmeet | ].
  cbn [Meet.meet_expanded_head] in Hmeet.
  unfold meet_expanded_head_step in Hmeet.
  cbn [Expanded_type.descr Expanded_type.create_naked_immediate
       meet_or_unknown_or_bottom meet_expanded_head0]
    in Hmeet.
  destruct (meet_head_of_kind_naked_immediate choices
              (Meet.meet_expanded_head join choices fuel) env
              (naked_immediates_head a) (naked_immediates_head b))
    as [[rb | r env'] | ] eqn:Hsets; cbn in Hmeet;
    [ | | discriminate Hmeet ]; injection Hmeet as <-; [ exact I | ].
  pose proof (meet_naked_immediates_sets _ _ _ _ _ _ Hsets) as Hanswer.
  cbn in Hanswer. destruct Hanswer as [Henv Hr].
  destruct r as [ | | | head]; cbn; (split; [ exact Henv | ]); try exact I.
  destruct Hr as (s0 & -> & Hsub). exists s0.
  split; [ reflexivity | exact Hsub ].
Qed.

(* The meet of two types, of which the first is a set of naked
   immediates with no relation, and the second is such a set or the
   type of one naked immediate: it answers bottom, or the environment
   that it was given and an input or a set of numbers of the first. *)
Lemma meet_type_sets (meet_head : meet_expanded_head) (env : Meet_env.t)
    (a : list Z) (t2 : flambda_type) (result : Meet_result.t flambda_type) :
  sets_meet meet_head ->
  (exists b : list Z, t2 = naked_immediates_set b)
  \/ (exists i : Z, t2 = this_naked_immediate i) ->
  Meet_env.meet_type env (naked_immediates_set a) t2 meet_head = Some result ->
  match result with
  | Meet_result.Bottom _ => True
  | Meet_result.Ok r env' =>
    env' = env
    /\ match r with
       | New_result ty =>
         exists s : list Z,
           ty = naked_immediates_set s /\ forall i : Z, In i s -> In i a
       | Left_input | Right_input | Both_inputs => True
       end
  end.
Proof.
  intros Hsets Ht2. unfold Meet_env.meet_type, Meet_env.meet. cbv zeta.
  destruct Ht2 as [(b & ->) | (i & ->)].
  - cbn.
    match goal with
    | |- context [meet_head ?e ?x ?y] =>
      destruct (meet_head e x y) as [[rb | r env'] | ] eqn:Hmeet
    end; cbn; [ | | discriminate ]; intros [= <-]; [ exact I | ].
    pose proof (Hsets env a b _ Hmeet) as Hanswer. cbn in Hanswer.
    destruct Hanswer as [-> Hr].
    destruct r as [ | | | e]; cbn; (split; [ reflexivity | ]); try exact I.
    destruct Hr as (s & -> & Hsub). exists s.
    split; [ reflexivity | exact Hsub ].
  - destruct (Typing_env.get_alias_then_canonical_simple_exn
                (Meet_env.typing_env env) (Some Name_mode.in_types) None
                (this_naked_immediate i))
      as [canonical | ] eqn:Hcanonical; [ | cbn; discriminate ].
    destruct (alias_then_canonical_cases _ _ canonical Hcanonical)
      as [[Hnone _] | (alias & Halias & ->)]; [ discriminate Hnone | ].
    cbn in Halias. injection Halias as <-. cbn.
    unfold Meet_env.add_concrete_equation_on_const. cbn.
    match goal with
    | |- context [meet_head ?e ?x ?y] =>
      destruct (meet_head e x y) as [[rb | r env'] | ] eqn:Hmeet
    end; cbn; [ | | discriminate ]; intros [= <-]; [ exact I | ].
    pose proof (Hsets env a [i] _ Hmeet) as Hanswer. cbn in Hanswer.
    destruct Hanswer as [-> _]. cbn. split; [ reflexivity | exact I ].
Qed.

(* What is left of a meet of two heads of values, after the meets of
   its parts are read: the cut of the scope that was entered, and the
   test for a bottom environment. *)
Ltac read_disjunction H :=
  repeat
    (cut_entered_in H; cbn in H;
     rewrite ?add_defined_vars_empty, ?extension_of_empty_level,
       ?add_empty_extension_strict in H;
     progress
       (repeat
          match type of H with
          | context [Typing_env.is_bottom ?t] =>
            destruct (Typing_env.is_bottom t)
          end;
        cbn in H)).

(* The heads of values that the second type of a meet may have: the
   head of [any_tagged_immediate], of a set of tagged immediates, of
   one tagged immediate, of null, or of the type that the binder gives
   for a value. *)
Definition right_value_head (head2 : head_of_kind_value) : Prop :=
  head2 = any_tagged_immediate_head
  \/ (exists b : list Z, head2 = tagged_set_head b)
  \/ (exists i : Z, head2 = head_of_kind_value_tagged_immediate i)
  \/ head2 = head_of_kind_value_null
  \/ head2 = binder_value_head.

(* The meet of the head of [any_tagged_immediate] with one of these: it
   keeps the typing environment, and answers an input. *)
Lemma meet_any_tagged_immediate_head (join : join_scoped_envs)
    (choices : meet_choices) (mh : meet_expanded_head) (env env' : Meet_env.t)
    (head2 : head_of_kind_value) (r : meet_return_value head_of_kind_value) :
  right_value_head head2 ->
  meet_head_of_kind_value join choices mh env any_tagged_immediate_head head2
  = Some (Meet_result.Ok r env') ->
  Meet_env.typing_env env' = Meet_env.typing_env env
  /\ forall head : head_of_kind_value, r <> New_result head.
Proof.
  intros Hhead Hmeet.
  destruct Hhead as [-> | [[b ->] | [[i ->] | [-> | ->]]]];
    unfold any_tagged_immediate_head, tagged_set_head, naked_immediates_set,
      head_of_kind_value_tagged_immediate, head_of_kind_value_null,
      binder_value_head in Hmeet;
    cbn in Hmeet.
  all: read_disjunction Hmeet.
  all: try discriminate Hmeet.
  all: injection Hmeet as <- <-; split;
    [ reflexivity | intros head; discriminate ].
Qed.

(* The meet of the head of the type that the binder gives for a value
   with one of these: it keeps the typing environment, and answers an
   input. With itself, both alternatives of both sides are left, and
   the join is given two environments to which nothing was added. *)
Lemma meet_binder_value_head (join : join_scoped_envs)
    (choices : meet_choices) (mh : meet_expanded_head) (env env' : Meet_env.t)
    (head2 : head_of_kind_value) (r : meet_return_value head_of_kind_value) :
  joins_two_of_nothing join ->
  right_value_head head2 ->
  meet_head_of_kind_value join choices mh env binder_value_head head2
  = Some (Meet_result.Ok r env') ->
  Meet_env.typing_env env' = Meet_env.typing_env env
  /\ forall head : head_of_kind_value, r <> New_result head.
Proof.
  intros Hjoins Hhead Hmeet.
  destruct Hhead as [-> | [[b ->] | [[i ->] | [-> | ->]]]];
    unfold any_tagged_immediate_head, tagged_set_head, naked_immediates_set,
      head_of_kind_value_tagged_immediate, head_of_kind_value_null,
      binder_value_head in Hmeet;
    cbn in Hmeet.
  - read_disjunction Hmeet. all: try discriminate Hmeet.
    all: injection Hmeet as <- <-; split;
      [ reflexivity | intros head; discriminate ].
  - read_disjunction Hmeet. all: try discriminate Hmeet.
    all: injection Hmeet as <- <-; split;
      [ reflexivity | intros head; discriminate ].
  - read_disjunction Hmeet. all: try discriminate Hmeet.
    all: injection Hmeet as <- <-; split;
      [ reflexivity | intros head; discriminate ].
  - read_disjunction Hmeet. all: try discriminate Hmeet.
    all: injection Hmeet as <- <-; split;
      [ reflexivity | intros head; discriminate ].
  - match type of Hmeet with
    | context [join ?m ?s ?e ?t ?l] =>
      destruct (join m s e t l) as [result | ] eqn:Hjoin;
        [ pose proof (Hjoins m e result Hjoin) as Hresult | ]
    end; cbn in Hmeet; [ | discriminate Hmeet ].
    cut_entered_in Hmeet. cbn in Hmeet.
    rewrite ?add_defined_vars_empty in Hmeet. cbn in Hmeet.
    injection Hmeet as <- <-. split;
      [ exact Hresult | intros head; discriminate ].
Qed.

(* The meet of two types is not opened below: it is read in
   [meet_type_sets]. *)
Local Arguments Meet_env.meet_type : simpl never.

(* The meet of the head of a set of tagged immediates with the head of
   [any_tagged_immediate], of such a set, of one tagged immediate, or
   of null: it keeps the typing environment, and a new head that it
   answers is the head of a set of numbers of the first set. *)
Lemma meet_tagged_set_head (join : join_scoped_envs) (choices : meet_choices)
    (mh : meet_expanded_head) (env env' : Meet_env.t) (a : list Z)
    (head2 : head_of_kind_value) (r : meet_return_value head_of_kind_value) :
  sets_meet mh ->
  right_value_head head2 ->
  meet_head_of_kind_value join choices mh env (tagged_set_head a) head2
  = Some (Meet_result.Ok r env') ->
  Meet_env.typing_env env' = Meet_env.typing_env env
  /\ match r with
     | New_result head =>
       exists s : list Z,
         head = tagged_set_head s /\ forall i : Z, In i s -> In i a
     | Left_input | Right_input | Both_inputs => True
     end.
Proof.
  intros Hsets Hhead Hmeet.
  destruct Hhead as [-> | [[b ->] | [[i ->] | [-> | ->]]]];
    unfold any_tagged_immediate_head, tagged_set_head, naked_immediates_set,
      head_of_kind_value_tagged_immediate, head_of_kind_value_null,
      binder_value_head in Hmeet;
    cbn in Hmeet.
  - read_disjunction Hmeet. all: try discriminate Hmeet.
    all: injection Hmeet as <- <-; split; [ reflexivity | exact I ].
  - match type of Hmeet with
    | context [FlambdaMeet.meet ?m ?e ?x ?y] =>
      change (FlambdaMeet.meet m e x y) with (Meet_env.meet_type e x y m)
        in Hmeet;
      destruct (Meet_env.meet_type e x y m) as [[rb | r1 env1] | ] eqn:Hinner
    end; cbn in Hmeet; [ | | discriminate Hmeet ].
    + read_disjunction Hmeet. all: discriminate Hmeet.
    + pose proof (meet_type_sets mh _ a _ _ Hsets
                    (or_introl (ex_intro _ b eq_refl)) Hinner) as Hanswer.
      cbn in Hanswer. destruct Hanswer as [-> Hr1].
      destruct r1 as [ | | | ty]; cbn in Hmeet; read_disjunction Hmeet.
      all: try discriminate Hmeet.
      all: injection Hmeet as <- <-; split; [ reflexivity | ]; try exact I.
      destruct Hr1 as (s & -> & Hsub). exists s.
      split; [ reflexivity | exact Hsub ].
  - match type of Hmeet with
    | context [FlambdaMeet.meet ?m ?e ?x ?y] =>
      change (FlambdaMeet.meet m e x y) with (Meet_env.meet_type e x y m)
        in Hmeet;
      destruct (Meet_env.meet_type e x y m) as [[rb | r1 env1] | ] eqn:Hinner
    end; cbn in Hmeet; [ | | discriminate Hmeet ].
    + read_disjunction Hmeet. all: discriminate Hmeet.
    + pose proof (meet_type_sets mh _ a _ _ Hsets
                    (or_intror (ex_intro _ i eq_refl)) Hinner) as Hanswer.
      cbn in Hanswer. destruct Hanswer as [-> Hr1].
      destruct r1 as [ | | | ty]; cbn in Hmeet; read_disjunction Hmeet.
      all: try discriminate Hmeet.
      all: injection Hmeet as <- <-; split; [ reflexivity | ]; try exact I.
      destruct Hr1 as (s & -> & Hsub). exists s.
      split; [ reflexivity | exact Hsub ].
  - read_disjunction Hmeet. all: try discriminate Hmeet.
    all: injection Hmeet as <- <-; split; [ reflexivity | exact I ].
  - read_disjunction Hmeet. all: try discriminate Hmeet.
    all: injection Hmeet as <- <-; split; [ reflexivity | exact I ].
Qed.

(* ======================================================================== *)
(* The meet of expanded types, on the types that may be stored              *)
(* ======================================================================== *)

(* The meet of expanded types, given on its left the expansion of a
   type that may be stored, and on its right such an expansion or the
   type of a constant: it answers bottom, or it keeps the typing
   environment, and a new type that it answers may be stored. *)
Definition keeps_shapes (meet_head : meet_expanded_head) : Prop :=
  forall (env : Meet_env.t) (e1 e2 : Expanded_type.t)
    (result : Meet_result.t Expanded_type.t),
    shape e1 ->
    shape e2 \/ (exists c : const, e2 = Expanded_type.create_const c) ->
    meet_head env e1 e2 = Some result ->
    match result with
    | Meet_result.Bottom _ => True
    | Meet_result.Ok r env' =>
      Meet_env.typing_env env' = Meet_env.typing_env env
      /\ match r with
         | New_result e' => shape e'
         | Left_input | Right_input | Both_inputs => True
         end
    end.

(* The expansion of a type whose numbers are in range and that is not
   an alias. *)
Lemma shape_of_in_range (ty : flambda_type) (e : Expanded_type.t) :
  type_numbers_in_range ty ->
  get_alias_opt ty = None ->
  Expanded_type.of_non_alias_type ty = Some e ->
  shape e.
Proof.
  intros [Hstorable | (s & Hs & _)] Halias He;
    [ exists ty; split; assumption | congruence ].
Qed.

(* The simple of an alias type whose numbers are in range. *)
Lemma alias_of_in_range (ty : flambda_type) (s : simple) :
  type_numbers_in_range ty ->
  get_alias_opt ty = Some s ->
  simple_in_range s = true.
Proof.
  intros [Hstorable | (s' & Hs' & Hrange)] Halias;
    [ rewrite (storable_no_alias ty Hstorable) in Halias;
      discriminate Halias
    | congruence ].
Qed.

(* What the second expanded type may be: unknown, bottom, one of the
   heads of values above, a set of naked immediates with no relation,
   or a head of another kind. *)
Lemma right_cases (e2 : Expanded_type.t) :
  shape e2 \/ (exists c : const, e2 = Expanded_type.create_const c) ->
  settled e2
  \/ (exists head2 : head_of_kind_value,
        Expanded_type.descr e2 = Ok (Expanded_type.Head_value head2)
        /\ right_value_head head2)
  \/ (exists b : list Z,
        Expanded_type.descr e2
        = Ok (Expanded_type.Head_naked_immediate (naked_immediates_head b)))
  \/ (exists (k : naked_number_kind) (numbers : list Z),
        Expanded_type.descr e2
        = Ok (Expanded_type.Head_naked_number k numbers)).
Proof.
  intros [Hshape | (c & ->)].
  - destruct (shape_cases e2 Hshape)
      as [Hsettled | [-> | [(b & -> & _) | [(b & -> & _) | (_ & ->)]]]].
    + left. exact Hsettled.
    + right. left. eexists. split; [ reflexivity | left; reflexivity ].
    + right. right. left. exists b. reflexivity.
    + right. left. eexists.
      split; [ reflexivity | right; left; exists b; reflexivity ].
    + right. left. eexists.
      split; [ reflexivity | right; right; right; right; reflexivity ].
  - destruct c as [i | i | f | f | i | i | i | i | i | bits | bits | bits | i
                  | | k];
      cbn;
      try (right; right; right; eexists; eexists; reflexivity).
    + right. right. left. exists [i]. reflexivity.
    + right. left. eexists. split; [ reflexivity | ].
      right. right. left. exists i. reflexivity.
    + right. left. eexists.
      split; [ reflexivity | right; right; right; left; reflexivity ].
    + left. left. reflexivity.
Qed.

(* Without the flag: for any join. With the flag: for a join that
   answers the typing environment that it was given, where it is given
   two environments to which nothing was added. *)
Lemma meet_expanded_head_keeps_shapes (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) :
  (with_binder = true -> joins_two_of_nothing join) ->
  keeps_shapes (Meet.meet_expanded_head join choices fuel).
Proof.
  intros Hjoins env e1 e2 result Hshape1 Hright Hmeet.
  destruct fuel as [ | fuel]; [ discriminate Hmeet | ].
  cbn [Meet.meet_expanded_head] in Hmeet.
  unfold meet_expanded_head_step in Hmeet.
  destruct (shape_cases e1 Hshape1)
    as [[Hleft | Hleft]
       | [-> | [(a & -> & Hrange) | [(a & -> & Hrange) | (Hb & ->)]]]].
  - rewrite Hleft in Hmeet.
    destruct (Expanded_type.descr e2); cbn in Hmeet;
      injection Hmeet as <-; cbn; auto.
  - rewrite Hleft in Hmeet.
    destruct (Expanded_type.descr e2); cbn in Hmeet;
      injection Hmeet as <-; cbn; auto.
  - cbn [Expanded_type.descr Expanded_type.create_value] in Hmeet.
    destruct (right_cases e2 Hright)
      as [[Hdescr | Hdescr]
         | [(head2 & Hdescr & Hhead2) | [(b & Hdescr) | (k & ns & Hdescr)]]];
      rewrite Hdescr in Hmeet; cbn [meet_or_unknown_or_bottom] in Hmeet.
    + injection Hmeet as <-. cbn. auto.
    + injection Hmeet as <-. exact I.
    + cbn [meet_expanded_head0] in Hmeet.
      destruct (meet_head_of_kind_value join choices
                  (Meet.meet_expanded_head join choices fuel) env
                  any_tagged_immediate_head head2)
        as [[rb | r env'] | ] eqn:Hvalue; cbn in Hmeet;
        [ | | discriminate Hmeet ]; injection Hmeet as <-; [ exact I | ].
      destruct (meet_any_tagged_immediate_head _ _ _ _ _ _ _ Hhead2 Hvalue)
        as [Henv Hnew].
      destruct r as [ | | | head]; cbn; (split; [ exact Henv | ]);
        try exact I.
      exfalso. exact (Hnew head eq_refl).
    + discriminate Hmeet.
    + discriminate Hmeet.
  - cbn [Expanded_type.descr Expanded_type.create_naked_immediate] in Hmeet.
    destruct (right_cases e2 Hright)
      as [[Hdescr | Hdescr]
         | [(head2 & Hdescr & _) | [(b & Hdescr) | (k & ns & Hdescr)]]];
      rewrite Hdescr in Hmeet; cbn [meet_or_unknown_or_bottom] in Hmeet.
    + injection Hmeet as <-. cbn. auto.
    + injection Hmeet as <-. exact I.
    + discriminate Hmeet.
    + cbn [meet_expanded_head0] in Hmeet.
      destruct (meet_head_of_kind_naked_immediate choices
                  (Meet.meet_expanded_head join choices fuel) env
                  (naked_immediates_head a) (naked_immediates_head b))
        as [[rb | r env'] | ] eqn:Hsets; cbn in Hmeet;
        [ | | discriminate Hmeet ]; injection Hmeet as <-; [ exact I | ].
      pose proof (meet_naked_immediates_sets _ _ _ _ _ _ Hsets) as Hanswer.
      cbn in Hanswer. destruct Hanswer as [Henv Hr].
      destruct r as [ | | | head]; cbn;
        (split; [ rewrite Henv; reflexivity | ]); try exact I.
      destruct Hr as (s0 & -> & Hsub).
      apply shape_of_set. intros i Hin. exact (Hrange i (Hsub i Hin)).
    + discriminate Hmeet.
  - cbn [Expanded_type.descr Expanded_type.create_value] in Hmeet.
    destruct (right_cases e2 Hright)
      as [[Hdescr | Hdescr]
         | [(head2 & Hdescr & Hhead2) | [(b & Hdescr) | (k & ns & Hdescr)]]];
      rewrite Hdescr in Hmeet; cbn [meet_or_unknown_or_bottom] in Hmeet.
    + injection Hmeet as <-. cbn. auto.
    + injection Hmeet as <-. exact I.
    + cbn [meet_expanded_head0] in Hmeet.
      destruct (meet_head_of_kind_value join choices
                  (Meet.meet_expanded_head join choices fuel) env
                  (tagged_set_head a) head2)
        as [[rb | r env'] | ] eqn:Hvalue; cbn in Hmeet;
        [ | | discriminate Hmeet ]; injection Hmeet as <-; [ exact I | ].
      destruct (meet_tagged_set_head _ _ _ _ _ _ _ _
                  (meet_expanded_head_sets_meet join choices fuel) Hhead2
                  Hvalue)
        as [Henv Hr].
      destruct r as [ | | | head]; cbn; (split; [ exact Henv | ]);
        try exact I.
      destruct Hr as (s0 & -> & Hsub).
      apply shape_of_tagged_set. intros i Hin. exact (Hrange i (Hsub i Hin)).
    + discriminate Hmeet.
    + discriminate Hmeet.
  - cbn [Expanded_type.descr Expanded_type.create_value] in Hmeet.
    destruct (right_cases e2 Hright)
      as [[Hdescr | Hdescr]
         | [(head2 & Hdescr & Hhead2) | [(b & Hdescr) | (k & ns & Hdescr)]]];
      rewrite Hdescr in Hmeet; cbn [meet_or_unknown_or_bottom] in Hmeet.
    + injection Hmeet as <-. cbn. auto.
    + injection Hmeet as <-. exact I.
    + cbn [meet_expanded_head0] in Hmeet.
      destruct (meet_head_of_kind_value join choices
                  (Meet.meet_expanded_head join choices fuel) env
                  binder_value_head head2)
        as [[rb | r env'] | ] eqn:Hvalue; cbn in Hmeet;
        [ | | discriminate Hmeet ]; injection Hmeet as <-; [ exact I | ].
      destruct (meet_binder_value_head _ _ _ _ _ _ _ (Hjoins Hb) Hhead2
                  Hvalue)
        as [Henv Hnew].
      destruct r as [ | | | head]; cbn; (split; [ exact Henv | ]);
        try exact I.
      exfalso. exact (Hnew head eq_refl).
    + discriminate Hmeet.
    + discriminate Hmeet.
Qed.

(* ======================================================================== *)
(* An equation                                                              *)
(* ======================================================================== *)

Section Equation.

Variable meet_head : meet_expanded_head.
Hypothesis Hmeet_head : keeps_shapes meet_head.

(* A step answers bottom, or an environment that has the invariant. *)
Definition ranged_or_bottom (r : Or_bottom.t Meet_env.t) : Prop :=
  match r with
  | Or_bottom.Bottom => True
  | Or_bottom.Ok env' => ranged (Meet_env.typing_env env')
  end.

(* A canonical name gets a type that may be stored; if the type has one
   constant for only value, the name becomes an alias of the
   constant. *)
Lemma replace_concrete_equation_ranged (tenv tenv' : Typing_env.t)
    (n : name) (ty : flambda_type) :
  ranged tenv ->
  is_canonical (Typing_env.aliases tenv) (simple_of_name n) ->
  storable ty ->
  Meet_env.replace_concrete_equation tenv n ty = Some tenv' ->
  ranged tenv'.
Proof.
  intros Hranged Hcanonical Hty.
  unfold Meet_env.replace_concrete_equation.
  destruct (must_be_singleton ty) as [[c | ] | ] eqn:Hsingle;
    cbv beta iota; [ | | discriminate ].
  - destruct (Typing_env.add_alias tenv (simple_of_name n) (Const c))
      as [[ | result | ] | ] eqn:Hadd; cbv beta iota; try discriminate.
    destruct (name_eqb (Typing_env.demoted_name result) n
              && simple_equal (Typing_env.canonical_element result)
                   (Const c)); [ | discriminate ].
    intros [= <-].
    destruct (add_alias_ranged tenv (simple_of_name n) (Const c) result
                Hranged Hcanonical eq_refl (simple_of_name_in_range n)
                (singleton_in_range ty c Hty Hsingle)
                ltac:(destruct n; discriminate) Hadd)
      as (Hranged' & Hdemoted & _ & _ & Hkept).
    exact (replace_demoted_ranged _ _ _ Hranged' Hdemoted
             (alias_in_range _ _ Hkept)).
  - destruct (get_alias_opt ty); [ discriminate | ].
    intros [= <-]. exact (replace_storable_ranged tenv n ty Hranged Hty).
Qed.

(* A canonical name is its own canonical element. *)
Lemma canonical_name_is_itself (tenv : Typing_env.t) (n : name) :
  is_canonical (Typing_env.aliases tenv) (simple_of_name n) ->
  simple_equal
    (Typing_env.get_canonical_simple_ignoring_name_mode tenv
       (simple_of_name n))
    (simple_of_name n)
  = true.
Proof.
  intros Hcanonical. apply simple_equal_decides_equality.
  unfold is_canonical in Hcanonical.
  destruct n as [x | sym];
    cbn [simple_of_name Typing_env.get_canonical_simple_ignoring_name_mode];
    unfold Aliases.get_canonical_ignoring_name_mode; cbv zeta;
    cbn [simple_of_name] in Hcanonical |- *; rewrite Hcanonical;
    reflexivity.
Qed.

(* The name is canonical still after the meet, which keeps the typing
   environment, so the recursive call [again] is not made. *)
Lemma concrete_equation_on_canonical_name_ranged
    (again : Meet_env.add_to_canonical) (env : Meet_env.t)
    (n : name) (e : Expanded_type.t) (r : Or_bottom.t Meet_env.t) :
  ranged (Meet_env.typing_env env) ->
  is_canonical (Typing_env.aliases (Meet_env.typing_env env))
    (simple_of_name n) ->
  shape e ->
  Meet_env.add_concrete_equation_on_canonical_name_with again true env n e
    meet_head
  = Some r ->
  ranged_or_bottom r.
Proof.
  intros Hranged Hcanonical Hshape.
  unfold Meet_env.add_concrete_equation_on_canonical_name_with. cbv zeta.
  destruct (Typing_env.find (Meet_env.typing_env env) n
              (Some (Expanded_type.kind e)))
    as [existing | ] eqn:Hfind; cbv beta iota; [ | discriminate ].
  destruct (Expanded_type.of_non_alias_type existing) as [e2 | ] eqn:He2;
    cbv beta iota; [ | discriminate ].
  assert (Hshape2 : shape e2).
  { exists existing. split; [ | exact He2 ].
    exact (proj2 (proj2 (proj2 Hranged) n _ existing Hfind) Hcanonical). }
  destruct (meet_head env e e2) as [[rb | r1 env1] | ] eqn:Hmeet;
    cbv beta iota; [ | | discriminate ].
  - intros [= <-]. exact I.
  - destruct (Hmeet_head env e e2 _ Hshape (or_introl Hshape2) Hmeet)
      as [Henv Hnew].
    assert (Hranged1 : ranged (Meet_env.typing_env env1))
      by (rewrite Henv; exact Hranged).
    assert (Hcanonical1 :
      is_canonical (Typing_env.aliases (Meet_env.typing_env env1))
        (simple_of_name n))
      by (rewrite Henv; exact Hcanonical).
    destruct r1 as [ | | | e'].
    + unfold Meet_env.record_result. cbv zeta.
      rewrite (canonical_name_is_itself _ n Hcanonical1).
      destruct (Meet_env.replace_concrete_equation (Meet_env.typing_env env1)
                  n (Expanded_type.to_type e))
        as [tenv' | ] eqn:Hreplace; cbv beta iota; [ | discriminate ].
      intros [= <-].
      exact (replace_concrete_equation_ranged _ tenv' n _ Hranged1
               Hcanonical1 (to_type_storable e Hshape) Hreplace).
    + intros [= <-]. exact Hranged1.
    + intros [= <-]. exact Hranged1.
    + unfold Meet_env.record_result. cbv zeta.
      rewrite (canonical_name_is_itself _ n Hcanonical1).
      destruct (Meet_env.replace_concrete_equation (Meet_env.typing_env env1)
                  n (Expanded_type.to_type e'))
        as [tenv' | ] eqn:Hreplace; cbv beta iota; [ | discriminate ].
      intros [= <-].
      exact (replace_concrete_equation_ranged _ tenv' n _ Hranged1
               Hcanonical1 (to_type_storable e' Hnew) Hreplace).
Qed.

Lemma equation_on_canonical_name_ranged
    (again : Meet_env.add_to_canonical) (env : Meet_env.t) (n : name)
    (e : Expanded_type.t) (r : Or_bottom.t Meet_env.t) :
  ranged (Meet_env.typing_env env) ->
  is_canonical (Typing_env.aliases (Meet_env.typing_env env))
    (simple_of_name n) ->
  shape e ->
  Meet_env.add_or_delay_concrete_equation_on_canonical_name_with again true
    env n e meet_head
  = Some r ->
  ranged_or_bottom r.
Proof.
  intros Hranged Hcanonical Hshape.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name_with.
  destruct (Keyed.among name_eqb n (Meet_env.adding_equations_for_names env)).
  - intros [= <-]. exact Hranged.
  - unfold Meet_env.adding_equation_for_name. cbv zeta.
    match goal with
    | |- match ?step with _ => _ end = _ -> _ =>
      destruct step as [[env1 | ] | ] eqn:Hstep
    end; cbv beta iota; [ | | discriminate ]; intros [= <-]; [ | exact I ].
    refine (concrete_equation_on_canonical_name_ranged again _ n e _ _ _
              Hshape Hstep);
      [ exact Hranged | exact Hcanonical ].
Qed.

Lemma equation_on_canonical_ranged (env : Meet_env.t) (s : simple)
    (e : Expanded_type.t) (r : Or_bottom.t Meet_env.t) :
  ranged (Meet_env.typing_env env) ->
  is_canonical (Typing_env.aliases (Meet_env.typing_env env)) s ->
  shape e ->
  Meet_env.add_or_delay_concrete_equation_on_canonical true env s e meet_head
  = Some r ->
  ranged_or_bottom r.
Proof.
  intros Hranged Hcanonical Hshape.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical.
  cbn [Meet_env.add_or_delay_concrete_equation_on_canonical_fuel].
  cbv zeta. destruct s as [x | sym | c].
  - exact (equation_on_canonical_name_ranged _ env (Name_var x) e r Hranged
             Hcanonical Hshape).
  - exact (equation_on_canonical_name_ranged _ env (Name_symbol sym) e r
             Hranged Hcanonical Hshape).
  - unfold Meet_env.add_concrete_equation_on_const.
    destruct (meet_head env e (Expanded_type.create_const c))
      as [[rb | r1 env1] | ] eqn:Hmeet;
      cbv beta iota; [ | | discriminate ]; intros [= <-]; [ exact I | ].
    destruct (Hmeet_head env e _ _ Hshape
                (or_intror (ex_intro _ c eq_refl)) Hmeet)
      as [Henv _].
    unfold ranged_or_bottom. rewrite Henv. exact Hranged.
Qed.

(* A name that was canonical, and whose type may be stored, is demoted:
   it gets the alias type, and the type that it had goes to the
   canonical element. *)
Lemma record_demotion_ranged (env : Meet_env.t) (kind : flambda_kind)
    (demoted : name) (canonical : simple) (r : Or_bottom.t Meet_env.t) :
  ranged (Meet_env.typing_env env) ->
  ~ is_canonical (Typing_env.aliases (Meet_env.typing_env env))
      (simple_of_name demoted) ->
  is_canonical (Typing_env.aliases (Meet_env.typing_env env)) canonical ->
  simple_in_range canonical = true ->
  (forall ty : flambda_type,
     Typing_env.find (Meet_env.typing_env env) demoted (Some kind) = Some ty ->
     storable ty) ->
  Meet_env.record_demotion true env kind demoted canonical meet_head
  = Some r ->
  ranged_or_bottom r.
Proof.
  intros Hranged Hdemoted Hcanonical Hin_range Hfound.
  unfold Meet_env.record_demotion. cbv zeta.
  destruct (Typing_env.find (Meet_env.typing_env env) demoted (Some kind))
    as [ty | ]; cbv beta iota; [ | discriminate ].
  pose proof (Hfound ty eq_refl) as Hty.
  unfold expand_head0. rewrite (storable_no_alias ty Hty).
  destruct (Expanded_type.of_non_alias_type ty) as [e | ] eqn:He;
    cbv beta iota; [ | discriminate ].
  apply equation_on_canonical_ranged.
  - exact (replace_demoted_ranged _ _ _ Hranged Hdemoted
             (alias_in_range kind canonical Hin_range)).
  - cbn [Meet_env.typing_env Meet_env.map_typing_env Meet_env.with_typing_env].
    rewrite replace_equation_aliases. exact Hcanonical.
  - exists ty. split; [ exact Hty | exact He ].
Qed.

(* Two canonical elements in range are made aliases. *)
Lemma alias_between_canonicals_ranged (env : Meet_env.t)
    (kind : flambda_kind) (c1 c2 : simple) (r : Or_bottom.t Meet_env.t) :
  ranged (Meet_env.typing_env env) ->
  is_canonical (Typing_env.aliases (Meet_env.typing_env env)) c1 ->
  is_canonical (Typing_env.aliases (Meet_env.typing_env env)) c2 ->
  simple_in_range c1 = true ->
  simple_in_range c2 = true ->
  Meet_env.add_alias_between_canonicals true env kind c1 c2 meet_head
  = Some r ->
  ranged_or_bottom r.
Proof.
  intros Hranged Hc1 Hc2 Hrange1 Hrange2.
  unfold Meet_env.add_alias_between_canonicals.
  destruct (simple_equal c1 c2) eqn:Hequal.
  - intros [= <-]. exact Hranged.
  - assert (Hne : c1 <> c2).
    { intros Heq. apply simple_equal_decides_equality in Heq. congruence. }
    destruct (Typing_env.add_alias (Meet_env.typing_env env) c1 c2)
      as [[ | result | ] | ] eqn:Hadd; cbv beta iota; [ | | | discriminate ].
    + intros [= <-]. exact Hranged.
    + destruct (add_alias_ranged _ c1 c2 result Hranged Hc1 Hc2 Hrange1
                  Hrange2 Hne Hadd)
        as (Hranged' & Hdemoted & Hkept & Hname & Hkept_range).
      apply record_demotion_ranged;
        cbn [Meet_env.typing_env Meet_env.with_typing_env];
        [ exact Hranged' | exact Hdemoted | exact Hkept | exact Hkept_range
        | ].
      intros ty Hfind.
      destruct (add_alias_cases _ c1 c2 result Hadd) as (added & _ & ->).
      apply (proj2 (proj2 (proj2 Hranged) (Aliases.demoted_name added)
                      (Some kind) ty Hfind)).
      destruct Hname as [Hname | Hname]; cbn in Hname; rewrite Hname;
        assumption.
    + intros [= <-]. exact I.
Qed.

(* The equation of a type whose numbers are in range, on a name. *)
Lemma add_equation_answer (te te' : Typing_env.t) (n : name)
    (t : flambda_type) :
  ranged te ->
  type_numbers_in_range t ->
  Meet_env.use_meet_env te
    (fun env => Meet_env.add_equation env n t meet_head)
  = Some te' ->
  ranged te'.
Proof.
  intros Hranged Htype.
  pose proof Hranged as (Hconsistent & Hconstants & Hfound).
  unfold Meet_env.use_meet_env, Meet_env.final_typing_env,
    Meet_env.add_equation, Meet_env.bottom_on_exception,
    Meet_env.add_equation0, Meet_env.add_equation_on_simple0.
  destruct (get_alias_opt t) as [s | ] eqn:Halias.
  - assert (Hs : simple_in_range s = true).
    { destruct Htype as [Hstorable | (s' & Hs' & Hrange)].
      - rewrite (storable_no_alias t Hstorable) in Halias.
        discriminate Halias.
      - congruence. }
    rewrite !canonical_simple_eq.
    cbn [Meet_env.typing_env Meet_env.create].
    destruct (Meet_env.add_alias_between_canonicals true (Meet_env.create te)
                (kind t) _ _ meet_head)
      as [[env' | ] | ] eqn:Hstep; cbn [option_map]; [ | | discriminate ];
      intros [= <-].
    + exact (alias_between_canonicals_ranged (Meet_env.create te) (kind t) _
               _ _ Hranged (canonical_element_canonical _ _ Hconsistent)
               (canonical_element_canonical _ _ Hconsistent)
               (canonical_in_range _ _ Hconstants
                  (simple_of_name_in_range n))
               (canonical_in_range _ _ Hconstants Hs) Hstep).
    + exact (make_bottom_ranged te Hranged).
  - assert (Hstorable : storable t).
    { destruct Htype as [Hstorable | (s' & Hs' & _)];
        [ exact Hstorable | congruence ]. }
    destruct (Expanded_type.of_non_alias_type t) as [e | ] eqn:He;
      cbv beta iota; [ | discriminate ].
    unfold Meet_env.add_concrete_equation_on_simple. cbv zeta.
    rewrite canonical_simple_eq.
    cbn [Meet_env.typing_env Meet_env.create].
    destruct (Meet_env.add_or_delay_concrete_equation_on_canonical true
                (Meet_env.create te) _ e meet_head)
      as [[env' | ] | ] eqn:Hstep; cbn [option_map]; [ | | discriminate ];
      intros [= <-].
    + exact (equation_on_canonical_ranged (Meet_env.create te) _ e _ Hranged
               (canonical_element_canonical _ _ Hconsistent)
               (ex_intro _ t (conj Hstorable He)) Hstep).
    + exact (make_bottom_ranged te Hranged).
Qed.

(* The meet of two types whose numbers are in range, where it answers
   an environment: the environment has the invariant, and a new type
   that is answered may be stored. *)
Lemma meet_answer (env env' : Meet_env.t) (t1 t2 : flambda_type)
    (r : meet_return_value Expanded_type.t) :
  ranged (Meet_env.typing_env env) ->
  type_numbers_in_range t1 ->
  type_numbers_in_range t2 ->
  Meet_env.meet env t1 t2 meet_head = Some (Meet_result.Ok r env') ->
  ranged (Meet_env.typing_env env')
  /\ match r with
     | New_result e => shape e
     | Left_input | Right_input | Both_inputs => True
     end.
Proof.
  intros Hranged Ht1 Ht2.
  pose proof Hranged as (Hconsistent & Hconstants & _).
  unfold Meet_env.meet.
  destruct (negb (kind_eqb (kind t1) (kind t2))); [ discriminate | ].
  cbv zeta.
  destruct (Typing_env.get_alias_then_canonical_simple_exn
              (Meet_env.typing_env env) (Some Name_mode.in_types) None t1)
    as [simple1 | ] eqn:Hsimple1; cbv beta iota; [ | discriminate ].
  destruct (Typing_env.get_alias_then_canonical_simple_exn
              (Meet_env.typing_env env) (Some Name_mode.in_types) None t2)
    as [simple2 | ] eqn:Hsimple2; cbv beta iota; [ | discriminate ].
  destruct (alias_then_canonical_cases _ _ simple1 Hsimple1)
    as [[Halias1 ->] | (a1 & Halias1 & ->)];
    destruct (alias_then_canonical_cases _ _ simple2 Hsimple2)
      as [[Halias2 ->] | (a2 & Halias2 & ->)];
    cbv beta iota.
  - rewrite (expand_head0_concrete _ t1 Halias1),
      (expand_head0_concrete _ t2 Halias2).
    destruct (Expanded_type.of_non_alias_type t1) as [e1 | ] eqn:He1;
      cbv beta iota; [ | discriminate ].
    destruct (Expanded_type.of_non_alias_type t2) as [e2 | ] eqn:He2;
      cbv beta iota; [ | discriminate ].
    intros Hmeet.
    destruct (Hmeet_head env e1 e2 _ (shape_of_in_range t1 e1 Ht1 Halias1 He1)
                (or_introl (shape_of_in_range t2 e2 Ht2 Halias2 He2)) Hmeet)
      as [Henv Hnew].
    split; [ rewrite Henv; exact Hranged | exact Hnew ].
  - rewrite (expand_head0_concrete _ t1 Halias1).
    destruct (Expanded_type.of_non_alias_type t1) as [e1 | ] eqn:He1;
      cbv beta iota; [ | discriminate ].
    rewrite canonical_simple_eq.
    destruct (Meet_env.add_or_delay_concrete_equation_on_canonical true env
                _ e1 meet_head)
      as [[env1 | ] | ] eqn:Hstep; cbv beta iota;
      [ | discriminate | discriminate ].
    intros [= <- <-]. split; [ | exact I ].
    exact (equation_on_canonical_ranged env _ e1 _ Hranged
             (canonical_element_canonical _ _ Hconsistent)
             (shape_of_in_range t1 e1 Ht1 Halias1 He1) Hstep).
  - rewrite (expand_head0_concrete _ t2 Halias2).
    destruct (Expanded_type.of_non_alias_type t2) as [e2 | ] eqn:He2;
      cbv beta iota; [ | discriminate ].
    rewrite canonical_simple_eq.
    destruct (Meet_env.add_or_delay_concrete_equation_on_canonical true env
                _ e2 meet_head)
      as [[env1 | ] | ] eqn:Hstep; cbv beta iota;
      [ | discriminate | discriminate ].
    intros [= <- <-]. split; [ | exact I ].
    exact (equation_on_canonical_ranged env _ e2 _ Hranged
             (canonical_element_canonical _ _ Hconsistent)
             (shape_of_in_range t2 e2 Ht2 Halias2 He2) Hstep).
  - rewrite !canonical_simple_eq.
    destruct (Meet_env.add_alias_between_canonicals true env (kind t1) _ _
                meet_head)
      as [[env1 | ] | ] eqn:Hstep; cbv beta iota;
      [ | discriminate | discriminate ].
    intros [= <- <-]. split; [ | exact I ].
    exact (alias_between_canonicals_ranged env (kind t1) _ _ _ Hranged
             (canonical_element_canonical _ _ Hconsistent)
             (canonical_element_canonical _ _ Hconsistent)
             (canonical_in_range _ _ Hconstants
                (alias_of_in_range t1 a1 Ht1 Halias1))
             (canonical_in_range _ _ Hconstants
                (alias_of_in_range t2 a2 Ht2 Halias2))
             Hstep).
Qed.

End Equation.

(* [Typing_env.add_equation] of the model. Without the flag: for any
   join, choices and fuel of the meet. *)
Theorem add_equation_numbers_in_range (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (te te' : Typing_env.t) (n : name)
    (t : flambda_type) :
  (with_binder = true -> joins_two_of_nothing join) ->
  aliases_consistent (Typing_env.aliases te) ->
  env_numbers_in_range te ->
  type_numbers_in_range t ->
  Flambda2_types.add_equation join choices fuel te n t = Some te' ->
  env_numbers_in_range te'.
Proof.
  intros Hjoins Hconsistent Henv Htype Hadd.
  exact (proj2
           (add_equation_answer (Meet.meet_expanded_head join choices fuel)
              (meet_expanded_head_keeps_shapes join choices fuel Hjoins) te
              te' n t (conj Hconsistent Henv) Htype Hadd)).
Qed.

(* [Meet.meet] of the model, where it answers a type and an
   environment: both have their numbers in range. The type answered is
   one of the two given, or a type that may be stored. *)
Theorem meet_numbers_in_range (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (te te' : Typing_env.t)
    (t1 t2 t : flambda_type) :
  (with_binder = true -> joins_two_of_nothing join) ->
  aliases_consistent (Typing_env.aliases te) ->
  env_numbers_in_range te ->
  type_numbers_in_range t1 ->
  type_numbers_in_range t2 ->
  Meet.meet join choices fuel te t1 t2 = Some (Or_bottom.Ok (t, te')) ->
  env_numbers_in_range te' /\ type_numbers_in_range t.
Proof.
  intros Hjoins Hconsistent Henv Ht1 Ht2. unfold Meet.meet.
  destruct (Typing_env.is_bottom te); [ discriminate | ].
  unfold Meet_env.meet_type.
  destruct (Meet_env.meet (Meet_env.create te) t1 t2
              (Meet.meet_expanded_head join choices fuel))
    as [[rb | r env'] | ] eqn:Hmeet;
    [ cbn; discriminate | | cbn; discriminate ].
  destruct (meet_answer _
              (meet_expanded_head_keeps_shapes join choices fuel Hjoins)
              (Meet_env.create te) env' t1 t2 r (conj Hconsistent Henv) Ht1
              Ht2 Hmeet)
    as [Hranged Hnew].
  destruct r as [ | | | e]; cbn.
  all:
    match goal with
    | |- context [is_obviously_bottom ?x] =>
      destruct (is_obviously_bottom x)
    end; [ discriminate | ].
  all: intros [= <- <-]; split; [ exact (proj2 Hranged) | ].
  - exact Ht1.
  - exact Ht2.
  - exact Ht1.
  - left. exact (to_type_storable e Hnew).
Qed.

(* ======================================================================== *)
(* The simple answered                                                      *)
(* ======================================================================== *)

(* The canonical element at a name mode of a simple in range is in
   range: it is the canonical element, or a name. *)
Lemma canonical_at_mode_in_range {A : Type}
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (aliases : Aliases.t) (element : simple)
    (elt_name_mode min_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t) (answer : simple) :
  canonical_constants_in_range aliases ->
  simple_in_range element = true ->
  Aliases.get_canonical_element_exn binding_time_resolver
    binding_times_and_modes aliases element elt_name_mode min_name_mode
    min_binding_time
  = Some answer ->
  simple_in_range answer = true.
Proof.
  intros Hconstants Helement. rewrite get_canonical_element_exn_eq.
  destruct (name_mode_at_least_b _ _).
  - intros [= <-]. exact (canonical_in_range aliases element Hconstants
                            Helement).
  - intros Hfind.
    destruct (find_earliest_alias_some _ _ _ _ _ _ _ Hfind)
      as (n & order & -> & _).
    apply simple_of_name_in_range.
Qed.

Theorem type_simple_in_term_in_range (te : Typing_env.t)
    (mode : option Name_mode.t) (s c : simple) (t : flambda_type) :
  env_numbers_in_range te ->
  simple_in_range s = true ->
  Typing_env.type_simple_in_term_exn te mode s = Some (Some (t, c)) ->
  simple_in_range c = true.
Proof.
  intros (Hconstants & _) Hs.
  unfold Typing_env.type_simple_in_term_exn.
  destruct (match s with
            | Const const =>
              Some (type_for_const const, Binding_time.With_name_mode.consts)
            | Var x =>
              Typing_env.find_with_binding_time_and_mode te (Name_var x) None
            | Symbol sym =>
              Typing_env.find_with_binding_time_and_mode te (Name_symbol sym)
                None
            end) as [[ty' binding_time_and_mode] | ];
    [ | discriminate ].
  destruct (Aliases.get_canonical_element_exn _ _ _ _ _ _ _) as [alias | ]
    eqn:Halias; [ | discriminate ].
  intros [= _ <-].
  exact (canonical_at_mode_in_range _ _ _ _ _ _ _ _ Hconstants Hs Halias).
Qed.

Theorem get_canonical_simple_in_range (te : Typing_env.t)
    (min_name_mode name_mode_of_existing_simple : option Name_mode.t)
    (s c : simple) :
  env_numbers_in_range te ->
  simple_in_range s = true ->
  Typing_env.get_canonical_simple_exn te min_name_mode
    name_mode_of_existing_simple s
  = Some (Some c) ->
  simple_in_range c = true.
Proof.
  intros (Hconstants & _) Hs.
  unfold Typing_env.get_canonical_simple_exn.
  match goal with
  | |- match ?mode with _ => _ end = _ -> _ =>
    destruct mode as [name_mode_simple | ]
  end; [ | discriminate ].
  cbv zeta. intros [= Hcanonical].
  exact (canonical_at_mode_in_range _ _ _ _ _ _ _ _ Hconstants Hs
           Hcanonical).
Qed.

(* ======================================================================== *)
(* The provers of the tagged immediates                                     *)
(* ======================================================================== *)

(* An alias type has no expansion of its own. *)
Lemma alias_not_expanded (ty : flambda_type) (s : simple) :
  get_alias_opt ty = Some s -> Expanded_type.of_non_alias_type ty = None.
Proof.
  destruct ty as [d | d | k d | d | d]; destruct d as [ | [h | s'] | ];
    cbn; intros Halias; try discriminate Halias; reflexivity.
Qed.

(* The expansion of a type that the environment answers for a name. *)
Lemma found_expanded (te : Typing_env.t) (n : name)
    (k : option flambda_kind) (ty : flambda_type) (e : Expanded_type.t) :
  env_numbers_in_range te ->
  Typing_env.find te n k = Some ty ->
  Expanded_type.of_non_alias_type ty = Some e ->
  shape e.
Proof.
  intros (_ & Hfound) Hfind He.
  destruct (Hfound n k ty Hfind) as [Hty _].
  destruct (get_alias_opt ty) as [s | ] eqn:Halias.
  - rewrite (alias_not_expanded ty s Halias) in He. discriminate He.
  - exact (shape_of_in_range ty e Hty Halias He).
Qed.

(* The expansion of the head of a type whose numbers are in range, in
   an environment whose numbers are in range: the expansion of a type
   that may be stored, or the head of a constant in range. *)
Lemma expand_head_in_range (te : Typing_env.t) (ty : flambda_type)
    (e : Expanded_type.t) :
  env_numbers_in_range te ->
  type_numbers_in_range ty ->
  expand_head te ty = Some e ->
  shape e
  \/ exists c : const,
       e = Expanded_type.create_const c /\ const_in_range c = true.
Proof.
  intros Henv Hty. unfold expand_head.
  destruct (get_alias_opt ty) as [s | ] eqn:Halias.
  - cbv zeta.
    destruct (Typing_env.get_canonical_simple_exn te
                (Some Name_mode.in_types) None s)
      as [[canonical | ] | ] eqn:Hcanonical; [ | | discriminate ].
    + pose proof (get_canonical_simple_in_range te _ _ s canonical Henv
                    (alias_of_in_range ty s Hty Halias) Hcanonical)
        as Hc.
      unfold expand_head_of_alias_type.
      destruct canonical as [x | sym | c].
      * destruct (Typing_env.find te (Name_var x) (Some (kind ty)))
          as [ty' | ] eqn:Hfind; [ | discriminate ].
        intros He. left.
        exact (found_expanded te (Name_var x) _ ty' e Henv Hfind He).
      * destruct (Typing_env.find te (Name_symbol sym) (Some (kind ty)))
          as [ty' | ] eqn:Hfind; [ | discriminate ].
        intros He. left.
        exact (found_expanded te (Name_symbol sym) _ ty' e Henv Hfind He).
      * intros [= <-]. right. exists c. split; [ reflexivity | exact Hc ].
    + intros He. left. exists (unknown (kind ty)). split; [ | exact He ].
      left. left. apply obviously_unknown_unknown.
  - intros He. left. exact (shape_of_in_range ty e Hty Halias He).
Qed.

(* A set of naked immediates in range may be stored. *)
Lemma set_in_range (imms : list Z) :
  immediates_in_range imms ->
  type_numbers_in_range (naked_immediates_set imms).
Proof.
  intros Hrange. left. right. right. left. exists imms.
  split; [ reflexivity | exact Hrange ].
Qed.

(* Each number of a set that the prover of the naked immediates answers
   is in range. *)
Lemma prove_naked_immediates_in_range (te : Typing_env.t)
    (ty : flambda_type) (imms : list Z) :
  env_numbers_in_range te ->
  type_numbers_in_range ty ->
  Provers.prove_naked_immediates_generic te ty
  = Some (Generic_proof.Proved imms) ->
  immediates_in_range imms.
Proof.
  intros Henv Hty.
  unfold Provers.prove_naked_immediates_generic, Provers.expand_head,
    Provers.wrong_kind.
  destruct (expand_head te ty) as [e | ] eqn:He; [ | discriminate ].
  destruct (expand_head_in_range te ty e Henv Hty He)
    as [Hshape | (c & -> & Hc)].
  - destruct (shape_cases e Hshape)
      as [Hsettled
         | [-> | [(set & -> & Hset) | [(set & -> & _) | (_ & ->)]]]].
    + destruct e as [k d]. unfold settled in Hsettled. cbn in Hsettled.
      destruct Hsettled as [-> | ->]; destruct k as [ | [] | | ]; cbn;
        discriminate.
    + cbn. discriminate.
    + cbn. unfold Provers.these_immediates.
      destruct (Keyed.is_empty set); [ discriminate | ].
      intros [= <-]. exact Hset.
    + cbn. discriminate.
    + cbn. discriminate.
  - destruct c as [i | i | f | f | i | i | i | i | i | bits | bits | bits | i
                  | | k];
      cbn; try discriminate.
    + intros [= <-]. intros j [<- | []]. exact Hc.
    + destruct k as [ | [] | | ]; cbn; discriminate.
Qed.

Local Arguments Provers.prove_naked_immediates_generic : simpl never.

(* [Provers.meet_equals_tagged_immediates] of the model: each number of
   a set that it answers is in range. For any flag. *)
Theorem meet_equals_tagged_immediates_in_range (te : Typing_env.t)
    (ty : flambda_type) (imms : list Z) :
  env_numbers_in_range te ->
  type_numbers_in_range ty ->
  Provers.meet_equals_tagged_immediates te ty
  = Some (Meet_shortcut.Known_result imms) ->
  immediates_in_range imms.
Proof.
  intros Henv Hty.
  unfold Provers.meet_equals_tagged_immediates, Provers.gen_value_to_meet,
    Provers.expand_head, Provers.wrong_kind.
  destruct (expand_head te ty) as [e | ] eqn:He; [ | discriminate ].
  destruct (expand_head_in_range te ty e Henv Hty He)
    as [Hshape | (c & -> & Hc)].
  - destruct (shape_cases e Hshape)
      as [Hsettled
         | [-> | [(set & -> & _) | [(set & -> & Hset) | (_ & ->)]]]].
    + destruct e as [k d]. unfold settled in Hsettled. cbn in Hsettled.
      destruct Hsettled as [-> | ->]; destruct k as [ | [] | | ]; cbn;
        discriminate.
    + cbn. discriminate.
    + cbn. discriminate.
    + cbn.
      match goal with
      | |- context [Provers.prove_naked_immediates_generic te ?t] =>
        destruct (Provers.prove_naked_immediates_generic te t)
          as [[proved | | ] | ] eqn:Hproved
      end;
        cbn; try discriminate.
      intros [= <-].
      exact (prove_naked_immediates_in_range te _ proved Henv
               (set_in_range set Hset) Hproved).
    + cbn. discriminate.
  - destruct c as [i | i | f | f | i | i | i | i | i | bits | bits | bits | i
                  | | k];
      cbn; try discriminate.
    + match goal with
      | |- context [Provers.prove_naked_immediates_generic te ?t] =>
        destruct (Provers.prove_naked_immediates_generic te t)
          as [[proved | | ] | ] eqn:Hproved
      end;
        cbn; try discriminate.
      intros [= <-].
      exact (prove_naked_immediates_in_range te _ proved Henv
               (alias_in_range (Naked_number Kind_naked_immediate)
                  (Const (Naked_immediate i)) Hc)
               Hproved).
    + destruct k as [ | [] | | ]; cbn; discriminate.
Qed.

(* [Provers.prove_equals_tagged_immediates] of the model: each number
   of a set that it answers is in range. For any flag. *)
Theorem prove_equals_tagged_immediates_in_range (te : Typing_env.t)
    (ty : flambda_type) (imms : list Z) :
  env_numbers_in_range te ->
  type_numbers_in_range ty ->
  Provers.prove_equals_tagged_immediates te ty
  = Some (Proof_of_property.Proved imms) ->
  immediates_in_range imms.
Proof.
  intros Henv Hty.
  unfold Provers.prove_equals_tagged_immediates, Provers.gen_value_to_proof,
    Provers.expand_head, Provers.wrong_kind.
  destruct (expand_head te ty) as [e | ] eqn:He; [ | discriminate ].
  destruct (expand_head_in_range te ty e Henv Hty He)
    as [Hshape | (c & -> & Hc)].
  - destruct (shape_cases e Hshape)
      as [Hsettled
         | [-> | [(set & -> & _) | [(set & -> & Hset) | (_ & ->)]]]].
    + destruct e as [k d]. unfold settled in Hsettled. cbn in Hsettled.
      destruct Hsettled as [-> | ->]; destruct k as [ | [] | | ]; cbn;
        discriminate.
    + cbn. discriminate.
    + cbn. discriminate.
    + cbn.
      match goal with
      | |- context [Provers.prove_naked_immediates_generic te ?t] =>
        destruct (Provers.prove_naked_immediates_generic te t)
          as [[proved | | ] | ] eqn:Hproved
      end;
        cbn; try discriminate.
      * intros [= <-].
        exact (prove_naked_immediates_in_range te _ proved Henv
                 (set_in_range set Hset) Hproved).
      * intros [= <-]. intros j [].
    + cbn. discriminate.
  - destruct c as [i | i | f | f | i | i | i | i | i | bits | bits | bits | i
                  | | k];
      cbn; try discriminate.
    + match goal with
      | |- context [Provers.prove_naked_immediates_generic te ?t] =>
        destruct (Provers.prove_naked_immediates_generic te t)
          as [[proved | | ] | ] eqn:Hproved
      end;
        cbn; try discriminate.
      intros [= <-].
      exact (prove_naked_immediates_in_range te _ proved Henv
               (alias_in_range (Naked_number Kind_naked_immediate)
                  (Const (Naked_immediate i)) Hc)
               Hproved).
    + destruct k as [ | [] | | ]; cbn; discriminate.
Qed.

(* ======================================================================== *)
(* The creators                                                             *)
(* ======================================================================== *)

Theorem alias_type_of_numbers_in_range (k : flambda_kind) (s : simple) :
  simple_in_range s = true ->
  type_numbers_in_range (alias_type_of k s).
Proof.
  intros Hs. right. exists s. split; [ | exact Hs ].
  destruct k as [ | [] | | ]; reflexivity.
Qed.

Theorem unknown_numbers_in_range (k : flambda_kind) :
  type_numbers_in_range (unknown k).
Proof. left. left. left. apply obviously_unknown_unknown. Qed.

Theorem bottom_numbers_in_range (k : flambda_kind) :
  type_numbers_in_range (bottom k).
Proof. left. left. right. apply obviously_bottom_bottom. Qed.

(* The type that a binder gives, at a kind that is not the kind of
   values, is the unknown type. *)
Theorem unknown_with_subkind_numbers_in_range (k : flambda_kind) :
  k <> Value ->
  type_numbers_in_range (unknown_with_subkind k).
Proof.
  intros Hk. destruct k as [ | number | | ]; [ contradiction | | | ];
    apply unknown_numbers_in_range.
Qed.

Theorem this_tagged_immediate_numbers_in_range (i : Z) :
  simple_in_range (Const (Tagged_immediate i)) = true ->
  type_numbers_in_range (this_tagged_immediate i).
Proof. apply alias_type_of_numbers_in_range. Qed.

Theorem this_naked_immediate_numbers_in_range (i : Z) :
  simple_in_range (Const (Naked_immediate i)) = true ->
  type_numbers_in_range (this_naked_immediate i).
Proof. apply alias_type_of_numbers_in_range. Qed.

Theorem any_tagged_immediate_numbers_in_range :
  type_numbers_in_range any_tagged_immediate.
Proof. left. right. left. reflexivity. Qed.

Theorem these_naked_immediates_numbers_in_range (imms : list Z) :
  (forall i : Z,
     In i imms -> simple_in_range (Const (Naked_immediate i)) = true) ->
  type_numbers_in_range (these_naked_immediates imms).
Proof.
  intros Hrange. destruct imms as [ | i [ | j rest]].
  - apply bottom_numbers_in_range.
  - apply this_naked_immediate_numbers_in_range. apply Hrange. left.
    reflexivity.
  - left. right. right. left. exists (i :: j :: rest).
    split; [ reflexivity | exact Hrange ].
Qed.

(* A list of two tagged immediates or more makes the fifth type that
   may be stored. *)
Theorem these_tagged_immediates_numbers_in_range (imms : list Z) :
  (forall i : Z,
     In i imms -> simple_in_range (Const (Tagged_immediate i)) = true) ->
  type_numbers_in_range (these_tagged_immediates imms).
Proof.
  intros Hrange. destruct imms as [ | i [ | j rest]].
  - apply bottom_numbers_in_range.
  - apply this_tagged_immediate_numbers_in_range. apply Hrange. left.
    reflexivity.
  - left. right. right. right. left. exists (i :: j :: rest).
    split; [ reflexivity | exact Hrange ].
Qed.

(* With the flag, the type that the model's binder gives has its
   numbers in range, at every kind. *)
Theorem binder_type_numbers_in_range (k : flambda_kind) :
  with_binder = true -> type_numbers_in_range (unknown_with_subkind k).
Proof.
  intros Hb. destruct k as [ | number | | ];
    [ | apply unknown_numbers_in_range | apply unknown_numbers_in_range
    | apply unknown_numbers_in_range ].
  left. right. right. right. right. split; [ exact Hb | reflexivity ].
Qed.

End Shapes.
