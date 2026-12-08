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
   known and which may be null. THE WIDE WITNESS HAS ONE FORM MORE:
   the tagged immediate whose number a simple in range holds, which is
   [tag_immediate] of the alias type of that simple. It is the shape
   of [%untag_imm], and the type that [%tag_imm] gives for a simple. A
   type has its numbers in range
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

   THE MEETS THAT CHANGE THE ENVIRONMENT. With the form more, a meet
   of two heads of values may go to the meet of two types of which
   one is an alias type: the type of the other goes to the canonical
   element of the alias, or two canonical elements are made aliases.
   So the meet of expanded types does not keep the typing environment.
   What it keeps is [keeps_ranged]: the invariant, and that each
   equation that it adds to the current level has a type whose numbers
   are in range ([adds_in_range]). The second is needed where a meet
   of two heads cuts the level that one alternative added and adds its
   equations again ([disjunction_first_left],
   [meet_tagged_heads_added]). The law is by induction on the fuel
   ([meet_expanded_head_keeps_ranged]). The pairs of heads of the
   forms of draft 29 keep the typing environment as before
   ([meet_expanded_head_steady]), and so do the form with
   [any_tagged_immediate], with the binder's type and with null
   ([meet_alias_head_kept]).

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
   ([meet_expanded_head_keeps_ranged]).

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

From Stdlib Require Import ZArith List Bool Lia.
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
  \/ (with_binder = true /\ ty = binder_value)
  \/ (exists s : simple,
        ty = tag_immediate (alias_type_of (Naked_number Kind_naked_immediate) s)
        /\ simple_in_range s = true).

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
  intros [Hnone
         | [->
           | [(imms & -> & _)
             | [(imms & -> & _) | [(_ & ->) | (s & -> & _)]]]]];
    [ exact (no_number_no_alias ty Hnone) | reflexivity | reflexivity
    | reflexivity | reflexivity | reflexivity ].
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

(* The head of [tag_immediate t]. *)
Definition tagged_head (t : flambda_type) : head_of_kind_value :=
  Head_of_kind_value
    (Ok
       (Variant None (Or_unknown.Known t) None
          (Or_unknown.Known row_like_for_blocks_bottom) No_extensions false))
    Not_null.

(* The head of the tagged immediate whose number a simple holds. *)
Definition tagged_alias_head (s : simple) : head_of_kind_value :=
  tagged_head (alias_type_of (Naked_number Kind_naked_immediate) s).

(* An alias type is an alias. *)
Lemma alias_type_is_alias (k : flambda_kind) (s : simple) :
  get_alias_opt (alias_type_of k s) <> None.
Proof. destruct k as [ | [] | | ]; cbn; discriminate. Qed.

(* The expansion of a type that may be stored. *)
Definition shape (e : Expanded_type.t) : Prop :=
  exists ty : flambda_type,
    storable ty /\ Expanded_type.of_non_alias_type ty = Some e.

(* The expansion of one of the forms of draft 29. *)
Definition steady_left (e : Expanded_type.t) : Prop :=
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

(* The expansion of a type that may be stored: that of a form of draft
   29, or the head of the tagged immediate whose number a simple in
   range holds. *)
Lemma shape_cases (e : Expanded_type.t) :
  shape e ->
  steady_left e
  \/ exists s : simple,
       e = Expanded_type.create_value (tagged_alias_head s)
       /\ simple_in_range s = true.
Proof.
  intros (ty
          & [Hnone
            | [->
              | [(imms & -> & Hrange)
                | [(imms & -> & Hrange) | [(Hb & ->) | (s & -> & Hs)]]]]]
          & He).
  - left. left. exact (non_alias_settled ty e Hnone He).
  - left. right. left. injection He as <-. reflexivity.
  - left. right. right. left. exists imms. injection He as <-.
    split; [ reflexivity | exact Hrange ].
  - left. right. right. right. left. exists imms. injection He as <-.
    split; [ reflexivity | exact Hrange ].
  - left. right. right. right. right. injection He as <-.
    split; [ exact Hb | reflexivity ].
  - right. exists s. injection He as <-.
    split; [ reflexivity | exact Hs ].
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
    as [[[Hdescr | Hdescr]
        | [->
          | [(imms & -> & Hrange) | [(imms & -> & Hrange) | (Hb & ->)]]]]
       | (s & -> & Hs)].
  - left. left. unfold Expanded_type.to_type. rewrite Hdescr.
    apply obviously_unknown_unknown.
  - left. right. unfold Expanded_type.to_type. rewrite Hdescr.
    apply obviously_bottom_bottom.
  - right. left. reflexivity.
  - right. right. left. exists imms. split; [ reflexivity | exact Hrange ].
  - right. right. right. left. exists imms.
    split; [ reflexivity | exact Hrange ].
  - right. right. right. right. left. split; [ exact Hb | reflexivity ].
  - right. right. right. right. right. exists s.
    split; [ reflexivity | exact Hs ].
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
         | [->
           | [(imms & -> & Hrange)
             | [(imms & -> & Hrange) | [(_ & ->) | (s & -> & Hs)]]]]].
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
  - destruct s as [x | sym | c0]; cbn; try discriminate.
    destruct c0 as [i | i | f | f | i | i | i | i | i | bits | bits | bits | i
                   | | k];
      cbn; try discriminate.
    + intros [= <-]. exact Hs.
    + destruct k as [ | [] | | ]; cbn; try discriminate.
      intros [= <-]. reflexivity.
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
(* What a step adds to the current level                                    *)
(* ======================================================================== *)

(* The second environment has the levels below the current one and the
   scope of the first, and each equation of its current level is an
   equation of the current level of the first, or has a type whose
   numbers are in range. *)
Definition adds_in_range (te te' : Typing_env.t) : Prop :=
  Typing_env.prev_levels te' = Typing_env.prev_levels te
  /\ Typing_env.current_scope te' = Typing_env.current_scope te
  /\ forall (n : name) (ty : flambda_type),
       In (n, ty)
         (Typing_env_level.equations
            (Typing_env.One_level.level (Typing_env.current_level te'))) ->
       type_numbers_in_range ty
       \/ In (n, ty)
            (Typing_env_level.equations
               (Typing_env.One_level.level (Typing_env.current_level te))).

Lemma adds_refl (te : Typing_env.t) : adds_in_range te te.
Proof.
  split; [ reflexivity | ]. split; [ reflexivity | ].
  intros n ty Hin. right. exact Hin.
Qed.

Lemma adds_trans (te1 te2 te3 : Typing_env.t) :
  adds_in_range te1 te2 -> adds_in_range te2 te3 -> adds_in_range te1 te3.
Proof.
  intros (Hprev1 & Hscope1 & Hequations1) (Hprev2 & Hscope2 & Hequations2).
  split; [ congruence | ]. split; [ congruence | ].
  intros n ty Hin.
  destruct (Hequations2 n ty Hin) as [Hty | Hin2];
    [ left; exact Hty | exact (Hequations1 n ty Hin2) ].
Qed.

(* An equation of a type whose numbers are in range. *)
Lemma adds_replace_equation (te : Typing_env.t) (n : name)
    (ty : flambda_type) :
  type_numbers_in_range ty ->
  adds_in_range te (Typing_env.replace_equation te n ty).
Proof.
  intros Hty. split; [ reflexivity | ]. split; [ reflexivity | ].
  intros m ty'. unfold Typing_env.replace_equation.
  cbn [Typing_env.with_current_level Typing_env.current_level
       Typing_env.One_level.level].
  unfold Typing_env_level.add_or_replace_equation.
  destruct (is_obviously_unknown ty); cbn [Typing_env_level.equations].
  - unfold Keyed.unbind. intros Hin. apply filter_In in Hin.
    right. exact (proj1 Hin).
  - intros [[= <- <-] | Hin]; [ left; exact Hty | right; exact Hin ].
Qed.

(* Two canonical elements made aliases: the levels are as they were. *)
Lemma add_alias_adds (te : Typing_env.t) (c1 c2 : simple)
    (result : Typing_env.add_alias_result) :
  Typing_env.add_alias te c1 c2 = Some (Ok result) ->
  adds_in_range te (Typing_env.add_alias_result_t result).
Proof.
  intros Hadd.
  destruct (add_alias_cases te c1 c2 result Hadd) as (added & _ & ->).
  split; [ reflexivity | ]. split; [ reflexivity | ].
  intros n ty Hin. right. exact Hin.
Qed.

(* The definition of a variable adds no equation. *)
Lemma adds_add_variable_definition (te : Typing_env.t) (x : variable)
    (kind : flambda_kind) (mode : Name_mode.t) :
  adds_in_range te (Typing_env.add_variable_definition te x kind mode).
Proof.
  split; [ reflexivity | ]. split; [ reflexivity | ].
  intros n ty Hin. right. exact Hin.
Qed.

(* The cut of an environment that was entered, at the scope that it
   was entered from: each equation of the level that is answered has a
   type whose numbers are in range. *)
Lemma cut_of_entered (te te' : Typing_env.t) (level : Typing_env_level.t) :
  adds_in_range (Typing_env.increment_scope te) te' ->
  Typing_env.cut te' (Typing_env.current_scope te) = Some level ->
  forall (n : name) (ty : flambda_type),
    In (n, ty) (Typing_env_level.equations level) ->
    type_numbers_in_range ty.
Proof.
  intros (Hprev & Hscope & Hequations).
  unfold Typing_env.cut. rewrite Hscope, Hprev.
  change (Typing_env.current_scope (Typing_env.increment_scope te))
    with (Scope.next (Typing_env.current_scope te)).
  unfold Scope.next.
  destruct
    (Z.leb_spec (Typing_env.current_scope te + 1)
       (Typing_env.current_scope te)) as [Hle | _]; [ lia | ].
  cbn [Typing_env.increment_scope Typing_env.prev_levels
       Typing_env.cut_loop].
  change (Typing_env.One_level.scope (Typing_env.current_level te))
    with (Typing_env.current_scope te).
  rewrite Z.ltb_irrefl. intros [= <-] n ty Hin.
  destruct (Hequations n ty Hin) as [Hty | Hnone];
    [ exact Hty | exact (False_ind _ Hnone) ].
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

(* The meet of the head of the tagged immediate whose number a simple
   holds with the head of [any_tagged_immediate], of the binder's type
   or of null, and the meet of the first two of these with that head:
   it keeps the typing environment, and answers an input. No meet of
   two types is called. *)
Lemma meet_alias_head_kept (join : join_scoped_envs) (choices : meet_choices)
    (mh : meet_expanded_head) (env env' : Meet_env.t) (s : simple)
    (head1 head2 : head_of_kind_value)
    (r : meet_return_value head_of_kind_value) :
  (head1 = tagged_alias_head s
   /\ (head2 = any_tagged_immediate_head \/ head2 = binder_value_head
       \/ head2 = head_of_kind_value_null))
  \/ (head2 = tagged_alias_head s
      /\ (head1 = any_tagged_immediate_head \/ head1 = binder_value_head)) ->
  meet_head_of_kind_value join choices mh env head1 head2
  = Some (Meet_result.Ok r env') ->
  Meet_env.typing_env env' = Meet_env.typing_env env
  /\ forall head : head_of_kind_value, r <> New_result head.
Proof.
  intros Hheads Hmeet.
  destruct Hheads as [[-> [-> | [-> | ->]]] | [-> [-> | ->]]];
    unfold tagged_alias_head, tagged_head, any_tagged_immediate_head,
      head_of_kind_value_null, binder_value_head in Hmeet;
    cbn in Hmeet.
  all: read_disjunction Hmeet.
  all: try discriminate Hmeet.
  all: injection Hmeet as <- <-; split;
    [ reflexivity | intros head; discriminate ].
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

(* The meet of expanded types, given an environment that has the
   invariant, on its left the expansion of a type that may be stored,
   and on its right such an expansion or the type of a constant in
   range: it answers bottom, or an environment that has the invariant
   and that adds in range to the one given, and a new type that it
   answers may be stored. *)
Definition keeps_ranged (meet_head : meet_expanded_head) : Prop :=
  forall (env : Meet_env.t) (e1 e2 : Expanded_type.t)
    (result : Meet_result.t Expanded_type.t),
    ranged (Meet_env.typing_env env) ->
    shape e1 ->
    shape e2
    \/ (exists c : const,
          e2 = Expanded_type.create_const c /\ const_in_range c = true) ->
    meet_head env e1 e2 = Some result ->
    match result with
    | Meet_result.Bottom _ => True
    | Meet_result.Ok r env' =>
      ranged (Meet_env.typing_env env')
      /\ adds_in_range (Meet_env.typing_env env) (Meet_env.typing_env env')
      /\ match r with
         | New_result e' => shape e'
         | Left_input | Right_input | Both_inputs => True
         end
    end.

(* A meet that keeps the typing environment has it. *)
Lemma keeps_shapes_keeps_ranged (meet_head : meet_expanded_head) :
  keeps_shapes meet_head -> keeps_ranged meet_head.
Proof.
  intros Hkeeps env e1 e2 result Hranged Hshape1 Hright Hmeet.
  assert (Hright' :
    shape e2 \/ (exists c : const, e2 = Expanded_type.create_const c)).
  { destruct Hright as [Hshape2 | (c & -> & _)];
      [ left; exact Hshape2 | right; exists c; reflexivity ]. }
  pose proof (Hkeeps env e1 e2 result Hshape1 Hright' Hmeet) as Hanswer.
  destruct result as [rb | r env']; [ exact I | ].
  destruct Hanswer as [Henv Hnew]. rewrite Henv.
  exact (conj Hranged (conj (adds_refl _) Hnew)).
Qed.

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

(* What the second expanded type may be, where it is not the form of
   the wide witness: unknown, bottom, one of the heads of values
   above, a set of naked immediates with no relation, or a head of
   another kind. *)
Definition steady_right (e2 : Expanded_type.t) : Prop :=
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

(* The second expanded type is one of these, or the head of the tagged
   immediate whose number a simple in range holds. The type of one
   tagged immediate in range is of the second sort. *)
Lemma right_cases (e2 : Expanded_type.t) :
  shape e2
  \/ (exists c : const,
        e2 = Expanded_type.create_const c /\ const_in_range c = true) ->
  steady_right e2
  \/ exists s : simple,
       e2 = Expanded_type.create_value (tagged_alias_head s)
       /\ simple_in_range s = true.
Proof.
  intros [Hshape | (c & -> & Hc)].
  - destruct (shape_cases e2 Hshape)
      as [[Hsettled | [-> | [(b & -> & _) | [(b & -> & _) | (_ & ->)]]]]
         | Hwide].
    + left. left. exact Hsettled.
    + left. right. left. eexists.
      split; [ reflexivity | left; reflexivity ].
    + left. right. right. left. exists b. reflexivity.
    + left. right. left. eexists.
      split; [ reflexivity | right; left; exists b; reflexivity ].
    + left. right. left. eexists.
      split; [ reflexivity | right; right; right; right; reflexivity ].
    + right. exact Hwide.
  - destruct c as [i | i | f | f | i | i | i | i | i | bits | bits | bits | i
                  | | k];
      try (left; right; right; right; eexists; eexists; reflexivity).
    + left. right. right. left. exists [i]. reflexivity.
    + right. exists (Const (Naked_immediate i)).
      split; [ reflexivity | exact Hc ].
    + left. right. left. eexists.
      split; [ reflexivity | right; right; right; left; reflexivity ].
    + left. left. left. reflexivity.
Qed.

(* The meet of expanded types on two of the forms of draft 29: it
   answers bottom, or it keeps the typing environment, and a new type
   that it answers may be stored. Without the flag: for any join. With
   the flag: for a join that answers the typing environment that it
   was given, where it is given two environments to which nothing was
   added. *)
Lemma meet_expanded_head_steady (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (env : Meet_env.t)
    (e1 e2 : Expanded_type.t) (result : Meet_result.t Expanded_type.t) :
  (with_binder = true -> joins_two_of_nothing join) ->
  steady_left e1 ->
  steady_right e2 ->
  Meet.meet_expanded_head join choices fuel env e1 e2 = Some result ->
  match result with
  | Meet_result.Bottom _ => True
  | Meet_result.Ok r env' =>
    Meet_env.typing_env env' = Meet_env.typing_env env
    /\ match r with
       | New_result e' => shape e'
       | Left_input | Right_input | Both_inputs => True
       end
  end.
Proof.
  intros Hjoins Hsteady1 Hright Hmeet.
  destruct fuel as [ | fuel]; [ discriminate Hmeet | ].
  cbn [Meet.meet_expanded_head] in Hmeet.
  unfold meet_expanded_head_step in Hmeet.
  destruct Hsteady1
    as [[Hleft | Hleft]
       | [-> | [(a & -> & Hrange) | [(a & -> & Hrange) | (Hb & ->)]]]].
  - rewrite Hleft in Hmeet.
    destruct (Expanded_type.descr e2); cbn in Hmeet;
      injection Hmeet as <-; cbn; auto.
  - rewrite Hleft in Hmeet.
    destruct (Expanded_type.descr e2); cbn in Hmeet;
      injection Hmeet as <-; cbn; auto.
  - cbn [Expanded_type.descr Expanded_type.create_value] in Hmeet.
    destruct Hright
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
    destruct Hright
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
    destruct Hright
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
    destruct Hright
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
Hypothesis Hmeet_head : keeps_ranged meet_head.

(* A step answers bottom, or an environment that has the invariant. *)
Definition ranged_or_bottom (r : Or_bottom.t Meet_env.t) : Prop :=
  match r with
  | Or_bottom.Bottom => True
  | Or_bottom.Ok env' => ranged (Meet_env.typing_env env')
  end.

(* A step from the environment [te] answers bottom, or an environment
   that has the invariant and that adds in range to [te]. *)
Definition added_or_bottom (te : Typing_env.t) (r : Or_bottom.t Meet_env.t)
    : Prop :=
  match r with
  | Or_bottom.Bottom => True
  | Or_bottom.Ok env' =>
    ranged (Meet_env.typing_env env')
    /\ adds_in_range te (Meet_env.typing_env env')
  end.

Lemma added_ranged (te : Typing_env.t) (r : Or_bottom.t Meet_env.t) :
  added_or_bottom te r -> ranged_or_bottom r.
Proof.
  destruct r as [env' | ]; [ exact (@proj1 _ _) | exact (fun H => H) ].
Qed.

(* A step after a step. *)
Lemma added_after (te te1 : Typing_env.t) (r : Or_bottom.t Meet_env.t) :
  adds_in_range te te1 -> added_or_bottom te1 r -> added_or_bottom te r.
Proof.
  intros Hadds. destruct r as [env' | ]; [ | exact (fun H => H) ].
  intros [Hranged Hadds'].
  exact (conj Hranged (adds_trans _ _ _ Hadds Hadds')).
Qed.

(* A canonical name gets a type that may be stored; if the type has one
   constant for only value, the name becomes an alias of the
   constant. *)
Lemma replace_concrete_equation_added (tenv tenv' : Typing_env.t)
    (n : name) (ty : flambda_type) :
  ranged tenv ->
  is_canonical (Typing_env.aliases tenv) (simple_of_name n) ->
  storable ty ->
  Meet_env.replace_concrete_equation tenv n ty = Some tenv' ->
  ranged tenv' /\ adds_in_range tenv tenv'.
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
    split.
    + exact (replace_demoted_ranged _ _ _ Hranged' Hdemoted
               (alias_in_range _ _ Hkept)).
    + exact (adds_trans _ _ _ (add_alias_adds tenv _ _ result Hadd)
               (adds_replace_equation _ _ _ (alias_in_range _ _ Hkept))).
  - destruct (get_alias_opt ty); [ discriminate | ].
    intros [= <-]. split.
    + exact (replace_storable_ranged tenv n ty Hranged Hty).
    + exact (adds_replace_equation tenv n ty (or_introl Hty)).
Qed.

(* A name whose canonical element is the name is canonical. *)
Lemma itself_is_canonical (tenv : Typing_env.t) (n : name) :
  aliases_consistent (Typing_env.aliases tenv) ->
  simple_equal
    (Typing_env.get_canonical_simple_ignoring_name_mode tenv
       (simple_of_name n))
    (simple_of_name n)
  = true ->
  is_canonical (Typing_env.aliases tenv) (simple_of_name n).
Proof.
  intros Hconsistent Hequal.
  apply (proj1 (simple_equal_decides_equality _ _)) in Hequal.
  rewrite canonical_simple_eq in Hequal.
  pose proof (canonical_element_canonical (Typing_env.aliases tenv)
                (simple_of_name n) Hconsistent) as Hcanonical.
  rewrite Hequal in Hcanonical. exact Hcanonical.
Qed.

(* What is asked of the recursive call [again]: on a canonical element
   in range, with a type that may be stored, it answers bottom or adds
   in range. *)
Definition again_added (again : Meet_env.add_to_canonical) : Prop :=
  forall (env : Meet_env.t) (s : simple) (e : Expanded_type.t)
    (r : Or_bottom.t Meet_env.t),
    ranged (Meet_env.typing_env env) ->
    is_canonical (Typing_env.aliases (Meet_env.typing_env env)) s ->
    simple_in_range s = true ->
    shape e ->
    again env s e = Some r ->
    added_or_bottom (Meet_env.typing_env env) r.

(* The type that the meet answered for a name is recorded. If the name
   is canonical still, it gets the type. If the meet made it an alias,
   the type goes to its canonical element, by the recursive call. *)
Lemma record_result_added (again : Meet_env.add_to_canonical)
    (env : Meet_env.t) (n : name) (e : Expanded_type.t)
    (r : Or_bottom.t Meet_env.t) :
  again_added again ->
  ranged (Meet_env.typing_env env) ->
  shape e ->
  Meet_env.record_result again env n e = Some r ->
  added_or_bottom (Meet_env.typing_env env) r.
Proof.
  intros Hagain Hranged Hshape.
  pose proof Hranged as (Hconsistent & Hconstants & _).
  unfold Meet_env.record_result. cbv zeta.
  destruct (simple_equal
              (Typing_env.get_canonical_simple_ignoring_name_mode
                 (Meet_env.typing_env env) (simple_of_name n))
              (simple_of_name n)) eqn:Hequal.
  - destruct (Meet_env.replace_concrete_equation (Meet_env.typing_env env) n
                (Expanded_type.to_type e))
      as [tenv' | ] eqn:Hreplace; cbv beta iota; [ | discriminate ].
    intros [= <-].
    exact (replace_concrete_equation_added _ tenv' n _ Hranged
             (itself_is_canonical _ n Hconsistent Hequal)
             (to_type_storable e Hshape) Hreplace).
  - rewrite canonical_simple_eq. intros Hstep.
    exact (Hagain env _ e r Hranged
             (canonical_element_canonical _ _ Hconsistent)
             (canonical_in_range _ _ Hconstants (simple_of_name_in_range n))
             Hshape Hstep).
Qed.

(* The type of a canonical name becomes the meet of the type that it
   has and of another that may be stored. The meet may change the
   environment, so the name may be an alias after it. *)
Lemma concrete_equation_on_canonical_name_added
    (again : Meet_env.add_to_canonical) (env : Meet_env.t)
    (n : name) (e : Expanded_type.t) (r : Or_bottom.t Meet_env.t) :
  again_added again ->
  ranged (Meet_env.typing_env env) ->
  is_canonical (Typing_env.aliases (Meet_env.typing_env env))
    (simple_of_name n) ->
  shape e ->
  Meet_env.add_concrete_equation_on_canonical_name_with again true env n e
    meet_head
  = Some r ->
  added_or_bottom (Meet_env.typing_env env) r.
Proof.
  intros Hagain Hranged Hcanonical Hshape.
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
  - destruct (Hmeet_head env e e2 _ Hranged Hshape (or_introl Hshape2) Hmeet)
      as (Hranged1 & Hadds1 & Hnew).
    destruct r1 as [ | | | e'].
    + intros Hstep.
      exact (added_after _ _ r Hadds1
               (record_result_added again env1 n e r Hagain Hranged1 Hshape
                  Hstep)).
    + intros [= <-]. exact (conj Hranged1 Hadds1).
    + intros [= <-]. exact (conj Hranged1 Hadds1).
    + intros Hstep.
      exact (added_after _ _ r Hadds1
               (record_result_added again env1 n e' r Hagain Hranged1 Hnew
                  Hstep)).
Qed.

Lemma equation_on_canonical_name_added
    (again : Meet_env.add_to_canonical) (env : Meet_env.t) (n : name)
    (e : Expanded_type.t) (r : Or_bottom.t Meet_env.t) :
  again_added again ->
  ranged (Meet_env.typing_env env) ->
  is_canonical (Typing_env.aliases (Meet_env.typing_env env))
    (simple_of_name n) ->
  shape e ->
  Meet_env.add_or_delay_concrete_equation_on_canonical_name_with again true
    env n e meet_head
  = Some r ->
  added_or_bottom (Meet_env.typing_env env) r.
Proof.
  intros Hagain Hranged Hcanonical Hshape.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name_with.
  destruct (Keyed.among name_eqb n (Meet_env.adding_equations_for_names env)).
  - intros [= <-]. exact (conj Hranged (adds_refl _)).
  - unfold Meet_env.adding_equation_for_name. cbv zeta.
    match goal with
    | |- match ?step with _ => _ end = _ -> _ =>
      destruct step as [[env1 | ] | ] eqn:Hstep
    end; cbv beta iota; [ | | discriminate ]; intros [= <-]; [ | exact I ].
    refine (concrete_equation_on_canonical_name_added again _ n e _ Hagain _
              _ Hshape Hstep);
      [ exact Hranged | exact Hcanonical ].
Qed.

(* The function on a number of turns. A turn is used where the meet
   made the name an alias: the type then goes to the canonical element
   of the name, which is in range. *)
Lemma equation_on_canonical_turns_added (turns : nat) :
  forall (env : Meet_env.t) (s : simple) (e : Expanded_type.t)
    (r : Or_bottom.t Meet_env.t),
    ranged (Meet_env.typing_env env) ->
    is_canonical (Typing_env.aliases (Meet_env.typing_env env)) s ->
    simple_in_range s = true ->
    shape e ->
    Meet_env.add_or_delay_concrete_equation_on_canonical_fuel turns true env
      s e meet_head
    = Some r ->
    added_or_bottom (Meet_env.typing_env env) r.
Proof.
  induction turns as [ | turns IH];
    intros env s e r Hranged Hcanonical Hs Hshape; [ discriminate | ].
  cbn [Meet_env.add_or_delay_concrete_equation_on_canonical_fuel]. cbv zeta.
  destruct s as [x | sym | c].
  - exact (equation_on_canonical_name_added
             (fun env simple ty =>
                Meet_env.add_or_delay_concrete_equation_on_canonical_fuel
                  turns true env simple ty meet_head)
             env (Name_var x) e r IH Hranged Hcanonical Hshape).
  - exact (equation_on_canonical_name_added
             (fun env simple ty =>
                Meet_env.add_or_delay_concrete_equation_on_canonical_fuel
                  turns true env simple ty meet_head)
             env (Name_symbol sym) e r IH Hranged Hcanonical Hshape).
  - unfold Meet_env.add_concrete_equation_on_const.
    destruct (meet_head env e (Expanded_type.create_const c))
      as [[rb | r1 env1] | ] eqn:Hmeet;
      cbv beta iota; [ | | discriminate ]; intros [= <-]; [ exact I | ].
    destruct (Hmeet_head env e _ _ Hranged Hshape
                (or_intror (ex_intro _ c (conj eq_refl Hs))) Hmeet)
      as (Hranged1 & Hadds1 & _).
    exact (conj Hranged1 Hadds1).
Qed.

Lemma equation_on_canonical_added (env : Meet_env.t) (s : simple)
    (e : Expanded_type.t) (r : Or_bottom.t Meet_env.t) :
  ranged (Meet_env.typing_env env) ->
  is_canonical (Typing_env.aliases (Meet_env.typing_env env)) s ->
  simple_in_range s = true ->
  shape e ->
  Meet_env.add_or_delay_concrete_equation_on_canonical true env s e meet_head
  = Some r ->
  added_or_bottom (Meet_env.typing_env env) r.
Proof.
  exact (equation_on_canonical_turns_added (S (Meet_env.demotion_turns env))
           env s e r).
Qed.

(* A name that was canonical, and whose type may be stored, is demoted:
   it gets the alias type, and the type that it had goes to the
   canonical element. *)
Lemma record_demotion_added (env : Meet_env.t) (kind : flambda_kind)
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
  added_or_bottom (Meet_env.typing_env env) r.
Proof.
  intros Hranged Hdemoted Hcanonical Hin_range Hfound.
  unfold Meet_env.record_demotion. cbv zeta.
  destruct (Typing_env.find (Meet_env.typing_env env) demoted (Some kind))
    as [ty | ]; cbv beta iota; [ | discriminate ].
  pose proof (Hfound ty eq_refl) as Hty.
  unfold expand_head0. rewrite (storable_no_alias ty Hty).
  destruct (Expanded_type.of_non_alias_type ty) as [e | ] eqn:He;
    cbv beta iota; [ | discriminate ].
  intros Hstep.
  match type of Hstep with
  | Meet_env.add_or_delay_concrete_equation_on_canonical true ?env1 _ _ _
    = _ =>
    assert (Hadds :
      adds_in_range (Meet_env.typing_env env) (Meet_env.typing_env env1))
      by exact (adds_replace_equation _ demoted _
                  (alias_in_range kind canonical Hin_range));
    assert (Hranged1 : ranged (Meet_env.typing_env env1))
      by exact (replace_demoted_ranged _ _ _ Hranged Hdemoted
                  (alias_in_range kind canonical Hin_range));
    assert (Hcanonical1 :
      is_canonical (Typing_env.aliases (Meet_env.typing_env env1)) canonical)
      by (cbn [Meet_env.typing_env Meet_env.map_typing_env
               Meet_env.with_typing_env];
          rewrite replace_equation_aliases; exact Hcanonical);
    exact (added_after _ _ r Hadds
             (equation_on_canonical_added env1 canonical e r Hranged1
                Hcanonical1 Hin_range (ex_intro _ ty (conj Hty He)) Hstep))
  end.
Qed.

(* Two canonical elements in range are made aliases. *)
Lemma alias_between_canonicals_added (env : Meet_env.t)
    (kind : flambda_kind) (c1 c2 : simple) (r : Or_bottom.t Meet_env.t) :
  ranged (Meet_env.typing_env env) ->
  is_canonical (Typing_env.aliases (Meet_env.typing_env env)) c1 ->
  is_canonical (Typing_env.aliases (Meet_env.typing_env env)) c2 ->
  simple_in_range c1 = true ->
  simple_in_range c2 = true ->
  Meet_env.add_alias_between_canonicals true env kind c1 c2 meet_head
  = Some r ->
  added_or_bottom (Meet_env.typing_env env) r.
Proof.
  intros Hranged Hc1 Hc2 Hrange1 Hrange2.
  unfold Meet_env.add_alias_between_canonicals.
  destruct (simple_equal c1 c2) eqn:Hequal.
  - intros [= <-]. exact (conj Hranged (adds_refl _)).
  - assert (Hne : c1 <> c2).
    { intros Heq. apply simple_equal_decides_equality in Heq. congruence. }
    destruct (Typing_env.add_alias (Meet_env.typing_env env) c1 c2)
      as [[ | result | ] | ] eqn:Hadd; cbv beta iota; [ | | | discriminate ].
    + intros [= <-]. exact (conj Hranged (adds_refl _)).
    + destruct (add_alias_ranged _ c1 c2 result Hranged Hc1 Hc2 Hrange1
                  Hrange2 Hne Hadd)
        as (Hranged' & Hdemoted & Hkept & Hname & Hkept_range).
      intros Hstep.
      refine (added_after _ _ r (add_alias_adds _ c1 c2 result Hadd)
                (record_demotion_added
                   (Meet_env.with_typing_env env
                      (Typing_env.add_alias_result_t result))
                   kind _ _ r Hranged' Hdemoted Hkept Hkept_range _ Hstep)).
      intros ty Hfind.
      cbn [Meet_env.typing_env Meet_env.with_typing_env] in Hfind.
      destruct (add_alias_cases _ c1 c2 result Hadd) as (added & _ & ->).
      apply (proj2 (proj2 (proj2 Hranged) (Aliases.demoted_name added)
                      (Some kind) ty Hfind)).
      destruct Hname as [Hname | Hname]; cbn in Hname; rewrite Hname;
        assumption.
    + intros [= <-]. exact I.
Qed.

(* The equation of a type whose numbers are in range, on a name, in any
   environment of the meet. *)
Lemma add_equation0_added (env : Meet_env.t) (n : name) (t : flambda_type)
    (r : Or_bottom.t Meet_env.t) :
  ranged (Meet_env.typing_env env) ->
  type_numbers_in_range t ->
  Meet_env.add_equation0 true env n t meet_head = Some r ->
  added_or_bottom (Meet_env.typing_env env) r.
Proof.
  intros Hranged Htype.
  pose proof Hranged as (Hconsistent & Hconstants & Hfound).
  unfold Meet_env.add_equation0, Meet_env.add_equation_on_simple0.
  destruct (get_alias_opt t) as [s | ] eqn:Halias.
  - rewrite !canonical_simple_eq. intros Hstep.
    exact (alias_between_canonicals_added env (kind t) _ _ _ Hranged
             (canonical_element_canonical _ _ Hconsistent)
             (canonical_element_canonical _ _ Hconsistent)
             (canonical_in_range _ _ Hconstants (simple_of_name_in_range n))
             (canonical_in_range _ _ Hconstants
                (alias_of_in_range t s Htype Halias))
             Hstep).
  - destruct (Expanded_type.of_non_alias_type t) as [e | ] eqn:He;
      cbv beta iota; [ | discriminate ].
    unfold Meet_env.add_concrete_equation_on_simple. cbv zeta.
    rewrite canonical_simple_eq. intros Hstep.
    exact (equation_on_canonical_added env _ e _ Hranged
             (canonical_element_canonical _ _ Hconsistent)
             (canonical_in_range _ _ Hconstants (simple_of_name_in_range n))
             (shape_of_in_range t e Htype Halias He) Hstep).
Qed.

(* The equations of a list, one after the other. *)
Lemma add_equations0_added (equations : list (name * flambda_type)) :
  (forall (n : name) (t : flambda_type),
     In (n, t) equations -> type_numbers_in_range t) ->
  forall (env : Meet_env.t) (r : Or_bottom.t Meet_env.t),
    ranged (Meet_env.typing_env env) ->
    Meet_env.add_equations0 true env equations meet_head = Some r ->
    added_or_bottom (Meet_env.typing_env env) r.
Proof.
  induction equations as [ | [n t] equations IH]; intros Hall env r Hranged;
    cbn [Meet_env.add_equations0].
  - intros [= <-]. exact (conj Hranged (adds_refl _)).
  - destruct (Meet_env.add_equation0 true env n t meet_head) as [[env1 | ] | ]
      eqn:Hstep; cbv beta iota;
      [ | intros [= <-]; exact I | discriminate ].
    destruct (add_equation0_added env n t _ Hranged
                (Hall n t (or_introl eq_refl)) Hstep)
      as [Hranged1 Hadds1].
    intros Hrest.
    exact (added_after _ _ r Hadds1
             (IH (fun n' t' Hin => Hall n' t' (or_intror Hin)) env1 r
                Hranged1 Hrest)).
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
  unfold Meet_env.use_meet_env, Meet_env.final_typing_env,
    Meet_env.add_equation, Meet_env.bottom_on_exception.
  destruct (Meet_env.add_equation0 true (Meet_env.create te) n t meet_head)
    as [[env' | ] | ] eqn:Hstep; cbn [option_map]; [ | | discriminate ];
    intros [= <-].
  - exact (proj1
             (add_equation0_added (Meet_env.create te) n t _ Hranged Htype
                Hstep)).
  - exact (make_bottom_ranged te Hranged).
Qed.

(* The meet of two types whose numbers are in range, where it answers
   an environment: the environment has the invariant and adds in range
   to the one given. A new type is answered only where neither type is
   an alias type, and it may be stored. *)
Lemma meet_added (env env' : Meet_env.t) (t1 t2 : flambda_type)
    (r : meet_return_value Expanded_type.t) :
  ranged (Meet_env.typing_env env) ->
  type_numbers_in_range t1 ->
  type_numbers_in_range t2 ->
  Meet_env.meet env t1 t2 meet_head = Some (Meet_result.Ok r env') ->
  ranged (Meet_env.typing_env env')
  /\ adds_in_range (Meet_env.typing_env env) (Meet_env.typing_env env')
  /\ match r with
     | New_result e =>
       shape e /\ get_alias_opt t1 = None /\ get_alias_opt t2 = None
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
    destruct (Hmeet_head env e1 e2 _ Hranged
                (shape_of_in_range t1 e1 Ht1 Halias1 He1)
                (or_introl (shape_of_in_range t2 e2 Ht2 Halias2 He2)) Hmeet)
      as (Hranged1 & Hadds1 & Hnew).
    split; [ exact Hranged1 | ]. split; [ exact Hadds1 | ].
    destruct r as [ | | | e]; try exact I.
    exact (conj Hnew (conj Halias1 Halias2)).
  - rewrite (expand_head0_concrete _ t1 Halias1).
    destruct (Expanded_type.of_non_alias_type t1) as [e1 | ] eqn:He1;
      cbv beta iota; [ | discriminate ].
    rewrite canonical_simple_eq.
    destruct (Meet_env.add_or_delay_concrete_equation_on_canonical true env
                _ e1 meet_head)
      as [[env1 | ] | ] eqn:Hstep; cbv beta iota;
      [ | discriminate | discriminate ].
    intros [= <- <-].
    destruct (equation_on_canonical_added env _ e1 _ Hranged
                (canonical_element_canonical _ _ Hconsistent)
                (canonical_in_range _ _ Hconstants
                   (alias_of_in_range t2 a2 Ht2 Halias2))
                (shape_of_in_range t1 e1 Ht1 Halias1 He1) Hstep)
      as [Hranged1 Hadds1].
    exact (conj Hranged1 (conj Hadds1 I)).
  - rewrite (expand_head0_concrete _ t2 Halias2).
    destruct (Expanded_type.of_non_alias_type t2) as [e2 | ] eqn:He2;
      cbv beta iota; [ | discriminate ].
    rewrite canonical_simple_eq.
    destruct (Meet_env.add_or_delay_concrete_equation_on_canonical true env
                _ e2 meet_head)
      as [[env1 | ] | ] eqn:Hstep; cbv beta iota;
      [ | discriminate | discriminate ].
    intros [= <- <-].
    destruct (equation_on_canonical_added env _ e2 _ Hranged
                (canonical_element_canonical _ _ Hconsistent)
                (canonical_in_range _ _ Hconstants
                   (alias_of_in_range t1 a1 Ht1 Halias1))
                (shape_of_in_range t2 e2 Ht2 Halias2 He2) Hstep)
      as [Hranged1 Hadds1].
    exact (conj Hranged1 (conj Hadds1 I)).
  - rewrite !canonical_simple_eq.
    destruct (Meet_env.add_alias_between_canonicals true env (kind t1) _ _
                meet_head)
      as [[env1 | ] | ] eqn:Hstep; cbv beta iota;
      [ | discriminate | discriminate ].
    intros [= <- <-].
    destruct (alias_between_canonicals_added env (kind t1) _ _ _ Hranged
                (canonical_element_canonical _ _ Hconsistent)
                (canonical_element_canonical _ _ Hconsistent)
                (canonical_in_range _ _ Hconstants
                   (alias_of_in_range t1 a1 Ht1 Halias1))
                (canonical_in_range _ _ Hconstants
                   (alias_of_in_range t2 a2 Ht2 Halias2))
                Hstep)
      as [Hranged1 Hadds1].
    exact (conj Hranged1 (conj Hadds1 I)).
Qed.

(* What is under a mapped answer. *)
Lemma mapped_ok {A B : Type} (f : A -> B) (x : option (Meet_result.t A))
    (r : meet_return_value B) (env' : Meet_env.t) :
  option_map (map_result f) x = Some (Meet_result.Ok r env') ->
  exists r0 : meet_return_value A,
    x = Some (Meet_result.Ok r0 env') /\ r = map_return_value f r0.
Proof.
  destruct x as [[rb | r0 env0] | ]; cbn [option_map map_result];
    [ discriminate | | discriminate ].
  destruct r0 as [ | | | a]; intros [= <- <-]; eexists; split; reflexivity.
Qed.

(* An answer that is an input is an input after it is mapped. *)
Lemma map_not_new {A B : Type} (f : A -> B) (r : meet_return_value A) :
  (forall a : A, r <> New_result a) ->
  forall b : B, map_return_value f r <> New_result b.
Proof.
  intros Hr b. destruct r as [ | | | a]; cbn; try discriminate.
  exfalso. exact (Hr a eq_refl).
Qed.

(* The meet of two types, as types. *)
Lemma meet_type_added (env env' : Meet_env.t) (t1 t2 : flambda_type)
    (r : meet_return_value flambda_type) :
  ranged (Meet_env.typing_env env) ->
  type_numbers_in_range t1 ->
  type_numbers_in_range t2 ->
  Meet_env.meet_type env t1 t2 meet_head = Some (Meet_result.Ok r env') ->
  ranged (Meet_env.typing_env env')
  /\ adds_in_range (Meet_env.typing_env env) (Meet_env.typing_env env')
  /\ match r with
     | New_result ty =>
       storable ty /\ get_alias_opt t1 = None /\ get_alias_opt t2 = None
     | Left_input | Right_input | Both_inputs => True
     end.
Proof.
  intros Hranged Ht1 Ht2 Hmeet. unfold Meet_env.meet_type in Hmeet.
  destruct (mapped_ok _ _ _ _ Hmeet) as (r0 & Hmeet0 & ->).
  destruct (meet_added env env' t1 t2 r0 Hranged Ht1 Ht2 Hmeet0)
    as (Hranged1 & Hadds1 & Hnew).
  split; [ exact Hranged1 | ]. split; [ exact Hadds1 | ].
  destruct r0 as [ | | | e]; cbn [map_return_value]; try exact I.
  destruct Hnew as (Hshape & Hnone1 & Hnone2).
  exact (conj (to_type_storable e Hshape) (conj Hnone1 Hnone2)).
Qed.

(* The same, without what is added: the environment has the invariant,
   and a new type that is answered may be stored. *)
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
  intros Hranged Ht1 Ht2 Hmeet.
  destruct (meet_added env env' t1 t2 r Hranged Ht1 Ht2 Hmeet)
    as (Hranged1 & _ & Hnew).
  split; [ exact Hranged1 | ].
  destruct r as [ | | | e]; try exact I. exact (proj1 Hnew).
Qed.

End Equation.

(* ======================================================================== *)
(* The meet of a disjunction where one alternative is left                  *)
(* ======================================================================== *)

(* What a lookup finds is the second component of a binding. *)
Lemma lookup_value_in {K A : Type} (eqb : K -> K -> bool) (key : K)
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

(* A property of every value of a map is one of every value of the map
   with one binding for each key. *)
Lemma compact_values_in {K A : Type} (eqb : K -> K -> bool) (P : A -> Prop)
    (bindings : Keyed.finite_map K A) :
  (forall (key : K) (a : A), In (key, a) bindings -> P a) ->
  forall (key : K) (a : A),
    In (key, a) (Keyed.compact eqb bindings) -> P a.
Proof.
  intros Hall key a Hin. unfold Keyed.compact, Keyed.tabulate in Hin.
  apply in_flat_map in Hin. destruct Hin as (key' & _ & Hin).
  destruct (Keyed.lookup eqb key' bindings) as [a' | ] eqn:Hfound;
    [ | contradiction Hin ].
  destruct Hin as [[= <- <-] | []].
  destruct (lookup_value_in eqb key' bindings a' Hfound) as (key'' & Hin).
  exact (Hall key'' a' Hin).
Qed.

Section Disjunction.

Variable join : join_scoped_envs.
Variable choices : meet_choices.

(* The meet of expanded types of less fuel: it adds in range. *)
Variable mh : meet_expanded_head.
Hypothesis Hmh : keeps_ranged mh.

(* The variables that a level defines are defined: no equation is
   added. *)
Lemma define_in_types_added (env env' : Meet_env.t) (var : variable)
    (k : flambda_kind) :
  ranged (Meet_env.typing_env env) ->
  define_in_types choices env var k = Some env' ->
  ranged (Meet_env.typing_env env')
  /\ adds_in_range (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold define_in_types, Meet_env.add_definition. intros Hranged Hdefined.
  destruct (define_again choices || _).
  - cbn [Typing_env.add_definition] in Hdefined. injection Hdefined as <-.
    split.
    + split; [ exact (proj1 Hranged) | ].
      exact (add_variable_definition_numbers_in_range _ var k
               Name_mode.in_types (proj2 Hranged)).
    + exact (adds_add_variable_definition _ var k Name_mode.in_types).
  - injection Hdefined as <-. exact (conj Hranged (adds_refl _)).
Qed.

Lemma add_defined_vars_added (env env' : Meet_env.t)
    (level : Typing_env_level.t) :
  ranged (Meet_env.typing_env env) ->
  add_defined_vars choices env level = Some env' ->
  ranged (Meet_env.typing_env env')
  /\ adds_in_range (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold add_defined_vars, Typing_env_level.fold_on_defined_vars.
  intros Hranged.
  assert (Hacc :
    forall e : Meet_env.t,
      Some (Some env) = Some (Some e) ->
      ranged (Meet_env.typing_env e)
      /\ adds_in_range (Meet_env.typing_env env) (Meet_env.typing_env e))
    by (intros e He; injection He as <-; exact (conj Hranged (adds_refl _))).
  revert Hacc. generalize (Some (Some env)) as acc.
  generalize (Typing_env_level.variables_in_order level) as vars.
  match goal with
  | |- context [List.fold_left ?f _ _] => set (step := f)
  end.
  induction vars as [ | var vars IH]; intros acc Hacc Hfold.
  - cbn in Hfold. destruct acc as [[env0 | ] | ]; try discriminate Hfold.
    injection Hfold as <-. exact (Hacc env0 eq_refl).
  - cbn [List.fold_left] in Hfold.
    apply (IH (step acc var)); [ | exact Hfold ].
    intros e He. unfold step in He.
    destruct acc as [[env0 | ] | ]; cbv beta iota in He;
      try discriminate He;
      destruct (Typing_env_level.find_kind level var) as [k | ];
      cbv beta iota in He; try discriminate He.
    injection He as He.
    destruct (Hacc env0 eq_refl) as [Hranged0 Hadds0].
    destruct (define_in_types_added env0 e var k Hranged0 He)
      as [Hranged1 Hadds1].
    exact (conj Hranged1 (adds_trans _ _ _ Hadds0 Hadds1)).
Qed.

(* What [meet_disjunction] answers where one alternative is bottom:
   what the other added, one scope further, goes to the environment of
   the meet. *)
Definition direct_return {A : Type} (initial_env : Meet_env.t)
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

(* The level that is cut has only equations in range; they are added
   again to the environment of the meet. *)
Lemma direct_return_added {A : Type} (initial_env scoped_env : Meet_env.t)
    (result r : meet_return_value A) (env' : Meet_env.t) :
  ranged (Meet_env.typing_env initial_env) ->
  adds_in_range
    (Typing_env.increment_scope (Meet_env.typing_env initial_env))
    (Meet_env.typing_env scoped_env) ->
  direct_return initial_env
    (Typing_env.current_scope (Meet_env.typing_env initial_env)) result
    scoped_env
  = Some (Meet_result.Ok r env') ->
  ranged (Meet_env.typing_env env')
  /\ adds_in_range (Meet_env.typing_env initial_env)
       (Meet_env.typing_env env')
  /\ r = result.
Proof.
  intros Hranged Hadds. unfold direct_return.
  destruct (Typing_env.cut (Meet_env.typing_env scoped_env) _)
    as [level | ] eqn:Hcut; cbv beta iota; [ | discriminate ].
  pose proof (cut_of_entered _ _ level Hadds Hcut) as Hlevel.
  destruct (add_defined_vars choices _ level) as [initial1 | ] eqn:Hdefined;
    cbv beta iota; [ | discriminate ].
  destruct (add_defined_vars_added
              (Meet_env.with_names_to_avoid initial_env
                 (Meet_env.names_to_avoid scoped_env))
              initial1 level Hranged Hdefined)
    as [Hranged1 Hadds1].
  unfold Meet_env.add_env_extension_strict.
  destruct (Typing_env.is_bottom (Meet_env.typing_env initial1));
    [ discriminate | ].
  unfold extension_of_level, Meet_env.add_env_extension0.
  destruct (Meet_env.add_equations0 true initial1 _ mh) as [[env1 | ] | ]
    eqn:Hfold; cbv beta iota; [ | discriminate | discriminate ].
  intros [= <- <-].
  destruct (add_equations0_added mh Hmh _
              (compact_values_in name_eqb _ _
                 (compact_values_in name_eqb _ _ Hlevel))
              initial1 _ Hranged1 Hfold)
    as [Hranged2 Hadds2].
  split; [ exact Hranged2 | ].
  split; [ exact (adds_trans _ _ _ Hadds1 Hadds2) | reflexivity ].
Qed.

(* The meet of one side, where it answers: the environment answered
   has the invariant and adds in range, and the answer has a
   property. *)
Definition side_adds {A : Type}
    (meet_a : Meet_env.t -> A -> A -> option (Meet_result.t A)) (a1 a2 : A)
    (Q : meet_return_value A -> Prop) : Prop :=
  forall (env env_a : Meet_env.t) (ra : meet_return_value A),
    ranged (Meet_env.typing_env env) ->
    meet_a env a1 a2 = Some (Meet_result.Ok ra env_a) ->
    ranged (Meet_env.typing_env env_a)
    /\ adds_in_range (Meet_env.typing_env env) (Meet_env.typing_env env_a)
    /\ Q ra.

(* The meet of a disjunction of which neither input has an extension,
   where the second alternative is bottom in any environment. The first
   is met one scope further; the level that it added is cut, and its
   equations are added to the environment of the meet. *)
Lemma disjunction_first_left {A B : Type}
    (meet_a : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (meet_b : Meet_env.t -> B -> B -> option (Meet_result.t B))
    (bottom_a : unit -> A) (bottom_b : unit -> B)
    (rb : meet_return_value unit) (Q : meet_return_value A -> Prop)
    (env env' : Meet_env.t) (a1 a2 : A) (b1 b2 : B)
    (r : meet_return_value (A * B * variant_extensions)) :
  ranged (Meet_env.typing_env env) ->
  side_adds meet_a a1 a2 Q ->
  (forall env_b : Meet_env.t,
     meet_b env_b b1 b2 = Some (Meet_result.Bottom rb)) ->
  meet_disjunction join choices mh meet_a meet_b bottom_a bottom_b env a1 b1
    No_extensions a2 b2 No_extensions
  = Some (Meet_result.Ok r env') ->
  ranged (Meet_env.typing_env env')
  /\ adds_in_range (Meet_env.typing_env env) (Meet_env.typing_env env')
  /\ exists ra : meet_return_value A,
       Q ra
       /\ r
          = combine_meet_return_values ra rb
              (fun _ =>
                 (extract_value ra a1 a2, bottom_b tt, No_extensions)).
Proof.
  intros Hranged Ha Hb Hmeet.
  unfold meet_disjunction in Hmeet.
  cbv beta iota zeta
    delta [Meet_env.enter_scope Meet_env.final_typing_env_strict
           Meet_env.final_typing_env] in Hmeet.
  destruct (meet_a _ a1 a2) as [[ra0 | ra env_a] | ] eqn:Ha1 in Hmeet;
    cbv beta iota in Hmeet; [ | | discriminate Hmeet ].
  - rewrite Hb in Hmeet. cbv beta iota in Hmeet. discriminate Hmeet.
  - rewrite Hb in Hmeet. cbv beta iota in Hmeet.
    match type of Ha1 with
    | meet_a ?scoped _ _ = _ =>
      destruct (Ha scoped env_a ra Hranged Ha1) as (_ & Hadds_a & HQ)
    end.
    destruct (direct_return_added env env_a _ r env' Hranged Hadds_a Hmeet)
      as (Hranged' & Hadds' & ->).
    split; [ exact Hranged' | ]. split; [ exact Hadds' | ].
    exists ra. split; [ exact HQ | reflexivity ].
Qed.

(* The meet of the immediates of two heads of [tag_immediate], where
   one of the two types is an alias type: it adds in range, and answers
   an input. *)
Lemma immediates_side_adds (t1 t2 : flambda_type) :
  type_numbers_in_range t1 ->
  type_numbers_in_range t2 ->
  get_alias_opt t1 <> None \/ get_alias_opt t2 <> None ->
  side_adds (meet_unknown (FlambdaMeet.meet mh) is_obviously_bottom)
    (Or_unknown.Known t1) (Or_unknown.Known t2)
    (fun ra => forall x : Or_unknown.t flambda_type, ra <> New_result x).
Proof.
  intros Ht1 Ht2 Halias env env_a ra Hranged.
  cbv beta iota delta [meet_unknown].
  destruct (is_obviously_bottom t1 && is_obviously_bottom t2);
    [ discriminate | ].
  destruct (is_obviously_bottom t1); [ discriminate | ].
  destruct (is_obviously_bottom t2); [ discriminate | ].
  intros Ha.
  destruct (mapped_ok _ _ _ _ Ha) as (r1 & Hm & ->).
  destruct (meet_type_added mh Hmh env env_a t1 t2 r1 Hranged Ht1 Ht2 Hm)
    as (Hranged1 & Hadds1 & Hnew).
  split; [ exact Hranged1 | ]. split; [ exact Hadds1 | ].
  apply map_not_new. intros ty ->.
  destruct Hnew as (_ & Hnone1 & Hnone2).
  destruct Halias as [Hsome | Hsome];
    [ exact (Hsome Hnone1) | exact (Hsome Hnone2) ].
Qed.

(* The meet of two variants that have no block, no relation and no
   extension, and whose immediates are two types in range of which one
   is an alias type. The blocks are bottom, so the immediates are the
   alternative that is left. *)
Lemma meet_variant_added (env env' : Meet_env.t) (t1 t2 : flambda_type)
    (r :
      meet_return_value
        (option variable * option variable
         * Or_unknown.t row_like_for_blocks * Or_unknown.t flambda_type
         * variant_extensions)) :
  ranged (Meet_env.typing_env env) ->
  type_numbers_in_range t1 ->
  type_numbers_in_range t2 ->
  get_alias_opt t1 <> None \/ get_alias_opt t2 <> None ->
  meet_variant join choices mh env None None
    (Or_unknown.Known row_like_for_blocks_bottom) (Or_unknown.Known t1) None
    None (Or_unknown.Known row_like_for_blocks_bottom) (Or_unknown.Known t2)
    No_extensions No_extensions
  = Some (Meet_result.Ok r env') ->
  ranged (Meet_env.typing_env env')
  /\ adds_in_range (Meet_env.typing_env env) (Meet_env.typing_env env')
  /\ forall x, r <> New_result x.
Proof.
  intros Hranged Ht1 Ht2 Halias.
  cbv beta iota zeta delta [meet_variant combine_results2 meet_relation].
  match goal with
  | |- context [meet_disjunction ?j ?c ?m ?ma ?mb ?ba ?bb ?e ?a1 ?b1 ?x1 ?a2
                  ?b2 ?x2] =>
    destruct (meet_disjunction j c m ma mb ba bb e a1 b1 x1 a2 b2 x2)
      as [[rb0 | r0 env0] | ] eqn:Hd
  end; cbn [option_map map_result]; [ discriminate | | discriminate ].
  match type of Hd with
  | meet_disjunction _ _ _ ?ma ?mb ?ba ?bb _ ?a1 ?b1 _ ?a2 ?b2 _ = _ =>
    destruct (disjunction_first_left ma mb ba bb Both_inputs
                (fun ra =>
                   forall x : Or_unknown.t flambda_type, ra <> New_result x)
                env env0 a1 a2 b1 b2 r0 Hranged
                (immediates_side_adds t1 t2 Ht1 Ht2 Halias)
                (fun _ => eq_refl) Hd)
      as (Hranged0 & Hadds0 & ra & HQ & ->)
  end.
  destruct ra as [ | | | x]; [ | | | exfalso; exact (HQ x eq_refl) ];
    cbn [combine_meet_return_values map_result]; intros [= <- <-];
    (split; [ exact Hranged0 | split; [ exact Hadds0 | ] ]);
    intros y; discriminate.
Qed.

(* The meet of the heads of [tag_immediate t1] and [tag_immediate t2],
   where the two types are in range and one of them is an alias type.
   Both heads are not null, so the null alternative is bottom; the meet
   has two cuts, one for the variant and one for the value. *)
Lemma meet_tagged_heads_added (env env' : Meet_env.t) (t1 t2 : flambda_type)
    (r : meet_return_value head_of_kind_value) :
  ranged (Meet_env.typing_env env) ->
  type_numbers_in_range t1 ->
  type_numbers_in_range t2 ->
  get_alias_opt t1 <> None \/ get_alias_opt t2 <> None ->
  meet_head_of_kind_value join choices mh env (tagged_head t1)
    (tagged_head t2)
  = Some (Meet_result.Ok r env') ->
  ranged (Meet_env.typing_env env')
  /\ adds_in_range (Meet_env.typing_env env) (Meet_env.typing_env env')
  /\ forall head : head_of_kind_value, r <> New_result head.
Proof.
  intros Hranged Ht1 Ht2 Halias.
  cbv beta iota zeta delta [tagged_head meet_head_of_kind_value].
  match goal with
  | |- context [meet_disjunction ?j ?c ?m ?ma ?mb ?ba ?bb ?e ?a1 ?b1 ?x1 ?a2
                  ?b2 ?x2] =>
    destruct (meet_disjunction j c m ma mb ba bb e a1 b1 x1 a2 b2 x2)
      as [[rb0 | r0 env0] | ] eqn:Hd
  end; cbn [option_map map_result]; [ discriminate | | discriminate ].
  match type of Hd with
  | meet_disjunction _ _ _ ?ma ?mb ?ba ?bb _ ?a1 ?b1 _ ?a2 ?b2 _ = _ =>
    assert (Hside :
      side_adds ma a1 a2
        (fun ra =>
           forall x : or_unknown_or_bottom head_of_kind_value_non_null,
             ra <> New_result x));
    [ | destruct (disjunction_first_left ma mb ba bb Both_inputs
                    (fun ra =>
                       forall
                         x : or_unknown_or_bottom head_of_kind_value_non_null,
                         ra <> New_result x)
                    env env0 a1 a2 b1 b2 r0 Hranged Hside (fun _ => eq_refl)
                    Hd)
        as (Hranged0 & Hadds0 & ra & HQ & ->) ]
  end.
  - intros env_s env_a ra Hranged_s.
    cbv beta iota zeta
      delta [meet_or_unknown_or_bottom meet_head_of_kind_value_non_null].
    intros Ha.
    destruct (mapped_ok _ _ _ _ Ha) as (r1 & Ha1 & ->).
    destruct (mapped_ok _ _ _ _ Ha1) as (r2 & Hvariant & ->).
    destruct (meet_variant_added env_s env_a t1 t2 r2 Hranged_s Ht1 Ht2
                Halias Hvariant)
      as (Hranged1 & Hadds1 & Hnew).
    split; [ exact Hranged1 | ]. split; [ exact Hadds1 | ].
    apply map_not_new. apply map_not_new. exact Hnew.
  - destruct ra as [ | | | x]; [ | | | exfalso; exact (HQ x eq_refl) ];
      cbn [combine_meet_return_values map_result]; intros [= <- <-];
      (split; [ exact Hranged0 | split; [ exact Hadds0 | ] ]);
      intros y; discriminate.
Qed.

End Disjunction.

(* ======================================================================== *)
(* The meet of expanded types keeps the range                               *)
(* ======================================================================== *)

(* What the second expanded type may be, where the first is the form of
   the wide witness: unknown or bottom; the head of
   [any_tagged_immediate], of the binder's type or of null; the head of
   [tag_immediate] of a type whose numbers are in range (a set, the
   alias type of a simple, the type of one naked immediate); or a head
   of another kind. *)
Lemma wide_right_cases (e2 : Expanded_type.t) :
  shape e2
  \/ (exists c : const,
        e2 = Expanded_type.create_const c /\ const_in_range c = true) ->
  settled e2
  \/ (exists head2 : head_of_kind_value,
        e2 = Expanded_type.create_value head2
        /\ (head2 = any_tagged_immediate_head \/ head2 = binder_value_head
            \/ head2 = head_of_kind_value_null))
  \/ (exists t2 : flambda_type,
        e2 = Expanded_type.create_value (tagged_head t2)
        /\ type_numbers_in_range t2)
  \/ (exists head : head_of_kind_naked_immediate,
        Expanded_type.descr e2 = Ok (Expanded_type.Head_naked_immediate head))
  \/ (exists (k : naked_number_kind) (numbers : list Z),
        Expanded_type.descr e2
        = Ok (Expanded_type.Head_naked_number k numbers)).
Proof.
  intros [Hshape | (c & -> & Hc)].
  - destruct (shape_cases e2 Hshape)
      as [[Hsettled
          | [-> | [(b & -> & Hset) | [(b & -> & Hset) | (_ & ->)]]]]
         | (s & -> & Hs)].
    + left. exact Hsettled.
    + right. left. eexists. split; [ reflexivity | left; reflexivity ].
    + right. right. right. left. eexists. reflexivity.
    + right. right. left. exists (naked_immediates_set b).
      split; [ reflexivity | ].
      left. right. right. left. exists b. split; [ reflexivity | exact Hset ].
    + right. left. eexists.
      split; [ reflexivity | right; left; reflexivity ].
    + right. right. left. eexists.
      split; [ reflexivity | exact (alias_in_range _ s Hs) ].
  - destruct c as [i | i | f | f | i | i | i | i | i | bits | bits | bits | i
                  | | k];
      try (right; right; right; right; eexists; eexists; reflexivity).
    + right. right. right. left. eexists. reflexivity.
    + right. right. left. exists (this_naked_immediate i).
      split; [ reflexivity | ].
      exact (alias_in_range (Naked_number Kind_naked_immediate)
               (Const (Naked_immediate i)) Hc).
    + right. left. eexists.
      split; [ reflexivity | right; right; reflexivity ].
    + left. left. reflexivity.
Qed.

(* An answer of the meet of two heads of values that has the invariant,
   adds in range and is an input, as an answer of the meet of expanded
   types. *)
Lemma value_answer_added (env : Meet_env.t)
    (x : option (Meet_result.t head_of_kind_value))
    (result : Meet_result.t Expanded_type.t) :
  (forall (r : meet_return_value head_of_kind_value) (env' : Meet_env.t),
     x = Some (Meet_result.Ok r env') ->
     ranged (Meet_env.typing_env env')
     /\ adds_in_range (Meet_env.typing_env env) (Meet_env.typing_env env')
     /\ forall head : head_of_kind_value, r <> New_result head) ->
  option_map (map_result Expanded_type.create_value) x = Some result ->
  match result with
  | Meet_result.Bottom _ => True
  | Meet_result.Ok r env' =>
    ranged (Meet_env.typing_env env')
    /\ adds_in_range (Meet_env.typing_env env) (Meet_env.typing_env env')
    /\ match r with
       | New_result e' => shape e'
       | Left_input | Right_input | Both_inputs => True
       end
  end.
Proof.
  intros Hanswer.
  destruct x as [[rb | r env'] | ]; cbn [option_map map_result];
    [ | | discriminate ].
  - intros [= <-]. exact I.
  - destruct (Hanswer r env' eq_refl) as (Hranged' & Hadds' & Hnew).
    destruct r as [ | | | head]; intros [= <-];
      [ exact (conj Hranged' (conj Hadds' I)) ..
      | exfalso; exact (Hnew head eq_refl) ].
Qed.

(* The model's meet of expanded types keeps the range, by induction on
   the fuel. Without the flag: for any join. With the flag: for a join
   that answers the typing environment that it was given, where it is
   given two environments to which nothing was added. *)
Lemma meet_expanded_head_keeps_ranged (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) :
  (with_binder = true -> joins_two_of_nothing join) ->
  keeps_ranged (Meet.meet_expanded_head join choices fuel).
Proof.
  intros Hjoins. induction fuel as [ | fuel IH];
    intros env e1 e2 result Hranged Hshape1 Hright Hmeet;
    [ discriminate Hmeet | ].
  destruct (shape_cases e1 Hshape1) as [Hsteady1 | (s & -> & Hs)].
  - destruct (right_cases e2 Hright) as [Hsteady2 | (s' & -> & Hs')].
    + (* Two forms of draft 29: the typing environment is kept. *)
      pose proof (meet_expanded_head_steady join choices (S fuel) env e1 e2
                    result Hjoins Hsteady1 Hsteady2 Hmeet) as Hanswer.
      destruct result as [rb | r env']; [ exact I | ].
      destruct Hanswer as [Henv Hnew]. rewrite Henv.
      exact (conj Hranged (conj (adds_refl _) Hnew)).
    + (* A form of draft 29 on the left, the form more on the right. *)
      cbn [Meet.meet_expanded_head] in Hmeet.
      unfold meet_expanded_head_step in Hmeet.
      destruct Hsteady1
        as [[Hleft | Hleft]
           | [-> | [(a & -> & Hrange) | [(a & -> & Hrange) | (Hb & ->)]]]].
      * rewrite Hleft in Hmeet.
        cbn [Expanded_type.descr Expanded_type.create_value
             meet_or_unknown_or_bottom] in Hmeet.
        injection Hmeet as <-. exact (conj Hranged (conj (adds_refl _) I)).
      * rewrite Hleft in Hmeet.
        cbn [Expanded_type.descr Expanded_type.create_value
             meet_or_unknown_or_bottom] in Hmeet.
        injection Hmeet as <-. exact I.
      * cbn [Expanded_type.descr Expanded_type.create_value
             meet_or_unknown_or_bottom meet_expanded_head0] in Hmeet.
        refine (value_answer_added env _ result _ Hmeet).
        intros r env' Hvalue.
        destruct (meet_alias_head_kept join choices _ env env' s' _ _ r
                    (or_intror (conj eq_refl (or_introl eq_refl))) Hvalue)
          as [Henv Hnew].
        rewrite Henv. exact (conj Hranged (conj (adds_refl _) Hnew)).
      * cbn [Expanded_type.descr Expanded_type.create_value
             Expanded_type.create_naked_immediate meet_or_unknown_or_bottom
             meet_expanded_head0] in Hmeet.
        discriminate Hmeet.
      * cbn [Expanded_type.descr Expanded_type.create_value
             meet_or_unknown_or_bottom meet_expanded_head0] in Hmeet.
        refine (value_answer_added env _ result _ Hmeet).
        intros r env' Hvalue.
        exact (meet_tagged_heads_added join choices _ IH env env'
                 (naked_immediates_set a)
                 (alias_type_of (Naked_number Kind_naked_immediate) s') r
                 Hranged
                 (or_introl
                    (or_intror
                       (or_intror
                          (or_introl (ex_intro _ a (conj eq_refl Hrange))))))
                 (alias_in_range _ s' Hs')
                 (or_intror (alias_type_is_alias _ s')) Hvalue).
      * cbn [Expanded_type.descr Expanded_type.create_value
             meet_or_unknown_or_bottom meet_expanded_head0] in Hmeet.
        refine (value_answer_added env _ result _ Hmeet).
        intros r env' Hvalue.
        destruct (meet_alias_head_kept join choices _ env env' s' _ _ r
                    (or_intror (conj eq_refl (or_intror eq_refl))) Hvalue)
          as [Henv Hnew].
        rewrite Henv. exact (conj Hranged (conj (adds_refl _) Hnew)).
  - (* The form more on the left. *)
    cbn [Meet.meet_expanded_head] in Hmeet.
    unfold meet_expanded_head_step in Hmeet.
    destruct (wide_right_cases e2 Hright)
      as [[Hdescr | Hdescr]
         | [(head2 & -> & Hhead2)
           | [(t2 & -> & Ht2) | [(head & Hdescr) | (k & ns & Hdescr)]]]].
    + rewrite Hdescr in Hmeet.
      cbn [Expanded_type.descr Expanded_type.create_value
           meet_or_unknown_or_bottom] in Hmeet.
      injection Hmeet as <-. exact (conj Hranged (conj (adds_refl _) I)).
    + rewrite Hdescr in Hmeet.
      cbn [Expanded_type.descr Expanded_type.create_value
           meet_or_unknown_or_bottom] in Hmeet.
      injection Hmeet as <-. exact I.
    + cbn [Expanded_type.descr Expanded_type.create_value
           meet_or_unknown_or_bottom meet_expanded_head0] in Hmeet.
      refine (value_answer_added env _ result _ Hmeet).
      intros r env' Hvalue.
      destruct (meet_alias_head_kept join choices _ env env' s _ _ r
                  (or_introl (conj eq_refl Hhead2)) Hvalue)
        as [Henv Hnew].
      rewrite Henv. exact (conj Hranged (conj (adds_refl _) Hnew)).
    + cbn [Expanded_type.descr Expanded_type.create_value
           meet_or_unknown_or_bottom meet_expanded_head0] in Hmeet.
      refine (value_answer_added env _ result _ Hmeet).
      intros r env' Hvalue.
      exact (meet_tagged_heads_added join choices _ IH env env'
               (alias_type_of (Naked_number Kind_naked_immediate) s) t2 r
               Hranged (alias_in_range _ s Hs) Ht2
               (or_introl (alias_type_is_alias _ s)) Hvalue).
    + rewrite Hdescr in Hmeet.
      cbn [Expanded_type.descr Expanded_type.create_value
           meet_or_unknown_or_bottom meet_expanded_head0] in Hmeet.
      discriminate Hmeet.
    + rewrite Hdescr in Hmeet.
      cbn [Expanded_type.descr Expanded_type.create_value
           meet_or_unknown_or_bottom meet_expanded_head0] in Hmeet.
      discriminate Hmeet.
Qed.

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
              (meet_expanded_head_keeps_ranged join choices fuel Hjoins) te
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
              (meet_expanded_head_keeps_ranged join choices fuel Hjoins)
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
      as [[Hsettled
          | [-> | [(set & -> & Hset) | [(set & -> & _) | (_ & ->)]]]]
         | (s & -> & _)].
    + destruct e as [k d]. unfold settled in Hsettled. cbn in Hsettled.
      destruct Hsettled as [-> | ->]; destruct k as [ | [] | | ]; cbn;
        discriminate.
    + cbn. discriminate.
    + cbn. unfold Provers.these_immediates.
      destruct (Keyed.is_empty set); [ discriminate | ].
      intros [= <-]. exact Hset.
    + cbn. discriminate.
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
      as [[Hsettled
          | [-> | [(set & -> & _) | [(set & -> & Hset) | (_ & ->)]]]]
         | (s & -> & Hs)].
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
    + cbn.
      match goal with
      | |- context [Provers.prove_naked_immediates_generic te ?t] =>
        destruct (Provers.prove_naked_immediates_generic te t)
          as [[proved | | ] | ] eqn:Hproved
      end;
        cbn; try discriminate.
      intros [= <-].
      exact (prove_naked_immediates_in_range te _ proved Henv
               (alias_in_range (Naked_number Kind_naked_immediate) s Hs)
               Hproved).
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
      as [[Hsettled
          | [-> | [(set & -> & _) | [(set & -> & Hset) | (_ & ->)]]]]
         | (s & -> & Hs)].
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
    + cbn.
      match goal with
      | |- context [Provers.prove_naked_immediates_generic te ?t] =>
        destruct (Provers.prove_naked_immediates_generic te t)
          as [[proved | | ] | ] eqn:Hproved
      end;
        cbn; try discriminate.
      * intros [= <-].
        exact (prove_naked_immediates_in_range te _ proved Henv
                 (alias_in_range (Naked_number Kind_naked_immediate) s Hs)
                 Hproved).
      * intros [= <-]. intros j [].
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
  left. right. right. right. right. left.
  split; [ exact Hb | reflexivity ].
Qed.

(* The form of the wide witness: [tag_immediate] of the alias type of
   a simple in range, and the shape that [%untag_imm] gives for a
   variable. *)
Theorem tag_immediate_of_alias_numbers_in_range (s : simple) :
  simple_in_range s = true ->
  type_numbers_in_range
    (tag_immediate (alias_type_of (Naked_number Kind_naked_immediate) s)).
Proof.
  intros Hs. left. right. right. right. right. right. exists s.
  split; [ reflexivity | exact Hs ].
Qed.

Theorem tagged_immediate_alias_to_numbers_in_range (u : variable) :
  type_numbers_in_range (tagged_immediate_alias_to u).
Proof.
  exact (tag_immediate_of_alias_numbers_in_range (Var u) eq_refl).
Qed.

End Shapes.
