(* A typing environment passes over a variable: the two queries that
   Simplify makes for a simple that occurs in a term never answer it.

   The queries are [Typing_env.type_simple_in_term_exn] and
   [Typing_env.get_canonical_simple_exn] (FlambdaTypingEnv.v), asked
   for the normal name mode.

   [usable_in_terms tenv s]: the simple has the normal name mode in
   [tenv], with the variables bound at [min_binding_time] or later in
   scope. [passed_over tenv x]: [tenv] knows the variable [x], and
   either [x] is not usable in terms, or [x] is not canonical and its
   class has a simple [w] that is usable in terms and is earlier than
   [x] in the order that chooses the canonical element.

   NEVER ANSWERED. [passed_over_not_typed] and
   [passed_over_not_canonical]: in an environment that has the
   invariant ([typing_env_invariant]), neither query answers a
   variable that is passed over, whatever simple is asked about.

   KEPT, by the calls that do not meet. [passed_kept tenv tenv']: the
   least binding time is the same, each variable that [tenv] knows has
   in [tenv'] the binding time and the name mode that it has in
   [tenv], two simples that are in one class are in one class, and a
   simple that is not canonical is not canonical.
   [passed_kept_passed_over]: such a call keeps [passed_over].
   [add_variable_definition] of a variable that the environment does
   not know, [add_symbol_definition], [increment_scope],
   [bump_current_level_scope], [with_code_age_relation],
   [replace_equation] and [make_bottom] have [passed_kept].
   [closure_env_passes_over]: after [closure_env], from an environment
   that has the invariant, every variable that it knows is passed
   over.

   MADE. [tenv] has the invariant and does not know [x]; the first
   query on a simple answers the type [ty] and the simple [c]; [x] is
   defined at the kind of [ty], with any name mode, and
   [Flambda2_types.add_equation] gives it [ty], with any join, choices
   and fuel.
   - [let_of_simple_passed_over]: if the environment answered is not
     bottom, it passes over [x].
   - [alias_of_new_variable_not_bottom]: it is not bottom if [tenv] is
     not bottom and has no bottom type ([no_bottom_types],
     FlambdaMeetSpec.v).
   - [let_of_simple_made]: so, from such a [tenv], the environment
     answered passes over [x].
   From a [tenv] that is bottom the conclusion can be false
   (PassedOverExample.v). *)

(* This copy is B6's file with the places changed that the model with a
   number of turns in the meet's environment forces (item B2S; the tree
   overnight-8dec/stream-b/b2/strict-trial/tree). There the functions
   that add a type to a canonical element are one function on a number
   of turns. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs FlambdaCodeAgeRelation
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetEnvAliasStepProofs
  HoldsAliased.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The relation                                                             *)
(* ======================================================================== *)

(* The simple has the normal name mode, where the variables bound at
   the least binding time of the environment or later are in scope. *)
Definition usable_in_terms (tenv : Typing_env.t) (s : simple) : Prop :=
  Aliases.compute_name_mode (Typing_env.names_to_types tenv) s
    (Typing_env.min_binding_time tenv)
  = Name_mode.Normal.

(* The environment knows the variable, and the variable is not usable
   in terms, or it is not canonical and a simple of its class is usable
   in terms and earlier than it. *)
Definition passed_over (tenv : Typing_env.t) (x : variable) : Prop :=
  Typing_env.mem None tenv (Name_var x) = true
  /\ (~ usable_in_terms tenv (Var x)
      \/ (~ is_canonical (Typing_env.aliases tenv) (Var x)
          /\ exists w : simple,
               aliased (Typing_env.aliases tenv) (Var x) w
               /\ usable_in_terms tenv w
               /\ Aliases.defined_earlier
                    (Typing_env.binding_time_resolver tenv)
                    (Typing_env.names_to_types tenv) w (Var x)
                  = true)).

(* ======================================================================== *)
(* Name modes                                                               *)
(* ======================================================================== *)

(* Only the normal name mode is at least the normal one. *)
Lemma at_least_normal (name_mode : Name_mode.t) :
  name_mode_at_least name_mode Name_mode.Normal
  <-> name_mode = Name_mode.Normal.
Proof.
  split.
  - intros (c & Hc & Hle).
    destruct name_mode; cbn in Hc; injection Hc as <-;
      [ reflexivity | lia | lia ].
  - intros ->. exists 0. split; [ reflexivity | lia ].
Qed.

(* A name mode that is normal in a scope is normal. *)
Lemma scoped_normal (binding_time_and_mode : Binding_time.With_name_mode.t)
    (min_binding_time : Binding_time.t) :
  Binding_time.With_name_mode.scoped_name_mode binding_time_and_mode
    min_binding_time
  = Name_mode.Normal ->
  Binding_time.With_name_mode.name_mode binding_time_and_mode
  = Name_mode.Normal.
Proof.
  unfold Binding_time.With_name_mode.scoped_name_mode.
  destruct (_ || _); intros H; [ exact H | discriminate H ].
Qed.

(* A variable that is usable in terms is known. *)
Lemma usable_variable_known (tenv : Typing_env.t) (y : variable) :
  usable_in_terms tenv (Var y) ->
  Typing_env.mem None tenv (Name_var y) = true.
Proof.
  unfold usable_in_terms, Aliases.compute_name_mode,
    Aliases.binding_time_and_name_mode.
  rewrite mem_var_is_bound. unfold Keyed.is_bound.
  destruct (Keyed.lookup name_eqb (Name_var y)
              (Typing_env.names_to_types tenv)) as [[ty b] | ];
    intros H; [ reflexivity | discriminate H ].
Qed.

(* ======================================================================== *)
(* What the aliases answer for the normal name mode                         *)
(* ======================================================================== *)

Section Answer.

Context {A : Type}.

Variable resolver : name -> Binding_time.With_name_mode.t.
Variable names : Keyed.finite_map name (A * Binding_time.With_name_mode.t).
Variable t : Aliases.t.
Variable min_binding_time : Binding_time.t.

Hypothesis consistent : aliases_consistent t.
Hypothesis recorded : name_modes_recorded names t.

(* The name mode that the query takes the canonical element to have,
   where its caller gives the name mode of the element in the scope. *)
Lemma canonical_name_mode_scoped (element : simple) :
  canonical_name_mode names t element
    (Aliases.compute_name_mode names element min_binding_time)
    min_binding_time
  = Aliases.compute_name_mode names (canonical_element_of t element)
      min_binding_time.
Proof.
  unfold canonical_name_mode, canonical_element_of.
  destruct (Aliases.canonical t element); reflexivity.
Qed.

(* A name that is listed under a canonical element is in its class. *)
Lemma listed_canonical (c : simple) (n : name) (name_mode : Name_mode.t) :
  Keyed.lookup name_eqb n (Aliases.get_aliases_of_canonical_element t c)
  = Some name_mode ->
  canonical_element_of t (simple_of_name n) = c.
Proof.
  intros Hlookup.
  assert (Hlisted : listed_alias t c n).
  { unfold listed_alias, Aliases.Aliases_of_canonical_element.mem,
      Keyed.is_bound.
    rewrite Hlookup. reflexivity. }
  apply (proj2 (proj2 consistent n c)) in Hlisted.
  unfold demoted_to in Hlisted.
  unfold canonical_element_of, Aliases.canonical.
  destruct n as [y | sym]; cbn [simple_of_name name_of_simple];
    rewrite Hlisted; reflexivity.
Qed.

(* The answer for the normal name mode is usable in terms. *)
Lemma normal_answer_usable (element answer : simple) :
  Aliases.get_canonical_element_exn resolver names t element
    (Aliases.compute_name_mode names element min_binding_time)
    Name_mode.Normal min_binding_time
  = Some answer ->
  Aliases.compute_name_mode names answer min_binding_time = Name_mode.Normal.
Proof.
  intros Hanswer.
  destruct (canonical_at_mode_name_mode _ _ _ _ _ _ _ _ _ Hanswer)
    as [[-> Hmode] | Hmode]; apply at_least_normal; exact Hmode.
Qed.

(* The answer for the normal name mode is not a variable that is not
   usable in terms, nor one that is not canonical and has in its class
   a simple that is usable in terms and earlier. *)
Lemma normal_answer_not_passed (element answer : simple) (x : variable) :
  Aliases.get_canonical_element_exn resolver names t element
    (Aliases.compute_name_mode names element min_binding_time)
    Name_mode.Normal min_binding_time
  = Some answer ->
  Aliases.compute_name_mode names (Var x) min_binding_time
  <> Name_mode.Normal
  \/ (~ is_canonical t (Var x)
      /\ exists w : simple,
           aliased t (Var x) w
           /\ Aliases.compute_name_mode names w min_binding_time
              = Name_mode.Normal
           /\ Aliases.defined_earlier resolver names w (Var x) = true) ->
  answer <> Var x.
Proof.
  intros Hanswer Hpassed ->.
  pose proof (normal_answer_usable _ _ Hanswer) as Hx_usable.
  destruct Hpassed as [Hnot | (Hnot_canonical & w & Haliased & Hw & Hearlier)];
    [ exact (Hnot Hx_usable) | ].
  pose proof (canonical_name_mode_scoped element) as Hmode.
  set (c := canonical_element_of t element) in *.
  assert (Hnot_usable :
    Aliases.compute_name_mode names c min_binding_time <> Name_mode.Normal ->
    False).
  { (* The canonical element is not usable: the answer is the earliest
       alias that is. *)
    intros Hc.
    destruct (earliest_alias _ resolver names t element
                (Aliases.compute_name_mode names element min_binding_time)
                Name_mode.Normal min_binding_time (Var x))
      as (n & order & Hn & Horder & [Hlookup Hscoped] & Hleast);
      [ rewrite Hmode; intros H; apply at_least_normal in H; exact (Hc H)
      | exact Hanswer | ].
    apply at_least_normal in Horder. subst order.
    assert (Hname : n = Name_var x).
    { destruct n as [y | sym]; [ | discriminate Hn ].
      injection Hn as ->. reflexivity. }
    subst n. fold c in Hlookup, Hleast.
    pose proof (listed_canonical c (Name_var x) _ Hlookup) as Hx_class.
    cbn [simple_of_name] in Hx_class.
    unfold aliased in Haliased. rewrite Hx_class in Haliased.
    (* [w] is the canonical element, or a name demoted to it. *)
    unfold canonical_element_of, Aliases.canonical in Haliased.
    destruct (name_of_simple w) as [nw | ] eqn:Hname_w.
    2: { rewrite <- Haliased in Hw. exact (Hc Hw). }
    destruct (Keyed.lookup name_eqb nw (Aliases.canonical_elements t))
      as [c0 | ] eqn:Hdemoted.
    2: { rewrite <- Haliased in Hw. exact (Hc Hw). }
    subst c0.
    assert (Hw_name : w = simple_of_name nw).
    { destruct w as [y | sym | cst]; cbn in Hname_w;
        [ injection Hname_w as <-; reflexivity
        | injection Hname_w as <-; reflexivity
        | discriminate Hname_w ]. }
    subst w.
    pose proof (proj1 (proj2 consistent nw c) Hdemoted) as Hlisted.
    unfold listed_alias, Aliases.Aliases_of_canonical_element.mem,
      Keyed.is_bound in Hlisted.
    destruct (Keyed.lookup name_eqb nw
                (Aliases.get_aliases_of_canonical_element t c))
      as [name_mode | ] eqn:Hlookup_w; [ | discriminate Hlisted ].
    pose proof (recorded c nw name_mode Hlookup_w) as Hrecorded.
    unfold Aliases.compute_name_mode_unscoped in Hrecorded.
    unfold Aliases.compute_name_mode in Hw.
    rewrite (scoped_normal _ _ Hw) in Hrecorded. subst name_mode.
    destruct (Hleast nw Name_mode.Normal
                (proj2 (at_least_normal _) eq_refl))
      as [_ Hnot_earlier].
    { split; [ exact Hlookup_w | right; exact Hw ]. }
    change (Var x) with (simple_of_name (Name_var x)) in Hearlier.
    rewrite defined_earlier_names in Hearlier.
    rewrite (Hnot_earlier eq_refl) in Hearlier. discriminate Hearlier. }
  destruct (Aliases.compute_name_mode names c min_binding_time) eqn:Hc;
    [ | exfalso; apply Hnot_usable; discriminate .. ].
  (* The canonical element is usable: it is the answer. *)
  rewrite canonical_at_mode in Hanswer;
    [ | rewrite Hmode; apply at_least_normal; reflexivity ].
  injection Hanswer as Hanswer. apply Hnot_canonical.
  rewrite <- Hanswer. exact (canonical_element_canonical t element consistent).
Qed.

End Answer.

(* ======================================================================== *)
(* The two queries of a typing environment                                  *)
(* ======================================================================== *)

(* The parts of the invariant that are used here. *)
Lemma invariant_for_queries (tenv : Typing_env.t) :
  typing_env_invariant tenv ->
  symbols_recorded tenv
  /\ aliases_consistent (Typing_env.aliases tenv)
  /\ name_modes_recorded (Typing_env.names_to_types tenv)
       (Typing_env.aliases tenv).
Proof.
  intros Hinvariant.
  destruct (invariant_elim tenv Hinvariant)
    as [((_ & _ & _ & _ & _ & Hsymbols) & _ & (Hconsistent & Hmodes & _)) _].
  auto.
Qed.

(* The name mode that the first query takes a simple to have is the
   one that the simple has in the scope. *)
Lemma found_name_mode (tenv : Typing_env.t) (s : simple) (ty : flambda_type)
    (binding_time_and_mode : Binding_time.With_name_mode.t) :
  symbols_recorded tenv ->
  match s with
  | Const const =>
    Some (type_for_const const, Binding_time.With_name_mode.consts)
  | Var x => Typing_env.find_with_binding_time_and_mode tenv (Name_var x) None
  | Symbol sym =>
    Typing_env.find_with_binding_time_and_mode tenv (Name_symbol sym) None
  end
  = Some (ty, binding_time_and_mode) ->
  Binding_time.With_name_mode.name_mode binding_time_and_mode
  = Aliases.compute_name_mode (Typing_env.names_to_types tenv) s
      (Typing_env.min_binding_time tenv).
Proof.
  intros Hsymbols Hfound.
  unfold Typing_env.find_with_binding_time_and_mode,
    Typing_env.find_with_binding_time_and_mode' in Hfound.
  unfold Aliases.compute_name_mode, Aliases.binding_time_and_name_mode.
  destruct s as [x | sym | cst].
  - destruct (Keyed.lookup name_eqb (Name_var x)
                (Typing_env.names_to_types tenv)) as [[ty0 b] | ];
      [ | discriminate Hfound ].
    cbn [Typing_env.check_optional_kind_matches] in Hfound.
    destruct (Typing_env.is_bottom tenv); cbn in Hfound;
      injection Hfound as _ <-; reflexivity.
  - destruct (Keyed.lookup name_eqb (Name_symbol sym)
                (Typing_env.names_to_types tenv)) as [[ty0 b] | ] eqn:Hlookup.
    + rewrite (Hsymbols sym ty0 b Hlookup) in Hfound.
      cbn [Typing_env.check_optional_kind_matches] in Hfound.
      destruct (Typing_env.is_bottom tenv); cbn in Hfound;
        injection Hfound as _ <-; reflexivity.
    + destruct (_ && _); [ | discriminate Hfound ].
      cbn in Hfound. injection Hfound as _ <-. reflexivity.
  - injection Hfound as _ <-. reflexivity.
Qed.

(* What the first query answers: the alias type of the answer of the
   aliases, at a kind. *)
Lemma type_simple_in_term_answer (tenv : Typing_env.t) (s c : simple)
    (ty : flambda_type) :
  symbols_recorded tenv ->
  Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) s
  = Some (Some (ty, c)) ->
  ty = alias_type_of (kind ty) c
  /\ Aliases.get_canonical_element_exn (Typing_env.binding_time_resolver tenv)
       (Typing_env.names_to_types tenv) (Typing_env.aliases tenv) s
       (Aliases.compute_name_mode (Typing_env.names_to_types tenv) s
          (Typing_env.min_binding_time tenv))
       Name_mode.Normal (Typing_env.min_binding_time tenv)
     = Some c.
Proof.
  intros Hsymbols Hquery. unfold Typing_env.type_simple_in_term_exn in Hquery.
  match type of Hquery with
  | context [match ?found with _ => _ end] =>
    destruct found as [[ty0 b] | ] eqn:Hfound
  end; [ | discriminate Hquery ].
  cbv beta iota zeta in Hquery.
  rewrite (found_name_mode tenv s ty0 b Hsymbols Hfound) in Hquery.
  injection Hquery as Hquery.
  destruct (Aliases.get_canonical_element_exn _ _ _ _ _ _ _) as [alias | ]
    eqn:Hanswer; [ | discriminate Hquery ].
  injection Hquery as <- <-.
  rewrite alias_step_kind_alias_type_of. split; reflexivity.
Qed.

(* What the second query answers. *)
Lemma get_canonical_simple_answer (tenv : Typing_env.t) (s c : simple) :
  Typing_env.get_canonical_simple_exn tenv (Some Name_mode.normal) None s
  = Some (Some c) ->
  Aliases.get_canonical_element_exn (Typing_env.binding_time_resolver tenv)
    (Typing_env.names_to_types tenv) (Typing_env.aliases tenv) s
    (Aliases.compute_name_mode (Typing_env.names_to_types tenv) s
       (Typing_env.min_binding_time tenv))
    Name_mode.Normal (Typing_env.min_binding_time tenv)
  = Some c.
Proof.
  unfold Typing_env.get_canonical_simple_exn,
    Typing_env.binding_time_and_mode_of_simple,
    Typing_env.binding_time_and_mode.
  intros Hquery.
  assert (Hmode :
    forall name_mode : Name_mode.t,
      option_map Binding_time.With_name_mode.name_mode
        match s with
        | Var x =>
          option_map snd
            (Typing_env.find_with_binding_time_and_mode tenv (Name_var x)
               None)
        | Symbol _ => Some Binding_time.With_name_mode.symbols
        | Const _ => Some Binding_time.With_name_mode.consts
        end
      = Some name_mode ->
      name_mode
      = Aliases.compute_name_mode (Typing_env.names_to_types tenv) s
          (Typing_env.min_binding_time tenv)).
  { intros name_mode H.
    unfold Aliases.compute_name_mode, Aliases.binding_time_and_name_mode.
    destruct s as [x | sym | cst].
    - unfold Typing_env.find_with_binding_time_and_mode,
        Typing_env.find_with_binding_time_and_mode' in H.
      destruct (Keyed.lookup name_eqb (Name_var x)
                  (Typing_env.names_to_types tenv)) as [[ty0 b] | ];
        [ | discriminate H ].
      cbn [Typing_env.check_optional_kind_matches] in H.
      destruct (Typing_env.is_bottom tenv); cbn in H; injection H as <-;
        reflexivity.
    - injection H as <-. reflexivity.
    - injection H as <-. reflexivity. }
  destruct (option_map Binding_time.With_name_mode.name_mode _)
    as [name_mode | ] eqn:Hname_mode; [ | discriminate Hquery ].
  cbv beta iota zeta in Hquery. injection Hquery as Hquery.
  rewrite (Hmode name_mode eq_refl) in Hquery. exact Hquery.
Qed.

(* NEVER ANSWERED: the first query does not answer a variable that is
   passed over. *)
Theorem passed_over_not_typed (tenv : Typing_env.t) (x : variable)
    (s c : simple) (ty : flambda_type) :
  typing_env_invariant tenv ->
  passed_over tenv x ->
  Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) s
  = Some (Some (ty, c)) ->
  c <> Var x.
Proof.
  intros Hinvariant [_ Hpassed] Hquery.
  destruct (invariant_for_queries tenv Hinvariant)
    as (Hsymbols & Hconsistent & Hmodes).
  destruct (type_simple_in_term_answer tenv s c ty Hsymbols Hquery)
    as [_ Hanswer].
  exact (normal_answer_not_passed _ _ _ _ Hconsistent Hmodes s c x Hanswer
           Hpassed).
Qed.

(* NEVER ANSWERED: nor does the second query. *)
Theorem passed_over_not_canonical (tenv : Typing_env.t) (x : variable)
    (s c : simple) :
  typing_env_invariant tenv ->
  passed_over tenv x ->
  Typing_env.get_canonical_simple_exn tenv (Some Name_mode.normal) None s
  = Some (Some c) ->
  c <> Var x.
Proof.
  intros Hinvariant [_ Hpassed] Hquery.
  destruct (invariant_for_queries tenv Hinvariant)
    as (_ & Hconsistent & Hmodes).
  exact (normal_answer_not_passed _ _ _ _ Hconsistent Hmodes s c x
           (get_canonical_simple_answer tenv s c Hquery) Hpassed).
Qed.

(* ======================================================================== *)
(* Calls that keep what is passed over                                      *)
(* ======================================================================== *)

(* The variable has the same binding time and name mode in the two
   environments, or neither knows it. *)
Definition same_time_and_mode (tenv tenv' : Typing_env.t) (y : variable)
    : Prop :=
  option_map snd
    (Keyed.lookup name_eqb (Name_var y) (Typing_env.names_to_types tenv'))
  = option_map snd
      (Keyed.lookup name_eqb (Name_var y) (Typing_env.names_to_types tenv)).

(* What a call keeps, from the environment that it is given to the one
   that it answers. *)
Definition passed_kept (tenv tenv' : Typing_env.t) : Prop :=
  Typing_env.min_binding_time tenv' = Typing_env.min_binding_time tenv
  /\ (forall y : variable,
        Typing_env.mem None tenv (Name_var y) = true ->
        same_time_and_mode tenv tenv' y)
  /\ (forall s1 s2 : simple,
        aliased (Typing_env.aliases tenv) s1 s2 ->
        aliased (Typing_env.aliases tenv') s1 s2)
  /\ forall s : simple,
       ~ is_canonical (Typing_env.aliases tenv) s ->
       ~ is_canonical (Typing_env.aliases tenv') s.

Lemma same_time_and_mode_known (tenv tenv' : Typing_env.t) (y : variable) :
  same_time_and_mode tenv tenv' y ->
  Typing_env.mem None tenv (Name_var y) = true ->
  Typing_env.mem None tenv' (Name_var y) = true.
Proof.
  unfold same_time_and_mode. rewrite !mem_var_is_bound. unfold Keyed.is_bound.
  destruct (Keyed.lookup name_eqb (Name_var y)
              (Typing_env.names_to_types tenv));
    destruct (Keyed.lookup name_eqb (Name_var y)
                (Typing_env.names_to_types tenv'));
    cbn; intros Hsame Hknown; try reflexivity; discriminate.
Qed.

Lemma passed_kept_refl (tenv : Typing_env.t) : passed_kept tenv tenv.
Proof.
  split; [ reflexivity | ]. split; [ intros y _; reflexivity | ].
  split; [ intros s1 s2 H; exact H | intros s H; exact H ].
Qed.

Lemma passed_kept_trans (tenv1 tenv2 tenv3 : Typing_env.t) :
  passed_kept tenv1 tenv2 -> passed_kept tenv2 tenv3 ->
  passed_kept tenv1 tenv3.
Proof.
  intros (Hmin12 & Htimes12 & Haliased12 & Hcanonical12)
    (Hmin23 & Htimes23 & Haliased23 & Hcanonical23).
  split; [ rewrite Hmin23; exact Hmin12 | ]. split.
  - intros y Hy. unfold same_time_and_mode.
    rewrite (Htimes23 y (same_time_and_mode_known _ _ y (Htimes12 y Hy) Hy)).
    exact (Htimes12 y Hy).
  - split.
    + intros s1 s2 H. exact (Haliased23 _ _ (Haliased12 _ _ H)).
    + intros s H. exact (Hcanonical23 _ (Hcanonical12 _ H)).
Qed.

(* A call that leaves the least binding time and the aliases as they
   are, and the times and modes of the variables known. *)
Lemma passed_kept_same_aliases (tenv tenv' : Typing_env.t) :
  Typing_env.min_binding_time tenv' = Typing_env.min_binding_time tenv ->
  Typing_env.aliases tenv' = Typing_env.aliases tenv ->
  (forall y : variable,
     Typing_env.mem None tenv (Name_var y) = true ->
     same_time_and_mode tenv tenv' y) ->
  passed_kept tenv tenv'.
Proof.
  intros Hmin Haliases Htimes. split; [ exact Hmin | ].
  split; [ exact Htimes | ]. rewrite Haliases.
  split; [ intros s1 s2 H; exact H | intros s H; exact H ].
Qed.

(* A call that leaves the names and their types as they are too. *)
Lemma passed_kept_same (tenv tenv' : Typing_env.t) :
  Typing_env.min_binding_time tenv' = Typing_env.min_binding_time tenv ->
  Typing_env.aliases tenv' = Typing_env.aliases tenv ->
  Typing_env.names_to_types tenv' = Typing_env.names_to_types tenv ->
  passed_kept tenv tenv'.
Proof.
  intros Hmin Haliases Hnames.
  apply passed_kept_same_aliases; [ exact Hmin | exact Haliases | ].
  intros y _. unfold same_time_and_mode. rewrite Hnames. reflexivity.
Qed.

(* Where a variable has the same time and mode, it is usable in terms
   in both environments or in neither, and the order has the same
   times for it. *)
Lemma same_time_and_mode_usable (tenv tenv' : Typing_env.t) (y : variable) :
  Typing_env.min_binding_time tenv' = Typing_env.min_binding_time tenv ->
  same_time_and_mode tenv tenv' y ->
  (usable_in_terms tenv' (Var y) <-> usable_in_terms tenv (Var y)).
Proof.
  unfold same_time_and_mode, usable_in_terms, Aliases.compute_name_mode,
    Aliases.binding_time_and_name_mode.
  intros -> Hsame.
  destruct (Keyed.lookup name_eqb (Name_var y)
              (Typing_env.names_to_types tenv)) as [[ty b] | ];
    destruct (Keyed.lookup name_eqb (Name_var y)
                (Typing_env.names_to_types tenv')) as [[ty' b'] | ];
    cbn in Hsame; try discriminate Hsame; [ | reflexivity ].
  injection Hsame as ->. reflexivity.
Qed.

Lemma same_time_and_mode_times (tenv tenv' : Typing_env.t) (y : variable) :
  same_time_and_mode tenv tenv' y ->
  binding_time_in (Typing_env.names_to_types tenv') y
  = binding_time_in (Typing_env.names_to_types tenv) y
  /\ resolved_binding_time (Typing_env.binding_time_resolver tenv') y
     = resolved_binding_time (Typing_env.binding_time_resolver tenv) y.
Proof.
  unfold same_time_and_mode, binding_time_in,
    Aliases.binding_time_and_name_mode, resolved_binding_time,
    Typing_env.binding_time_resolver.
  intros Hsame.
  destruct (Keyed.lookup name_eqb (Name_var y)
              (Typing_env.names_to_types tenv)) as [[ty b] | ];
    destruct (Keyed.lookup name_eqb (Name_var y)
                (Typing_env.names_to_types tenv')) as [[ty' b'] | ];
    cbn in Hsame; try discriminate Hsame; [ | split; reflexivity ].
  injection Hsame as ->. split; reflexivity.
Qed.

(* KEPT: a call that has [passed_kept] keeps what is passed over. *)
Theorem passed_kept_passed_over (tenv tenv' : Typing_env.t) (x : variable) :
  passed_kept tenv tenv' -> passed_over tenv x -> passed_over tenv' x.
Proof.
  intros (Hmin & Htimes & Haliased & Hcanonical) [Hknown Hcases].
  pose proof (Htimes x Hknown) as Hx.
  split; [ exact (same_time_and_mode_known _ _ x Hx Hknown) | ].
  destruct Hcases as [Hnot | (Hnot_canonical & w & Hclass & Hw & Hearlier)].
  - left. intros H. apply Hnot.
    exact (proj1 (same_time_and_mode_usable _ _ x Hmin Hx) H).
  - right. split; [ exact (Hcanonical _ Hnot_canonical) | ].
    exists w. split; [ exact (Haliased _ _ Hclass) | ].
    destruct w as [y | sym | cst].
    + pose proof (Htimes y (usable_variable_known tenv y Hw)) as Hy.
      split; [ exact (proj2 (same_time_and_mode_usable _ _ y Hmin Hy) Hw) | ].
      change (Var y) with (simple_of_name (Name_var y)) in Hearlier |- *.
      change (Var x) with (simple_of_name (Name_var x)) in Hearlier |- *.
      rewrite defined_earlier_names in Hearlier |- *.
      apply variable_earlier in Hearlier. apply variable_earlier.
      destruct (same_time_and_mode_times _ _ x Hx) as [-> ->].
      destruct (same_time_and_mode_times _ _ y Hy) as [-> ->].
      exact Hearlier.
    + split.
      * unfold usable_in_terms in Hw |- *. rewrite Hmin. exact Hw.
      * change (Symbol sym) with (simple_of_name (Name_symbol sym)).
        change (Var x) with (simple_of_name (Name_var x)).
        rewrite defined_earlier_names.
        exact (proj1 (symbol_earlier _ _ _ sym x (Name_var x))).
    + split.
      * unfold usable_in_terms in Hw |- *. rewrite Hmin. exact Hw.
      * change (Var x) with (simple_of_name (Name_var x)).
        exact (proj1 (constant_earliest _ _ _ cst (Var x) (Name_var x))).
Qed.

(* The calls that do not meet. *)

Lemma add_variable_definition_passed_kept (tenv : Typing_env.t)
    (var : variable) (kind : flambda_kind) (name_mode : Name_mode.t) :
  Typing_env.mem None tenv (Name_var var) = false ->
  passed_kept tenv (Typing_env.add_variable_definition tenv var kind name_mode).
Proof.
  intros Hunknown.
  apply passed_kept_same_aliases; [ reflexivity | reflexivity | ].
  intros y Hy. unfold same_time_and_mode.
  rewrite add_variable_definition_lookup.
  assert (Hne : name_eqb (Name_var y) (Name_var var) = false).
  { cbn. apply Pos.eqb_neq. intros ->. rewrite Hunknown in Hy.
    discriminate Hy. }
  rewrite Hne. reflexivity.
Qed.

Lemma add_symbol_definition_passed_kept (tenv : Typing_env.t) (sym : symbol) :
  passed_kept tenv (Typing_env.add_symbol_definition tenv sym).
Proof. apply passed_kept_same; reflexivity. Qed.

Lemma increment_scope_passed_kept (tenv : Typing_env.t) :
  passed_kept tenv (Typing_env.increment_scope tenv).
Proof. apply passed_kept_same; reflexivity. Qed.

Lemma bump_current_level_scope_passed_kept (tenv : Typing_env.t) :
  passed_kept tenv (Typing_env.bump_current_level_scope tenv).
Proof. apply passed_kept_same; reflexivity. Qed.

Lemma with_code_age_relation_passed_kept (tenv : Typing_env.t)
    (rel : Code_age_relation.t) :
  passed_kept tenv (Typing_env.with_code_age_relation tenv rel).
Proof. apply passed_kept_same; reflexivity. Qed.

Lemma make_bottom_passed_kept (tenv : Typing_env.t) :
  passed_kept tenv (Typing_env.make_bottom tenv).
Proof. apply passed_kept_same; reflexivity. Qed.

Lemma replace_equation_passed_kept (tenv : Typing_env.t) (n : name)
    (ty : flambda_type) :
  passed_kept tenv (Typing_env.replace_equation tenv n ty).
Proof.
  apply passed_kept_same_aliases;
    [ reflexivity | apply replace_equation_aliases | ].
  intros y _.
  unfold same_time_and_mode, Typing_env.replace_equation,
    Typing_env.names_to_types.
  destruct n as [var | sym];
    cbn [Typing_env.with_current_level Typing_env.just_after_level].
  - unfold Cached_level.replace_variable_binding.
    destruct (Keyed.lookup name_eqb (Name_var var)
                (Cached_level.names_to_types
                   (Typing_env.just_after_level tenv)))
      as [[ty0 b] | ] eqn:Hlookup; [ | reflexivity ].
    cbn [Cached_level.names_to_types Keyed.lookup].
    destruct (name_eqb (Name_var y) (Name_var var)) eqn:Heq; [ | reflexivity ].
    cbn in Heq. apply Pos.eqb_eq in Heq. subst y.
    rewrite Hlookup. reflexivity.
  - reflexivity.
Qed.

(* After [closure_env], every variable that the environment knows is
   passed over: it is out of scope. *)
Theorem closure_env_passes_over (tenv : Typing_env.t) (x : variable) :
  typing_env_invariant tenv ->
  Typing_env.mem None tenv (Name_var x) = true ->
  passed_over (Typing_env.closure_env tenv) x.
Proof.
  intros Hinvariant Hknown.
  destruct (invariant_parts tenv Hinvariant) as (_ & Hrange & _).
  split; [ exact Hknown | ]. left.
  unfold usable_in_terms, Aliases.compute_name_mode,
    Aliases.binding_time_and_name_mode.
  change (Typing_env.names_to_types (Typing_env.closure_env tenv))
    with (Typing_env.names_to_types tenv).
  change (Typing_env.min_binding_time (Typing_env.closure_env tenv))
    with (Typing_env.next_binding_time tenv).
  apply mem_var_lookup in Hknown. destruct Hknown as (ty & b & Hlookup).
  rewrite Hlookup. destruct (Hrange x ty b Hlookup) as [Hearliest Hnext].
  unfold Binding_time.With_name_mode.scoped_name_mode.
  replace (Binding_time.With_name_mode.binding_time b
           <? Binding_time.earliest_var) with false
    by (symmetry; apply Z.ltb_ge; exact Hearliest).
  replace (Typing_env.next_binding_time tenv
           <=? Binding_time.With_name_mode.binding_time b) with false
    by (symmetry; apply Z.leb_gt; exact Hnext).
  cbn. discriminate.
Qed.

(* ======================================================================== *)
(* The equation of a new variable does not make the environment bottom      *)
(* ======================================================================== *)

(* A type whose head is bottom is the bottom type. *)
Lemma bottom_head_of_bottom_type (ty : flambda_type) (e : Expanded_type.t) :
  Expanded_type.of_non_alias_type ty = Some e ->
  Expanded_type.descr e = Bottom ->
  is_obviously_bottom ty = true.
Proof.
  destruct ty; cbn;
    match goal with
    | d : type_descr _ |- _ => destruct d as [ | [h | alias] | ]
    end;
    cbn; intros H Hdescr; try discriminate H; injection H as <-;
    try discriminate Hdescr; reflexivity.
Qed.

(* An unknown head, added to a canonical element whose type is not
   bottom, in an environment of the meet that is adding no other
   equation, leaves the environment as it is. *)
Lemma unknown_head_on_canonical (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (env : Meet_env.t) (c : simple)
    (e : Expanded_type.t) (r : Or_bottom.t Meet_env.t) :
  Meet_env.adding_equations_for_names env = [] ->
  Expanded_type.descr e = Unknown ->
  (forall (n : name) (existing : flambda_type),
     c = simple_of_name n ->
     Typing_env.find (Meet_env.typing_env env) n
       (Some (Expanded_type.kind e))
     = Some existing ->
     is_obviously_bottom existing = false) ->
  Meet_env.add_or_delay_concrete_equation_on_canonical true env c e
    (Meet.meet_expanded_head join choices fuel)
  = Some r ->
  r = Or_bottom.Ok env.
Proof.
  intros Hnames Hdescr Hexisting Hadd.
  assert (Hmeet_ok :
    forall (env0 : Meet_env.t) (e2 : Expanded_type.t)
      (result : Meet_result.t Expanded_type.t),
      Expanded_type.descr e2 <> Bottom ->
      Meet.meet_expanded_head join choices fuel env0 e e2 = Some result ->
      exists r0 : meet_return_value Expanded_type.t,
        result = Meet_result.Ok r0 env0
        /\ (r0 = Right_input \/ r0 = Both_inputs)).
  { intros env0 e2 result He2 Hmeet.
    destruct fuel as [ | fuel']; [ discriminate Hmeet | ].
    cbn [Meet.meet_expanded_head] in Hmeet.
    unfold meet_expanded_head_step, meet_or_unknown_or_bottom in Hmeet.
    rewrite Hdescr in Hmeet.
    destruct (Expanded_type.descr e2);
      [ | | exfalso; apply He2; reflexivity ];
      injection Hmeet as <-; eexists; (split; [ reflexivity | auto ]). }
  assert (Hname :
    forall (again : Meet_env.add_to_canonical) (n : name),
      c = simple_of_name n ->
      Meet_env.add_or_delay_concrete_equation_on_canonical_name_with again
        true env n e (Meet.meet_expanded_head join choices fuel)
      = Some r ->
      r = Or_bottom.Ok env).
  { intros again n Hc Hn.
    unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name_with
      in Hn.
    rewrite Hnames in Hn. cbn [Keyed.among existsb] in Hn.
    unfold Meet_env.adding_equation_for_name,
      Meet_env.add_concrete_equation_on_canonical_name_with in Hn.
    cbn [Meet_env.typing_env] in Hn.
    destruct (Typing_env.find _ n _) as [existing | ] eqn:Hfind;
      [ | discriminate Hn ].
    destruct (Expanded_type.of_non_alias_type existing) as [e2 | ] eqn:He2;
      [ | discriminate Hn ].
    destruct (Meet.meet_expanded_head join choices fuel _ e e2)
      as [result | ] eqn:Hmeet; [ | discriminate Hn ].
    assert (He2_not_bottom : Expanded_type.descr e2 <> Bottom).
    { intros Hbottom. pose proof (Hexisting n existing Hc Hfind) as H.
      rewrite (bottom_head_of_bottom_type existing e2 He2 Hbottom) in H.
      discriminate H. }
    destruct (Hmeet_ok _ e2 result He2_not_bottom Hmeet) as (r0 & -> & Hr0).
    destruct Hr0 as [-> | ->]; injection Hn as <-;
      destruct env as [tenv names avoid]; cbn in Hnames; subst names;
      reflexivity. }
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical in Hadd.
  cbn [Meet_env.add_or_delay_concrete_equation_on_canonical_fuel] in Hadd.
  cbv zeta in Hadd.
  destruct c as [y | sym | cst];
    [ exact (Hname _ (Name_var y) eq_refl Hadd)
    | exact (Hname _ (Name_symbol sym) eq_refl Hadd) | ].
  unfold Meet_env.add_concrete_equation_on_const in Hadd.
  destruct (Meet.meet_expanded_head join choices fuel env e _)
    as [result | ] eqn:Hmeet; [ | discriminate Hadd ].
  assert (Hconst :
    Expanded_type.descr (Expanded_type.create_const cst) <> Bottom)
    by (destruct cst; cbn; discriminate).
  destruct (Hmeet_ok _ _ result Hconst Hmeet) as (r0 & -> & _).
  injection Hadd as <-. reflexivity.
Qed.

(* The unknown type of a kind has an unknown head. *)
Lemma expand_unknown (tenv : Typing_env.t) (k : flambda_kind)
    (known : option simple) :
  exists e : Expanded_type.t,
    expand_head0 tenv (unknown k) known = Some e
    /\ Expanded_type.descr e = Unknown.
Proof. destruct k as [ | [] | | ]; eexists; (split; reflexivity). Qed.

(* A variable that an environment does not know is defined and given
   the alias type of a simple. If the environment is not bottom and
   has no bottom type, the environment answered is not bottom. *)
Lemma alias_of_new_variable_not_bottom (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (tenv tenv' : Typing_env.t)
    (p : variable) (k : flambda_kind) (name_mode : Name_mode.t)
    (a : simple) :
  typing_env_invariant tenv ->
  Typing_env.mem None tenv (Name_var p) = false ->
  Typing_env.is_bottom tenv = false ->
  no_bottom_types tenv ->
  Flambda2_types.add_equation join choices fuel
    (Typing_env.add_variable_definition tenv p k name_mode) (Name_var p)
    (alias_type_of k a)
  = Some tenv' ->
  Typing_env.is_bottom tenv' = false.
Proof.
  intros Hinvariant Hunknown Hnot_bottom Hno_bottom Hadd.
  set (defined := Typing_env.add_variable_definition tenv p k name_mode) in *.
  set (c := canonical_element_of (Typing_env.aliases tenv) a).
  unfold Flambda2_types.add_equation, Meet_env.use_meet_env in Hadd.
  destruct (Meet_env.add_equation (Meet_env.create defined) (Name_var p)
              (alias_type_of k a) _) as [env' | ] eqn:Henv;
    [ | discriminate Hadd ].
  cbn in Hadd. injection Hadd as <-.
  unfold Meet_env.add_equation, Meet_env.bottom_on_exception in Henv.
  destruct (Meet_env.add_equation0 true _ _ _ _) as [r0 | ] eqn:H0;
    [ | discriminate Henv ].
  assert (Hr0 :
    exists env0 : Meet_env.t,
      r0 = Or_bottom.Ok env0
      /\ Typing_env.is_bottom (Meet_env.typing_env env0) = false).
  { unfold Meet_env.add_equation0, Meet_env.add_equation_on_simple0 in H0.
    cbn [simple_of_name Meet_env.typing_env Meet_env.create] in H0.
    rewrite alias_step_get_alias_opt_alias_type_of in H0.
    rewrite !get_canonical_simple in H0.
    change (Typing_env.aliases defined) with (Typing_env.aliases tenv) in H0.
    rewrite (unknown_variable_canonical tenv p Hinvariant Hunknown) in H0.
    fold c in H0.
    rewrite alias_step_kind_alias_type_of in H0.
    unfold Meet_env.add_alias_between_canonicals in H0.
    destruct (simple_equal (Var p) c) eqn:Hequal.
    { injection H0 as <-. eexists. split; [ reflexivity | exact Hnot_bottom ]. }
    assert (Hother : c <> Var p).
    { intros Hc. rewrite Hc in Hequal.
      rewrite (proj2 (simple_equal_decides_equality (Var p) (Var p)) eq_refl)
        in Hequal.
      discriminate Hequal. }
    cbn [Meet_env.typing_env Meet_env.create] in H0.
    unfold Typing_env.add_alias, Typing_env.aliases_add in H0.
    change (Typing_env.aliases defined) with (Typing_env.aliases tenv) in H0.
    destruct (Aliases.add _ _ (Typing_env.aliases tenv) (Var p) c)
      as [[added | ] | ] eqn:Hadded; [ | exfalso | discriminate H0 ].
    2: { apply add_bottom in Hadded.
         destruct Hadded as (c1 & c2 & Hc1 & _). discriminate Hc1. }
    pose proof (add_result _ _ _ _ (Var p) c added Hadded) as Hresult.
    pose proof
      (new_variable_not_earlier tenv p k name_mode c Hinvariant Hother)
      as Hnot_earlier.
    cbv zeta in Hnot_earlier. fold defined in Hnot_earlier.
    rewrite Hnot_earlier in Hresult. destruct Hresult as [Hcanonical Hdemoted].
    assert (Hdemoted_name : Aliases.demoted_name added = Name_var p).
    { destruct (Aliases.demoted_name added) as [x | sym];
        [ injection Hdemoted as ->; reflexivity | discriminate Hdemoted ]. }
    cbn [Typing_env.demoted_name Typing_env.canonical_element
      Typing_env.add_alias_result_t] in H0.
    rewrite Hdemoted_name, Hcanonical in H0.
    unfold Meet_env.record_demotion in H0.
    cbn [Meet_env.typing_env Meet_env.with_typing_env Meet_env.create] in H0.
    unfold defined in H0 at 1. rewrite find_new_variable in H0.
    rewrite Hnot_bottom in H0.
    unfold Meet_env.map_typing_env, Meet_env.with_typing_env in H0.
    cbn [Meet_env.typing_env Meet_env.adding_equations_for_names
      Meet_env.names_to_avoid] in H0.
    match type of H0 with
    | context [expand_head0 ?tenv0 ?ty ?known] =>
      destruct (expand_unknown tenv0 k known) as (e & Hexpand & Hdescr)
    end.
    rewrite Hexpand in H0.
    apply unknown_head_on_canonical in H0;
      [ | reflexivity | exact Hdescr | ].
    { eexists. split; [ exact H0 | exact Hnot_bottom ]. }
    (* The type that the canonical element has is not bottom. *)
    intros n existing Hc Hfind.
    cbn [Meet_env.typing_env] in Hfind.
    unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'
      in Hfind.
    unfold defined in Hfind. rewrite alias_step_names_to_types in Hfind.
    assert (Hne : name_eqb n (Name_var p) = false).
    { destruct n as [y | sym]; [ | reflexivity ].
      cbn. apply Pos.eqb_neq. intros ->. apply Hother. exact Hc. }
    cbn [Keyed.lookup] in Hfind. rewrite Hne in Hfind.
    change (Typing_env.is_bottom
              (Typing_env.replace_equation _ (Name_var p) _))
      with (Typing_env.is_bottom tenv) in Hfind.
    rewrite Hnot_bottom in Hfind.
    destruct (Keyed.lookup name_eqb n (Typing_env.names_to_types tenv))
      as [[ty0 b] | ] eqn:Hlookup.
    - destruct (Typing_env.check_optional_kind_matches ty0 _);
        [ | discriminate Hfind ].
      injection Hfind as <-. exact (Hno_bottom Hnot_bottom n ty0 b Hlookup).
    - destruct n as [y | sym]; [ discriminate Hfind | ].
      destruct (_ && _); [ | discriminate Hfind ].
      injection Hfind as <-. reflexivity. }
  destruct Hr0 as (env0 & -> & Hresult). injection Henv as <-. exact Hresult.
Qed.

(* ======================================================================== *)
(* The variable of a Let of a simple                                        *)
(* ======================================================================== *)

(* MADE: a variable that is just defined and given the type that the
   first query answers for a simple is passed over, if the environment
   answered is not bottom. *)
Theorem let_of_simple_passed_over (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (tenv tenv' : Typing_env.t)
    (x : variable) (name_mode : Name_mode.t) (s c : simple)
    (ty : flambda_type) :
  typing_env_invariant tenv ->
  Typing_env.mem None tenv (Name_var x) = false ->
  Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) s
  = Some (Some (ty, c)) ->
  Flambda2_types.add_equation join choices fuel
    (Typing_env.add_variable_definition tenv x (kind ty) name_mode)
    (Name_var x) ty
  = Some tenv' ->
  Typing_env.is_bottom tenv' = false ->
  passed_over tenv' x.
Proof.
  intros Hinvariant Hunknown Hquery Hadd Hnot_bottom.
  destruct (invariant_for_queries tenv Hinvariant)
    as (Hsymbols & Hconsistent & Hmodes).
  destruct (invariant_parts tenv Hinvariant) as (_ & Hrange & _).
  destruct (type_simple_in_term_answer tenv s c ty Hsymbols Hquery)
    as [Hty Hanswer].
  set (k := kind ty) in *. rewrite Hty in Hadd. clearbody k.
  assert (Hc_usable : usable_in_terms tenv c)
    by exact (normal_answer_usable _ _ _ _ s c Hanswer).
  assert (Hother : c <> Var x).
  { intros ->. rewrite (usable_variable_known tenv x Hc_usable) in Hunknown.
    discriminate Hunknown. }
  assert (Hx_canonical : is_canonical (Typing_env.aliases tenv) (Var x)).
  { pose proof (canonical_element_canonical _ (Var x) Hconsistent) as H.
    rewrite (unknown_variable_canonical tenv x Hinvariant Hunknown) in H.
    exact H. }
  destruct (alias_of_new_variable_cases join choices fuel tenv tenv' x k
              name_mode c Hinvariant Hunknown Hadd)
    as [[Hc _] | [-> | (added & Hadded & Hdifferent & Hdemoted & _ & ->)]];
    [ contradiction | discriminate Hnot_bottom | ].
  set (c' := canonical_element_of (Typing_env.aliases tenv) c) in *.
  assert (Hc'_canonical : is_canonical (Typing_env.aliases tenv) c')
    by exact (canonical_element_canonical _ c Hconsistent).
  split; [ rewrite mem_after_alias; apply mem_new_variable | ].
  right. rewrite replace_equation_aliases.
  cbn [Typing_env.aliases Typing_env.with_aliases
    Typing_env.with_current_level Typing_env.just_after_level
    Cached_level.with_aliases Cached_level.aliases].
  split.
  - intros Hcanonical.
    apply (add_is_canonical _ _ _ _ (Var x) c' added (Var x) Hconsistent
             Hx_canonical Hc'_canonical (fun H => Hdifferent (eq_sym H))
             Hadded) in Hcanonical.
    destruct Hcanonical as [_ Hne]. apply Hne. rewrite Hdemoted. reflexivity.
  - exists c. split.
    { apply (add_aliased _ _ _ _ (Var x) c' added (Var x) c Hconsistent
               Hx_canonical Hc'_canonical Hadded).
      right. left. split; [ reflexivity | ].
      unfold aliased. symmetry.
      exact (canonical_element_idempotent _ c Hconsistent). }
    unfold usable_in_terms. rewrite alias_step_names_to_types.
    change (Typing_env.min_binding_time
              (Typing_env.replace_equation _ (Name_var x) _))
      with (Typing_env.min_binding_time tenv).
    unfold Typing_env.binding_time_resolver.
    rewrite alias_step_names_to_types.
    destruct c as [y | sym | cst].
    + assert (Hne : name_eqb (Name_var y) (Name_var x) = false).
      { cbn. apply Pos.eqb_neq. intros ->. apply Hother. reflexivity. }
      split.
      * unfold Aliases.compute_name_mode, Aliases.binding_time_and_name_mode.
        cbn [Keyed.lookup]. rewrite Hne. exact Hc_usable.
      * change (Var y) with (simple_of_name (Name_var y)).
        change (Var x) with (simple_of_name (Name_var x)).
        rewrite defined_earlier_names. apply variable_earlier. left.
        unfold binding_time_in, Aliases.binding_time_and_name_mode.
        cbn [Keyed.lookup]. rewrite Hne, name_eqb_refl. cbn.
        pose proof (usable_variable_known tenv y Hc_usable) as Hy.
        apply mem_var_lookup in Hy. destruct Hy as (ty0 & b & Hlookup).
        rewrite Hlookup. exact (proj2 (Hrange y ty0 b Hlookup)).
    + split; [ exact Hc_usable | ].
      change (Symbol sym) with (simple_of_name (Name_symbol sym)).
      change (Var x) with (simple_of_name (Name_var x)).
      rewrite defined_earlier_names.
      exact (proj1 (symbol_earlier _ _ _ sym x (Name_var x))).
    + split; [ exact Hc_usable | ].
      change (Var x) with (simple_of_name (Name_var x)).
      exact (proj1 (constant_earliest _ _ _ cst (Var x) (Name_var x))).
Qed.

(* MADE, from an environment that is not bottom and has no bottom
   type: the same conclusion, with nothing asked of the environment
   answered. *)
Theorem let_of_simple_made (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (tenv tenv' : Typing_env.t)
    (x : variable) (name_mode : Name_mode.t) (s c : simple)
    (ty : flambda_type) :
  typing_env_invariant tenv ->
  no_bottom_types tenv ->
  Typing_env.is_bottom tenv = false ->
  Typing_env.mem None tenv (Name_var x) = false ->
  Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) s
  = Some (Some (ty, c)) ->
  Flambda2_types.add_equation join choices fuel
    (Typing_env.add_variable_definition tenv x (kind ty) name_mode)
    (Name_var x) ty
  = Some tenv' ->
  passed_over tenv' x.
Proof.
  intros Hinvariant Hno_bottom Hnot_bottom Hunknown Hquery Hadd.
  apply (let_of_simple_passed_over join choices fuel tenv tenv' x name_mode s
           c ty Hinvariant Hunknown Hquery Hadd).
  destruct (invariant_for_queries tenv Hinvariant) as (Hsymbols & _).
  destruct (type_simple_in_term_answer tenv s c ty Hsymbols Hquery)
    as [Hty _].
  rewrite Hty in Hadd. rewrite alias_step_kind_alias_type_of in Hadd.
  exact (alias_of_new_variable_not_bottom join choices fuel tenv tenv' x
           (kind ty) name_mode c Hinvariant Hunknown Hnot_bottom Hno_bottom
           Hadd).
Qed.
