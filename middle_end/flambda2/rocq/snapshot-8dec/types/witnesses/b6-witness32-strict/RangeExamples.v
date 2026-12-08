(* AN EXAMPLE FOR THE LAWS OF THE RANGE. A file in scratch, beside
   draft 32 of the types contract. Nothing here is in the tree.

   The example is for a client of TypesContractDraft32Spec.v. Its
   first section ([Walk]) is over the first record of the laws of the
   range. Its second section ([Continuation]) is over the second
   record ([second_range_laws]) and the laws of the second class: the
   steps that Simplify makes at a continuation and its uses.

   THE FIRST SECTION. It uses
   the laws of the first class ([first_class_slice]) and the laws of
   the range ([range_laws]), and no fact of a witness. It walks through
   five steps of Simplify:
   - a [Let] of a sum that Simplify does not compute: the variable gets
     the type of every tagged immediate ([let_of_a_sum]);
   - a [Let] of a comparison that it does not compute: the variable
     gets the type of the two booleans ([let_of_a_comparison]);
   - a [Let] of a sum of which Simplify computes every result that the
     types of the arguments allow: the variable gets the type of the
     set of the results ([let_of_a_sum_of_sets]). The list of the
     results is any list in range: one known result, or two results or
     more (the types of the sets {0, 1} and {2} give {2, 3});
   - a [Let] of a simple: the variable gets the type answered for the
     simple, and the simple answered goes into the term
     ([let_of_a_simple]);
   - a return: the simple answered goes into the term
     ([return_of_a_simple]).
   One more lemma is for the step of an operation on two tagged
   immediates: each number of the set that the prover answers for the
   type answered for an argument is in range ([set_proved_in_range]).
   After each step the environment has the invariant of the walk
   ([walked]): the invariant of the contract, and its numbers in range.
   Each simple that goes into the term is in range ([walk_in_range],
   and [walk_from_create] from the first environment of the library).
   After each [Let] the environment has one name more, the variable
   ([one_name_more]): so a variable that is new at the start, and is
   not one of those defined before it, is new when it is defined.

   WHAT THE EXAMPLE TAKES AS GIVEN. Each call of the library returned
   the answer named: the hypotheses are the relations of the calls. No
   law says that these calls return, but for [kind]. The call of
   [kind] is not a hypothesis where a creator made the type: [kind]
   returns ([law_kind_returns]), and its answer is the kind of the
   creator ([kind_of_any_tagged_immediate],
   [kind_of_these_tagged_immediates],
   [kind_of_these_naked_immediates]). At the [Let] of a simple the
   hypothesis [kind F t k] names the answer of the call, which
   Simplify gives to the definition of the variable. The first
   environment knows none of the four variables (from [create]: they
   are not imported names), and they are four different variables.
   Each simple of the term is in range, and each result of the third
   sum is in range.

   WHAT THE LAWS GIVE. No premise is missing. The domain of the
   equation is the first half of [equation_in_domain]: the variable has
   no type yet ([Untyped_defined]) and the type is of its kind. That
   the type may be given ([type_fits]) is from the laws of the creators
   ([law_creators_usable], [law_more_creators_usable]). The invariant
   after the equation is from [law_add_equation_keeps], and the names
   after it from [law_new_variable_equation].

   THE SECOND SECTION. Each lemma is one step, and says that the
   environment answered has the invariant of the walk:
   - the fork enters a scope ([scope_entered]);
   - at a use, the type of an argument is met with the type that the
     binder of the parameter gives, whatever the binder states: the
     environment and the type answered. Simplify calls this meet in
     two orders, and there is one lemma for each: the type of the
     argument first, where a use is recorded
     ([argument_met_with_binder_in_range]), and the binder's type
     first, where the parameters get their types in the environment of
     a use ([binder_met_with_argument_in_range]);
   - a parameter is defined and gets the type that its binder gives,
     whatever the binder states ([let_of_a_binder_type]): what Simplify
     does where it makes no join;
   - the parameters are defined together ([parameters_defined]);
   - the environment of a handler gets a code age relation and the
     scope of its level is raised ([handler_entered]);
   - at an arm of a [Switch] the type of the scrutinee is met with the
     type of one naked immediate ([arm_taken_in_range]).
   The law of the range of the meet has no domain, so these two steps
   ask nothing of what is plain.
   The type answered for a simple of a term may be given, and its
   numbers are in range ([type_answered_in_range], in the first
   section). No step is a join: the second record has no law for the
   join of one use. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaWellFormedSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  TypesContractDraft32Spec.
Import ListNotations.

Section Walk.

Variable F : Contract.functions.
Variable M : Contract.meaning F.
Variable R : Contract.range_meaning F.

Hypothesis Hclass : Contract.first_class_slice F M.
Hypothesis Hrange_laws : Contract.range_laws F M R.

(* The invariant of the walk. *)
Definition walked (te : Contract.tenv F) : Prop :=
  Contract.fits M te /\ Contract.env_numbers_in_range R te.

(* The second environment has the names of the first and the variable,
   and no other. *)
Definition one_name_more (te te' : Contract.tenv F) (x : variable) : Prop :=
  forall n : name,
    Contract.knows M te' n -> n = Name_var x \/ Contract.knows M te n.

(* So another variable that is new before is new after. *)
Lemma new_after (te te' : Contract.tenv F) (x y : variable) :
  one_name_more te te' x ->
  y <> x ->
  ~ Contract.knows M te (Name_var y) ->
  ~ Contract.knows M te' (Name_var y).
Proof.
  intros Hnames Hyx Hy Hy'.
  destruct (Hnames _ Hy') as [Heq | Hknown].
  - apply Hyx. injection Heq as Heq. exact Heq.
  - exact (Hy Hknown).
Qed.

(* The first environment has it. *)
Lemma walked_at_create (te : Contract.tenv F) :
  Contract.create F te -> walked te.
Proof.
  intros Hte. split.
  - exact (proj1 (Contract.class_create F M Hclass te Hte)).
  - exact (Contract.range_create F M R Hrange_laws te Hte).
Qed.

(* A new variable, defined at the kind of a type, gets that type by an
   equation. The type may be given in the environment of the variable,
   and its numbers are in range. *)
Lemma let_of_a_typed_variable (te te1 te2 : Contract.tenv F) (x : variable)
    (k : flambda_kind) (t : Contract.ty F) :
  walked te ->
  ~ Contract.knows M te (Name_var x) ->
  Contract.kind F t k ->
  Contract.add_variable F te x k te1 ->
  (Contract.fits M te1 -> Contract.type_fits M te1 t) ->
  Contract.type_numbers_in_range R t ->
  Contract.add_equation F te1 (Name_var x) t te2 ->
  walked te2 /\ one_name_more te te2 x.
Proof.
  intros (Hfits & Hrange) Hfresh Hkind Hx Htype Hnumbers Hadd.
  destruct (Contract.class_add_variable F M Hclass te te1 x k
              empty_static_env [] (Value_const (Tagged_immediate 0%Z)) Hfits
              Hfresh Hx)
    as (Hfits1 & _ & Hkind_in & _).
  assert (Hdomain : Contract.equation_in_domain F M te1 (Name_var x) t).
  { left. exists x, k. split; [ reflexivity | ].
    split; [ | exact Hkind ].
    exact (Contract.Untyped_defined F M te te1 x k Hfits Hfresh Hx). }
  split; [ split | ].
  - exact (proj1 (Contract.class_add_equation_keeps F M Hclass te1 te2
                    (Name_var x) t k Hfits1 (Htype Hfits1) Hkind Hkind_in
                    Hadd)).
  - exact (Contract.range_add_equation F M R Hrange_laws te1 te2
             (Name_var x) t Hfits1 Hdomain (Htype Hfits1)
             (Contract.range_add_variable F M R Hrange_laws te te1 x k
                Hfits Hfresh Hrange Hx)
             Hnumbers Hadd).
  - exact (proj1 (Contract.class_new_variable_equation F M Hclass te te1
                    te2 x k t Hfits Hfresh Hx (Htype Hfits1) Hkind Hadd)).
Qed.

(* [kind] returns for a type that one of three creators made, and
   answers the kind of the creator. *)
Lemma kind_of_any_tagged_immediate (t : Contract.ty F) :
  Contract.any_tagged_immediate F t -> Contract.kind F t Value.
Proof.
  intros Ht. destruct (Contract.class_kind_returns F M Hclass t) as (k & Hk).
  pose proof (proj1 (proj2 (proj2 (Contract.class_more_creators_kind F M
                                     Hclass k t Hk)))
                Ht)
    as Heq.
  subst k. exact Hk.
Qed.

Lemma kind_of_these_tagged_immediates (imms : list Z) (t : Contract.ty F) :
  Contract.these_tagged_immediates F imms t -> Contract.kind F t Value.
Proof.
  intros Ht. destruct (Contract.class_kind_returns F M Hclass t) as (k & Hk).
  pose proof (proj1 (proj2 (proj2 (proj2 (Contract.class_more_creators_kind
                                            F M Hclass k t Hk))))
                imms Ht)
    as Heq.
  subst k. exact Hk.
Qed.

Lemma kind_of_these_naked_immediates (imms : list Z) (t : Contract.ty F) :
  Contract.these_naked_immediates F imms t ->
  Contract.kind F t (Naked_number Kind_naked_immediate).
Proof.
  intros Ht. destruct (Contract.class_kind_returns F M Hclass t) as (k & Hk).
  pose proof (proj2 (proj2 (proj2 (proj2 (Contract.class_more_creators_kind
                                            F M Hclass k t Hk))))
                imms Ht)
    as Heq.
  subst k. exact Hk.
Qed.

(* A [Let] of a sum that is not computed: the variable gets the type of
   every tagged immediate. *)
Lemma let_of_a_sum (te te1 te2 : Contract.tenv F) (x : variable)
    (t : Contract.ty F) :
  walked te ->
  ~ Contract.knows M te (Name_var x) ->
  Contract.any_tagged_immediate F t ->
  Contract.add_variable F te x Value te1 ->
  Contract.add_equation F te1 (Name_var x) t te2 ->
  walked te2 /\ one_name_more te te2 x.
Proof.
  intros Hwalked Hfresh Ht Hx Hadd.
  apply (let_of_a_typed_variable te te1 te2 x Value t Hwalked Hfresh
           (kind_of_any_tagged_immediate t Ht) Hx);
    [ | | exact Hadd ].
  - intros Hfits1.
    exact (proj1
             (proj1
                (proj2
                   (Contract.class_more_creators_usable F M Hclass te1
                      empty_static_env [] Hfits1))
                t Ht)).
  - exact (Contract.range_any_tagged_immediate F M R Hrange_laws t Ht).
Qed.

(* A [Let] of a sum of which every result that the types of the
   arguments allow is computed: the variable gets the type of the set
   of the results. The list may have one number, or two or more. *)
Lemma let_of_a_sum_of_sets (te te1 te2 : Contract.tenv F) (x : variable)
    (imms : list Z) (t : Contract.ty F) :
  walked te ->
  ~ Contract.knows M te (Name_var x) ->
  Contract.these_tagged_immediates F imms t ->
  (forall i : Z,
     In i imms ->
     FlambdaWellFormedSpec.simple_in_range (Const (Tagged_immediate i))
     = true) ->
  Contract.add_variable F te x Value te1 ->
  Contract.add_equation F te1 (Name_var x) t te2 ->
  walked te2 /\ one_name_more te te2 x.
Proof.
  intros Hwalked Hfresh Ht Himms Hx Hadd.
  apply (let_of_a_typed_variable te te1 te2 x Value t Hwalked Hfresh
           (kind_of_these_tagged_immediates imms t Ht) Hx);
    [ | | exact Hadd ].
  - intros Hfits1.
    exact (proj1
             (proj1
                (proj2
                   (proj2
                      (Contract.class_more_creators_usable F M Hclass te1
                         empty_static_env [] Hfits1)))
                imms t Ht)).
  - exact (Contract.range_these_tagged_immediates F M R Hrange_laws imms t
             Ht Himms).
Qed.

(* A [Let] of a comparison that is not computed: the variable gets the
   type of the two booleans. *)
Lemma let_of_a_comparison (te te1 te2 : Contract.tenv F) (x : variable)
    (t : Contract.ty F) :
  walked te ->
  ~ Contract.knows M te (Name_var x) ->
  Contract.these_naked_immediates F [0%Z; 1%Z] t ->
  Contract.add_variable F te x (Naked_number Kind_naked_immediate) te1 ->
  Contract.add_equation F te1 (Name_var x) t te2 ->
  walked te2 /\ one_name_more te te2 x.
Proof.
  intros Hwalked Hfresh Ht Hx Hadd.
  apply (let_of_a_typed_variable te te1 te2 x
           (Naked_number Kind_naked_immediate) t Hwalked Hfresh
           (kind_of_these_naked_immediates [0%Z; 1%Z] t Ht) Hx);
    [ | | exact Hadd ].
  - intros Hfits1.
    exact (proj1
             (proj2
                (proj2
                   (proj2
                      (Contract.class_more_creators_usable F M Hclass te1
                         empty_static_env [] Hfits1)))
                [0%Z; 1%Z] t Ht)).
  - apply (Contract.range_these_naked_immediates F M R Hrange_laws
             [0%Z; 1%Z] t Ht).
    intros i [<- | [<- | []]]; reflexivity.
Qed.

(* A [Let] of a simple: the simple answered is in range, and the
   variable gets the type answered. *)
Lemma let_of_a_simple (te te1 te2 : Contract.tenv F) (s c : simple)
    (x : variable) (k : flambda_kind) (t : Contract.ty F) :
  walked te ->
  ~ Contract.knows M te (Name_var x) ->
  Contract.type_simple_in_term F te s (t, c) ->
  FlambdaWellFormedSpec.simple_in_range s = true ->
  Contract.kind F t k ->
  Contract.add_variable F te x k te1 ->
  Contract.add_equation F te1 (Name_var x) t te2 ->
  FlambdaWellFormedSpec.simple_in_range c = true
  /\ walked te2 /\ one_name_more te te2 x.
Proof.
  intros Hwalked Hfresh Hterm Hs Hkind Hx Hadd.
  pose proof Hwalked as (Hfits & Hrange).
  pose proof (Contract.range_type_simple_in_term F M R Hrange_laws te s c t
                Hfits Hrange Hterm Hs)
    as Hc.
  split; [ exact Hc | ].
  destruct (Contract.class_type_simple_in_term_alias F M Hclass te s c t
              Hfits Hterm)
    as (k' & Halias & Hat).
  assert (Hk : k = k')
    by exact (proj2 (proj2 (Contract.class_creators_kind F M Hclass k' k t
                              Hkind))
                c Halias).
  subst k'.
  apply (let_of_a_typed_variable te te1 te2 x k t Hwalked Hfresh Hkind Hx);
    [ | | exact Hadd ].
  - intros Hfits1.
    destruct (Contract.class_add_variable F M Hclass te te1 x k
                empty_static_env [] (Value_const (Tagged_immediate 0%Z))
                Hfits Hfresh Hx)
      as (_ & _ & _ & Hknows & Hkinds & _).
    assert (Hat1 : Contract.simple_at_kind M te1 c k).
    { destruct c as [y | sym | cst]; cbn in Hat |- *.
      - split; [ exact (Hknows _ (proj1 Hat))
               | exact (Hkinds _ _ (proj2 Hat)) ].
      - split; [ exact (Hknows _ (proj1 Hat))
               | exact (Hkinds _ _ (proj2 Hat)) ].
      - exact Hat. }
    exact (proj1
             (proj2
                (proj2
                   (proj2
                      (Contract.class_creators_usable F M Hclass te1
                         empty_static_env [] Hfits1)))
                k c t Halias Hat1)).
  - exact (Contract.range_alias_type_of F M R Hrange_laws k c t Halias Hc).
Qed.

(* The type answered for a simple of a term: the simple answered is in
   range, the type may be given, and its numbers are in range. *)
Lemma type_answered_in_range (te : Contract.tenv F) (s c : simple)
    (t : Contract.ty F) :
  walked te ->
  Contract.type_simple_in_term F te s (t, c) ->
  FlambdaWellFormedSpec.simple_in_range s = true ->
  FlambdaWellFormedSpec.simple_in_range c = true
  /\ Contract.type_fits M te t
  /\ Contract.type_numbers_in_range R t.
Proof.
  intros (Hfits & Hrange) Hterm Hs.
  pose proof (Contract.range_type_simple_in_term F M R Hrange_laws te s c t
                Hfits Hrange Hterm Hs)
    as Hc.
  destruct (Contract.class_type_simple_in_term_alias F M Hclass te s c t
              Hfits Hterm)
    as (k & Halias & Hat).
  split; [ exact Hc | ]. split.
  - exact (proj1
             (proj2
                (proj2
                   (proj2
                      (Contract.class_creators_usable F M Hclass te
                         empty_static_env [] Hfits)))
                k c t Halias Hat)).
  - exact (Contract.range_alias_type_of F M R Hrange_laws k c t Halias Hc).
Qed.

(* A return: the simple answered for an argument is in range. *)
Lemma return_of_a_simple (te : Contract.tenv F) (s c : simple)
    (t : Contract.ty F) :
  walked te ->
  Contract.type_simple_in_term F te s (t, c) ->
  FlambdaWellFormedSpec.simple_in_range s = true ->
  FlambdaWellFormedSpec.simple_in_range c = true.
Proof.
  intros (Hfits & Hrange) Hterm Hs.
  exact (Contract.range_type_simple_in_term F M R Hrange_laws te s c t Hfits
           Hrange Hterm Hs).
Qed.

(* The set that the prover of the tagged immediates answers for the
   type answered for a simple of the term: each number of it is in
   range. Simplify computes the results of an operation on two tagged
   immediates from two such sets. *)
Lemma set_proved_in_range (te : Contract.tenv F) (s c : simple)
    (t : Contract.ty F) (imms : list Z) :
  walked te ->
  Contract.type_simple_in_term F te s (t, c) ->
  FlambdaWellFormedSpec.simple_in_range s = true ->
  Contract.meet_equals_tagged_immediates F te t
    (Contract.Known_result imms) ->
  forall i : Z,
    In i imms ->
    FlambdaWellFormedSpec.simple_in_range (Const (Tagged_immediate i))
    = true.
Proof.
  intros Hwalked Hterm Hs Hprover.
  destruct (type_answered_in_range te s c t Hwalked Hterm Hs)
    as (_ & _ & Hnumbers).
  exact (Contract.range_meet_equals_tagged_immediates F M R Hrange_laws te
           t imms (proj1 Hwalked) (proj2 Hwalked) Hnumbers Hprover).
Qed.

(* The five steps, one after the other, from an environment that has
   the invariant of the walk and knows none of the four variables:
   [let x = a sum in let y = a comparison in let v = a sum of sets in
   let z = s in return s']. Each simple that goes into the term is in
   range, and the last environment has the invariant of the walk. *)
Theorem walk_in_range
    (te0 te1 te2 te3 te4 te5 te6 te7 te8 : Contract.tenv F)
    (x y v z : variable) (kz : flambda_kind) (imms : list Z)
    (tx ty tv tz t' : Contract.ty F) (s c s' c' : simple) :
  walked te0 ->
  ~ Contract.knows M te0 (Name_var x) ->
  ~ Contract.knows M te0 (Name_var y) ->
  ~ Contract.knows M te0 (Name_var v) ->
  ~ Contract.knows M te0 (Name_var z) ->
  y <> x -> v <> x -> v <> y -> z <> x -> z <> y -> z <> v ->
  Contract.any_tagged_immediate F tx ->
  Contract.add_variable F te0 x Value te1 ->
  Contract.add_equation F te1 (Name_var x) tx te2 ->
  Contract.these_naked_immediates F [0%Z; 1%Z] ty ->
  Contract.add_variable F te2 y (Naked_number Kind_naked_immediate) te3 ->
  Contract.add_equation F te3 (Name_var y) ty te4 ->
  Contract.these_tagged_immediates F imms tv ->
  (forall i : Z,
     In i imms ->
     FlambdaWellFormedSpec.simple_in_range (Const (Tagged_immediate i))
     = true) ->
  Contract.add_variable F te4 v Value te5 ->
  Contract.add_equation F te5 (Name_var v) tv te6 ->
  Contract.type_simple_in_term F te6 s (tz, c) ->
  FlambdaWellFormedSpec.simple_in_range s = true ->
  Contract.kind F tz kz ->
  Contract.add_variable F te6 z kz te7 ->
  Contract.add_equation F te7 (Name_var z) tz te8 ->
  Contract.type_simple_in_term F te8 s' (t', c') ->
  FlambdaWellFormedSpec.simple_in_range s' = true ->
  FlambdaWellFormedSpec.simple_in_range c = true
  /\ FlambdaWellFormedSpec.simple_in_range c' = true
  /\ walked te8.
Proof.
  intros Hwalked0 Hx Hy Hv Hz Hyx Hvx Hvy Hzx Hzy Hzv Htx Hdefx Heqx Hty
    Hdefy Heqy Htv Himms Hdefv Heqv Hterm Hs Hkz Hdefz Heqz Hterm' Hs'.
  destruct (let_of_a_sum te0 te1 te2 x tx Hwalked0 Hx Htx Hdefx Heqx)
    as (Hwalked2 & Hnames2).
  pose proof (new_after te0 te2 x y Hnames2 Hyx Hy) as Hy2.
  pose proof (new_after te0 te2 x v Hnames2 Hvx Hv) as Hv2.
  pose proof (new_after te0 te2 x z Hnames2 Hzx Hz) as Hz2.
  destruct (let_of_a_comparison te2 te3 te4 y ty Hwalked2 Hy2 Hty Hdefy
              Heqy)
    as (Hwalked4 & Hnames4).
  pose proof (new_after te2 te4 y v Hnames4 Hvy Hv2) as Hv4.
  pose proof (new_after te2 te4 y z Hnames4 Hzy Hz2) as Hz4.
  destruct (let_of_a_sum_of_sets te4 te5 te6 v imms tv Hwalked4 Hv4 Htv
              Himms Hdefv Heqv)
    as (Hwalked6 & Hnames6).
  pose proof (new_after te4 te6 v z Hnames6 Hzv Hz4) as Hz6.
  destruct (let_of_a_simple te6 te7 te8 s c z kz tz Hwalked6 Hz6 Hterm Hs
              Hkz Hdefz Heqz)
    as (Hc & Hwalked8 & _).
  split; [ exact Hc | ]. split; [ | exact Hwalked8 ].
  exact (return_of_a_simple te8 s' c' t' Hwalked8 Hterm' Hs').
Qed.

(* The same walk from the first environment of the library. That
   environment has the imported names only ([law_create]), so it is
   enough that the four variables are not imported names. *)
Corollary walk_from_create
    (te0 te1 te2 te3 te4 te5 te6 te7 te8 : Contract.tenv F)
    (x y v z : variable) (kz : flambda_kind) (imms : list Z)
    (tx ty tv tz t' : Contract.ty F) (s c s' c' : simple) :
  Contract.create F te0 ->
  ~ Contract.imported M (Name_var x) ->
  ~ Contract.imported M (Name_var y) ->
  ~ Contract.imported M (Name_var v) ->
  ~ Contract.imported M (Name_var z) ->
  y <> x -> v <> x -> v <> y -> z <> x -> z <> y -> z <> v ->
  Contract.any_tagged_immediate F tx ->
  Contract.add_variable F te0 x Value te1 ->
  Contract.add_equation F te1 (Name_var x) tx te2 ->
  Contract.these_naked_immediates F [0%Z; 1%Z] ty ->
  Contract.add_variable F te2 y (Naked_number Kind_naked_immediate) te3 ->
  Contract.add_equation F te3 (Name_var y) ty te4 ->
  Contract.these_tagged_immediates F imms tv ->
  (forall i : Z,
     In i imms ->
     FlambdaWellFormedSpec.simple_in_range (Const (Tagged_immediate i))
     = true) ->
  Contract.add_variable F te4 v Value te5 ->
  Contract.add_equation F te5 (Name_var v) tv te6 ->
  Contract.type_simple_in_term F te6 s (tz, c) ->
  FlambdaWellFormedSpec.simple_in_range s = true ->
  Contract.kind F tz kz ->
  Contract.add_variable F te6 z kz te7 ->
  Contract.add_equation F te7 (Name_var z) tz te8 ->
  Contract.type_simple_in_term F te8 s' (t', c') ->
  FlambdaWellFormedSpec.simple_in_range s' = true ->
  FlambdaWellFormedSpec.simple_in_range c = true
  /\ FlambdaWellFormedSpec.simple_in_range c' = true
  /\ walked te8.
Proof.
  intros Hcreate Hx Hy Hv Hz.
  pose proof (proj2 (proj2 (Contract.class_create F M Hclass te0 Hcreate)))
    as Himported.
  apply (walk_in_range te0 te1 te2 te3 te4 te5 te6 te7 te8 x y v z kz imms
           tx ty tv tz t' s c s' c' (walked_at_create te0 Hcreate)).
  - intros Hknown. exact (Hx (Himported _ Hknown)).
  - intros Hknown. exact (Hy (Himported _ Hknown)).
  - intros Hknown. exact (Hv (Himported _ Hknown)).
  - intros Hknown. exact (Hz (Himported _ Hknown)).
Qed.

End Walk.

(* ======================================================================== *)
(* A continuation and its uses                                              *)
(* ======================================================================== *)

Section Continuation.

Variable F : Contract.functions.
Variable M : Contract.meaning F.
Variable R : Contract.range_meaning F.

Hypothesis Hsecond : Contract.second_class_slice F M.
Hypothesis Hsecond_range : Contract.second_range_laws F M R.

Let Hclass : Contract.first_class_slice F M :=
  Contract.second_first_class F M Hsecond.
Let Hrange_laws : Contract.range_laws F M R :=
  Contract.second_range_first F M R Hsecond_range.

(* The fork enters a scope. *)
Lemma scope_entered (te te' : Contract.tenv F) :
  walked F M R te -> Contract.increment_scope F te te' -> walked F M R te'.
Proof.
  intros (Hfits & Hrange) Hcall. split.
  - exact (proj1 (Contract.second_increment_scope F M Hsecond te te' Hfits
                    Hcall)).
  - exact (Contract.range_increment_scope F M R Hsecond_range te te' Hfits
             Hrange Hcall).
Qed.

(* The environment of a handler gets a code age relation, and the scope
   of its level is raised. *)
Lemma handler_entered (te te1 te2 : Contract.tenv F)
    (ages : Contract.code_ages F) :
  walked F M R te ->
  Contract.with_code_age_relation F te ages te1 ->
  Contract.bump_current_level_scope F te1 te2 ->
  walked F M R te2.
Proof.
  intros (Hfits & Hrange) Hages Hbump.
  pose proof (proj1 (Contract.second_with_code_age_relation F M Hsecond te
                       te1 ages Hfits Hages))
    as Hfits1.
  pose proof (Contract.range_with_code_age_relation F M R Hsecond_range te
                te1 ages Hfits Hrange Hages)
    as Hrange1.
  split.
  - exact (proj1 (Contract.second_bump_current_level_scope F M Hsecond te1
                    te2 Hfits1 Hbump)).
  - exact (Contract.range_bump_current_level_scope F M R Hsecond_range te1
             te2 Hfits1 Hrange1 Hbump).
Qed.

(* [kind] answers, for the type that a binder gives, the kind of the
   binder. *)
Lemma kind_of_binder_type (w : Contract.width) (k : flambda_kind)
    (ps : param_subkind) (t : Contract.ty F) :
  Contract.unknown_with_subkind F w k ps t -> Contract.kind F t k.
Proof.
  intros Ht. destruct (Contract.class_kind_returns F M Hclass t) as (k' & Hk).
  pose proof (proj1 (Contract.class_more_creators_kind F M Hclass k' t Hk)
                w k ps Ht)
    as Heq.
  subst k'. exact Hk.
Qed.

(* At a use: the type of an argument is met with the type that the
   binder of the parameter gives, whatever the binder states. The
   environment answered has the invariant of the walk; the type
   answered may be given in it, and its numbers are in range.
   Simplify calls this meet in two orders, and no law says that the
   two answer the same. Here THE BINDER'S TYPE IS THE FIRST, as where
   the parameters get their types in the environment of a use
   (simplify/join_points.ml, line 294). *)
Lemma binder_met_with_argument_in_range (te te' : Contract.tenv F)
    (k : flambda_kind) (ps : param_subkind)
    (binder argument t : Contract.ty F) :
  walked F M R te ->
  Contract.unknown_with_subkind F (Contract.target_width M) k ps binder ->
  Contract.type_fits M te argument ->
  Contract.type_numbers_in_range R argument ->
  Contract.kind F argument k ->
  Contract.meet F te binder argument (Contract.Ok (t, te')) ->
  walked F M R te'
  /\ Contract.type_fits M te' t
  /\ Contract.type_numbers_in_range R t.
Proof.
  intros (Hfits & Hrange) Hbinder Hargument Hnumbers Hkind Hmeet.
  assert (Hbinder_fits : Contract.type_fits M te binder)
    by exact (proj1
                (proj1
                   (Contract.class_more_creators_usable F M Hclass te
                      empty_static_env [] Hfits)
                   k ps binder Hbinder)).
  destruct (Contract.class_meet_keeps F M Hclass te te' binder argument t k
              Hfits Hbinder_fits Hargument
              (kind_of_binder_type _ k ps binder Hbinder) Hkind Hmeet)
    as (Hfits' & Ht & _).
  destruct (Contract.range_meet F M R Hsecond_range te te' binder argument t
              Hfits Hbinder_fits Hargument Hrange
              (Contract.binder_type_in_range F M R Hsecond_range _ k ps
                 binder Hbinder)
              Hnumbers Hmeet)
    as (Hrange' & Hnumbers').
  split; [ split; assumption | ]. split; assumption.
Qed.

(* The same, where THE TYPE OF THE ARGUMENT IS THE FIRST, as where a
   use is recorded (simplify/env/continuation_uses_env.ml, line 83). *)
Lemma argument_met_with_binder_in_range (te te' : Contract.tenv F)
    (k : flambda_kind) (ps : param_subkind)
    (binder argument t : Contract.ty F) :
  walked F M R te ->
  Contract.unknown_with_subkind F (Contract.target_width M) k ps binder ->
  Contract.type_fits M te argument ->
  Contract.type_numbers_in_range R argument ->
  Contract.kind F argument k ->
  Contract.meet F te argument binder (Contract.Ok (t, te')) ->
  walked F M R te'
  /\ Contract.type_fits M te' t
  /\ Contract.type_numbers_in_range R t.
Proof.
  intros (Hfits & Hrange) Hbinder Hargument Hnumbers Hkind Hmeet.
  assert (Hbinder_fits : Contract.type_fits M te binder)
    by exact (proj1
                (proj1
                   (Contract.class_more_creators_usable F M Hclass te
                      empty_static_env [] Hfits)
                   k ps binder Hbinder)).
  destruct (Contract.class_meet_keeps F M Hclass te te' argument binder t k
              Hfits Hargument Hbinder_fits Hkind
              (kind_of_binder_type _ k ps binder Hbinder) Hmeet)
    as (Hfits' & Ht & _).
  destruct (Contract.range_meet F M R Hsecond_range te te' argument binder t
              Hfits Hargument Hbinder_fits Hrange Hnumbers
              (Contract.binder_type_in_range F M R Hsecond_range _ k ps
                 binder Hbinder)
              Hmeet)
    as (Hrange' & Hnumbers').
  split; [ split; assumption | ]. split; assumption.
Qed.

(* A parameter is defined and gets the type that its binder gives,
   whatever the binder states. *)
Lemma let_of_a_binder_type (te te1 te2 : Contract.tenv F) (x : variable)
    (k : flambda_kind) (ps : param_subkind) (t : Contract.ty F) :
  walked F M R te ->
  ~ Contract.knows M te (Name_var x) ->
  Contract.unknown_with_subkind F (Contract.target_width M) k ps t ->
  Contract.add_variable F te x k te1 ->
  Contract.add_equation F te1 (Name_var x) t te2 ->
  walked F M R te2 /\ one_name_more F M te te2 x.
Proof.
  intros Hwalked Hfresh Ht Hx Hadd.
  apply (let_of_a_typed_variable F M R Hclass Hrange_laws te te1 te2 x k t
           Hwalked Hfresh (kind_of_binder_type _ k ps t Ht) Hx);
    [ | | exact Hadd ].
  - intros Hfits1.
    exact (proj1
             (proj1
                (Contract.class_more_creators_usable F M Hclass te1
                   empty_static_env [] Hfits1)
                k ps t Ht)).
  - exact (Contract.binder_type_in_range F M R Hsecond_range _ k ps t Ht).
Qed.

(* The parameters of a handler are defined together. *)
Lemma parameters_defined (te te' : Contract.tenv F)
    (params : list (variable * flambda_kind)) :
  walked F M R te ->
  NoDup (map fst params) ->
  (forall param : variable * flambda_kind,
     In param params -> ~ Contract.knows M te (Name_var (fst param))) ->
  Contract.add_definitions_of_params F te params te' ->
  walked F M R te'.
Proof.
  intros (Hfits & Hrange) Hnodup Hfresh Hcall. split.
  - exact (proj1
             (Contract.variables_added_keeps F M
                (Contract.class_add_variable F M Hclass)
                (Contract.second_add_variable_names F M Hsecond) params te
                te' Hfits Hnodup Hfresh
                (Contract.second_add_definitions_of_params F M Hsecond te
                   te' params Hcall))).
  - exact (Contract.parameters_defined_in_range F M R
             (Contract.class_add_variable F M Hclass)
             (Contract.second_add_variable_names F M Hsecond)
             (Contract.second_add_definitions_of_params F M Hsecond)
             (Contract.range_add_variable F M R Hrange_laws) params te te'
             Hfits Hnodup Hfresh Hrange Hcall).
Qed.

(* At an arm of a [Switch]: the type of the scrutinee is met with the
   type of one naked immediate. The environment answered has the
   invariant of the walk. *)
Lemma arm_taken_in_range (te te' : Contract.tenv F) (i : Z)
    (scrutinee shape t : Contract.ty F) :
  walked F M R te ->
  Contract.type_fits M te scrutinee ->
  Contract.type_numbers_in_range R scrutinee ->
  Contract.kind F scrutinee (Naked_number Kind_naked_immediate) ->
  Contract.this_naked_immediate F i shape ->
  FlambdaWellFormedSpec.simple_in_range (Const (Naked_immediate i)) = true ->
  Contract.meet F te scrutinee shape (Contract.Ok (t, te')) ->
  walked F M R te'.
Proof.
  intros (Hfits & Hrange) Hscrutinee Hnumbers Hkind Hshape Hi Hmeet.
  pose proof (Contract.second_this_naked_immediate F M Hsecond i shape
                Hshape)
    as Hset.
  assert (Hshape_fits : Contract.type_fits M te shape)
    by exact (proj1
                (proj2
                   (proj2
                      (proj2
                         (Contract.class_more_creators_usable F M Hclass te
                            empty_static_env [] Hfits)))
                   [i] shape Hset)).
  split.
  - exact (proj1
             (Contract.class_meet_keeps F M Hclass te te' scrutinee shape t
                (Naked_number Kind_naked_immediate) Hfits Hscrutinee
                Hshape_fits Hkind
                (kind_of_these_naked_immediates F M Hclass [i] shape Hset)
                Hmeet)).
  - exact (proj1
             (Contract.range_meet F M R Hsecond_range te te' scrutinee shape
                t Hfits Hscrutinee Hshape_fits Hrange Hnumbers
                (Contract.range_this_naked_immediate F M R Hrange_laws i
                   shape Hshape Hi)
                Hmeet)).
Qed.

End Continuation.
