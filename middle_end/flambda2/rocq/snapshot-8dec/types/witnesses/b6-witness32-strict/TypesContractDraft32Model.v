(* A DRAFT, in scratch, number 32: the model's library of types is a
   witness of the contract of TypesContractDraft32Spec.v.

   Nothing here is in the tree. The pages WITNESS-MODEL-2.md (with
   draft 5), WITNESS-MODEL-3.md (with draft 6), WITNESS-MODEL-4.md (with
   draft 7), WITNESS-MODEL-5.md (with draft 8), WITNESS-MODEL-6.md (with
   draft 9), WITNESS-MODEL-7.md (with draft 10), WITNESS-MODEL-8.md
   (with draft 11), WITNESS-MODEL-9.md (with draft 12),
   WITNESS-MODEL-10.md (with draft 13), WITNESS-MODEL-11.md (with draft
   14), WITNESS-MODEL-12.md (with draft 15), WITNESS-MODEL-13.md (with
   draft 16), WITNESS-MODEL-14.md (with draft 17), WITNESS-MODEL-15.md
   (with draft 18), WITNESS-MODEL-16.md (with draft 19),
   WITNESS-MODEL-17.md (with draft 20), WITNESS-MODEL-18.md (with draft
   21), WITNESS-MODEL-19.md (with draft 22), WITNESS-MODEL-20.md (with
   draft 23), WITNESS-MODEL-21.md (with draft 24), WITNESS-MODEL-22.md
   (with draft 25), WITNESS-MODEL-23.md (with draft 26),
   WITNESS-MODEL-24.md (with draft 27), WITNESS-MODEL-25.md (with
   draft 28), WITNESS-MODEL-26.md (with draft 29), WITNESS-MODEL-27.md
   (with draft 30), WITNESS-MODEL-28.md (with draft 31) and
   WITNESS-MODEL-29.md, beside this file, have one row for each law.
   The file is compiled against the model in which a [Get_tag]
   relation holds only of a block (the tree
   overnight-8dec/stream-b/b2/strict-trial/tree), with one premise more
   in the contract of the join inside the meet (CutAndAddLaw.v), and
   against thirteen files beside this file:
   ChecksPassOneUse.v, MeetSteadyInterface1.v, MeetEnvSteady.v,
   MeetStepSteady.v, ChecksPassAccounted.v, HoldsAliased.v,
   HoldsAliasedMeet.v, HoldsAliasedJoin.v, PassedOver.v,
   MeetStepOnce.v, PassedOverMeet.v, PassedOverJoin.v and
   NumbersInRange.v. In HoldsAliasedMeet.v, HoldsAliasedJoin.v,
   PassedOverMeet.v and PassedOverJoin.v the premise of what is proved
   of the model's meet is on the meet, not on the join inside it.
   MeetEnvSteady.v, HoldsAliased.v and PassedOver.v are changed where
   they read the functions of the meet's environment. For that model
   one line of the proof of [model_add_get_tag_relation] and the first
   premise of [n_way_laws_of_what_is_kept] differ from the file for
   the tip. TypesContractDraft32Strict.v, beside this file, has the
   witness with the compiler's choice at [Get_tag].

   THE IMPLEMENTATION is the model's functions, where a call is an
   optional answer and returns the answer that it holds. The model's meet
   takes its join, its choices and its fuel as parameters, and so does
   the implementation. The join at a join point is the model's n-way join
   ([model_join_with], FlambdaJoinMeetSpec.v) over the meet of expanded
   types of that meet; it takes a test for recovering relations, a depth
   and its fuel. The context of a call of the join is the scope to cut
   after. The names that the join must avoid are the variables that the
   fork and the uses know. The uses are numbered in the order of the
   list reversed, as types/join_levels.ml does (line 51). The witness
   is of one machine width, which is a parameter: [machine_width]
   answers it, and the types that the model makes do not depend on it.
   An extension is the list of its equations, and [find_params] is
   [find] of each parameter.

   TWO FACTS. The witness's functions are the model's functions as they
   stand. The laws that say that a valuation is valued need two facts of
   the model's functions, and both are proved. First, the environment
   that [add_equation], a relation, [add_env_extension] or [meet]
   answers has no variable that the first does not have: that holds of
   the model's meet with every join inside the meet that answers the
   environment that it is given ([meet_expanded_head_is_steady], from
   MeetEnvSteady.v and MeetStepSteady.v). Second, every variable of
   the answer of [cut_and_n_way_join] is a variable of the fork or of a
   use, or has a definition in the analysis
   ([join_answer_accounted_with], ChecksPassAccounted.v). The first
   fact is a third contract of the meet of expanded types
   ([meet_steady], MeetSteadyInterface1.v).

   PLAIN AND MILD. For this witness every environment is plain, and
   every type is plain and mild: its meet brings no variable in,
   whatever the types are. So the law of an equation on a new variable
   and the laws of what is plain are the first of the two facts above.

   THE DOMAINS. The witness has the laws of the values of an equation,
   of the meet, of an extension and of the join with no domain
   ([model_add_equation_unrestricted], [model_meet_unrestricted],
   [model_add_env_extension_unrestricted], [model_join_unrestricted]),
   and the laws of the values of the two relations. The laws in their
   domains follow from them. The answer of a join of one use has no
   variable but those of the fork and of the use
   ([model_join_one_use_variables]): the second of the two facts
   above, and the analysis of a join of one use has no definition
   ([join_of_one_use_has_no_definition], ChecksPassOneUse.v).

   HELD EQUAL. An environment holds two simples equal if it is bottom
   or the two are in one class of its aliases ([holds_aliased],
   HoldsAliased.v). The laws of what is held equal are for a join
   inside the meet with which the meet keeps what is aliased at every
   fuel ([aliased_at_every_fuel], HoldsAliasedMeet.v): an
   equation of an alias type makes the name and the simple aliased, and
   the calls that meet keep what is aliased (HoldsAliasedMeet.v); the
   answer of the join at a join point holds aliased what the fork
   holds aliased (HoldsAliasedJoin.v). The
   two laws of a meet with an alias type are from the form of the
   model's [Meet_env.meet], for any join.

   PASSED OVER. An environment passes a variable over if it knows the
   variable, and the variable is not usable in terms, or it is not
   canonical and a simple of its class is usable in terms and earlier
   than it ([passed_over], PassedOver.v). The law of what is kept is
   for choices of the meet that do not define a known variable again
   ([define_again]) and a join inside the meet with which the meet
   keeps what is passed over at every fuel ([passed_at_every_fuel],
   PassedOverMeet.v; PassedOverJoin.v).

   THE MEANING. A type holds the values of [type_satisfied]. An
   environment admits the valuations that satisfy it strictly, under a
   static environment that is valid ([model_admits]); so an environment
   that is bottom admits none. A variable may occur in terms if the
   environment has it in scope at the normal name mode
   ([in_scope_in_terms]). The environment stores the variables that it
   knows. Under a valid static environment every valuation is one of
   the start. No name is imported, the resolver answers nothing (the
   model has none), every static environment agrees, and
   every valuation respects every type: the
   model has one compilation unit, and in its meaning a [Get_tag]
   relation holds only of a block, so that a valuation that an
   environment admits gives a block to the scrutinee of each [Get_tag]
   relation that the environment has for a name that holds a value.
   A use is joinable with a fork, in the context of any scope, if the
   fork knows every symbol that the use knows, and the use has, at the
   kind of the fork, each name that both know ([model_joinable]).

   WHAT IS PROVED. Section [Model] has the laws for any join, choices
   and fuel of the meet; those of the meet, of [add_equation], of the
   relations and of the join are under the three contracts of the meet
   of expanded types ([meet_expanded_head_keeps],
   [meet_expanded_head_sound] and [meet_steady]), and those of what is
   held equal and of what is passed over are under
   [aliased_at_every_fuel] and [passed_at_every_fuel]. A join inside
   the meet that answers the environment that it is given has the
   third contract and these two. Section [Forgetful]
   has ONE implementation for which all of these are proved with
   no premise: the model's meet with the join that forgets and the
   repaired choices ([meet_with_forgetful_join_has_contracts],
   FlambdaJoinMeetProofs.v, [forgetful_join_answers_its_env] and
   [meet_expanded_head_is_steady]).
   [model_is_a_witness] says that it is a witness,
   [model_is_an_unrestricted_witness] that it has the laws with no
   domain besides ([forgetful_laws] has the three records),
   [model_has_the_first_class] that it has the laws of the first class,
   and [model_has_the_second_class] those of the second.
   THE CONTRACT IS THE GUARDED RECORDS of the Spec, in which six laws
   have the premise [resolves_nothing]. The witness has each of the
   six with no premise, so it has the guarded records:
   [model_is_a_guarded_witness], [forgetful_guarded_slices],
   [model_has_the_guarded_first_class] and
   [model_has_the_guarded_second_class]. Its meaning has
   [resolves_nothing] ([model_resolves_nothing]): the model has no
   resolver. So the witness is no evidence for the six laws where a
   resolver answers types.
   That meet is not the compiler's, and not the model's n-way meet.

   THE RANGE OF THE NUMBERS. The model's library has no notion "the
   numbers of an environment are in range", and its creators take any
   integer. So the two predicates of the witness are those of
   NumbersInRange.v ([model_range_meaning]). They are narrow. A type
   may be stored if it is the unknown type or the bottom type of its
   kind, [any_tagged_immediate], a set of naked immediates in range
   with no relation to a name, the tagged immediates of such a set, or
   the type that [tag_immediate] makes of the alias type, at the kind
   of the naked immediates, of a simple in range.
   A type has its predicate if it may be stored, or it is an alias
   type of a simple in range; an environment has its predicate if the
   constants of its aliases are in range, each type that it answers
   for a name has its predicate, and each type that it answers for a
   canonical name may be stored. With them the eighteen laws of the
   range hold for any join, choices and fuel of the meet, with no
   contract of the meet ([model_range_laws]);
   [model_has_the_range_laws] says it of the witness. An environment
   with an equation of another type, or with a symbol defined, does
   not have the predicate of this witness.

   THE SECOND RECORD OF THE RANGE has predicates with one type more
   that may be stored: the type that the model's binder gives for a
   value ([model_range_meaning_with true]). The meet of that type with
   itself calls the join inside the meet, with two environments to
   which nothing was added. So the laws of the second record
   ([model_second_range_laws]), and those of the first record at these
   predicates, are for a join that answers there the typing
   environment that it was given ([joins_two_of_nothing],
   NumbersInRange.v). The join that forgets is such a join;
   [model_has_the_second_range_laws] says it of the witness. The last
   law of the second record is of the join of one use
   ([model_range_join_one_use_no_domain]): its proof is
   RangeJoinOneUse.v, beside this file. With one use the model's join
   calls no join of types, so the law needs no domain.

   [model_laws_under_contracts] has the three records under the three
   contracts of the meet of expanded types, [aliased_at_every_fuel]
   and [passed_at_every_fuel], for choices that do not define a
   known variable again; so
   [model_is_a_witness_under_contracts] and
   [model_is_an_unrestricted_witness_under_contracts]. Section [N_way] has the
   model's n-way join inside the meet, and the laws of what is kept, which
   need no contract of values. The last section runs the witness on the
   arms of a [Switch].

   Each law is proved from theorems of the model's library. Three lemmas
   here are about the model's functions themselves:
   [join_with_extends], which puts together the lemmas of the model's
   proof of [model_join_with_guarantees_on_inputs], and
   [add_relation_kept] and [add_relation_added], which put together the
   model's statements of [Meet_env.add_equation] and
   [Meet_env.add_equation_on_simple]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaTypeWellFormedSpec
  FlambdaTypeWellFormedProofs FlambdaTypeAliasKindsSpec
  FlambdaTypeAliasKindsProofs FlambdaTypeCreatorsSpec
  FlambdaTypeCreatorsProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvKindedProofs FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaTypingEnvRefinementSpec
  FlambdaTypingEnvRefinementProofs FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetStepsSpec
  FlambdaMeetStepsProofs FlambdaMeetEnvSpec FlambdaMeetEnvProofs
  FlambdaMeetImmediateProofs FlambdaMeetFuelSpec FlambdaMeetFuelProofs
  FlambdaTypingEnvFitsSpec FlambdaTypingEnvFitsProofs
  FlambdaTypingEnvKeptSpec FlambdaTypingEnvKeptProofs FlambdaProvers
  FlambdaProversSpec FlambdaProversProofs FlambdaMeetKeepsSpec
  FlambdaMeetKeepsProofs FlambdaMeetExamplesSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinEnvProofs
  FlambdaJoinStateSpec FlambdaJoinDefineSpec FlambdaJoinDefineProofs
  FlambdaJoinFitsSpec FlambdaJoinKindsSpec FlambdaJoinMeet
  FlambdaJoinMeetSpec FlambdaJoinMeetProofs FlambdaJoinMeetFitsSpec
  FlambdaJoinMeetFitsProofs FlambdaJoinProofs FlambdaJoinInTermsSpec
  FlambdaJoinInTermsProofs FlambdaJoinStateProofs FlambdaJoinFitsProofs
  FlambdaJoinAddsSpec FlambdaJoinAddsProofs FlambdaJoinKindsProofs
  FlambdaJoinNamesSpec FlambdaJoinNamesProofs FlambdaJoinTypes
  FlambdaJoinTypesSpec FlambdaJoinWellFormedSpec FlambdaJoinWellFormedProofs
  FlambdaJoinEquationNamesSpec FlambdaJoinEquationNamesProofs
  FlambdaJoinRepairSpec FlambdaJoinRepairProofs FlambdaJoinBroughtInSpec
  FlambdaJoinBroughtInProofs FlambdaCodeAgeRelation
  FlambdaTypingEnvCodeAgeSpec FlambdaTypingEnvCodeAgeProofs
  FlambdaMeetScopesProofs FlambdaMeetSatisfiedLaws TypesContractDraft32Spec.
From OxCamlFlambda2Types Require ChecksPassOneUse MeetSteadyInterface1
  MeetEnvSteady MeetStepSteady ChecksPassAccounted HoldsAliased
  HoldsAliasedMeet HoldsAliasedJoin PassedOver MeetStepOnce PassedOverMeet
  PassedOverJoin NumbersInRange RangeJoinOneUse
  FlambdaMeetAliasUnknownProofs FlambdaMeetHeadsProofs.
Import ListNotations.

(* A call of the model is an optional answer. *)
Definition model_calls : Contract.calls :=
  {| Contract.call := option;
     Contract.returns := fun (A : Type) (c : option A) (a : A) => c = Some a |}.

(* Whether two widths are the same. *)
Definition width_eqb (w1 w2 : Contract.width) : bool :=
  match w1, w2 with
  | Contract.Width_thirty_two, Contract.Width_thirty_two => true
  | Contract.Width_thirty_two_no_gc_tag_bit,
    Contract.Width_thirty_two_no_gc_tag_bit => true
  | Contract.Width_sixty_four, Contract.Width_sixty_four => true
  | _, _ => false
  end.

Lemma width_eqb_eq (w1 w2 : Contract.width) :
  width_eqb w1 w2 = true -> w1 = w2.
Proof. destruct w1, w2; (reflexivity || discriminate). Qed.

Lemma width_eqb_refl (w : Contract.width) : width_eqb w w = true.
Proof. destruct w; reflexivity. Qed.

Definition answer_of (r : Or_bottom.t (flambda_type * Typing_env.t))
    : Contract.or_bottom (flambda_type * Typing_env.t) :=
  match r with
  | Or_bottom.Ok a => Contract.Ok a
  | Or_bottom.Bottom => Contract.Bottom
  end.

(* The answer of [meet_shape]. *)
Definition shape_answer_of (r : Or_bottom.t Typing_env.t)
    : Contract.or_bottom Typing_env.t :=
  match r with
  | Or_bottom.Ok te => Contract.Ok te
  | Or_bottom.Bottom => Contract.Bottom
  end.

Definition proof_of {A : Type} (r : Proof_of_property.t A)
    : Contract.proof A :=
  match r with
  | Proof_of_property.Proved a => Contract.Proved a
  | Proof_of_property.Unknown => Contract.Unknown
  end.

Definition shortcut_of {A : Type} (r : Meet_shortcut.t A)
    : Contract.shortcut A :=
  match r with
  | Meet_shortcut.Known_result a => Contract.Known_result a
  | Meet_shortcut.Need_meet => Contract.Need_meet
  | Meet_shortcut.Invalid => Contract.Invalid
  end.

(* The condition that a witness for the compiler's choice at [Get_tag]
   needs of a valuation, for a relation that is the whole type of a
   name: the scrutinee holds a block. It is not used below. *)
Definition get_tag_scrutinee_is_block (statics : static_env)
    (valuation : env) (tenv : Typing_env.t) : Prop :=
  forall (n scrutinee : name)
    (binding_time_and_mode : Binding_time.With_name_mode.t) (w : value),
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (get_tag_for_block scrutinee, binding_time_and_mode) ->
    eval_simple valuation (simple_of_name scrutinee) = Some w ->
    is_block statics w.

(* ======================================================================== *)
(* Lists                                                                    *)
(* ======================================================================== *)

(* The answers of a list of calls, if every call returns. *)
Fixpoint all_some {X : Type} (calls : list (option X)) : option (list X) :=
  match calls with
  | [] => Some []
  | None :: _ => None
  | Some x :: calls => option_map (cons x) (all_some calls)
  end.

Lemma all_some_in {X : Type} (calls : list (option X)) (answers : list X)
    (x : X) :
  all_some calls = Some answers -> In x answers -> In (Some x) calls.
Proof.
  revert answers. induction calls as [ | [y | ] calls IH ];
    intros answers Hall Hin.
  - injection Hall as <-. destruct Hin.
  - cbn in Hall. destruct (all_some calls) as [answers' | ];
      [ | discriminate Hall ].
    cbn in Hall. injection Hall as <-. destruct Hin as [<- | Hin].
    + left. reflexivity.
    + right. exact (IH answers' eq_refl Hin).
  - discriminate Hall.
Qed.

(* In a list of pairs whose second components differ, a second component
   has one first component. *)
Lemma second_determines_first {X Y : Type} (pairs : list (X * Y)) (a b : X)
    (i : Y) :
  NoDup (map snd pairs) -> In (a, i) pairs -> In (b, i) pairs -> a = b.
Proof.
  induction pairs as [ | [c j] pairs IH ]; intros Hnodup Ha Hb;
    [ destruct Ha | ].
  cbn in Hnodup. inversion Hnodup as [ | j' rest Hnotin Hrest ]; subst.
  destruct Ha as [Ha | Ha]; destruct Hb as [Hb | Hb].
  - congruence.
  - injection Ha as -> ->. exfalso. apply Hnotin.
    exact (in_map snd pairs (b, i) Hb).
  - injection Hb as -> ->. exfalso. apply Hnotin.
    exact (in_map snd pairs (a, i) Ha).
  - exact (IH Hrest Ha Hb).
Qed.

(* In a list of pairs whose first components differ, a first component is
   at one place. *)
Lemma first_determines_place {X Y : Type} (pairs : list (X * Y))
    (i j : nat) (a : X) (x y : Y) :
  NoDup (map fst pairs) ->
  nth_error pairs i = Some (a, x) ->
  nth_error pairs j = Some (a, y) ->
  i = j.
Proof.
  intros Hnodup Hi Hj.
  apply (proj1 (NoDup_nth_error (map fst pairs)) Hnodup i j).
  - rewrite length_map. apply nth_error_Some. rewrite Hi. discriminate.
  - rewrite (map_nth_error fst i pairs Hi), (map_nth_error fst j pairs Hj).
    reflexivity.
Qed.

(* ======================================================================== *)
(* An environment that has no new variable                                  *)
(* ======================================================================== *)

(* The second environment has no variable that the first does not
   have. *)
Definition no_new_variable_b (te te' : Typing_env.t) : bool :=
  forallb (fun x => Typing_env.mem None te (Name_var x))
    (Join_env.variables_of_env te').

Lemma no_new_variable (te te' : Typing_env.t) (x : variable) :
  no_new_variable_b te te' = true ->
  Typing_env.mem None te' (Name_var x) = true ->
  Typing_env.mem None te (Name_var x) = true.
Proof.
  intros Hnew Hx.
  exact (proj1 (forallb_forall _ _) Hnew x
           (proj2 (variables_of_env_knows te' x) Hx)).
Qed.

Lemma no_new_variable_same (te : Typing_env.t) :
  no_new_variable_b te te = true.
Proof.
  apply forallb_forall. intros x Hx.
  exact (proj1 (variables_of_env_knows te x) Hx).
Qed.

(* The same, from the statement of MeetSteadyInterface1.v. *)
Lemma no_new_variable_b_holds (te te' : Typing_env.t) :
  MeetSteadyInterface1.no_new_variable te te' ->
  no_new_variable_b te te' = true.
Proof.
  intros Hnone. apply forallb_forall. intros x Hx.
  exact (Hnone x (proj1 (variables_of_env_knows te' x) Hx)).
Qed.

Section Model.

(* The parameters of the model's meet. *)
Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variable fuel : nat.

(* The identifiers of the uses, and the parameters of the model's join at
   a join point. *)
Variable A : Type.
Variable join_choices : Join_env.choices.
Variable join_depth : nat.
Variable join_fuel : fuels.

(* The machine width of the target that the witness is of. The numbers
   of the model are not restricted to a width (FlambdaTermLanguage.v),
   so the model gives a witness at each width. *)
Variable target_width : Contract.width.

(* ======================================================================== *)
(* The join at a join point, as it is called                                *)
(* ======================================================================== *)

(* The inputs of the model's join: the fork, the scope, and the uses with
   the identifier first, numbered in the order of the list reversed. *)
Definition model_join_inputs (fork : Typing_env.t) (cut_after : Scope.t)
    (us : list (Typing_env.t * A)) : join_inputs A :=
  {| source := fork;
     cut_after := cut_after;
     uses := rev (map (fun use => (snd use, fst use)) us) |}.

(* The names that the join must avoid: the variables that the fork and
   the uses know. *)
Definition model_avoid (fork : Typing_env.t) (us : list (Typing_env.t * A))
    : list variable :=
  Join_env.variables_of_env fork
  ++ flat_map (fun use => Join_env.variables_of_env (fst use)) us.

(* Every variable of the answer of the join is a variable of the fork
   or of a use, or has a definition in the analysis. *)
Definition accounted_b (fork : Typing_env.t) (us : list (Typing_env.t * A))
    (te' : Typing_env.t) (a : Analysis.t A) : bool :=
  forallb
    (fun x =>
       Typing_env.mem None fork (Name_var x)
       || existsb (fun use => Typing_env.mem None (fst use) (Name_var x)) us
       || is_bound x (Analysis.definitions_in_joined_envs a))
    (Join_env.variables_of_env te').

(* [cut_and_n_way_join]. *)
Definition model_cut_and_n_way_join (fork : Typing_env.t)
    (cut_after : Scope.t) (us : list (Typing_env.t * A))
    : option (Typing_env.t * option (Analysis.t A)) :=
  match
    model_join_with join_choices join_depth join_fuel
      (Meet.meet_expanded_head join choices fuel) (model_avoid fork us)
      (model_join_inputs fork cut_after us)
  with
  | Some (te', a) => Some (te', Some a)
  | None => None
  end.

(* What the two folds of the analysis visit: each variable of
   [Analysis.variables_created_at_join], with its kind and the list of
   [Analysis.definitions_at_uses]. *)
Definition model_created_at_join (a : Analysis.t A)
    : option (list (name * flambda_kind * list (A * simple))) :=
  all_some
    (map
       (fun created : variable * Simples_in_joined_envs.t * flambda_kind =>
          option_map
            (fun definitions =>
               (Name_var (fst (fst created)), snd created, definitions))
            (Analysis.definitions_at_uses (Analysis.external_ids a)
               (snd (fst created))))
       (Analysis.variables_created_at_join a)).

(* The test of the analysis. *)
Definition model_kept_defined_at_uses (fork : Typing_env.t)
    (cut_after : Scope.t) (us : list (Typing_env.t * A)) (a : Analysis.t A)
    : option bool :=
  Some (kept_defined_at_uses_b (model_join_inputs fork cut_after us) a).

(* ======================================================================== *)
(* The implementation and the meaning                                       *)
(* ======================================================================== *)

(* The model's functions, as they are called. [arity_of_list] is
   [arity_of_kinds] of the kinds of the types, and [machine_width]
   answers the width of the witness. [create_at] answers the first
   environment at the width of the witness, and does not answer at
   another width: the model's environment has no width of its own.
   [tag_immediate] answers for a type of the kind of the naked
   immediates only: the compiler's function stops the run for a type
   of another kind (types/grammar/type_grammar.ml, lines 4721 to
   4724). *)
(* CR-someday mshinwell: The model's [unknown_with_subkind] takes a kind
   only, so this implementation gives the type of every value of the
   kind, whatever the binder states. A witness that refines the type by
   what the binder states needs that function in the model. *)
Definition model_implementation : Contract.implementation model_calls :=
  Contract.Build_implementation model_calls
    flambda_type
    Typing_env.t
    (fun k => Some (unknown k))
    (fun _ k _ => Some (unknown_with_subkind k))
    (fun k => Some (bottom k))
    (fun k s => Some (alias_type_of k s))
    (fun i => Some (this_tagged_immediate i))
    (Some any_tagged_immediate)
    (fun imms => Some (these_tagged_immediates imms))
    (fun imms => Some (these_naked_immediates imms))
    (fun t => Some (kind t))
    (fun ts => Some (arity_of_kinds (map kind ts)))
    (Some Typing_env.create)
    (fun w =>
       if width_eqb w target_width then Some Typing_env.create else None)
    (fun _ => Some target_width)
    (fun te x k =>
       Some (Typing_env.add_variable_definition te x k Name_mode.normal))
    (fun te sym => Some (Typing_env.add_symbol_definition te sym))
    (fun te n t => Flambda2_types.add_equation join choices fuel te n t)
    (fun te n s =>
       Flambda2_types.add_is_int_relation join choices fuel te n s)
    (fun te n s =>
       Flambda2_types.add_get_tag_relation join choices fuel te n s)
    (fun te n => Some (Typing_env.mem None te n))
    (fun te n k => Typing_env.find te n k)
    (fun te s =>
       match
         Typing_env.type_simple_in_term_exn te (Some Name_mode.normal) s
       with
       | Some (Some r) => Some r
       | Some None | None => None
       end)
    (fun te t1 t2 =>
       option_map answer_of (Meet.meet join choices fuel te t1 t2))
    (fun te t =>
       option_map proof_of (Provers.prove_equals_tagged_immediates te t))
    (fun te t =>
       option_map shortcut_of (Provers.meet_equals_tagged_immediates te t))
    A
    Scope.t
    (Analysis.t A)
    model_cut_and_n_way_join
    model_created_at_join
    model_kept_defined_at_uses
    (fun te => Some (Typing_env.increment_scope te))
    (fun te params => Some (Typing_env.add_definitions_of_params te params))
    (fun te params =>
       all_some
         (map
            (fun param : variable * flambda_kind =>
               Typing_env.find te (Name_var (fst param)) (Some (snd param)))
            params))
    (fun te equations =>
       Flambda2_types.add_env_extension join choices fuel te
         (Env_extension equations))
    (fun te s =>
       Typing_env.get_canonical_simple_exn te (Some Name_mode.normal) None s)
    (fun i => Some (this_naked_immediate i))
    Scope.t
    (fun te => Some (Typing_env.current_scope te))
    (fun te => Some (Typing_env.bump_current_level_scope te))
    Code_age_relation.t
    (fun te => Some (Typing_env.code_age_relation te))
    (fun te ages => Some (Typing_env.with_code_age_relation te ages))
    (fun u => Some (tagged_immediate_alias_to u))
    (fun te t shape =>
       option_map shape_answer_of
         (Meet.meet_shape join choices fuel te t shape))
    (fun t =>
       if kind_eqb (kind t) (Naked_number Kind_naked_immediate)
       then Some (tag_immediate t)
       else None).

Definition model_functions : Contract.functions :=
  Contract.graph model_implementation.

(* A use is joinable with a fork, in the context of any scope: the fork
   knows every symbol that the use knows, and a name that the use knows
   and that the fork has at a kind, the use has at that kind. The scope
   is not asked about: an environment that has the invariant can be cut
   after every scope ([cut_defined], FlambdaTypingEnvInvariantProofs.v). *)
Definition model_joinable (fork : Typing_env.t) (cut_after : Scope.t)
    (use : Typing_env.t) : Prop :=
  (forall sym : symbol,
     Typing_env.mem None use (Name_symbol sym) = true ->
     Typing_env.mem None fork (Name_symbol sym) = true)
  /\ forall (n : name) (kind : flambda_kind) (ty : flambda_type),
       Typing_env.mem None use n = true ->
       Typing_env.find fork n (Some kind) = Some ty ->
       exists ty' : flambda_type,
         Typing_env.find use n (Some kind) = Some ty'.

(* An environment admits a valuation, under a static environment: the
   valuation satisfies it strictly, and the static environment is
   valid. *)
Definition model_admits (statics : static_env) (valuation : env)
    (te : Typing_env.t) : Prop :=
  typing_env_satisfied_strictly statics valuation te
  /\ statics_valid statics.

Definition model_meaning : Contract.meaning model_functions :=
  Contract.Build_meaning model_functions
    type_satisfied
    model_admits
    (fun _ _ _ => True)
    (fun statics _ => statics_valid statics)
    (fun _ => False)
    (fun _ => True)
    typing_env_fits
    type_fits
    (fun te n => Typing_env.mem None te n = true)
    (fun te n k => simple_of_kind te (simple_of_name n) k)
    in_scope_in_terms
    (fun te x => Typing_env.mem None te (Name_var x) = true)
    HoldsAliased.holds_aliased
    PassedOver.passed_over
    (fun _ => True)
    (fun _ => True)
    (fun _ => True)
    True
    model_joinable
    target_width.

(* A valuation that differs from a valued one only on new variables is
   valued in an environment that has no new variable. *)
Lemma valued_kept (te te' : Typing_env.t) (statics : static_env)
    (valuation valuation' : env) :
  no_new_variable_b te te' = true ->
  extended_from te valuation valuation' ->
  Contract.valued model_functions model_meaning statics valuation te ->
  Contract.valued model_functions model_meaning statics valuation' te'.
Proof.
  intros Hnew Hextended (Hvalues & Hblocks). split.
  - intros x Hx. pose proof (no_new_variable te te' x Hnew Hx) as Hbefore.
    rewrite (Hextended x Hbefore). exact (Hvalues x Hbefore).
  - intros s w tag fields Hknown Heval.
    apply (Hblocks s w tag fields).
    + intros x Hs. exact (no_new_variable te te' x Hnew (Hknown x Hs)).
    + destruct s as [x | sym | c]; [ | exact Heval | exact Heval ].
      cbn in Heval |- *.
      rewrite <- (Hextended x
                    (no_new_variable te te' x Hnew (Hknown x eq_refl))).
      exact Heval.
Qed.

(* A call of the contract's meet that returns is a call of the model's
   meet that returns. *)
Lemma meet_call (te : Typing_env.t) (t1 t2 : flambda_type)
    (answer : Contract.or_bottom (flambda_type * Typing_env.t)) :
  Contract.meet model_functions te t1 t2 answer ->
  exists r : Or_bottom.t (flambda_type * Typing_env.t),
    Meet.meet join choices fuel te t1 t2 = Some r /\ answer_of r = answer.
Proof.
  intros Hanswer. cbn in Hanswer.
  destruct (Meet.meet join choices fuel te t1 t2) as [r | ] eqn:Hmeet;
    [ | discriminate Hanswer ].
  cbn in Hanswer. injection Hanswer as Hanswer.
  exists r. split; [ reflexivity | exact Hanswer ].
Qed.

(* ======================================================================== *)
(* The laws that hold for every join, choices and fuel                      *)
(* ======================================================================== *)

Theorem model_start : Contract.law_start model_functions model_meaning.
Proof. intros statics Hvalid _. exact Hvalid. Qed.

Theorem model_admits_valid_statics
    : Contract.law_admits_valid_statics model_functions model_meaning.
Proof. intros te statics valuation (_ & Hvalid). exact Hvalid. Qed.

Theorem model_create_returns : Contract.law_create_returns model_functions.
Proof. exists Typing_env.create. reflexivity. Qed.

Theorem model_unknown_returns
    : Contract.law_unknown_returns model_functions.
Proof. intros k. exists (unknown k). reflexivity. Qed.

Theorem model_kind_returns : Contract.law_kind_returns model_functions.
Proof. intros t. exists (kind t). reflexivity. Qed.

Theorem model_machine_width_returns
    : Contract.law_machine_width_returns model_functions.
Proof. intros te. exists target_width. reflexivity. Qed.

(* [create_at] of the model is [create] at the width of the witness.
   It does not answer at another width, so the proof does not use the
   premise of the law. *)
Theorem model_create_at
    : Contract.law_create_at model_functions model_meaning.
Proof.
  intros w te Hte _. cbn in Hte |- *.
  destruct (width_eqb w target_width); [ exact Hte | discriminate Hte ].
Qed.

Theorem model_create_at_width
    : Contract.law_create_at_width model_functions.
Proof.
  intros w te Hte. cbn in Hte |- *.
  destruct (width_eqb w target_width) eqn:Hw; [ | discriminate Hte ].
  rewrite (width_eqb_eq w target_width Hw). reflexivity.
Qed.

(* No law asks it: [create_at] of the model returns at the width of
   the witness. *)
Theorem model_create_at_returns
    : exists te : Typing_env.t,
        Contract.create_at model_functions target_width te.
Proof.
  exists Typing_env.create. cbn. rewrite width_eqb_refl. reflexivity.
Qed.

(* The width of the witness is the width that it was made at. *)
Lemma model_target_width
    : Contract.target_width model_meaning = target_width.
Proof. reflexivity. Qed.

(* The witness has no name from the start, so no simple is held equal
   to a variable that it has from the start. *)
Theorem model_untyped_alone
    : Contract.law_untyped_alone model_functions model_meaning.
Proof.
  intros te x k _. left. intros y Himported. exact (False_ind _ Himported).
Qed.

Theorem model_create : Contract.law_create model_functions model_meaning.
Proof.
  intros te Hte. cbn in Hte. injection Hte as <-. split; [ | split ].
  - exact create_fits.
  - intros statics valuation Hvalid. split; [ | exact Hvalid ].
    split; [ reflexivity | ]. split.
    + intros n ty binding_time_and_mode v Hlookup. discriminate.
    + apply empty_respected.
  - intros n Hknows. cbn in Hknows. destruct n; discriminate.
Qed.

Theorem model_unknown : Contract.law_unknown model_functions model_meaning.
Proof.
  intros k t statics valuation v Ht. cbn in Ht. injection Ht as <-.
  exact (unknown_satisfied statics valuation v k).
Qed.

Theorem model_bottom : Contract.law_bottom model_functions model_meaning.
Proof.
  intros k t statics valuation v Ht. cbn in Ht. injection Ht as <-.
  exact (bottom_satisfied statics valuation v k).
Qed.

Theorem model_alias_type_of
    : Contract.law_alias_type_of model_functions model_meaning.
Proof.
  intros k s t statics valuation v Ht. cbn in Ht. injection Ht as <-.
  exact (alias_satisfied statics valuation v k s).
Qed.

Theorem model_this_tagged_immediate
    : Contract.law_this_tagged_immediate model_functions model_meaning.
Proof.
  intros i t statics valuation v Ht. cbn in Ht. injection Ht as <-.
  exact (this_const_satisfied statics valuation v (Tagged_immediate i)).
Qed.

(* A type with no name fits every environment. *)
Lemma unknown_type_fits (te : Typing_env.t) (k : flambda_kind) :
  type_fits te (unknown k).
Proof.
  apply closed_type_fits.
  - apply unknown_well_formed.
  - destruct k as [ | [] | | ]; reflexivity.
  - destruct k as [ | [] | | ]; reflexivity.
  - exact (proj1 equation_names_none k).
Qed.

Lemma bottom_type_fits (te : Typing_env.t) (k : flambda_kind) :
  type_fits te (bottom k).
Proof.
  apply closed_type_fits.
  - apply bottom_well_formed.
  - destruct k as [ | [] | | ]; reflexivity.
  - destruct k as [ | [] | | ]; reflexivity.
  - exact (proj1 (proj2 equation_names_none) k).
Qed.

Lemma kind_type_for_const (c : const) :
  kind (type_for_const c) = kind_of_const c.
Proof. destruct c; try reflexivity. apply kind_unknown. Qed.

Theorem model_creators_usable
    : Contract.law_creators_usable model_functions model_meaning.
Proof.
  intros te statics valuation Hfits.
  split; [ | split; [ | split ] ].
  - intros k t Ht. cbn in Ht. injection Ht as <-.
    split; [ apply unknown_type_fits | exact I ].
  - intros k t Ht. cbn in Ht. injection Ht as <-.
    split; [ apply bottom_type_fits | exact I ].
  - intros i t Ht. cbn in Ht. injection Ht as <-.
    split; [ | exact I ].
    apply (type_fits_alias te (kind_of_const (Tagged_immediate i))
             (Const (Tagged_immediate i))); reflexivity.
  - intros k s t Ht Hkind. cbn in Ht. injection Ht as <-.
    split; [ | exact I ].
    apply type_fits_alias.
    + destruct s as [x | sym | c]; cbn in Hkind.
      * exact (proj1 Hkind).
      * exact (proj1 Hkind).
      * reflexivity.
    + destruct s as [x | sym | c]; cbn in Hkind.
      * exact (proj2 Hkind).
      * exact (proj2 Hkind).
      * cbn. rewrite kind_type_for_const. exact Hkind.
Qed.

Theorem model_kind : Contract.law_kind model_functions model_meaning.
Proof.
  intros t k statics valuation v Hk Hv. cbn in Hk. injection Hk as <-.
  exact (type_satisfied_kind statics valuation v t Hv).
Qed.

Theorem model_kind_determined
    : Contract.law_kind_determined model_functions.
Proof.
  intros t k k' Hk Hk'. cbn in Hk, Hk'. congruence.
Qed.

Theorem model_creators_kind : Contract.law_creators_kind model_functions.
Proof.
  intros k k' t Hk. cbn in Hk. injection Hk as <-. repeat split.
  - intros Ht. cbn in Ht. injection Ht as <-. apply kind_unknown.
  - intros Ht. cbn in Ht. injection Ht as <-. apply kind_bottom.
  - intros s Ht. cbn in Ht. injection Ht as <-. apply kind_alias_type_of.
Qed.

Theorem model_mem : Contract.law_mem model_functions model_meaning.
Proof.
  intros te n b Hb. cbn in Hb. injection Hb as <-. cbn. tauto.
Qed.

Theorem model_find : Contract.law_find model_functions model_meaning.
Proof.
  intros te n k t statics valuation v (Hadmits & _) Hfind.
  split; [ | exact I ].
  intros Hvalue.
  exact (find_satisfied_strictly statics valuation te n k t v Hadmits Hfind
           Hvalue).
Qed.

Theorem model_find_fits
    : Contract.law_find_fits model_functions model_meaning.
Proof.
  intros te n k t Hfits Hfind. exact (find_type_fits te n k t Hfits Hfind).
Qed.

(* The witness does not use the premise of the resolver. *)
Theorem model_find_kind
    : Contract.law_find_kind model_functions model_meaning.
Proof.
  intros _ te n k t Hfind. split.
  - cbn. f_equal. exact (find_kind te n k t Hfind).
  - destruct n as [x | sym]; cbn; exists t; exact Hfind.
Qed.

(* The model's look-up compares the kind for every name, so the law of
   a stored variable is the law of every name. *)
Theorem model_find_kind_stored
    : Contract.law_find_kind_stored model_functions model_meaning.
Proof.
  intros te x k t _ Hfind.
  exact (model_find_kind I te (Name_var x) k t Hfind).
Qed.

(* The model's environment holds no resolver: every environment is
   quiet. So the witness is no evidence for the laws of the resolver
   of an environment. *)
Definition model_resolver_meaning
    : Contract.resolver_meaning model_functions :=
  Contract.Build_resolver_meaning model_functions (fun _ => True).

Theorem model_quiet_slice
    : Contract.quiet_slice model_functions model_meaning
        model_resolver_meaning.
Proof.
  constructor.
  - intros _ te _. exact I.
  - intros te te' _ _ _. exact I.
  - intros te te' _ _. exact I.
  - intros te te' _ _. exact I.
  - intros te te' ages _ _. exact I.
  - intros te n k t _ Hfind. exact (model_find_kind I te n k t Hfind).
Qed.

Theorem model_type_simple_in_term
    : Contract.law_type_simple_in_term model_functions model_meaning.
Proof.
  intros te s canonical t statics valuation (Hadmits & _) Hterm.
  cbn in Hterm.
  destruct (Typing_env.type_simple_in_term_exn te (Some Name_mode.normal) s)
    as [ [r | ] | ] eqn:Hcall; try discriminate Hterm.
  injection Hterm as ->.
  exact (type_simple_in_term_satisfied (fun _ => False) statics valuation te
           (Some Name_mode.normal) s canonical t Hadmits Hcall).
Qed.

Theorem model_prove_equals_tagged_immediates
    : Contract.law_prove_equals_tagged_immediates model_functions
        model_meaning.
Proof.
  intros te t x statics valuation v Hfits (Htype_fits & _) (Hadmits & _)
    Hv Hprover.
  cbn in Hprover.
  destruct (Provers.prove_equals_tagged_immediates te t) as [r | ] eqn:Hcall;
    [ | discriminate Hprover ].
  destruct r as [a | ]; cbn in Hprover; [ | discriminate Hprover ].
  injection Hprover as <-.
  destruct Hfits as (_ & Hwf & _). destruct Htype_fits as (Htwf & _).
  exact (prove_equals_tagged_immediates_sound statics valuation te t a v
           Hadmits (conj Hwf Htwf) Hv Hcall).
Qed.

Theorem model_meet_equals_tagged_immediates
    : Contract.law_meet_equals_tagged_immediates model_functions
        model_meaning.
Proof.
  intros te t statics valuation v Hfits (Htype_fits & _) (Hadmits & _) Hv
    Hdomain.
  destruct Hfits as (_ & Hwf & _). destruct Htype_fits as (Htwf & _).
  pose proof (meet_equals_tagged_immediates_sound statics valuation te t v
                Hadmits (conj Hwf Htwf) Hv Hdomain) as Hsound.
  split.
  - intros x Hprover. cbn in Hprover.
    destruct (Provers.meet_equals_tagged_immediates te t) as [r | ];
      [ | discriminate Hprover ].
    destruct r as [a | | ]; cbn in Hprover; try discriminate Hprover.
    injection Hprover as <-. exact Hsound.
  - intros Hprover. cbn in Hprover.
    destruct (Provers.meet_equals_tagged_immediates te t) as [r | ];
      [ | discriminate Hprover ].
    destruct r as [a | | ]; cbn in Hprover; try discriminate Hprover.
    exact Hsound.
Qed.

(* ======================================================================== *)
(* The other creators, the arity, a symbol and the width                    *)
(* ======================================================================== *)

Theorem model_these_tagged_immediates
    : Contract.law_these_tagged_immediates model_functions model_meaning.
Proof.
  intros imms t statics valuation v Ht. cbn in Ht. injection Ht as <-.
  exact (these_tagged_immediates_satisfied statics valuation v imms).
Qed.

Theorem model_any_tagged_immediate
    : Contract.law_any_tagged_immediate model_functions model_meaning.
Proof.
  intros t statics valuation v Ht. cbn in Ht. injection Ht as <-.
  exact (any_tagged_immediate_satisfied statics valuation v).
Qed.

Theorem model_these_naked_immediates
    : Contract.law_these_naked_immediates model_functions model_meaning.
Proof.
  intros imms t statics valuation v Ht. cbn in Ht. injection Ht as <-.
  exact (these_naked_immediates_satisfied statics valuation v imms).
Qed.

(* The model's type holds every value of the kind, so the premise on
   what the binder states is not used. *)
Theorem model_unknown_with_subkind
    : Contract.law_unknown_with_subkind model_functions model_meaning.
Proof.
  intros k ps t statics valuation v Ht Hkind _. cbn in Ht.
  injection Ht as <-.
  exact (proj2 (unknown_with_subkind_satisfied statics valuation v k) Hkind).
Qed.

Lemma unknown_with_subkind_fits (te : Typing_env.t) (k : flambda_kind) :
  type_fits te (unknown_with_subkind k).
Proof.
  destruct k as [ | n | | ]; try apply unknown_type_fits.
  apply closed_type_fits; reflexivity.
Qed.

Lemma any_tagged_immediate_fits (te : Typing_env.t) :
  type_fits te any_tagged_immediate.
Proof.
  apply closed_type_fits;
    [ apply any_tagged_immediate_well_formed | reflexivity .. ].
Qed.

Lemma these_naked_immediates_fits (te : Typing_env.t) (imms : list Z) :
  type_fits te (these_naked_immediates imms).
Proof.
  destruct imms as [ | i [ | j imms ] ].
  - apply bottom_type_fits.
  - apply (type_fits_alias te (kind_of_const (Naked_immediate i))
             (Const (Naked_immediate i))); reflexivity.
  - apply closed_type_fits;
      [ apply (these_naked_immediates_well_formed (i :: j :: imms))
      | reflexivity .. ].
Qed.

Lemma these_tagged_immediates_fits (te : Typing_env.t) (imms : list Z) :
  type_fits te (these_tagged_immediates imms).
Proof.
  destruct imms as [ | i [ | j imms ] ].
  - apply bottom_type_fits.
  - apply (type_fits_alias te (kind_of_const (Tagged_immediate i))
             (Const (Tagged_immediate i))); reflexivity.
  - apply closed_type_fits;
      [ apply (these_tagged_immediates_well_formed (i :: j :: imms))
      | reflexivity .. ].
Qed.

Theorem model_more_creators_usable
    : Contract.law_more_creators_usable model_functions model_meaning.
Proof.
  intros te statics valuation Hfits.
  split; [ | split; [ | split ] ].
  - intros k ps t Ht. cbn in Ht. injection Ht as <-.
    split; [ apply unknown_with_subkind_fits | exact I ].
  - intros t Ht. cbn in Ht. injection Ht as <-.
    split; [ apply any_tagged_immediate_fits | exact I ].
  - intros imms t Ht. cbn in Ht. injection Ht as <-.
    split; [ apply these_tagged_immediates_fits | exact I ].
  - intros imms t Ht. cbn in Ht. injection Ht as <-.
    split; [ apply these_naked_immediates_fits | exact I ].
Qed.

Lemma kind_unknown_with_subkind (k : flambda_kind) :
  kind (unknown_with_subkind k) = k.
Proof. destruct k as [ | n | | ]; try reflexivity; apply kind_unknown. Qed.

Lemma kind_these_tagged_immediates (imms : list Z) :
  kind (these_tagged_immediates imms) = Value.
Proof. destruct imms as [ | i [ | j imms ] ]; reflexivity. Qed.

Lemma kind_these_naked_immediates (imms : list Z) :
  kind (these_naked_immediates imms) = Naked_number Kind_naked_immediate.
Proof. destruct imms as [ | i [ | j imms ] ]; reflexivity. Qed.

Theorem model_more_creators_kind
    : Contract.law_more_creators_kind model_functions.
Proof.
  intros k' t Hk. cbn in Hk. injection Hk as <-.
  split; [ | split; [ | split; [ | split ] ] ].
  - intros w k ps Ht. cbn in Ht. injection Ht as <-.
    apply kind_unknown_with_subkind.
  - intros i Ht. cbn in Ht. injection Ht as <-. reflexivity.
  - intros Ht. cbn in Ht. injection Ht as <-. reflexivity.
  - intros imms Ht. cbn in Ht. injection Ht as <-.
    apply kind_these_tagged_immediates.
  - intros imms Ht. cbn in Ht. injection Ht as <-.
    apply kind_these_naked_immediates.
Qed.

Theorem model_arity_of_list : Contract.law_arity_of_list model_functions.
Proof.
  intros ts a Ha. cbn in Ha. injection Ha as <-.
  exists (map kind ts). split; [ | reflexivity ].
  induction ts as [ | t ts IH ]; constructor; [ reflexivity | exact IH ].
Qed.

(* A symbol that has a type has one of the kind [Value]
   ([symbols_of_kind_value], in the invariant), so the symbol defined is
   of that kind whether the environment had it or not. *)
Theorem model_add_symbol_definition
    : Contract.law_add_symbol_definition model_functions model_meaning.
Proof.
  intros te te' sym Hfits Hadd. cbn in Hadd. injection Hadd as <-.
  destruct (add_symbol_definition_kept te sym Hfits)
    as (Hfits' & _ & Hkinds & Hnames).
  assert (Hmem :
    Typing_env.mem None (Typing_env.add_symbol_definition te sym)
      (Name_symbol sym)
    = true).
  { cbn. rewrite Pos.eqb_refl. reflexivity. }
  split; [ exact Hfits' | ].
  split; [ exact Hmem | ].
  split.
  { apply (proj2 (simple_of_kind_name
                    (Typing_env.add_symbol_definition te sym)
                    (Name_symbol sym) Value)).
    destruct (Keyed.lookup name_eqb (Name_symbol sym)
                (Typing_env.names_to_types
                   (Typing_env.add_symbol_definition te sym)))
      as [ [ty binding_time_and_mode] | ] eqn:Hlookup.
    - left. exists ty, binding_time_and_mode. split; [ reflexivity | ].
      destruct Hfits' as (_ & _ & (_ & _ & Hsymbols) & _).
      exact (Hsymbols sym ty binding_time_and_mode Hlookup).
    - right. split; [ reflexivity | ].
      split; [ exact Hmem | reflexivity ]. }
  split; [ exact Hnames | ].
  split; [ intros n k Hk; exact (Hkinds (simple_of_name n) k Hk) | ].
  intros statics valuation (Hadmits & Hvalid). split; [ | exact Hvalid ].
  exact (proj2 (add_symbol_definition_satisfied (fun _ => False) statics
                  valuation te sym) Hadmits).
Qed.

Theorem model_machine_width
    : Contract.law_machine_width model_functions model_meaning.
Proof.
  intros te w _ Hw. cbn in Hw. injection Hw as <-. reflexivity.
Qed.

(* ======================================================================== *)
(* The variables that may occur in terms                                    *)
(* ======================================================================== *)

Theorem model_in_terms_known
    : Contract.law_in_terms_known model_functions model_meaning.
Proof.
  intros te x Hx.
  change (Typing_env.mem None te (Name_var x) = true).
  destruct (Typing_env.mem None te (Name_var x)) eqn:Hknown;
    [ reflexivity | ].
  change (in_scope_in_terms te x) in Hx. unfold in_scope_in_terms in Hx.
  rewrite (FlambdaMeetScopesProofs.unknown_not_in_terms te x Hknown) in Hx.
  discriminate Hx.
Qed.

(* The model's environment stores the variables that it knows. *)
Theorem model_in_terms_stored
    : Contract.law_in_terms_stored model_functions model_meaning.
Proof.
  intros te x Hx. exact (model_in_terms_known te x Hx).
Qed.

Theorem model_create_in_terms
    : Contract.law_create_in_terms model_functions model_meaning.
Proof.
  intros te x Hte Hx. cbn in Hte. injection Hte as <-. cbn in Hx.
  discriminate Hx.
Qed.

Theorem model_add_variable_in_terms
    : Contract.law_add_variable_in_terms model_functions model_meaning.
Proof.
  intros te te' x y k Hfits Hadd. cbn in Hadd. injection Hadd as <-.
  destruct (add_variable_definition_in_scope te x k y (proj1 (proj1 Hfits)))
    as [Hto Hfrom].
  split.
  - intros Hy.
    destruct (Hto Hy) as [-> | [_ Hy']];
      [ left; reflexivity | right; exact Hy' ].
  - intros [-> | Hy]; [ exact (Hfrom (or_introl eq_refl)) | ].
    destruct (Pos.eq_dec y x) as [-> | Hne];
      [ exact (Hfrom (or_introl eq_refl))
      | exact (Hfrom (or_intror (conj Hne Hy))) ].
Qed.

Theorem model_add_symbol_definition_in_terms
    : Contract.law_add_symbol_definition_in_terms model_functions
        model_meaning.
Proof.
  intros te te' sym x Hadd. cbn in Hadd. injection Hadd as <-.
  split; intros Hx; exact Hx.
Qed.

(* The canonical element answered at the normal name mode, if it is a
   variable, is a variable in scope at that mode: the simple asked
   about, whose name mode in scope the lookup has found to be normal, or
   another ([canonical_at_mode_name_mode], FlambdaEnvAliasesSpec.v). *)
Theorem model_type_simple_in_term_in_terms
    : Contract.law_type_simple_in_term_in_terms model_functions
        model_meaning.
Proof.
  intros te s t y Hterm. cbn in Hterm.
  destruct (Typing_env.type_simple_in_term_exn te (Some Name_mode.normal) s)
    as [ [r | ] | ] eqn:Hcall; try discriminate Hterm.
  injection Hterm as ->.
  revert Hcall. unfold Typing_env.type_simple_in_term_exn.
  destruct (match s with
            | Const const =>
              Some (type_for_const const, Binding_time.With_name_mode.consts)
            | Var x =>
              Typing_env.find_with_binding_time_and_mode te (Name_var x) None
            | Symbol sym =>
              Typing_env.find_with_binding_time_and_mode te (Name_symbol sym)
                None
            end) as [[ty' binding_time_and_mode] | ] eqn:Hfound;
    [ | discriminate ].
  destruct (Aliases.get_canonical_element_exn _ _ _ _ _ _ _) as [alias | ]
    eqn:Halias; [ | discriminate ].
  intros [= _ ->].
  pose proof Halias as Hnormal.
  apply get_canonical_element_exn_normal in Hnormal.
  destruct Hnormal as [-> | [data [binding_time_and_mode' [Hlookup Hmode]]]].
  - unfold Typing_env.find_with_binding_time_and_mode in Hfound.
    destruct (Typing_env.find_with_binding_time_and_mode' te (Name_var y)
                None) as [[ty0 found] | ] eqn:Hfound';
      [ | discriminate Hfound ].
    cbn in Hfound. injection Hfound as _ <-.
    assert (Hlookup :
      exists ty1 : flambda_type,
        Keyed.lookup name_eqb (Name_var y) (Typing_env.names_to_types te)
        = Some (ty1, found)).
    { revert Hfound'. unfold Typing_env.find_with_binding_time_and_mode'.
      destruct (Keyed.lookup name_eqb (Name_var y)
                  (Typing_env.names_to_types te)) as [[ty1 found1] | ];
        [ | discriminate ].
      destruct (Typing_env.check_optional_kind_matches ty1 None);
        [ | discriminate ].
      destruct (Typing_env.is_bottom te); intros [= _ <-]; exists ty1;
        reflexivity. }
    destruct Hlookup as [ty1 Hlookup].
    assert (Hmode :
      name_mode_at_least
        (Binding_time.With_name_mode.scoped_name_mode found
           (Typing_env.min_binding_time te))
        Name_mode.Normal).
    { apply canonical_at_mode_name_mode in Halias.
      destruct Halias as [[_ Hleast] | Hleast]; [ exact Hleast | ].
      unfold Aliases.compute_name_mode, Aliases.binding_time_and_name_mode
        in Hleast.
      rewrite Hlookup in Hleast. exact Hleast. }
    apply in_scope_in_terms_lookup. exists ty1, found.
    split; [ exact Hlookup | ].
    destruct Hmode as [c [Hcompare Hc]].
    destruct (Binding_time.With_name_mode.scoped_name_mode found
                (Typing_env.min_binding_time te));
      [ reflexivity | | ]; simpl in Hcompare; injection Hcompare as <-; lia.
  - apply in_scope_in_terms_lookup. exists data, binding_time_and_mode'.
    split; assumption.
Qed.

Theorem model_add_variable
    : Contract.law_add_variable model_functions model_meaning.
Proof.
  intros te te' x k statics valuation v Hfits Hfresh Hadd.
  cbn in Hadd. injection Hadd as <-.
  assert (Hmem : Typing_env.mem None te (Name_var x) = false).
  { destruct (Typing_env.mem None te (Name_var x)) eqn:Hknown;
      [ exfalso; exact (Hfresh Hknown) | reflexivity ]. }
  destruct (add_variable_definition_kept te x k Name_mode.normal Hfits Hmem)
    as (Hfits' & _ & Hkinds & Hnames).
  assert (Hkind :
    simple_of_kind
      (Typing_env.add_variable_definition te x k Name_mode.normal) (Var x) k).
  { exact (proj2 (add_variable_definition_simple_of_kind te x k
                    Name_mode.normal (Var x) k)
             (or_introl (conj eq_refl eq_refl))). }
  split; [ exact Hfits' | ].
  split; [ exact (simple_of_kind_mem _ (Name_var x) k (proj1 Hfits') Hkind) | ].
  split; [ exact Hkind | ].
  split; [ exact Hnames | ].
  split; [ intros n k' Hk'; exact (Hkinds (simple_of_name n) k' Hk') | ].
  intros (Hadmits & Hvalid) Hvalue. split; [ | exact Hvalid ].
  apply (add_variable_definition_satisfied_bind (fun _ => False) statics
           valuation te x k Name_mode.normal v Hadmits).
  - exact (well_formed_not_mentioned te x (proj1 (proj1 Hfits)) Hmem).
  - exact Hvalue.
Qed.

(* ======================================================================== *)
(* The laws under the three contracts of the meet of expanded types         *)
(* ======================================================================== *)

Hypothesis meet_keeps :
  meet_expanded_head_keeps (Meet.meet_expanded_head join choices fuel).
Hypothesis meet_sound_ :
  meet_expanded_head_sound (Meet.meet_expanded_head join choices fuel).
Hypothesis meet_steady_ :
  MeetSteadyInterface1.meet_steady
    (Meet.meet_expanded_head join choices fuel).

(* A call that is steady from an environment that has the invariant
   brings no variable in. *)
Lemma steady_no_new_variable (te te' : Typing_env.t) :
  typing_env_fits te ->
  MeetSteadyInterface1.steady te te' ->
  no_new_variable_b te te' = true.
Proof.
  intros Hfits Hsteady. apply no_new_variable_b_holds.
  exact (proj2 (Hsteady (MeetEnvSteady.invariant_defined_known te
                           (proj1 Hfits)))).
Qed.

(* A step of the meet's environment that keeps it leaves the variables
   that may occur in terms as they were: a variable that it knew keeps
   its name mode, and a variable that the step defines may not occur in
   terms ([new_names_avoided], FlambdaMeetSpec.v). *)
Lemma kept_by_meet_in_terms (menv menv' : Meet_env.t) (x : variable) :
  meet_env_kept_by_meet menv menv' ->
  (in_scope_in_terms (Meet_env.typing_env menv') x
   <-> in_scope_in_terms (Meet_env.typing_env menv) x).
Proof.
  intros [[Hextends _] Hnames]. unfold in_scope_in_terms.
  destruct (Typing_env.mem None (Meet_env.typing_env menv) (Name_var x))
    eqn:Hknown.
  - rewrite (meet_env_extends_mode menv menv' (Some Name_mode.normal) x
               Hextends Hknown).
    split; intros Hx; exact Hx.
  - rewrite (FlambdaMeetScopesProofs.unknown_not_in_terms _ x Hknown).
    split; [ | discriminate ].
    intros Hx. exfalso.
    destruct (Typing_env.mem None (Meet_env.typing_env menv') (Name_var x))
      eqn:Hmem.
    + destruct (Hnames x Hmem Hknown) as (_ & _ & Hterms).
      rewrite Hterms in Hx. discriminate Hx.
    + rewrite (FlambdaMeetScopesProofs.unknown_not_in_terms _ x Hmem) in Hx.
      discriminate Hx.
Qed.

(* A step of the meet's environment that keeps it brings in no
   symbol. *)
Lemma kept_by_meet_symbols (menv menv' : Meet_env.t) (sym : symbol) :
  meet_env_kept_by_meet menv menv' ->
  Typing_env.mem None (Meet_env.typing_env menv') (Name_symbol sym) = true ->
  Typing_env.mem None (Meet_env.typing_env menv) (Name_symbol sym) = true.
Proof.
  intros [[(_ & _ & _ & Hsymbols & _) _] _]. cbn. rewrite Hsymbols.
  intros Hsym. exact Hsym.
Qed.

Theorem model_add_equation_unrestricted
    : Contract.law_add_equation_unrestricted model_functions model_meaning.
Proof.
  intros te te' n t statics valuation v Hfits (Htype_fits & _) Hvalid
    (Hadmits & _) Hvalue Hv Hadd.
  pose proof (steady_no_new_variable te te' Hfits
                (MeetEnvSteady.add_equation_steady join choices fuel
                   meet_steady_ te te' n t Hadd)) as Hnew.
  destruct (typing_env_functions_sound join choices fuel meet_keeps
              meet_sound_) as (Hsound & _).
  destruct (Hsound statics valuation te te' n t v Hfits Htype_fits Hvalid
              Hadmits Hvalue Hv Hadd)
    as (valuation' & Hextended & Hsatisfied & _).
  exists valuation'.
  split; [ exact Hextended | ]. split; [ exact (conj Hsatisfied Hvalid) | ].
  exact (valued_kept te te' statics valuation valuation' Hnew Hextended).
Qed.

Theorem model_add_equation_keeps
    : Contract.law_add_equation_keeps model_functions model_meaning.
Proof.
  intros te te' n t k Hfits Htype_fits Hkind Hkind_in Hadd.
  cbn in Hkind. injection Hkind as Hkind. subst k.
  destruct (typing_env_functions_keep join choices fuel meet_keeps)
    as (Hkeep & _).
  destruct (Hkeep te te' n t Hfits Htype_fits Hkind_in Hadd)
    as (Hfits' & _ & Hkinds & Hnames).
  split; [ exact Hfits' | ]. split; [ exact Hnames | ].
  intros n' k' Hk'. exact (Hkinds (simple_of_name n') k' Hk').
Qed.

Theorem model_meet_unrestricted
    : Contract.law_meet_unrestricted model_functions model_meaning.
Proof.
  intros te t1 t2 answer statics valuation v Hfits (Hfits1 & _) (Hfits2 & _)
    Hvalid (Hadmits & _) Hv1 Hv2 Hanswer.
  destruct (meet_call te t1 t2 answer Hanswer) as (r & Hmeet & <-).
  destruct (meet_of_fuel_contract join choices fuel meet_keeps meet_sound_)
    as (Hsound & _).
  assert (Hkinds : kind t1 = kind t2).
  { rewrite <- (type_satisfied_kind statics valuation v t1 Hv1).
    exact (type_satisfied_kind statics valuation v t2 Hv2). }
  destruct (Hsound statics valuation te t1 t2 v r
              (conj Hfits (conj Hfits1 (conj Hfits2 Hkinds))) Hvalid Hadmits
              Hv1 Hv2 Hmeet)
    as (t & te' & valuation' & Hr & Hextended & Hsatisfied & Hv & _).
  subst r.
  pose proof (steady_no_new_variable te te' Hfits
                (MeetEnvSteady.meet_steady_of_types join choices fuel
                   meet_steady_ te te' t1 t2 t Hmeet)) as Hnew.
  exists t, te', valuation'.
  split; [ reflexivity | ].
  split; [ exact Hextended | ]. split; [ exact (conj Hsatisfied Hvalid) | ].
  split; [ exact Hv | ]. split; [ exact I | ].
  exact (valued_kept te te' statics valuation valuation' Hnew Hextended).
Qed.

Theorem model_meet_keeps
    : Contract.law_meet_keeps model_functions model_meaning.
Proof.
  intros te te' t1 t2 t k Hfits Hfits1 Hfits2 Hk1 Hk2 Hanswer.
  cbn in Hk1, Hk2. injection Hk1 as Hk1. injection Hk2 as Hk2.
  destruct (meet_call te t1 t2 _ Hanswer) as (r & Hmeet & Hr).
  destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
  injection Hr as <- <-.
  destruct (meet_of_fuel_contract join choices fuel meet_keeps meet_sound_)
    as (_ & Hkeeps & _).
  destruct (Hkeeps te te'' t1 t2 t'
              (conj Hfits
                 (conj Hfits1 (conj Hfits2 (eq_trans Hk1 (eq_sym Hk2)))))
              Hmeet)
    as (Hfits' & Htype_fits' & Hkind & Hnames).
  split; [ exact Hfits' | ]. split; [ exact Htype_fits' | ].
  split; [ cbn; f_equal; rewrite Hkind; exact Hk1 | exact Hnames ].
Qed.

Theorem model_add_equation_in_terms
    : Contract.law_add_equation_in_terms model_functions model_meaning.
Proof.
  intros te te' n t k x Hfits Htype_fits Hkind Hkind_in Hadd.
  cbn in Hkind. injection Hkind as Hkind. subst k.
  cbn in Hadd.
  unfold Flambda2_types.add_equation, Meet_env.use_meet_env in Hadd.
  set (mh := Meet.meet_expanded_head join choices fuel) in *.
  destruct (Meet_env.add_equation (Meet_env.create te) n t mh)
    as [menv' | ] eqn:Hadd1; [ | discriminate Hadd ].
  cbn in Hadd. injection Hadd as <-.
  exact (kept_by_meet_in_terms (Meet_env.create te) menv' x
           (FlambdaMeetEnvProofs.add_equation_keeps mh (Meet_env.create te)
              menv' n t meet_keeps Hfits Htype_fits Hkind_in Hadd1)).
Qed.

Theorem model_meet_in_terms
    : Contract.law_meet_in_terms model_functions model_meaning.
Proof.
  intros te te' t1 t2 t x Hfits Hfits1 Hfits2 Hanswer.
  destruct (meet_call te t1 t2 _ Hanswer) as (r & Hmeet & Hr).
  destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
  injection Hr as <- <-.
  set (mh := Meet.meet_expanded_head join choices fuel) in *.
  unfold Meet.meet in Hmeet. fold mh in Hmeet.
  destruct (Typing_env.is_bottom te); [ discriminate Hmeet | ].
  destruct (Meet_env.meet_type (Meet_env.create te) t1 t2 mh)
    as [ [ r0 | r menv' ] | ] eqn:Htype; try discriminate Hmeet.
  cbv beta iota zeta in Hmeet.
  destruct (is_obviously_bottom (extract_value r t1 t2));
    [ discriminate Hmeet | ].
  cbn in Hmeet. injection Hmeet as <- <-.
  destruct (meet_type_keeps mh (Meet_env.create te) menv' t1 t2 r meet_keeps
              Hfits Hfits1 Hfits2 Htype)
    as (Hkept & _ & _).
  exact (kept_by_meet_in_terms (Meet_env.create te) menv' x Hkept).
Qed.

(* ======================================================================== *)
(* The relations                                                            *)
(* ======================================================================== *)

(* The types that [Flambda2_types.add_get_tag_relation] and
   [add_is_int_relation] give to a scrutinee: a variant with the variable
   for the result of the relation. *)
Definition get_tag_scrutinee_head (x : variable) : head_of_kind_value :=
  Head_of_kind_value
    (Ok
       (Variant None Or_unknown.Unknown (Some x) Or_unknown.Unknown
          No_extensions false))
    Not_null.

Definition get_tag_scrutinee_type (x : variable) : flambda_type :=
  Type_value (Ok (No_alias (get_tag_scrutinee_head x))).

Definition is_int_scrutinee_head (x : variable) : head_of_kind_value :=
  Head_of_kind_value
    (Ok
       (Variant (Some x) Or_unknown.Unknown None Or_unknown.Unknown
          No_extensions false))
    Not_null.

Definition is_int_scrutinee_type (x : variable) : flambda_type :=
  Type_value (Ok (No_alias (is_int_scrutinee_head x))).

(* These types, and the types of the results, fit an environment that
   knows their variables, the variable of a result as a naked
   immediate. *)
Lemma get_tag_for_block_fits (te : Typing_env.t) (m : name) :
  Typing_env.mem None te m = true -> type_fits te (get_tag_for_block m).
Proof.
  intros Hm. split; [ reflexivity | ]. split; [ | split ].
  - intros x Hx. destruct m as [y | sym]; cbn in Hx; [ | destruct Hx ].
    destruct Hx as [<- | []]. exact Hm.
  - intros s k Hin. cbn in Hin. destruct Hin.
  - intros n k Hin. cbn in Hin. destruct Hin.
Qed.

Lemma is_int_for_scrutinee_fits (te : Typing_env.t) (m : name) :
  Typing_env.mem None te m = true -> type_fits te (is_int_for_scrutinee m).
Proof.
  intros Hm. split; [ reflexivity | ]. split; [ | split ].
  - intros x Hx. destruct m as [y | sym]; cbn in Hx; [ | destruct Hx ].
    destruct Hx as [<- | []]. exact Hm.
  - intros s k Hin. cbn in Hin. destruct Hin.
  - intros n k Hin. cbn in Hin. destruct Hin.
Qed.

Lemma get_tag_scrutinee_type_fits (te : Typing_env.t) (x : variable) :
  Typing_env.mem None te (Name_var x) = true ->
  simple_of_kind te (Var x) (Naked_number Kind_naked_immediate) ->
  type_fits te (get_tag_scrutinee_type x).
Proof.
  intros Hx Hkind. split; [ reflexivity | ]. split; [ | split ].
  - intros y Hy. cbn in Hy. destruct Hy as [<- | []]. exact Hx.
  - intros s k Hin. cbn in Hin. destruct Hin as [Heq | []].
    injection Heq as <- <-. exact Hkind.
  - intros n k Hin. cbn in Hin. destruct Hin.
Qed.

Lemma is_int_scrutinee_type_fits (te : Typing_env.t) (x : variable) :
  Typing_env.mem None te (Name_var x) = true ->
  simple_of_kind te (Var x) (Naked_number Kind_naked_immediate) ->
  type_fits te (is_int_scrutinee_type x).
Proof.
  intros Hx Hkind. split; [ reflexivity | ]. split; [ | split ].
  - intros y Hy. cbn in Hy. destruct Hy as [<- | []]. exact Hx.
  - intros s k Hin. cbn in Hin. destruct Hin as [Heq | []].
    injection Heq as <- <-. exact Hkind.
  - intros n k Hin. cbn in Hin. destruct Hin.
Qed.

(* A block has the type of a scrutinee of [Get_tag] where the variable
   holds its tag. *)
Lemma get_tag_scrutinee_type_satisfied (statics : static_env)
    (valuation : env) (w : value) (x : variable) (tag : Z)
    (fields : list value) :
  block_of statics w = Some (tag, fields) ->
  lookup x valuation = Some (Value_const (Naked_immediate tag)) ->
  type_satisfied statics valuation w (get_tag_scrutinee_type x).
Proof.
  intros Hblock Hx.
  cbv [get_tag_scrutinee_type get_tag_scrutinee_head type_satisfied
       descr_satisfied].
  right. split; [ intros ->; cbn in Hblock; discriminate Hblock | ].
  split; [ | exact I ].
  right. exists tag, fields. split; [ exact Hblock | ].
  split; [ exact I | ]. split; [ exact Hx | ]. split; exact I.
Qed.

(* A tagged immediate, where the variable holds 1, and a block, where it
   holds 0, have the type of a scrutinee of [Is_int]. *)
Lemma is_int_scrutinee_type_satisfied (statics : static_env)
    (valuation : env) (w : value) (x : variable) (answer : Z) :
  ((exists i : Z, w = Value_const (Tagged_immediate i)) /\ answer = 1%Z)
  \/ ((exists (tag : Z) (fields : list value),
         block_of statics w = Some (tag, fields))
      /\ answer = 0%Z) ->
  lookup x valuation = Some (Value_const (Naked_immediate answer)) ->
  type_satisfied statics valuation w (is_int_scrutinee_type x).
Proof.
  intros Hcases Hx.
  cbv [is_int_scrutinee_type is_int_scrutinee_head type_satisfied
       descr_satisfied].
  right.
  destruct Hcases as [[[i ->] ->] | [(tag & fields & Hblock) ->]].
  - split; [ discriminate | ]. split; [ | exact I ].
    left. exists i. split; [ reflexivity | ]. split; [ exact Hx | ].
    split; exact I.
  - split; [ intros ->; cbn in Hblock; discriminate Hblock | ].
    split; [ | exact I ].
    right. exists tag, fields. split; [ exact Hblock | ].
    split; [ exact Hx | ]. split; [ exact I | ]. split; exact I.
Qed.

(* [Flambda2_types.add_relation] keeps the environment, where the type of
   the name fits and is of the kind of the name and, if the name is a
   variable, the type of the scrutinee fits and the scrutinee is a
   value. *)
Lemma add_relation_kept (te te' : Typing_env.t) (n : name)
    (scrutinee : simple) (name_ty : flambda_type)
    (scrutinee_head : variable -> head_of_kind_value) :
  typing_env_fits te ->
  type_fits te name_ty ->
  simple_of_kind te (simple_of_name n) (kind name_ty) ->
  (forall x : variable,
     n = Name_var x ->
     type_fits te (Type_value (Ok (No_alias (scrutinee_head x))))
     /\ simple_of_kind te scrutinee Value) ->
  Flambda2_types.add_relation join choices fuel te n scrutinee name_ty
    scrutinee_head
  = Some te' ->
  typing_env_kept te te'
  /\ (forall y : variable,
        in_scope_in_terms te' y <-> in_scope_in_terms te y)
  /\ forall sym : symbol,
       Typing_env.mem None te' (Name_symbol sym) = true ->
       Typing_env.mem None te (Name_symbol sym) = true.
Proof.
  intros Hfits Hname_ty Hkind Hscrutinee Hadd.
  unfold Flambda2_types.add_relation, Meet_env.use_meet_env in Hadd.
  set (mh := Meet.meet_expanded_head join choices fuel) in *.
  destruct (Meet_env.add_equation (Meet_env.create te) n name_ty mh)
    as [menv1 | ] eqn:Hadd1; [ | discriminate Hadd ].
  cbv beta iota in Hadd.
  pose proof (FlambdaMeetEnvProofs.add_equation_keeps mh
                (Meet_env.create te) menv1 n name_ty meet_keeps Hfits
                Hname_ty Hkind Hadd1) as Hkept1.
  destruct n as [x | sym].
  - destruct (Meet_env.add_equation_on_simple menv1 scrutinee
                (Type_value (Ok (No_alias (scrutinee_head x)))) mh)
      as [menv2 | ] eqn:Hadd2; [ | discriminate Hadd ].
    cbn in Hadd. injection Hadd as <-.
    pose proof Hkept1 as [[Hextends1 Hfits1] _].
    pose proof (meet_env_extends_tenv _ _ Hextends1) as Htenv1.
    change (Meet_env.typing_env (Meet_env.create te)) with te in Htenv1.
    destruct (Hscrutinee x eq_refl) as (Hty & Hvalue).
    pose proof (FlambdaMeetEnvProofs.add_equation_on_simple_keeps mh menv1
                  menv2 scrutinee
                  (Type_value (Ok (No_alias (scrutinee_head x)))) meet_keeps
                  Hfits1 (tenv_extends_type_fits _ _ _ Htenv1 Hty)
                  (proj1 (proj2 (proj2 (proj2 (proj2 Htenv1)))) scrutinee
                     Value Hvalue)
                  Hadd2) as Hkept2.
    pose proof Hkept2 as [[Hextends2 Hfits2] _].
    split;
      [ | split;
          [ intros y;
            exact (iff_trans (kept_by_meet_in_terms menv1 menv2 y Hkept2)
                     (kept_by_meet_in_terms (Meet_env.create te) menv1 y
                        Hkept1))
          | intros sym Hsym;
            exact (kept_by_meet_symbols (Meet_env.create te) menv1 sym
                     Hkept1
                     (kept_by_meet_symbols menv1 menv2 sym Hkept2 Hsym)) ] ].
    pose proof (meet_env_extends_tenv _ _
                  (meet_env_extends_trans _ _ _ Hextends1 Hextends2))
      as Htenv.
    change (Meet_env.typing_env (Meet_env.create te)) with te in Htenv.
    split; [ exact Hfits2 | ].
    split; [ intros ty Hty'; exact (tenv_extends_type_fits _ _ ty Htenv Hty')
           | ].
    split; [ exact (proj1 (proj2 (proj2 (proj2 (proj2 Htenv))))) | ].
    intros n Hn. exact (tenv_extends_mem _ _ n Htenv Hn).
  - cbn in Hadd. injection Hadd as <-.
    split; [ exact (typing_env_kept_of_meet_env te menv1 Hkept1) | ].
    split;
      [ intros y;
        exact (kept_by_meet_in_terms (Meet_env.create te) menv1 y Hkept1)
      | ].
    intros sym' Hsym.
    exact (kept_by_meet_symbols (Meet_env.create te) menv1 sym' Hkept1 Hsym).
Qed.

(* [Flambda2_types.add_relation] adds what is true: the model's
   statements of [Meet_env.add_equation] and of
   [Meet_env.add_equation_on_simple], put together. The name has a value
   of the type given for it. If the name is a variable, the type of the
   scrutinee fits, and the scrutinee has a value of it under every
   valuation that agrees with the first on what the environment knows. *)
Lemma add_relation_added (statics : static_env) (valuation : env)
    (te te' : Typing_env.t) (n : name) (scrutinee : simple)
    (name_ty : flambda_type)
    (scrutinee_head : variable -> head_of_kind_value) (v w : value) :
  typing_env_fits te ->
  statics_valid statics ->
  typing_env_satisfied_strictly statics valuation te ->
  Typing_env.mem None te n = true ->
  type_fits te name_ty ->
  value_of_name valuation n = Some v ->
  type_satisfied statics valuation v name_ty ->
  (forall x : variable,
     n = Name_var x ->
     type_fits te (Type_value (Ok (No_alias (scrutinee_head x))))
     /\ simple_of_kind te scrutinee Value
     /\ forall valuation1 : env,
          extended_from te valuation valuation1 ->
          eval_simple valuation1 scrutinee = Some w
          /\ type_satisfied statics valuation1 w
               (Type_value (Ok (No_alias (scrutinee_head x))))) ->
  Flambda2_types.add_relation join choices fuel te n scrutinee name_ty
    scrutinee_head
  = Some te' ->
  exists valuation' : env,
    extended_from te valuation valuation'
    /\ model_admits statics valuation' te'.
Proof.
  intros Hfits Hvalid Hsatisfied Hmem Hname_ty Hvalue Hv Hscrutinee Hadd.
  unfold Flambda2_types.add_relation, Meet_env.use_meet_env in Hadd.
  set (mh := Meet.meet_expanded_head join choices fuel) in *.
  destruct (Meet_env.add_equation (Meet_env.create te) n name_ty mh)
    as [menv1 | ] eqn:Hadd1; [ | discriminate Hadd ].
  cbv beta iota in Hadd.
  pose proof (known_name_of_kind statics valuation te n name_ty v Hsatisfied
                Hmem Hvalue Hv) as Hkind.
  destruct (meet_env_add_equation_sound mh statics valuation
              (Meet_env.create te) menv1 n name_ty v meet_keeps meet_sound_
              Hfits Hname_ty Hkind Hvalid Hsatisfied Hvalue Hv Hadd1)
    as (valuation1 & Hext1 & Hsat1 & _).
  change (Meet_env.typing_env (Meet_env.create te)) with te in Hext1.
  destruct n as [x | sym].
  - destruct (Meet_env.add_equation_on_simple menv1 scrutinee
                (Type_value (Ok (No_alias (scrutinee_head x)))) mh)
      as [menv2 | ] eqn:Hadd2; [ | discriminate Hadd ].
    cbn in Hadd. injection Hadd as <-.
    destruct (FlambdaMeetEnvProofs.add_equation_keeps mh
                (Meet_env.create te) menv1 (Name_var x) name_ty meet_keeps
                Hfits Hname_ty Hkind Hadd1)
      as [[Hextends1 Hfits1] _].
    pose proof (meet_env_extends_tenv _ _ Hextends1) as Htenv1.
    change (Meet_env.typing_env (Meet_env.create te)) with te in Htenv1.
    destruct (Hscrutinee x eq_refl) as (Hty & Hkind_scrutinee & Hvalues).
    destruct (Hvalues valuation1 Hext1) as (Heval & Hw).
    destruct (meet_env_add_equation_on_simple_sound mh statics valuation1
                menv1 menv2 scrutinee
                (Type_value (Ok (No_alias (scrutinee_head x)))) w meet_keeps
                meet_sound_ Hfits1
                (tenv_extends_type_fits _ _ _ Htenv1 Hty)
                (proj1 (proj2 (proj2 (proj2 (proj2 Htenv1)))) scrutinee
                   Value Hkind_scrutinee)
                Hvalid Hsat1 Heval Hw Hadd2)
      as (valuation2 & Hext2 & Hsat2 & _).
    exists valuation2. split; [ | exact (conj Hsat2 Hvalid) ].
    intros y Hy.
    rewrite (Hext2 y (tenv_extends_mem _ _ _ Htenv1 Hy)).
    exact (Hext1 y Hy).
  - cbn in Hadd. injection Hadd as <-.
    exists valuation1. split; [ exact Hext1 | exact (conj Hsat1 Hvalid) ].
Qed.

(* A scrutinee that the environment knows, and that holds a value under a
   valuation, holds it under every valuation that agrees with the first
   on what the environment knows. *)
Lemma scrutinee_value_kept (te : Typing_env.t) (valuation valuation1 : env)
    (m : name) (w : value) :
  Typing_env.mem None te m = true ->
  eval_simple valuation (simple_of_name m) = Some w ->
  extended_from te valuation valuation1 ->
  eval_simple valuation1 (simple_of_name m) = Some w.
Proof.
  intros Hm Heval Hext. destruct m as [y | sym]; [ | exact Heval ].
  cbn. cbn in Heval. rewrite (Hext y Hm). exact Heval.
Qed.

Theorem model_add_get_tag_relation
    : Contract.law_add_get_tag_relation model_functions model_meaning.
Proof.
  intros te te' n scrutinee statics valuation w tag fields Hfits Hn
    Hscrutinee Hvalid (Hadmits & _) Heval Hblock Htag Hvalue Hadd.
  pose proof (steady_no_new_variable te te' Hfits
                (MeetEnvSteady.add_get_tag_relation_steady join choices fuel
                   meet_steady_ te te' n scrutinee Hadd)) as Hnew.
  cut (exists valuation' : env,
         extended_from te valuation valuation'
         /\ model_admits statics valuation' te').
  { intros (valuation' & Hextended & Hadmits').
    exists valuation'. split; [ exact Hextended | ].
    split; [ exact Hadmits' | ].
    exact (valued_kept te te' statics valuation valuation' Hnew
             Hextended). }
  assert (Hname :
    exists m : name,
      scrutinee = simple_of_name m /\ Typing_env.mem None te m = true).
  { destruct scrutinee as [y | sym | c].
    - exists (Name_var y). split; [ reflexivity | exact Hscrutinee ].
    - exists (Name_symbol sym). split; [ reflexivity | exact Hscrutinee ].
    - cbn in Heval. injection Heval as <-. cbn in Hblock.
      discriminate Hblock. }
  destruct Hname as (m & -> & Hm).
  cbn in Hadd. unfold Flambda2_types.add_get_tag_relation in Hadd.
  assert (Hty :
    Flambda2_types.get_tag_of_simple (simple_of_name m)
    = get_tag_for_block m) by (destruct m; reflexivity).
  rewrite Hty in Hadd.
  assert (Hv :
    type_satisfied statics valuation (Value_const (Naked_immediate tag))
      (get_tag_for_block m)).
  { apply get_tag_for_block_satisfied. exists tag, w.
    split; [ reflexivity | ]. split; [ exact Heval | ].
    split; [ exists fields; exact Hblock | exact Htag ]. }
  apply (add_relation_added statics valuation te te' n (simple_of_name m)
           (get_tag_for_block m) get_tag_scrutinee_head
           (Value_const (Naked_immediate tag)) w Hfits Hvalid Hadmits Hn
           (get_tag_for_block_fits te m Hm) Hvalue Hv); [ | exact Hadd ].
  intros x ->.
  assert (Hw :
    forall valuation1 : env,
      extended_from te valuation valuation1 ->
      type_satisfied statics valuation1 w (get_tag_scrutinee_type x)).
  { intros valuation1 Hext.
    apply (get_tag_scrutinee_type_satisfied statics valuation1 w x tag
             fields Hblock).
    rewrite (Hext x Hn). exact Hvalue. }
  split.
  { apply get_tag_scrutinee_type_fits; [ exact Hn | ].
    exact (known_name_of_kind statics valuation te (Name_var x)
             (get_tag_for_block m) _ Hadmits Hn Hvalue Hv). }
  split.
  { exact (known_name_of_kind statics valuation te m
             (get_tag_scrutinee_type x) w Hadmits Hm Heval
             (Hw valuation (fun y _ => eq_refl))). }
  intros valuation1 Hext.
  split; [ exact (scrutinee_value_kept te valuation valuation1 m w Hm Heval
                    Hext)
         | exact (Hw valuation1 Hext) ].
Qed.

Theorem model_add_is_int_relation
    : Contract.law_add_is_int_relation model_functions model_meaning.
Proof.
  intros te te' n scrutinee statics valuation w answer Hfits Hn Hscrutinee
    Hvalid (Hadmits & _) Heval Hcases Hvalue Hadd.
  pose proof (steady_no_new_variable te te' Hfits
                (MeetEnvSteady.add_is_int_relation_steady join choices fuel
                   meet_steady_ te te' n scrutinee Hadd)) as Hnew.
  cut (exists valuation' : env,
         extended_from te valuation valuation'
         /\ model_admits statics valuation' te').
  { intros (valuation' & Hextended & Hadmits').
    exists valuation'. split; [ exact Hextended | ].
    split; [ exact Hadmits' | ].
    exact (valued_kept te te' statics valuation valuation' Hnew
             Hextended). }
  cbn in Hadd. unfold Flambda2_types.add_is_int_relation in Hadd.
  assert (Hw :
    forall (x : variable) (valuation1 : env),
      n = Name_var x ->
      extended_from te valuation valuation1 ->
      type_satisfied statics valuation1 w (is_int_scrutinee_type x)).
  { intros x valuation1 -> Hext.
    apply (is_int_scrutinee_type_satisfied statics valuation1 w x answer
             Hcases).
    rewrite (Hext x Hn). exact Hvalue. }
  destruct scrutinee as [y | sym | c].
  - (* The scrutinee is a variable. *)
    assert (Hv :
      type_satisfied statics valuation (Value_const (Naked_immediate answer))
        (is_int_for_scrutinee (Name_var y))).
    { apply is_int_for_scrutinee_satisfied. exists answer, w.
      split; [ reflexivity | ]. split; [ exact Heval | exact Hcases ]. }
    apply (add_relation_added statics valuation te te' n (Var y)
             (is_int_for_scrutinee (Name_var y)) is_int_scrutinee_head
             (Value_const (Naked_immediate answer)) w Hfits Hvalid Hadmits
             Hn (is_int_for_scrutinee_fits te (Name_var y) Hscrutinee)
             Hvalue Hv); [ | exact Hadd ].
    intros x Heq. split.
    { apply is_int_scrutinee_type_fits; [ rewrite <- Heq; exact Hn | ].
      rewrite Heq in Hvalue, Hn.
      exact (known_name_of_kind statics valuation te (Name_var x)
               (is_int_for_scrutinee (Name_var y)) _ Hadmits Hn Hvalue Hv). }
    split.
    { exact (known_name_of_kind statics valuation te (Name_var y)
               (is_int_scrutinee_type x) w Hadmits Hscrutinee Heval
               (Hw x valuation Heq (fun z _ => eq_refl))). }
    intros valuation1 Hext.
    split; [ exact (scrutinee_value_kept te valuation valuation1
                      (Name_var y) w Hscrutinee Heval Hext)
           | exact (Hw x valuation1 Heq Hext) ].
  - (* The scrutinee is a symbol. *)
    assert (Hv :
      type_satisfied statics valuation (Value_const (Naked_immediate answer))
        (is_int_for_scrutinee (Name_symbol sym))).
    { apply is_int_for_scrutinee_satisfied. exists answer, w.
      split; [ reflexivity | ]. split; [ exact Heval | exact Hcases ]. }
    apply (add_relation_added statics valuation te te' n (Symbol sym)
             (is_int_for_scrutinee (Name_symbol sym)) is_int_scrutinee_head
             (Value_const (Naked_immediate answer)) w Hfits Hvalid Hadmits
             Hn (is_int_for_scrutinee_fits te (Name_symbol sym) Hscrutinee)
             Hvalue Hv); [ | exact Hadd ].
    intros x Heq. split.
    { apply is_int_scrutinee_type_fits; [ rewrite <- Heq; exact Hn | ].
      rewrite Heq in Hvalue, Hn.
      exact (known_name_of_kind statics valuation te (Name_var x)
               (is_int_for_scrutinee (Name_symbol sym)) _ Hadmits Hn Hvalue
               Hv). }
    split.
    { exact (known_name_of_kind statics valuation te (Name_symbol sym)
               (is_int_scrutinee_type x) w Hadmits Hscrutinee Heval
               (Hw x valuation Heq (fun z _ => eq_refl))). }
    intros valuation1 Hext.
    split; [ exact Heval | exact (Hw x valuation1 Heq Hext) ].
  - (* The scrutinee is a constant: a tagged immediate, and the name
       holds 1. *)
    cbn in Heval. injection Heval as <-.
    destruct Hcases as [[[i Hc] ->] | [(tag & fields & Hblock) _]];
      [ | cbn in Hblock; discriminate Hblock ].
    injection Hc as ->.
    assert (Hv :
      type_satisfied statics valuation (Value_const (Naked_immediate 1))
        (this_naked_immediate 1)).
    { apply this_const_satisfied. reflexivity. }
    assert (Hone_fits : type_fits te (this_naked_immediate 1)).
    { apply (type_fits_alias te (kind_of_const (Naked_immediate 1))
               (Const (Naked_immediate 1))); reflexivity. }
    apply (add_relation_added statics valuation te te' n
             (Const (Tagged_immediate i)) (this_naked_immediate 1)
             is_int_scrutinee_head (Value_const (Naked_immediate 1))
             (Value_const (Tagged_immediate i)) Hfits Hvalid Hadmits Hn
             Hone_fits Hvalue Hv); [ | exact Hadd ].
    intros x Heq. split.
    { apply is_int_scrutinee_type_fits; [ rewrite <- Heq; exact Hn | ].
      rewrite Heq in Hvalue, Hn.
      exact (known_name_of_kind statics valuation te (Name_var x)
               (this_naked_immediate 1) _ Hadmits Hn Hvalue Hv). }
    split; [ reflexivity | ].
    intros valuation1 Hext.
    split; [ reflexivity | exact (Hw x valuation1 Heq Hext) ].
Qed.

(* The environment has the simple as a value. *)
Lemma simple_at_kind_value (te : Typing_env.t) (s : simple) :
  Contract.simple_at_kind model_meaning te s Value ->
  simple_of_kind te s Value.
Proof.
  destruct s as [y | sym | c]; cbn.
  - intros [_ Hkind]. exact Hkind.
  - intros [_ Hkind]. exact Hkind.
  - intros Hkind. rewrite kind_type_for_const. exact Hkind.
Qed.

(* What adding a [Get_tag] relation keeps, under the premises of the
   two laws that say so. *)
Lemma get_tag_relation_kept (te te' : Typing_env.t) (n : name)
    (scrutinee : simple) :
  typing_env_fits te ->
  Typing_env.mem None te n = true ->
  simple_of_kind te (simple_of_name n) (Naked_number Kind_naked_immediate) ->
  Contract.simple_at_kind model_meaning te scrutinee Value ->
  Contract.add_get_tag_relation model_functions te n scrutinee te' ->
  typing_env_kept te te'
  /\ (forall y : variable,
        in_scope_in_terms te' y <-> in_scope_in_terms te y)
  /\ forall sym : symbol,
       Typing_env.mem None te' (Name_symbol sym) = true ->
       Typing_env.mem None te (Name_symbol sym) = true.
Proof.
  intros Hfits Hn Hkind Hscrutinee Hadd.
  unfold Flambda2_types.add_get_tag_relation in Hadd.
  apply (add_relation_kept te te' n scrutinee
           (Flambda2_types.get_tag_of_simple scrutinee)
           get_tag_scrutinee_head Hfits); [ | | | exact Hadd ].
  - destruct scrutinee as [y | sym | c].
    + exact (get_tag_for_block_fits te (Name_var y) (proj1 Hscrutinee)).
    + exact (get_tag_for_block_fits te (Name_symbol sym)
               (proj1 Hscrutinee)).
    + apply unknown_type_fits.
  - destruct scrutinee as [y | sym | c]; exact Hkind.
  - intros x ->.
    split; [ exact (get_tag_scrutinee_type_fits te x Hn Hkind) | ].
    exact (simple_at_kind_value te scrutinee Hscrutinee).
Qed.

Theorem model_add_get_tag_relation_keeps
    : Contract.law_add_get_tag_relation_keeps model_functions model_meaning.
Proof.
  intros te te' n scrutinee Hfits Hn Hkind Hscrutinee Hadd.
  destruct (get_tag_relation_kept te te' n scrutinee Hfits Hn Hkind
              Hscrutinee Hadd)
    as ((Hfits' & _ & Hkinds & Hnames) & _).
  split; [ exact Hfits' | ]. split; [ exact Hnames | ].
  intros n' k' Hk'. exact (Hkinds (simple_of_name n') k' Hk').
Qed.

Theorem model_add_get_tag_relation_in_terms
    : Contract.law_add_get_tag_relation_in_terms model_functions
        model_meaning.
Proof.
  intros te te' n scrutinee x Hfits Hn Hkind Hscrutinee Hadd.
  exact (proj1 (proj2 (get_tag_relation_kept te te' n scrutinee Hfits Hn
                         Hkind Hscrutinee Hadd))
           x).
Qed.

(* The same of an [Is_int] relation. *)
Lemma is_int_relation_kept (te te' : Typing_env.t) (n : name)
    (scrutinee : simple) :
  typing_env_fits te ->
  Typing_env.mem None te n = true ->
  simple_of_kind te (simple_of_name n) (Naked_number Kind_naked_immediate) ->
  Contract.simple_at_kind model_meaning te scrutinee Value ->
  Contract.add_is_int_relation model_functions te n scrutinee te' ->
  typing_env_kept te te'
  /\ (forall y : variable,
        in_scope_in_terms te' y <-> in_scope_in_terms te y)
  /\ forall sym : symbol,
       Typing_env.mem None te' (Name_symbol sym) = true ->
       Typing_env.mem None te (Name_symbol sym) = true.
Proof.
  intros Hfits Hn Hkind Hscrutinee Hadd.
  unfold Flambda2_types.add_is_int_relation in Hadd.
  apply (add_relation_kept te te' n scrutinee
           (Flambda2_types.is_int_of_simple scrutinee)
           is_int_scrutinee_head Hfits); [ | | | exact Hadd ].
  - destruct scrutinee as [y | sym | c].
    + exact (is_int_for_scrutinee_fits te (Name_var y) (proj1 Hscrutinee)).
    + exact (is_int_for_scrutinee_fits te (Name_symbol sym)
               (proj1 Hscrutinee)).
    + apply (type_fits_alias te (kind_of_const (Naked_immediate 1))
               (Const (Naked_immediate 1))); reflexivity.
  - destruct scrutinee as [y | sym | c]; exact Hkind.
  - intros x ->.
    split; [ exact (is_int_scrutinee_type_fits te x Hn Hkind) | ].
    exact (simple_at_kind_value te scrutinee Hscrutinee).
Qed.

Theorem model_add_is_int_relation_keeps
    : Contract.law_add_is_int_relation_keeps model_functions model_meaning.
Proof.
  intros te te' n scrutinee Hfits Hn Hkind Hscrutinee Hadd.
  destruct (is_int_relation_kept te te' n scrutinee Hfits Hn Hkind
              Hscrutinee Hadd)
    as ((Hfits' & _ & Hkinds & Hnames) & _).
  split; [ exact Hfits' | ]. split; [ exact Hnames | ].
  intros n' k' Hk'. exact (Hkinds (simple_of_name n') k' Hk').
Qed.

Theorem model_add_is_int_relation_in_terms
    : Contract.law_add_is_int_relation_in_terms model_functions
        model_meaning.
Proof.
  intros te te' n scrutinee x Hfits Hn Hkind Hscrutinee Hadd.
  exact (proj1 (proj2 (is_int_relation_kept te te' n scrutinee Hfits Hn
                         Hkind Hscrutinee Hadd))
           x).
Qed.

(* ======================================================================== *)
(* The join at a join point                                                 *)
(* ======================================================================== *)

(* An environment that the join passes over as bottom
   ([Join_env.cut_for_joins], FlambdaJoinEnv.v) admits no valuation. *)
Lemma model_bottom_admits_nothing (statics : static_env) (valuation : env)
    (te : Typing_env.t) :
  Typing_env.is_bottom te = true ->
  ~ Contract.admits model_meaning statics valuation te.
Proof.
  intros Hbottom ((Hnot_bottom & _) & _). rewrite Hbottom in Hnot_bottom.
  discriminate Hnot_bottom.
Qed.

(* A use of the inputs is a use of the list, and the converse. *)
Lemma use_at_in (fork : Typing_env.t) (cut_after : Scope.t)
    (us : list (Typing_env.t * A)) (index : Index.t) (id : A)
    (use : Typing_env.t) :
  nth_error (uses (model_join_inputs fork cut_after us)) index
  = Some (id, use) ->
  In (use, id) us.
Proof.
  intros Hnth. apply nth_error_In in Hnth. cbn in Hnth.
  pose proof (proj2 (in_rev _ _) Hnth) as Hin.
  apply in_map_iff in Hin. destruct Hin as ([use' id'] & Heq & Hin).
  cbn in Heq. injection Heq as -> ->. exact Hin.
Qed.

Lemma in_use_at (fork : Typing_env.t) (cut_after : Scope.t)
    (us : list (Typing_env.t * A)) (id : A) (use : Typing_env.t) :
  In (use, id) us ->
  exists index : Index.t,
    nth_error (uses (model_join_inputs fork cut_after us)) index
    = Some (id, use).
Proof.
  intros Hin. apply In_nth_error. cbn. apply (proj1 (in_rev _ _)).
  exact (in_map (fun use => (snd use, fst use)) us (use, id) Hin).
Qed.

Lemma model_ids_distinct (fork : Typing_env.t) (cut_after : Scope.t)
    (us : list (Typing_env.t * A)) :
  NoDup (map snd us) ->
  NoDup (map fst (uses (model_join_inputs fork cut_after us))).
Proof.
  intros Hnodup. cbn. rewrite map_rev, map_map. apply NoDup_rev.
  exact Hnodup.
Qed.

(* The inputs of the contract are inputs of the model's theorems. *)
Lemma inputs_of_fit (fork : Typing_env.t) (cut_after : Scope.t)
    (us : list (Typing_env.t * A)) :
  Contract.join_inputs_fit model_functions model_meaning fork cut_after us ->
  let inputs := model_join_inputs fork cut_after us in
  join_inputs_well_formed typing_env_invariant (model_avoid fork us) inputs
  /\ uses_kinded inputs
  /\ uses_agree_with_source_on_kinds inputs
  /\ typing_env_fits (source inputs)
  /\ uses_fit_otherwise inputs.
Proof.
  intros (Hfork & _ & Huses) inputs.
  assert (Hat :
    forall (index : Index.t) (use : Typing_env.t),
      use_at inputs index use ->
      typing_env_fits use /\ model_joinable fork cut_after use).
  { intros index use [id Hnth].
    exact (Huses use id (use_at_in fork cut_after us index id use Hnth)). }
  split.
  { split; [ | split; [ | split; [ | split ] ] ].
    - split; [ exact (proj1 Hfork) | ].
      intros index use Huse. exact (proj1 (proj1 (Hat index use Huse))).
    - split; [ exact (proj2 (proj2 (proj2 (proj2 Hfork)))) | ].
      intros index use Huse.
      exact (proj2 (proj2 (proj2 (proj2 (proj1 (Hat index use Huse)))))).
    - intros index use Huse _.
      destruct (Hat index use Huse) as (((Hwf & _) & _) & _).
      exact (cut_defined use cut_after Hwf).
    - intros index use sym Huse Hmem.
      destruct (Hat index use Huse) as (_ & Hsymbols & _).
      exact (Hsymbols sym Hmem).
    - split.
      + intros x Hx. apply among_In. apply in_or_app. left.
        exact (proj2 (variables_of_env_knows fork x) Hx).
      + intros index use x [id Hnth] Hx. apply among_In. apply in_or_app.
        right. apply in_flat_map. exists (use, id).
        split; [ exact (use_at_in fork cut_after us index id use Hnth) | ].
        exact (proj2 (variables_of_env_knows use x) Hx). }
  split.
  { intros index use Huse.
    exact (proj1 (proj2 (proj2 (proj1 (Hat index use Huse))))). }
  split.
  { intros index use n kind ty Huse Hmem Hfind.
    destruct (Hat index use Huse) as (_ & _ & Hkinds).
    exact (Hkinds n kind ty Hmem Hfind). }
  split; [ exact Hfork | ].
  intros index use Huse _.
  destruct (Hat index use Huse) as ((_ & Hwf & _ & Hequations & _) & _).
  split; [ exact Hwf | exact Hequations ].
Qed.

(* A call of the contract's join that returns is a call of the model's
   join that returns. *)
Lemma join_call (fork te' : Typing_env.t) (cut_after : Scope.t)
    (us : list (Typing_env.t * A)) (a : Analysis.t A) :
  Contract.cut_and_n_way_join model_functions fork cut_after us (te', Some a)
  ->
  model_join_with join_choices join_depth join_fuel
    (Meet.meet_expanded_head join choices fuel) (model_avoid fork us)
    (model_join_inputs fork cut_after us)
  = Some (te', a).
Proof.
  intros Hcall. cbn in Hcall. unfold model_cut_and_n_way_join in Hcall.
  destruct (model_join_with join_choices join_depth join_fuel
              (Meet.meet_expanded_head join choices fuel)
              (model_avoid fork us) (model_join_inputs fork cut_after us))
    as [[target analysis] | ]; [ | discriminate Hcall ].
  cbv beta iota in Hcall.
  injection Hcall as <- <-. reflexivity.
Qed.

(* Every variable of the answer of a call of the contract's join is a
   variable of the fork or of a use, or has a definition in the
   analysis ([join_answer_accounted_with], ChecksPassAccounted.v). *)
Lemma join_accounted (fork te' : Typing_env.t) (cut_after : Scope.t)
    (us : list (Typing_env.t * A)) (a : Analysis.t A) :
  typing_env_fits fork ->
  Contract.cut_and_n_way_join model_functions fork cut_after us (te', Some a)
  ->
  accounted_b fork us te' a = true.
Proof.
  intros Hfits Hcall.
  pose proof (join_call fork te' cut_after us a Hcall) as Hjoin.
  set (mh := Meet.meet_expanded_head join choices fuel) in *.
  assert (Hextension :
    ChecksPassAccounted.extension_brings_no_variable
      MeetSteadyInterface1.defined_known mh).
  { intros menv menv' extension Hdefined Hadd.
    destruct (MeetEnvSteady.meet_env_functions_steady mh meet_steady_)
      as (_ & _ & _ & Hsteady & _).
    exact (Hsteady menv menv' extension Hadd Hdefined). }
  apply forallb_forall. intros x Hx.
  destruct (ChecksPassAccounted.join_answer_accounted_with
              MeetSteadyInterface1.defined_known A join_choices join_depth
              join_fuel mh (model_avoid fork us)
              (model_join_inputs fork cut_after us) te' a
              MeetEnvSteady.add_variable_definition_defined_known
              Hextension
              (MeetEnvSteady.invariant_defined_known fork (proj1 Hfits))
              Hjoin x (proj1 (variables_of_env_knows te' x) Hx))
    as [Hfork | [(id & use & Hin & Huse) | Hbound]].
  - apply orb_true_iff. left. apply orb_true_iff. left. exact Hfork.
  - apply orb_true_iff. left. apply orb_true_iff. right.
    apply existsb_exists. exists (use, id). split; [ | exact Huse ].
    apply in_rev in Hin. apply in_map_iff in Hin.
    destruct Hin as ([use0 id0] & Heq & Hin). cbn in Heq.
    injection Heq as -> ->. exact Hin.
  - apply orb_true_iff. right. exact Hbound.
Qed.

(* A variable that the folds report has a definition at the normal mode
   in the analysis, and its list is that of
   [Analysis.definitions_at_uses]. *)
Lemma created_found (a : Analysis.t A)
    (created : list (name * flambda_kind * list (A * simple))) (n : name)
    (k : flambda_kind) (definitions : list (A * simple)) :
  Contract.created_at_join model_functions a created ->
  In (n, k, definitions) created ->
  exists (x : variable) (simples : Simples_in_joined_envs.t),
    n = Name_var x
    /\ lookup x (Analysis.canonical_definitions_at_normal_mode a)
       = Some (simples, k)
    /\ Analysis.definitions_at_uses (Analysis.external_ids a) simples
       = Some definitions.
Proof.
  intros Hcreated Hin. cbn in Hcreated.
  unfold model_created_at_join in Hcreated.
  apply (all_some_in _ _ _ Hcreated) in Hin. apply in_map_iff in Hin.
  destruct Hin as ([[x simples] kind] & Heq & Hin). cbn [fst snd] in Heq.
  destruct (Analysis.definitions_at_uses (Analysis.external_ids a) simples)
    as [definitions' | ] eqn:Hdefinitions; [ | discriminate Heq ].
  cbn in Heq. injection Heq as <- <- <-.
  exists x, simples. split; [ reflexivity | ].
  split; [ | exact Hdefinitions ].
  unfold Analysis.variables_created_at_join in Hin.
  apply in_map_iff in Hin. destruct Hin as ([x' [simples' kind']] & Heq & Hin).
  cbn in Heq. injection Heq as -> -> ->.
  exact (proj1 (in_compact x (simples, kind) _) Hin).
Qed.

(* The target of the model's join extends the source: the lemmas of the
   model's proof of [model_join_with_guarantees_on_inputs], put
   together. *)
Lemma join_with_extends (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) :
  meet_expanded_head_keeps mh ->
  join_inputs_well_formed typing_env_invariant avoid inputs ->
  uses_kinded inputs ->
  uses_agree_with_source_on_kinds inputs ->
  typing_env_fits (source inputs) ->
  uses_fit_otherwise inputs ->
  model_join_with join_choices join_depth join_fuel mh avoid inputs
  = Some (target, analysis) ->
  tenv_extends (source inputs) target.
Proof.
  intros Hmh Hinputs Hkinded Hagree Hfits Hfit_uses Hjoin.
  destruct (join_with_run_found join_choices join_depth join_fuel mh avoid
              inputs target analysis Hjoin) as [envs [Hcut Hcases]].
  set (initial_env := Meet_env.create (source inputs)) in *.
  destruct (Keyed.is_empty envs) eqn:Hempty.
  { destruct (join_with_unfold join_choices join_depth join_fuel mh avoid
                inputs target analysis envs Hjoin Hcut)
      as [target_env [definitions' [names [Hjoin0 ->]]]].
    unfold Join_env.cut_and_n_way_join0 in Hjoin0. rewrite Hempty in Hjoin0.
    injection Hjoin0 as <- _ _.
    cbn [Join_env.make_bottom meet_env_functions].
    destruct (make_bottom_keeps initial_env Hfits) as [Hextends _].
    exact (meet_env_extends_tenv _ _ Hextends). }
  destruct Hcases
    as [Hcontra | [s3 [relations3 [kept [equations [relation_equations
          [definitions Hrun]]]]]]];
    [ try rewrite Hempty in Hcontra; discriminate Hcontra | ].
  pose proof (model_join_run_adds_types_that_fit_otherwise A join_choices
                join_depth join_fuel avoid inputs envs s3 relations3 kept
                equations relation_equations definitions Hinputs Hkinded
                Hagree Hfits Hfit_uses Hrun) as Hrest.
  pose proof Hrun
    as [s1 [s2 [relations2 [_ [Haliases [Hdelayed [Hloop Hadds]]]]]]].
  destruct (join_with_replayed join_choices join_depth join_fuel mh avoid
              inputs target analysis envs s3 relations3 kept equations
              relation_equations definitions Hjoin Hrun Hempty)
    as [menv1 [target_env [Hadd1 [Hadd2 [-> _]]]]].
  unfold model_join_defined in Hrest, Hadd1. fold initial_env in Hrest, Hadd1.
  set (names :=
         Bindings_in_target_env.names_to_avoid (Join_env.bindings s3)) in *.
  set (menv_a := Meet_env.with_names_to_avoid initial_env names) in *.
  set (menv0 :=
         variables_defined meet_env_functions menv_a
           (Bindings_in_target_env.imported_variables_in_order
              (Join_env.bindings s3)
            ++ kept)) in *.
  destruct (inputs_first_phases join_choices join_depth join_fuel avoid
              inputs envs s1 s2 s3 relations2 relations3 Hinputs Hkinded
              Hagree Hcut Haliases Hdelayed Hloop)
    as (Htrue3 & Hrelations3 & _ & Hstate3 & Hnonempty3 & Hscoped3 & HX & HR
        & _ & _ & _ & Hinvariant3 & Hkinded3 & Hsymbols3).
  destruct (last_phase_kept _ (fuel_of_env join_fuel) (source inputs) s3
              relations3 mh menv_a menv1 target_env kept equations
              relation_equations definitions Htrue3 Hrelations3 Hnonempty3
              Hscoped3 Hstate3 Hinvariant3 Hkinded3 Hsymbols3 HX HR eq_refl
              Hfits Hadds Hrest Hmh Hadd1 Hadd2) as [Hkept0 [Hstep1 Hstep2]].
  fold menv0 in Hkept0, Hstep1.
  assert (Hextends_a : meet_env_extends initial_env menv_a).
  { apply with_names_extends. intros x Hx. discriminate Hx. }
  pose proof (meet_env_extends_trans _ _ _ Hextends_a (proj1 Hkept0))
    as Hextends0.
  pose proof (meet_env_extends_trans _ _ _ Hextends0 (proj1 (proj1 Hstep1)))
    as Hextends1.
  pose proof (meet_env_extends_trans _ _ _ Hextends1 (proj1 (proj1 Hstep2)))
    as Hextends2.
  exact (meet_env_extends_tenv _ _ Hextends2).
Qed.

Theorem model_join_answers_analysis
    : Contract.law_join_answers_analysis model_functions.
Proof.
  intros fork te' cut_after us a Hcall. cbn in Hcall.
  unfold model_cut_and_n_way_join in Hcall.
  destruct (model_join_with join_choices join_depth join_fuel
              (Meet.meet_expanded_head join choices fuel)
              (model_avoid fork us) (model_join_inputs fork cut_after us))
    as [[target analysis] | ]; [ | discriminate Hcall ].
  cbv beta iota in Hcall.
  injection Hcall as _ <-. discriminate.
Qed.

Theorem model_join_keeps
    : Contract.law_join_keeps model_functions model_meaning.
Proof.
  intros fork te' cut_after us a created Hfit Hcall Hcreated.
  pose proof (join_call fork te' cut_after us a Hcall) as Hjoin.
  destruct (inputs_of_fit fork cut_after us Hfit)
    as (Hinputs & Hkinded & Hagree & Hfits & Hotherwise).
  set (inputs := model_join_inputs fork cut_after us) in *.
  destruct (model_join_with_guarantees_on_inputs A join_choices join_depth
              join_fuel (Meet.meet_expanded_head join choices fuel)
              (model_avoid fork us) inputs te' a meet_keeps Hinputs Hkinded
              Hagree Hfits Hotherwise Hjoin)
    as (Htarget & _ & _ & _ & _ & Hnormal).
  pose proof (join_with_extends (Meet.meet_expanded_head join choices fuel)
                (model_avoid fork us) inputs te' a meet_keeps Hinputs
                Hkinded Hagree Hfits Hotherwise Hjoin) as Hextends.
  split; [ exact Htarget | ].
  split; [ intros n Hn; exact (tenv_extends_mem fork te' n Hextends Hn) | ].
  split.
  { intros n k Hk.
    exact (proj1 (proj2 (proj2 (proj2 (proj2 Hextends)))) (simple_of_name n)
             k Hk). }
  intros n k definitions Hn Hsome.
  destruct (created_found a created n k definitions Hcreated Hn)
    as (x & simples & -> & Hlookup & Hdefinitions).
  destruct definitions as [ | [id s] definitions ];
    [ exfalso; exact (Hsome eq_refl) | ].
  destruct (definitions_at_uses_found A (Analysis.external_ids a) simples
              ((id, s) :: definitions) id s Hdefinitions
              (or_introl eq_refl)) as (index & _ & Hfind).
  destruct (Hnormal x simples k index s Hlookup Hfind) as (Hkind & _).
  split; [ | exact Hkind ].
  exact (simple_of_kind_mem te' (Name_var x) k (proj1 Htarget) Hkind).
Qed.

Theorem model_created_defined_at_uses
    : Contract.law_created_defined_at_uses model_functions model_meaning.
Proof.
  intros fork te' use cut_after us id a created n k definitions s Hfit Hcall
    Hcreated Hin Hn Hs.
  pose proof (join_call fork te' cut_after us a Hcall) as Hjoin.
  destruct (inputs_of_fit fork cut_after us Hfit)
    as (Hinputs & Hkinded & Hagree & Hfits & Hotherwise).
  destruct Hfit as (_ & Hnodup & Huses).
  set (inputs := model_join_inputs fork cut_after us) in *.
  destruct (model_join_with_guarantees_on_inputs A join_choices join_depth
              join_fuel (Meet.meet_expanded_head join choices fuel)
              (model_avoid fork us) inputs te' a meet_keeps Hinputs Hkinded
              Hagree Hfits Hotherwise Hjoin)
    as (_ & _ & _ & _ & _ & Hnormal).
  destruct (created_found a created n k definitions Hcreated Hn)
    as (x & simples & _ & Hlookup & Hdefinitions).
  destruct (definitions_at_uses_found A (Analysis.external_ids a) simples
              definitions id s Hdefinitions Hs) as (index & Hid & Hfind).
  destruct (Hnormal x simples k index s Hlookup Hfind)
    as (_ & id' & use' & Hnth & Hid' & Hkind & _).
  assert (Hsame : id' = id) by congruence. subst id'.
  pose proof (use_at_in fork cut_after us index id use' Hnth) as Hin'.
  assert (Huse : use' = use)
    by exact (second_determines_first us use' use id Hnodup Hin' Hin).
  subst use'.
  destruct (Huses use id Hin) as ((Hinvariant & _) & _).
  destruct s as [y | sym | c].
  - split; [ | exact Hkind ].
    exact (simple_of_kind_mem use (Name_var y) k Hinvariant Hkind).
  - split; [ | exact Hkind ].
    exact (simple_of_kind_mem use (Name_symbol sym) k Hinvariant Hkind).
  - cbn. cbn in Hkind. rewrite <- Hkind. symmetry.
    apply kind_type_for_const.
Qed.

(* The sixth part of the contract of the model's join, at a use that
   knows every variable that the join brought in, for a valuation that
   gives a value to every variable that the use or the source knows.
   This is the model's [join_with_admits_brought_in]
   (FlambdaJoinBroughtInProofs.v) and its proof, without its premise
   that the use knows every variable that the source knows: the values
   of the variables of the source, and the tags of their blocks, are
   premises here. *)
Lemma join_admits_at_valued_run (mh : meet_expanded_head)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (statics : static_env) (valuation : env) :
  meet_expanded_head_keeps mh ->
  meet_expanded_head_sound mh ->
  join_inputs_well_formed typing_env_invariant avoid inputs ->
  uses_kinded inputs ->
  uses_agree_with_source_on_kinds inputs ->
  typing_env_fits (source inputs) ->
  uses_fit_otherwise inputs ->
  model_join_with join_choices join_depth join_fuel mh avoid inputs
  = Some (target, analysis) ->
  use_at inputs index use ->
  Typing_env.is_bottom use = false ->
  brought_in_known_at inputs target use ->
  kept_defined_at inputs analysis index ->
  typing_env_satisfied_strictly statics valuation use ->
  typing_env_satisfied_strictly statics valuation (source inputs) ->
  statics_valid statics ->
  known_have_values use valuation ->
  known_have_values (source inputs) valuation ->
  blocks_have_tags (fun x => knows use x \/ knows (source inputs) x) statics
    valuation ->
  exists valuation' : env,
    typing_env_satisfied_strictly statics valuation' target
    /\ agrees_on_known use valuation valuation'
    /\ agrees_on_known (source inputs) valuation valuation'
    /\ definitions_hold (Analysis.definitions_in_joined_envs analysis) index
         valuation valuation'
    /\ definitions_hold
         (Analysis.canonical_definitions_at_normal_mode analysis) index
         valuation valuation'
    /\ forall x : variable,
         knows (source inputs) x
         \/ knows use x
         \/ is_bound x (Analysis.definitions_in_joined_envs analysis) = true
         ->
         exists v : value, lookup x valuation' = Some v.
Proof.
  intros Hmh Hsound Hinputs Hkinded Hagree Hfits Hfit_uses Hjoin Hat Hbottom
    Hbrought Hdefined Hsat_use Hsat_source Hstatics Hvalues Hsource_values
    Htags.
  destruct (model_join_with_guarantees_on_inputs A join_choices join_depth
              join_fuel mh avoid inputs target analysis Hmh Hinputs Hkinded
              Hagree Hfits Hfit_uses Hjoin)
    as [_ [_ [_ [_ [Hdescribes _]]]]].
  destruct (join_with_run_found join_choices join_depth join_fuel mh avoid
              inputs target analysis Hjoin)
    as [envs [Hcut [Hempty | [s3 [relations3 [kept [equations
          [relation_equations [definitions Hrun]]]]]]]]].
  { (* The use is not bottom, so there is an environment to join. *)
    exfalso.
    destruct (cut_for_joins_has (cut_after inputs) (numbered_uses inputs) envs
                Hcut (numbered_uses_distinct inputs) index use
                (proj2 (numbered_uses_in inputs index use) Hat) Hbottom)
      as [level [_ Hlookup]].
    destruct envs; [ discriminate Hlookup | discriminate Hempty ]. }
  pose proof Hrun
    as [s1 [s2 [relations2 [Hcut' [Haliases [Hdelayed [Hloop Hadds]]]]]]].
  change (Join_env.cut_for_joins (cut_after inputs) (numbered_uses inputs)
          = Some envs) in Hcut'.
  destruct (inputs_first_phases join_choices join_depth join_fuel avoid
              inputs envs s1 s2 s3 relations2 relations3 Hinputs Hkinded
              Hagree Hcut' Haliases Hdelayed Hloop)
    as (Htrue3 & Hrelations3 & Hgrows3 & Hstate3 & Hnonempty3 & Hscoped3 & HX
        & HR & Hnames_kept & Hmade & Huse3 & Hinvariant3 & Hkinded3
        & Hsymbols3).
  assert (Huse : Join_env.joined_env s3 index = Some use).
  { apply Huse3. split; [ exact Hat | exact Hbottom ]. }
  assert (Hempty : Keyed.is_empty envs = false).
  { pose proof Huse as Huse0. rewrite (proj1 Hgrows3) in Huse0.
    destruct envs; [ discriminate Huse0 | reflexivity ]. }
  pose proof (proj2 (proj2 Htrue3)) as Hsource3.
  destruct (join_with_replayed join_choices join_depth join_fuel mh avoid inputs
              target analysis envs s3 relations3 kept equations
              relation_equations definitions Hjoin Hrun Hempty)
    as [menv1 [target_env [Hadd1 [Hadd2 [Htarget [at_normal_mode
          [_ [Hdefinitions _]]]]]]]].
  (* A variable that the join has brought in is known to the target,
     and so, by the premise, to the use. *)
  assert (Himp_use : ∀ x : variable, is_imported s3 x -> knows use x).
  { pose proof (model_join_run_adds_types_that_fit_otherwise A join_choices
                  join_depth join_fuel avoid inputs envs s3 relations3 kept
                  equations relation_equations definitions Hinputs Hkinded
                  Hagree Hfits Hfit_uses Hrun) as Hrest.
    unfold model_join_defined in Hrest, Hadd1.
    set (menv_a :=
           Meet_env.with_names_to_avoid (Meet_env.create (source inputs))
             (Bindings_in_target_env.names_to_avoid (Join_env.bindings s3)))
      in *.
    set (menv0 :=
           variables_defined meet_env_functions menv_a
             (Bindings_in_target_env.imported_variables_in_order
                (Join_env.bindings s3)
              ++ kept)) in *.
    destruct (last_phase_kept _ (fuel_of_env join_fuel) (source inputs) s3
                relations3 mh menv_a menv1 target_env kept equations
                relation_equations definitions Htrue3 Hrelations3 Hnonempty3
                Hscoped3 Hstate3 Hinvariant3 Hkinded3 Hsymbols3 HX HR eq_refl
                Hfits Hadds Hrest Hmh Hadd1 Hadd2) as [_ [Hstep1 Hstep2]].
    fold menv0 in Hstep1.
    destruct (last_phase_adds_kept _ (fuel_of_env join_fuel) s3 relations3 kept
                equations relation_equations definitions Hadds)
      as [Hdistinct Hkept_in].
    assert (Hsource_a : Meet_env.typing_env menv_a = Join_env.source_env s3).
    { rewrite (proj2 (proj2 Htrue3)). reflexivity. }
    destruct (target_variables_defined s3 menv_a kept (proj1 Htrue3)
                Hsource_a Hfits Hkept_in Hdistinct) as [_ [Hmem0 _]].
    fold menv0 in Hmem0.
    intros x Himp. destruct (proj1 Htrue3) as [_ [_ [_ [_ Himports]]]].
    destruct (Himports x Himp) as [Hnot [index0 [use0 [Huse0 Hknows0]]]].
    apply (Hbrought x).
    - unfold knows. rewrite Htarget.
      apply (extends_knows menv1 target_env x (proj1 (proj1 Hstep2))).
      apply (extends_knows menv0 menv1 x (proj1 (proj1 Hstep1))).
      apply (proj1 (Hmem0 x)). right. left. exact Himp.
    - intros Hsource. apply Hnot. rewrite (proj2 (proj2 Htrue3)).
      exact Hsource.
    - exists index0, use0.
      destruct (proj1 (Huse3 index0 use0) Huse0) as [Hat0 Hbottom0].
      split; [ exact Hat0 | ]. split; [ exact Hbottom0 | exact Hknows0 ]. }
  destruct (target_valuation_extends s3 index use valuation (proj1 Htrue3)
              Huse) as [[use' [Huse' [Hagree_use Hdefs_tv]]] Hagree_source].
  rewrite Huse in Huse'. injection Huse' as <-.
  pose proof (scoped_aliases_not_made s3 (proj1 Htrue3) (proj2 Hscoped3))
    as Hnot_made.
  set (tv := target_valuation s3 index use valuation) in *.
  (* What the valuation of the target gives: to a variable of the
     source, to one brought in (the use knows it), and to one that the
     last phase defines. *)
  assert (Hsource_tv :
            ∀ x : variable,
              knows (Join_env.source_env s3) x ->
              ∃ v : value, lookup x tv = Some v).
  { intros x Hx. rewrite (Hagree_source x Hx). rewrite Hsource3 in Hx.
    exact (Hsource_values x Hx). }
  assert (Himp_tv :
            ∀ x : variable,
              is_imported s3 x -> ∃ v : value, lookup x tv = Some v).
  { intros x Himp. pose proof (Himp_use x Himp) as Hx.
    rewrite (Hagree_use x Hx). exact (Hvalues x Hx). }
  assert (Hkept_tv :
            ∀ x : variable,
              x ∈ map fst kept -> ∃ v : value, lookup x tv = Some v).
  { intros x Hkept. apply in_map_iff in Hkept.
    destruct Hkept as [[y k] [Heq Hin_kept]]. cbn [fst] in Heq. subst y.
    pose proof (kept_definitions _ (fuel_of_env join_fuel) s3 relations3 kept
                  equations relation_equations definitions x k Hnot_made Hadds
                  Hin_kept) as Hdef.
    destruct (last_phase_adds_kept _ (fuel_of_env join_fuel) s3 relations3 kept
                equations relation_equations definitions Hadds)
      as [_ Hkept_in].
    assert (Hex : is_existential s3 x).
    { apply is_bound_lookup. exists k.
      exact (in_order_lookup _ _ _ (Hkept_in _ Hin_kept)). }
    destruct (proj1 Htrue3) as [_ [Hnew [[_ [_ Hrecorded]] _]]].
    pose proof (Hrecorded x Hex) as Hbound_def.
    apply is_bound_lookup in Hbound_def.
    destruct Hbound_def as [[simples kind] Hlookup_def].
    destruct (Hdefined x simples kind) as [simple Hfind].
    { rewrite Hdefinitions, Hdef. exact Hlookup_def. }
    { rewrite <- Hsource3. exact (proj1 (Hnew x Hex)). }
    pose proof (proj2 (proj2 (proj2 (proj1 (proj2 Htrue3))))) as Hin_envs.
    destruct (Hin_envs x simples kind Hlookup_def index simple Hfind)
      as [use0 [Huse0 Hscope]].
    rewrite Huse in Huse0. injection Huse0 as <-.
    assert (Hvalue : ∃ v : value, eval_simple valuation simple = Some v).
    { destruct simple as [y | sym | c]; cbn [eval_simple].
      - apply Hvalues. apply Hscope. left. reflexivity.
      - eexists. reflexivity.
      - eexists. reflexivity. }
    destruct Hvalue as [v Hv]. exists v.
    exact (Hdefs_tv x simples kind simple v Hlookup_def Hfind Hv). }
  destruct (model_join_with_admits_use_outright A join_choices join_depth
              join_fuel mh avoid inputs target analysis envs s3 relations3
              kept equations relation_equations definitions index use statics
              valuation Hmh Hsound Hinputs Hkinded Hagree Hfits Hfit_uses
              Hjoin Hrun Hat Hbottom Hstatics Hsat_use Hsat_source)
    as [valuation' [Hsat [Hfrom_use [Hfrom_source [Hdefs Hdefs_normal]]]]].
  - (* the blocks have tags *)
    intros simple v tag fields Hknown Heval Hblock.
    apply (Htags simple v tag fields); [ | exact Heval | exact Hblock ].
    intros x Hx. specialize (Hknown x Hx). unfold known_to in Hknown.
    apply orb_true_iff in Hknown.
    destruct Hknown as [H | H]; [ left; exact H | ].
    right. rewrite Hsource3 in H. exact H.
  - (* the aliases have values *)
    apply (aliases_have_values_of_values (source inputs) s3 index use
             valuation Htrue3 Huse).
    + intros x _ Hx. exact (Hvalues x Hx).
    + intros x Hx _. rewrite Hsource3 in Hx. exact (Hsource_values x Hx).
  - (* the variables that the relations are on have values *)
    intros r relation x v Hrecorded _.
    destruct (Hrelations3 r relation (Name_var x) Hrecorded)
      as [x' [Heq [Hx_target _]]].
    injection Heq as <-.
    destruct (in_target_cases s3 x Hx_target) as [Hsrc | [Hex | Himp]];
      [ exact (Hsource_tv x Hsrc) | | exact (Himp_tv x Himp) ].
    destruct (Aliases_of_existentials.aliases_of_existential_var
                (Join_env.aliases_of_existentials s3) x)
      as [ | alias aliases] eqn:Haliases_of.
    + (* no alias: the last phase defines the variable *)
      apply Hkept_tv.
      apply (related_kept _ (fuel_of_env join_fuel) s3 relations3 kept equations
               relation_equations definitions x Hnot_made Hadds Hex
               Haliases_of).
      unfold Join_env.in_inverse_relations. apply orb_true_iff. right.
      destruct Hrecorded as [recorded [Hlookup Hin]].
      apply existsb_exists. exists (r, recorded).
      split; [ apply (proj2 (in_compact _ _ _)); exact Hlookup | ].
      cbn [snd]. apply existsb_exists. exists (relation, Name_var x).
      split; [ exact Hin | ]. cbn [snd name_eqb]. apply Pos.eqb_refl.
    + (* an alias, which is a variable of the source or one brought
         in *)
      assert (Hin_alias :
                alias
                ∈ Aliases_of_existentials.aliases_of_existential_var
                    (Join_env.aliases_of_existentials s3) x).
      { rewrite Haliases_of. left. reflexivity. }
      destruct (proj1 (proj2 (proj2 (proj1 (proj2 Htrue3)))) x alias
                  Hin_alias) as [Halias_target [_ [Hsame _]]].
      assert (Halias_tv : ∃ w : value, lookup alias tv = Some w).
      { destruct (in_target_cases s3 alias Halias_target)
          as [Hsrc | [Hex' | Himp]];
          [ exact (Hsource_tv alias Hsrc)
          | exfalso; exact (Hnot_made x alias Hin_alias Hex')
          | exact (Himp_tv alias Himp) ]. }
      destruct Halias_tv as [w Hw]. exists w.
      exact (Hsame index use statics valuation w Huse Hsat_use Hw).
  - (* the names of the equations have values *)
    intros n ty Hin.
    destruct (last_phase_adds_on_variables _ (fuel_of_env join_fuel) s3
                relations3 kept equations relation_equations definitions
                Hadds n ty Hin)
      as [x ->].
    destruct (last_phase_adds_in_scope _ (fuel_of_env join_fuel)
                (source inputs) s3 relations3 kept equations
                relation_equations definitions Htrue3 Hrelations3 Hnonempty3
                (proj1 Hscoped3) Hnot_made Hadds) as [Hscope1 Hscope2].
    assert (Hfinal : in_final_target s3 kept x).
    { apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      - apply (proj1 (Hscope1 _ _ Hin)). left. reflexivity.
      - apply (proj1 (Hscope2 _ _ Hin)). left. reflexivity. }
    change (∃ v : value, lookup x tv = Some v).
    destruct Hfinal as [Hsrc | [Himp | Hkept]];
      [ exact (Hsource_tv x Hsrc) | exact (Himp_tv x Himp)
        | exact (Hkept_tv x Hkept) ].
  - (* the witness *)
    exists valuation'. split; [ exact Hsat | ].
    split; [ exact Hfrom_use | ]. split; [ exact Hfrom_source | ].
    split; [ exact Hdefs | ]. split; [ exact Hdefs_normal | ].
    intros x Hx.
    destruct (Typing_env.mem None (source inputs) (Name_var x)) eqn:Hmem.
    + destruct (Hsource_values x Hmem) as [v Hv]. exists v.
      rewrite (Hfrom_source x Hmem). exact Hv.
    + destruct Hx as [Hx | [Hx | Hx]].
      { unfold knows in Hx. rewrite Hmem in Hx. discriminate Hx. }
      { destruct (Hvalues x Hx) as [v Hv]. exists v.
        rewrite (Hfrom_use x Hx). exact Hv. }
      apply is_bound_lookup in Hx. destruct Hx as [[simples kind] Hlookup].
      destruct (Hdefined x simples kind Hlookup) as [simple Hfind].
      { unfold knows. rewrite Hmem. discriminate. }
      destruct (Hdescribes x simples kind index simple Hlookup Hfind)
        as [_ [id0 [use0 [Hnth0 [_ Hkind0]]]]].
      destruct Hat as [id Hnth]. rewrite Hnth in Hnth0.
      injection Hnth0 as _ <-.
      assert (Hvalue : ∃ v : value, eval_simple valuation simple = Some v).
      { destruct simple as [y | sym | c]; cbn [eval_simple].
        - apply Hvalues. exact (simple_of_kind_var_known use y kind Hkind0).
        - eexists. reflexivity.
        - eexists. reflexivity. }
      destruct Hvalue as [v Hv]. exists v.
      exact (Hdefs x simples kind simple v Hlookup Hfind Hv).
Qed.

Theorem model_join_unrestricted
    : Contract.law_join_unrestricted model_functions model_meaning.
Proof.
  intros fork te' use cut_after us id a created statics valuation Hfit Hcall
    Htest Hcreated Hin Hbrought Hvalid (Hadmits & _) (Hfork & _) Hvalued
    Hvalued_fork.
  pose proof (join_call fork te' cut_after us a Hcall) as Hjoin.
  pose proof (join_accounted fork te' cut_after us a (proj1 Hfit) Hcall)
    as Haccounted.
  destruct (inputs_of_fit fork cut_after us Hfit)
    as (Hinputs & Hkinded & Hagree & Hfits & Hotherwise).
  destruct Hfit as (_ & Hnodup & Huses_fit).
  pose proof (proj1 (proj1 (Huses_fit use id Hin))) as Hinvariant_use.
  pose proof (model_ids_distinct fork cut_after us Hnodup) as Hdistinct.
  set (inputs := model_join_inputs fork cut_after us) in *.
  destruct (in_use_at fork cut_after us id use Hin) as [index Hnth].
  assert (Huse : use_at inputs index use) by (exists id; exact Hnth).
  assert (Hnot_bottom : Typing_env.is_bottom use = false)
    by exact (proj1 Hadmits).
  cbn in Htest. unfold model_kept_defined_at_uses in Htest.
  injection Htest as Htest.
  pose proof (kept_defined_at_uses_b_sound A inputs a index use Htest Huse
                Hnot_bottom) as Hkept.
  assert (Hknown : brought_in_known_at inputs te' use).
  { intros x Htarget Hnot (index0 & use0 & [id0 Hnth0] & _ & Hknows0).
    apply (Hbrought x Htarget Hnot). exists use0, id0.
    split; [ | exact Hknows0 ].
    exact (use_at_in fork cut_after us index0 id0 use0 Hnth0). }
  assert (Htags :
    blocks_have_tags (fun x => knows use x \/ knows (source inputs) x)
      statics valuation).
  { intros s w tag fields Hvars Heval Hblock.
    destruct s as [x | sym | c].
    - destruct (Hvars x (or_introl eq_refl)) as [Hx | Hx].
      + apply (proj2 Hvalued (Var x) w tag fields);
          [ | exact Heval | exact Hblock ].
        intros y Heq. injection Heq as <-. exact Hx.
      + apply (proj2 Hvalued_fork (Var x) w tag fields);
          [ | exact Heval | exact Hblock ].
        intros y Heq. injection Heq as <-. exact Hx.
    - apply (proj2 Hvalued (Symbol sym) w tag fields);
        [ | exact Heval | exact Hblock ].
      intros y Heq. discriminate Heq.
    - apply (proj2 Hvalued (Const c) w tag fields);
        [ | exact Heval | exact Hblock ].
      intros y Heq. discriminate Heq. }
  destruct (join_admits_at_valued_run
              (Meet.meet_expanded_head join choices fuel)
              (model_avoid fork us) inputs te' a index use statics valuation
              meet_keeps meet_sound_ Hinputs Hkinded Hagree Hfits Hotherwise
              Hjoin Huse Hnot_bottom Hknown Hkept Hadmits Hfork Hvalid
              (proj1 Hvalued) (proj1 Hvalued_fork) Htags)
    as (valuation' & Hsatisfied & Huse_agrees & Hfork_agrees & Hdefs_all
        & Hdefs & Hvalues').
  destruct (model_join_with_guarantees_on_inputs A join_choices join_depth
              join_fuel (Meet.meet_expanded_head join choices fuel)
              (model_avoid fork us) inputs te' a meet_keeps Hinputs Hkinded
              Hagree Hfits Hotherwise Hjoin)
    as (_ & _ & _ & Hids & Hdescribes & _).
  (* A variable of the answer is one of the fork, one of this use, or
     one that has a definition and that the fork does not have. *)
  assert (Hcases :
    forall x : variable,
      Typing_env.mem None te' (Name_var x) = true ->
      Typing_env.mem None fork (Name_var x) = true
      \/ Typing_env.mem None use (Name_var x) = true
      \/ (Typing_env.mem None fork (Name_var x) = false
          /\ is_bound x (Analysis.definitions_in_joined_envs a) = true)).
  { intros x Hx.
    destruct (Typing_env.mem None fork (Name_var x)) eqn:Hfork_x;
      [ left; reflexivity | right ].
    pose proof (proj1 (forallb_forall _ _) Haccounted x
                  (proj2 (variables_of_env_knows te' x) Hx)) as Hx_accounted.
    cbv beta in Hx_accounted. rewrite Hfork_x in Hx_accounted.
    cbn [orb] in Hx_accounted. apply orb_true_iff in Hx_accounted.
    destruct Hx_accounted as [Hsome | Hbound];
      [ left | right; split; [ reflexivity | exact Hbound ] ].
    apply existsb_exists in Hsome.
    destruct Hsome as ([other id'] & Hother & Hother_x).
    apply (Hbrought x Hx).
    - intros Hfork'. change (Typing_env.mem None fork (Name_var x) = true)
        in Hfork'.
      rewrite Hfork_x in Hfork'. discriminate Hfork'.
    - exists other, id'. split; [ exact Hother | exact Hother_x ]. }
  assert (Hvalued' :
    Contract.valued model_functions model_meaning statics valuation' te').
  { split.
    - intros x Hx. apply Hvalues'.
      destruct (Hcases x Hx) as [Hs | [Hu | [_ Hb]]];
        [ left; exact Hs | right; left; exact Hu | right; right; exact Hb ].
    - intros s w tag fields Hstored Heval Hblock.
      destruct s as [x | sym | c].
      + destruct (Hcases x (Hstored x eq_refl)) as [Hs | [Hu | [Hnot Hb]]].
        * apply (proj2 Hvalued_fork (Var x) w tag fields);
            [ intros y Heq; injection Heq as <-; exact Hs | | exact Hblock ].
          cbn in Heval |- *. rewrite <- (Hfork_agrees x Hs). exact Heval.
        * apply (proj2 Hvalued (Var x) w tag fields);
            [ intros y Heq; injection Heq as <-; exact Hu | | exact Hblock ].
          cbn in Heval |- *. rewrite <- (Huse_agrees x Hu). exact Heval.
        * destruct (proj1 (is_bound_lookup x _) Hb)
            as [[simples kind] Hlookup].
          assert (Hnot_source : ~ knows (source inputs) x).
          { intros Hk.
            change (Typing_env.mem None fork (Name_var x) = true) in Hk.
            rewrite Hnot in Hk. discriminate Hk. }
          destruct (Hkept x simples kind Hlookup Hnot_source)
            as [simple Hfind].
          destruct (Hdescribes x simples kind index simple Hlookup Hfind)
            as (_ & id' & use' & Hnth' & _ & Hkind_simple).
          assert (Hsame_use : Some (id', use') = Some (id, use))
            by (rewrite <- Hnth'; exact Hnth).
          injection Hsame_use as _ ->.
          pose proof (simple_of_kind_mem_simple use simple kind
                        Hinvariant_use Hkind_simple) as Hmem.
          assert (Hvalue_simple :
            exists v : value, eval_simple valuation simple = Some v).
          { destruct simple as [y | sym | c];
              [ exact (proj1 Hvalued y Hmem)
              | eexists; reflexivity
              | eexists; reflexivity ]. }
          destruct Hvalue_simple as [v Hv].
          pose proof (Hdefs_all x simples kind simple v Hlookup Hfind Hv)
            as Hx_value.
          cbn in Heval. rewrite Hx_value in Heval. injection Heval as <-.
          apply (proj2 Hvalued simple v tag fields);
            [ | exact Hv | exact Hblock ].
          intros y Heq. subst simple. exact Hmem.
      + apply (proj2 Hvalued (Symbol sym) w tag fields);
          [ intros y Heq; discriminate Heq | exact Heval | exact Hblock ].
      + apply (proj2 Hvalued (Const c) w tag fields);
          [ intros y Heq; discriminate Heq | exact Heval | exact Hblock ]. }
  exists valuation'.
  split; [ exact Huse_agrees | ]. split; [ exact Hfork_agrees | ].
  split; [ exact (conj Hsatisfied Hvalid) | ].
  split; [ exact Hvalued' | ].
  intros n k definitions s v Hn Hs Heval.
  destruct (created_found a created n k definitions Hcreated Hn)
    as (x & simples & -> & Hlookup & Hdefinitions).
  destruct (definitions_at_uses_found A (Analysis.external_ids a) simples
              definitions id s Hdefinitions Hs) as (index' & Hid & Hfind).
  destruct (Hids index' id Hid) as (use' & Hnth' & _).
  assert (Hsame : index' = index)
    by exact (first_determines_place (uses inputs) index' index id use' use
                Hdistinct Hnth' Hnth).
  subst index'.
  exact (Hdefs x simples k s v Hlookup Hfind Heval).
Qed.

(* The join of one use: the model's join of one use defines no variable
   of its own, so the test answers [true] and the folds report
   nothing. *)
Theorem model_kept_defined_at_one_use
    : Contract.law_kept_defined_at_one_use model_functions model_meaning.
Proof.
  intros fork te' use cut_after id a _ Hcall.
  pose proof (join_call fork te' cut_after [(use, id)] a Hcall) as Hjoin.
  cbn. unfold model_kept_defined_at_uses. f_equal.
  exact (ChecksPassOneUse.join_of_one_use_passes_the_test A join_choices
           join_depth join_fuel (Meet.meet_expanded_head join choices fuel)
           (model_avoid fork [(use, id)])
           (model_join_inputs fork cut_after [(use, id)]) id use te' a
           eq_refl Hjoin).
Qed.

(* The analysis that the model's join answers is made by
   [Analysis.create]. *)
Lemma join_analysis_created (mh : meet_expanded_head)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) :
  model_join_with join_choices join_depth join_fuel mh avoid inputs
  = Some (target, analysis) ->
  exists (ids : Keyed.finite_map Index.t A) (envs : Joined_envs.t)
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind)),
    Analysis.create ids envs definitions = Some analysis.
Proof.
  unfold model_join_with, join_with, cut_and_n_way_join_with_analysis.
  cbv zeta. intros Hjoin.
  destruct (Join_env.cut_for_joins _ _) as [envs | ];
    [ | discriminate Hjoin ].
  cbv beta iota in Hjoin.
  destruct (Join_env.cut_and_n_way_join0 _ _ _ _ _ _ _ _ _ _)
    as [[[target_env definitions] names] | ]; [ | discriminate Hjoin ].
  cbv beta iota in Hjoin.
  destruct (Analysis.create _ envs definitions) as [analysis0 | ] eqn:Hcreate;
    [ | discriminate Hjoin ].
  injection Hjoin as _ <-. eexists _, envs, definitions. exact Hcreate.
Qed.

(* An analysis with no definition has no variable for the folds. *)
Lemma no_definition_nothing_created (ids : Keyed.finite_map Index.t A)
    (envs : Joined_envs.t)
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (analysis : Analysis.t A) :
  Analysis.create ids envs definitions = Some analysis ->
  Analysis.definitions_in_joined_envs analysis = [] ->
  Analysis.variables_created_at_join analysis = [].
Proof.
  unfold Analysis.create. intros Hcreate Hnone.
  destruct (Analysis.definitions_at_normal_mode envs (compact definitions))
    as [at_normal_mode | ] eqn:Hnormal; [ | discriminate Hcreate ].
  injection Hcreate as <-. cbn in Hnone. subst definitions.
  cbn in Hnormal. injection Hnormal as <-. reflexivity.
Qed.

Theorem model_one_use_reports_nothing
    : Contract.law_one_use_reports_nothing model_functions.
Proof.
  intros fork te' use cut_after id a created Hcall Hcreated.
  pose proof (join_call fork te' cut_after [(use, id)] a Hcall) as Hjoin.
  destruct (join_analysis_created _ _ _ _ _ Hjoin)
    as (ids & envs & definitions & Hcreate).
  pose proof (no_definition_nothing_created ids envs definitions a Hcreate
                (ChecksPassOneUse.join_of_one_use_has_no_definition A
                   join_choices join_depth join_fuel
                   (Meet.meet_expanded_head join choices fuel)
                   (model_avoid fork [(use, id)])
                   (model_join_inputs fork cut_after [(use, id)]) id use te'
                   a eq_refl Hjoin))
    as Hnone.
  cbn in Hcreated. unfold model_created_at_join in Hcreated.
  rewrite Hnone in Hcreated. cbn in Hcreated. injection Hcreated as <-.
  reflexivity.
Qed.

(* The answer of the model's join of one use has no variable but those
   of the fork and of the use: every variable of the answer is one of
   theirs or has a definition in the analysis ([join_accounted]), and
   the analysis of a join of one use has no definition. *)
Theorem model_join_one_use_variables
    : Contract.law_join_one_use_variables model_functions model_meaning.
Proof.
  intros fork te' use cut_after id a (Hfits & _) _ Hcall.
  pose proof (join_call fork te' cut_after [(use, id)] a Hcall) as Hjoin.
  pose proof (ChecksPassOneUse.join_of_one_use_has_no_definition A
                join_choices join_depth join_fuel
                (Meet.meet_expanded_head join choices fuel)
                (model_avoid fork [(use, id)])
                (model_join_inputs fork cut_after [(use, id)]) id use te' a
                eq_refl Hjoin)
    as Hnone.
  pose proof (join_accounted fork te' cut_after [(use, id)] a Hfits Hcall)
    as Haccounted.
  assert (Hvariables :
    forall x : variable,
      Typing_env.mem None te' (Name_var x) = true ->
      Typing_env.mem None fork (Name_var x) = true
      \/ Typing_env.mem None use (Name_var x) = true).
  { intros x Hx. unfold accounted_b in Haccounted.
    pose proof (proj1 (forallb_forall _ _) Haccounted x
                  (proj2 (variables_of_env_knows te' x) Hx))
      as Hone.
    cbv beta in Hone. rewrite Hnone in Hone. cbn in Hone.
    rewrite !orb_false_r in Hone.
    apply orb_true_iff in Hone. exact Hone. }
  split.
  - exact Hvariables.
  - intros x Hx. destruct (Hvariables x Hx) as [Hfork | Huse].
    + left. exact Hfork.
    + right. left. exact Huse.
Qed.

(* For this witness every environment is plain. *)
Theorem model_join_one_use_plain
    : Contract.law_join_one_use_plain model_functions model_meaning.
Proof. intros fork te' use cut_after id a _ _ _. exact I. Qed.
(* ======================================================================== *)
(* A valuation that agrees on the variables of the environment              *)
(* ======================================================================== *)

Theorem model_admits_extended
    : Contract.law_admits_extended model_functions model_meaning.
Proof.
  intros te statics valuation valuation' Hfits (Hadmits & Hvalid) Hextended.
  split; [ | exact Hvalid ].
  exact (strictly_extended statics te valuation valuation'
           (proj1 (proj1 Hfits)) Hextended Hadmits).
Qed.

(* ======================================================================== *)
(* The variables that an environment stores                                 *)
(* ======================================================================== *)

Theorem model_stored_known
    : Contract.law_stored_known model_functions model_meaning.
Proof.
  intros te x Hx. exact Hx.
Qed.

Theorem model_create_no_variable
    : Contract.law_create_no_variable model_functions model_meaning.
Proof.
  intros te x Hcreate Hx. cbn in Hcreate. injection Hcreate as <-.
  cbn in Hx. discriminate Hx.
Qed.

Theorem model_add_variable_stores
    : Contract.law_add_variable_stores model_functions model_meaning.
Proof.
  intros te te' x y k Hadd. cbn in Hadd. injection Hadd as <-.
  change (Typing_env.mem None
            (Typing_env.add_variable_definition te x k Name_mode.normal)
            (Name_var y)
          = true
          <-> y = x \/ Typing_env.mem None te (Name_var y) = true).
  destruct (Pos.eq_dec y x) as [-> | Hne].
  - split; [ intros _; left; reflexivity | intros _ ].
    rewrite mem_var_is_bound. unfold Keyed.is_bound.
    rewrite add_variable_definition_lookup.
    destruct (keyed_eqb_spec name_eqb name_eqb_eq (Name_var x) (Name_var x))
      as [_ | Hne]; [ reflexivity | exfalso; exact (Hne eq_refl) ].
  - rewrite (mem_add_variable_definition te x k Name_mode.normal y Hne).
    split; [ intros Hy; right; exact Hy | ].
    intros [Heq | Hy]; [ contradiction | exact Hy ].
Qed.

Theorem model_add_symbol_definition_stores
    : Contract.law_add_symbol_definition_stores model_functions
        model_meaning.
Proof.
  intros te te' sym x Hadd. cbn in Hadd. injection Hadd as <-.
  split; intros Hx; exact Hx.
Qed.

(* ======================================================================== *)
(* The type answered for a simple of a term is an alias type                *)
(* ======================================================================== *)

(* A name that is found, at no kind asked, is of the kind of the type
   found. *)
Lemma found_of_kind (te : Typing_env.t) (n : name) (ty : flambda_type)
    (found : Binding_time.With_name_mode.t) :
  Typing_env.find_with_binding_time_and_mode te n None = Some (ty, found) ->
  simple_of_kind te (simple_of_name n) (kind ty).
Proof.
  unfold Typing_env.find_with_binding_time_and_mode.
  destruct (Typing_env.find_with_binding_time_and_mode' te n None)
    as [[ty0 found0] | ] eqn:Hfound; [ | discriminate ].
  cbn. intros [= <- _]. revert Hfound.
  unfold Typing_env.find_with_binding_time_and_mode'.
  destruct (Keyed.lookup name_eqb n (Typing_env.names_to_types te))
    as [[ty1 found1] | ] eqn:Hlookup.
  - cbn [Typing_env.check_optional_kind_matches].
    destruct (Typing_env.is_bottom te); intros [= <- _];
      apply simple_of_kind_name; left; exists ty1, found1;
      (split; [ exact Hlookup | ]).
    + symmetry. apply kind_bottom.
    + reflexivity.
  - destruct n as [x | sym]; [ discriminate | ].
    destruct (among sym (Typing_env.defined_symbols te)) eqn:Hdefined;
      [ | discriminate ].
    cbn. intros [= <- _].
    apply (proj2 (simple_of_kind_name te (Name_symbol sym)
                    (kind any_non_null_value))).
    right.
    split; [ exact Hlookup | ]. split; [ exact Hdefined | reflexivity ].
Qed.

(* The canonical element of a simple of some kind, at a name mode, is of
   that kind, and the environment knows it. This is the model's
   [canonical_at_mode_kinded] (FlambdaJoinMeetProofs.v), of the call
   that [Typing_env.type_simple_in_term_exn] makes. *)
Lemma canonical_element_kinded (te : Typing_env.t) (s canonical : simple)
    (mode_of_s mode : Name_mode.t) (k : flambda_kind) :
  typing_env_fits te ->
  simple_of_kind te s k ->
  Aliases.get_canonical_element_exn (Typing_env.binding_time_resolver te)
    (Typing_env.names_to_types te) (Typing_env.aliases te) s mode_of_s mode
    (Typing_env.min_binding_time te)
  = Some canonical ->
  simple_of_kind te canonical k
  /\ Typing_env.mem_simple None te canonical = true.
Proof.
  intros (Hinvariant & _ & Hkinded & _) Hk Hcanonical.
  pose proof (proj1 Hinvariant) as Hwf.
  pose proof (simple_of_kind_mem_simple te s k Hinvariant Hk) as Hmem.
  destruct (proj1 (typing_env_well_formed_iff te) Hwf)
    as [_ [_ [Hconsistent _]]].
  pose proof (canonical_at_mode_aliased _ _ _ _ _ _ _ _ _ Hconsistent
                Hcanonical) as Haliased.
  assert (Hknown : Typing_env.mem_simple None te canonical = true).
  { destruct (simple_equal canonical s) eqn:Hequal.
    - apply simple_equal_decides_equality in Hequal. subst canonical.
      exact Hmem.
    - assert (Hne : canonical <> s).
      { intros Heq. apply simple_equal_decides_equality in Heq.
        congruence. }
      destruct canonical as [x | sym | c]; [ | | reflexivity ].
      + exact (well_formed_mentioned_known te _ Hwf
                 (aliased_mentioned _ _ _ (Name_var x) Haliased Hne
                    eq_refl)).
      + exact (well_formed_mentioned_known te _ Hwf
                 (aliased_mentioned _ _ _ (Name_symbol sym) Haliased Hne
                    eq_refl)). }
  split; [ | exact Hknown ].
  destruct (mem_simple_of_some_kind te canonical Hknown) as [k' Hk'].
  rewrite (proj1 (proj2 Hkinded) canonical s k' k Haliased Hk' Hk) in Hk'.
  exact Hk'.
Qed.

Theorem model_type_simple_in_term_alias
    : Contract.law_type_simple_in_term_alias model_functions model_meaning.
Proof.
  intros te s canonical t Hfits Hterm. cbn in Hterm.
  destruct (Typing_env.type_simple_in_term_exn te (Some Name_mode.normal) s)
    as [ [r | ] | ] eqn:Hcall; try discriminate Hterm.
  injection Hterm as ->.
  revert Hcall. unfold Typing_env.type_simple_in_term_exn.
  destruct (match s with
            | Const const =>
              Some (type_for_const const, Binding_time.With_name_mode.consts)
            | Var x =>
              Typing_env.find_with_binding_time_and_mode te (Name_var x) None
            | Symbol sym =>
              Typing_env.find_with_binding_time_and_mode te (Name_symbol sym)
                None
            end) as [[ty' binding_time_and_mode] | ] eqn:Hfound;
    [ | discriminate ].
  destruct (Aliases.get_canonical_element_exn _ _ _ _ _ _ _) as [alias | ]
    eqn:Halias; [ | discriminate ].
  intros [= <- <-].
  exists (kind ty'). split; [ reflexivity | ].
  assert (Hs : simple_of_kind te s (kind ty')).
  { destruct s as [x | sym | c].
    - exact (found_of_kind te (Name_var x) ty' binding_time_and_mode Hfound).
    - exact (found_of_kind te (Name_symbol sym) ty' binding_time_and_mode
               Hfound).
    - injection Hfound as <- _. reflexivity. }
  destruct (canonical_element_kinded te s alias _ _ (kind ty') Hfits Hs
              Halias) as (Hkind & Hknown).
  destruct alias as [y | sym | c].
  - split; [ exact Hknown | exact Hkind ].
  - split; [ exact Hknown | exact Hkind ].
  - cbn. cbn in Hkind. rewrite <- Hkind. symmetry.
    apply kind_type_for_const.
Qed.

(* ======================================================================== *)
(* The calls that answer the environment unchanged                          *)
(* ======================================================================== *)

Theorem model_increment_scope
    : Contract.law_increment_scope model_functions model_meaning.
Proof.
  intros te te' Hfits Hcall. cbn in Hcall. injection Hcall as <-.
  destruct (increment_scope_kept te Hfits) as (Hfits' & Htypes & _ & _).
  split; [ exact Hfits' | ].
  split; [ intros n; split; intros Hn; exact Hn | ].
  split;
    [ intros n k; exact (increment_scope_simple_of_kind te (simple_of_name n) k)
    | ].
  split; [ intros x; split; intros Hx; exact Hx | ].
  split; [ exact Htypes | ].
  split;
    [
    | split;
      [ intros x; split; intros Hx; exact Hx
      | split;
        [ intros s1 s2;
          exact (HoldsAliased.increment_scope_holds_aliased te s1 s2)
        | split;
          [ split; intros Hplain; exact Hplain
          | intros x;
            exact (PassedOver.passed_kept_passed_over te _ x
                     (PassedOver.increment_scope_passed_kept te)) ] ] ] ].
  intros statics valuation.
  split; intros (Hadmits & Hvalid); (split; [ | exact Hvalid ]).
  - exact (proj1 (increment_scope_satisfied (fun _ => False) statics
                    valuation te) Hadmits).
  - exact (proj2 (increment_scope_satisfied (fun _ => False) statics
                    valuation te) Hadmits).
Qed.

Theorem model_bump_current_level_scope
    : Contract.law_bump_current_level_scope model_functions model_meaning.
Proof.
  intros te te' Hfits Hcall. cbn in Hcall. injection Hcall as <-.
  destruct (bump_current_level_scope_kept te Hfits)
    as (Hfits' & Htypes & _ & _).
  split; [ exact Hfits' | ].
  split; [ intros n; split; intros Hn; exact Hn | ].
  split; [ intros n k; split; intros Hk; exact Hk | ].
  split; [ intros x; split; intros Hx; exact Hx | ].
  split; [ exact Htypes | ].
  split;
    [
    | split;
      [ intros x; split; intros Hx; exact Hx
      | split;
        [ intros s1 s2;
          exact (HoldsAliased.bump_current_level_scope_holds_aliased te s1
                   s2)
        | split;
          [ split; intros Hplain; exact Hplain
          | intros x;
            exact (PassedOver.passed_kept_passed_over te _ x
                     (PassedOver.bump_current_level_scope_passed_kept te))
          ] ] ] ].
  intros statics valuation. split; intros Hadmits; exact Hadmits.
Qed.

Theorem model_with_code_age_relation
    : Contract.law_with_code_age_relation model_functions model_meaning.
Proof.
  intros te te' ages Hfits Hcall. cbn in Hcall. injection Hcall as <-.
  split; [ exact Hfits | ].
  split; [ intros n; split; intros Hn; exact Hn | ].
  split; [ intros n k; split; intros Hk; exact Hk | ].
  split; [ intros x; split; intros Hx; exact Hx | ].
  split; [ intros t Ht; exact Ht | ].
  split;
    [
    | split;
      [ intros x; split; intros Hx; exact Hx
      | split;
        [ intros s1 s2;
          exact (HoldsAliased.with_code_age_relation_holds_aliased te ages
                   s1 s2)
        | split;
          [ split; intros Hplain; exact Hplain
          | intros x;
            exact (PassedOver.passed_kept_passed_over te _ x
                     (PassedOver.with_code_age_relation_passed_kept te
                        ages)) ] ] ] ].
  intros statics valuation. split; intros Hadmits; exact Hadmits.
Qed.

Theorem model_this_naked_immediate
    : Contract.law_this_naked_immediate model_functions.
Proof.
  intros i t Ht. exact Ht.
Qed.

(* ======================================================================== *)
(* The names after a call                                                   *)
(* ======================================================================== *)

Theorem model_add_variable_names
    : Contract.law_add_variable_names model_functions model_meaning.
Proof.
  intros te te' x k Hadd. cbn in Hadd. injection Hadd as <-.
  split.
  - intros [y | sym] Hn; [ | right; exact Hn ].
    destruct (Pos.eq_dec y x) as [-> | Hne]; [ left; reflexivity | right ].
    change (Typing_env.mem None te (Name_var y) = true).
    rewrite <- (mem_add_variable_definition te x k Name_mode.normal y Hne).
    exact Hn.
  - intros n k' Hk'.
    destruct (proj1 (add_variable_definition_simple_of_kind te x k
                       Name_mode.normal (simple_of_name n) k') Hk')
      as [[Heq ->] | [_ Hbefore]]; [ left | right; exact Hbefore ].
    split; [ | reflexivity ].
    destruct n as [y | sym]; [ | discriminate Heq ].
    injection Heq as ->. reflexivity.
Qed.

Theorem model_add_equation_symbols
    : Contract.law_add_equation_symbols model_functions model_meaning.
Proof.
  intros te te' n t k Hfits Htype_fits Hkind Hkind_in Hadd sym Hsym.
  cbn in Hkind. injection Hkind as Hkind. subst k.
  cbn in Hadd.
  unfold Flambda2_types.add_equation, Meet_env.use_meet_env in Hadd.
  set (mh := Meet.meet_expanded_head join choices fuel) in *.
  destruct (Meet_env.add_equation (Meet_env.create te) n t mh)
    as [menv' | ] eqn:Hadd1; [ | discriminate Hadd ].
  cbn in Hadd. injection Hadd as <-.
  exact (kept_by_meet_symbols (Meet_env.create te) menv' sym
           (FlambdaMeetEnvProofs.add_equation_keeps mh (Meet_env.create te)
              menv' n t meet_keeps Hfits Htype_fits Hkind_in Hadd1)
           Hsym).
Qed.

Theorem model_meet_names
    : Contract.law_meet_names model_functions model_meaning.
Proof.
  intros te te' t1 t2 t Hfits Hfits1 Hfits2 Hanswer.
  destruct (meet_call te t1 t2 _ Hanswer) as (r & Hmeet & Hr).
  destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
  injection Hr as <- <-.
  set (mh := Meet.meet_expanded_head join choices fuel) in *.
  unfold Meet.meet in Hmeet. fold mh in Hmeet.
  destruct (Typing_env.is_bottom te); [ discriminate Hmeet | ].
  destruct (Meet_env.meet_type (Meet_env.create te) t1 t2 mh)
    as [ [ r0 | r menv' ] | ] eqn:Htype; try discriminate Hmeet.
  cbv beta iota zeta in Hmeet.
  destruct (is_obviously_bottom (extract_value r t1 t2));
    [ discriminate Hmeet | ].
  cbn in Hmeet. injection Hmeet as <- <-.
  destruct (meet_type_keeps mh (Meet_env.create te) menv' t1 t2 r meet_keeps
              Hfits Hfits1 Hfits2 Htype)
    as (Hkept & _ & _).
  split.
  - intros n k Hk. destruct Hkept as [[(_ & _ & _ & _ & Hkinds & _) _] _].
    exact (Hkinds (simple_of_name n) k Hk).
  - intros sym Hsym.
    exact (kept_by_meet_symbols (Meet_env.create te) menv' sym Hkept Hsym).
Qed.

Theorem model_add_get_tag_relation_symbols
    : Contract.law_add_get_tag_relation_symbols model_functions
        model_meaning.
Proof.
  intros te te' n scrutinee Hfits Hn Hkind Hscrutinee Hadd sym Hsym.
  exact (proj2 (proj2 (get_tag_relation_kept te te' n scrutinee Hfits Hn
                         Hkind Hscrutinee Hadd))
           sym Hsym).
Qed.

Theorem model_add_is_int_relation_symbols
    : Contract.law_add_is_int_relation_symbols model_functions
        model_meaning.
Proof.
  intros te te' n scrutinee Hfits Hn Hkind Hscrutinee Hadd sym Hsym.
  exact (proj2 (proj2 (is_int_relation_kept te te' n scrutinee Hfits Hn
                         Hkind Hscrutinee Hadd))
           sym Hsym).
Qed.

(* ======================================================================== *)
(* More of the typing environment                                           *)
(* ======================================================================== *)

Theorem model_add_definitions_of_params
    : Contract.law_add_definitions_of_params model_functions.
Proof.
  intros te te' params Hcall. cbn in Hcall. injection Hcall as <-.
  revert te. induction params as [ | [x k] params IH ]; intros te.
  - reflexivity.
  - exists (Typing_env.add_variable_definition te x k Name_mode.normal).
    split; [ reflexivity | ].
    exact (IH (Typing_env.add_variable_definition te x k Name_mode.normal)).
Qed.

Theorem model_find_params : Contract.law_find_params model_functions.
Proof.
  intros te params ts Hcall.
  change (all_some
            (map
               (fun param : variable * flambda_kind =>
                  Typing_env.find te (Name_var (fst param))
                    (Some (snd param)))
               params)
          = Some ts) in Hcall.
  revert ts Hcall. induction params as [ | param params IH ];
    intros ts Hcall.
  - injection Hcall as <-. constructor.
  - cbn [map all_some] in Hcall.
    destruct (Typing_env.find te (Name_var (fst param)) (Some (snd param)))
      as [t | ] eqn:Hfind; [ | discriminate Hcall ].
    destruct (all_some
                (map
                   (fun param : variable * flambda_kind =>
                      Typing_env.find te (Name_var (fst param))
                        (Some (snd param)))
                   params)) as [ts' | ] eqn:Hall; [ | discriminate Hcall ].
    cbn in Hcall. injection Hcall as <-.
    constructor; [ exact Hfind | exact (IH ts' eq_refl) ].
Qed.

Theorem model_add_env_extension_unrestricted
    : Contract.law_add_env_extension_unrestricted model_functions
        model_meaning.
Proof.
  intros te te' equations statics valuation Hfits Hequations Hvalid
    (Hadmits & _) Hcall.
  pose proof (steady_no_new_variable te te' Hfits
                (MeetEnvSteady.add_env_extension_steady join choices fuel
                   meet_steady_ te te' (Env_extension equations) Hcall))
    as Hnew.
  destruct (typing_env_functions_sound join choices fuel meet_keeps
              meet_sound_) as (_ & Hsound & _).
  assert (Hext_fits : env_extension_fits te (Env_extension equations)).
  { intros n ty Hlookup.
    destruct (Hequations n ty
                (keyed_lookup_in name_eqb name_eqb_eq n ty equations
                   Hlookup))
      as (Hn & (Hty & _) & _).
    split; [ exact Hn | exact Hty ]. }
  assert (Hext_satisfied :
    env_extension_satisfied statics valuation (Env_extension equations)).
  { apply (proj2 (keyed_for_all_bindings_lookup name name_eqb name_eqb_eq
                    flambda_type _ equations)).
    intros n ty Hlookup.
    destruct (Hequations n ty
                (keyed_lookup_in name_eqb name_eqb_eq n ty equations
                   Hlookup))
      as (_ & _ & v & Hvalue & Hv).
    exists v. split; [ exact Hvalue | exact Hv ]. }
  destruct (Hsound statics valuation te te' (Env_extension equations) Hfits
              Hext_fits Hvalid Hadmits Hext_satisfied Hcall)
    as (valuation' & Hextended & Hsatisfied & _).
  exists valuation'.
  split; [ exact Hextended | ]. split; [ exact (conj Hsatisfied Hvalid) | ].
  exact (valued_kept te te' statics valuation valuation' Hnew Hextended).
Qed.

Theorem model_add_env_extension_keeps
    : Contract.law_add_env_extension_keeps model_functions model_meaning.
Proof.
  intros te te' equations Hfits Hequations Hcall.
  change (Flambda2_types.add_env_extension join choices fuel te
            (Env_extension equations)
          = Some te') in Hcall.
  unfold Flambda2_types.add_env_extension, Meet_env.use_meet_env in Hcall.
  set (mh := Meet.meet_expanded_head join choices fuel) in *.
  destruct (Meet_env.add_env_extension (Meet_env.create te)
              (Env_extension equations) mh)
    as [menv' | ] eqn:Hadd; [ | discriminate Hcall ].
  cbn in Hcall. injection Hcall as <-.
  assert (Hext_fits : env_extension_fits te (Env_extension equations)).
  { intros n ty Hlookup.
    destruct (Hequations n ty
                (keyed_lookup_in name_eqb name_eqb_eq n ty equations
                   Hlookup))
      as (Hn & Hty & _).
    split; [ exact Hn | exact Hty ]. }
  assert (Hext_kinded :
    FlambdaMeetEnvSpec.env_extension_kinded te (Env_extension equations)).
  { intros n ty Hlookup.
    destruct (Hequations n ty
                (keyed_lookup_in name_eqb name_eqb_eq n ty equations
                   Hlookup))
      as (_ & _ & k & Hk & Hkind_in).
    cbn in Hk. injection Hk as <-. exact Hkind_in. }
  pose proof (FlambdaMeetEnvProofs.add_env_extension_keeps mh
                (Meet_env.create te) menv' (Env_extension equations)
                meet_keeps Hfits Hext_fits Hext_kinded Hadd) as Hkept.
  destruct (typing_env_kept_of_meet_env te menv' Hkept)
    as (Hfits' & _ & Hkinds & Hnames).
  split; [ exact Hfits' | ]. split; [ exact Hnames | ].
  split; [ intros n k Hk; exact (Hkinds (simple_of_name n) k Hk) | ].
  split;
    [ intros x; exact (kept_by_meet_in_terms (Meet_env.create te) menv' x
                         Hkept)
    | ].
  intros sym Hsym.
  exact (kept_by_meet_symbols (Meet_env.create te) menv' sym Hkept Hsym).
Qed.

Theorem model_add_env_extension_empty
    : Contract.law_add_env_extension_empty model_functions model_meaning.
Proof.
  intros te te' Hfits Hcall. cbn in Hcall.
  injection Hcall as <-.
  split; [ exact Hfits | ].
  split; [ intros n; split; intros Hn; exact Hn | ].
  split; [ intros n k; split; intros Hk; exact Hk | ].
  split; [ intros x; split; intros Hx; exact Hx | ].
  split; [ intros t Ht; exact Ht | ].
  split;
    [
    | split;
      [ intros x; split; intros Hx; exact Hx
      | split;
        [ intros s1 s2; split; intros Hequal; exact Hequal
        | split;
          [ split; intros Hplain; exact Hplain
          | intros x Hx; exact Hx ] ] ] ].
  intros statics valuation. split; intros Hadmits; exact Hadmits.
Qed.

Theorem model_get_canonical_simple
    : Contract.law_get_canonical_simple model_functions model_meaning.
Proof.
  intros te s canonical statics valuation (Hadmits & _) Hcall.
  exact (get_canonical_simple_satisfied (fun _ => False) statics valuation
           te (Some Name_mode.normal) None s canonical Hadmits Hcall).
Qed.

(* As [model_type_simple_in_term_in_terms]. *)
Theorem model_get_canonical_simple_in_terms
    : Contract.law_get_canonical_simple_in_terms model_functions
        model_meaning.
Proof.
  intros te s y Hcall.
  change (Typing_env.get_canonical_simple_exn te (Some Name_mode.normal)
            None s
          = Some (Some (Var y))) in Hcall.
  revert Hcall. unfold Typing_env.get_canonical_simple_exn.
  destruct (Typing_env.binding_time_and_mode_of_simple te s)
    as [found_of_s | ] eqn:Hfound; [ | discriminate ].
  cbn [option_map]. intros [= Halias].
  pose proof Halias as Hnormal.
  apply get_canonical_element_exn_normal in Hnormal.
  destruct Hnormal as [-> | [data [binding_time_and_mode' [Hlookup Hmode]]]].
  - unfold Typing_env.binding_time_and_mode_of_simple,
      Typing_env.binding_time_and_mode,
      Typing_env.find_with_binding_time_and_mode in Hfound.
    destruct (Typing_env.find_with_binding_time_and_mode' te (Name_var y)
                None) as [[ty0 found] | ] eqn:Hfound';
      [ | discriminate Hfound ].
    cbn in Hfound. injection Hfound as <-.
    assert (Hlookup :
      exists ty1 : flambda_type,
        Keyed.lookup name_eqb (Name_var y) (Typing_env.names_to_types te)
        = Some (ty1, found)).
    { revert Hfound'. unfold Typing_env.find_with_binding_time_and_mode'.
      destruct (Keyed.lookup name_eqb (Name_var y)
                  (Typing_env.names_to_types te)) as [[ty1 found1] | ];
        [ | discriminate ].
      destruct (Typing_env.check_optional_kind_matches ty1 None);
        [ | discriminate ].
      destruct (Typing_env.is_bottom te); intros [= _ <-]; exists ty1;
        reflexivity. }
    destruct Hlookup as [ty1 Hlookup].
    assert (Hmode :
      name_mode_at_least
        (Binding_time.With_name_mode.scoped_name_mode found
           (Typing_env.min_binding_time te))
        Name_mode.Normal).
    { apply canonical_at_mode_name_mode in Halias.
      destruct Halias as [[_ Hleast] | Hleast]; [ exact Hleast | ].
      unfold Aliases.compute_name_mode, Aliases.binding_time_and_name_mode
        in Hleast.
      rewrite Hlookup in Hleast. exact Hleast. }
    apply in_scope_in_terms_lookup. exists ty1, found.
    split; [ exact Hlookup | ].
    destruct Hmode as [c [Hcompare Hc]].
    destruct (Binding_time.With_name_mode.scoped_name_mode found
                (Typing_env.min_binding_time te));
      [ reflexivity | | ]; simpl in Hcompare; injection Hcompare as <-; lia.
  - apply in_scope_in_terms_lookup. exists data, binding_time_and_mode'.
    split; assumption.
Qed.

(* ======================================================================== *)
(* More of the join                                                         *)
(* ======================================================================== *)

Theorem model_created_in_terms_at_uses
    : Contract.law_created_in_terms_at_uses model_functions model_meaning.
Proof.
  intros fork te' use cut_after us id a created n k definitions y Hfit
    Hcall Hcreated Hin Hn Hs.
  pose proof (join_call fork te' cut_after us a Hcall) as Hjoin.
  destruct (inputs_of_fit fork cut_after us Hfit)
    as (Hinputs & Hkinded & Hagree & Hfits & Hotherwise).
  destruct Hfit as (_ & Hnodup & Huses).
  set (inputs := model_join_inputs fork cut_after us) in *.
  destruct (model_join_with_guarantees_on_inputs A join_choices join_depth
              join_fuel (Meet.meet_expanded_head join choices fuel)
              (model_avoid fork us) inputs te' a meet_keeps Hinputs Hkinded
              Hagree Hfits Hotherwise Hjoin)
    as (_ & _ & _ & _ & _ & Hnormal).
  destruct (created_found a created n k definitions Hcreated Hn)
    as (x & simples & _ & Hlookup & Hdefinitions).
  destruct (definitions_at_uses_found A (Analysis.external_ids a) simples
              definitions id (Var y) Hdefinitions Hs)
    as (index & Hid & Hfind).
  destruct (Hnormal x simples k index (Var y) Hlookup Hfind)
    as (_ & id' & use' & Hnth & Hid' & _ & Hmode).
  assert (Hsame : id' = id) by congruence. subst id'.
  pose proof (use_at_in fork cut_after us index id use' Hnth) as Hin'.
  assert (Huse : use' = use)
    by exact (second_determines_first us use' use id Hnodup Hin' Hin).
  subst use'. exact Hmode.
Qed.

Theorem model_join_names
    : Contract.law_join_names model_functions model_meaning.
Proof.
  intros fork te' cut_after us a Hfit Hcall.
  pose proof (join_call fork te' cut_after us a Hcall) as Hjoin.
  destruct (inputs_of_fit fork cut_after us Hfit)
    as (Hinputs & Hkinded & Hagree & Hfits & Hotherwise).
  set (inputs := model_join_inputs fork cut_after us) in *.
  destruct (model_join_with_guarantees_on_inputs A join_choices join_depth
              join_fuel (Meet.meet_expanded_head join choices fuel)
              (model_avoid fork us) inputs te' a meet_keeps Hinputs Hkinded
              Hagree Hfits Hotherwise Hjoin)
    as (_ & Hkeeps & Hintroduces & _).
  pose proof (join_with_extends (Meet.meet_expanded_head join choices fuel)
                (model_avoid fork us) inputs te' a meet_keeps Hinputs
                Hkinded Hagree Hfits Hotherwise Hjoin) as Hextends.
  split.
  - intros sym Hsym. destruct Hkeeps as (_ & Hsymbols & _).
    exact (eq_trans (eq_sym (Hsymbols sym)) Hsym).
  - intros x.
    change (in_scope_in_terms te' x <-> in_scope_in_terms fork x).
    unfold in_scope_in_terms.
    destruct (Typing_env.mem None fork (Name_var x)) eqn:Hknown.
    + destruct Hextends as (_ & _ & Hmin & _ & _ & Hnames).
      rewrite (keeps_names_mode fork te' (Some Name_mode.normal) x Hnames
                 Hmin Hknown).
      split; intros Hx; exact Hx.
    + rewrite (FlambdaMeetScopesProofs.unknown_not_in_terms fork x Hknown).
      split; [ | discriminate ].
      intros Hx. exfalso.
      destruct (Typing_env.mem None te' (Name_var x)) eqn:Hmem.
      * assert (Hnot : ~ knows (source inputs) x).
        { intros Hk.
          change (Typing_env.mem None fork (Name_var x) = true) in Hk.
          rewrite Hknown in Hk. discriminate Hk. }
        destruct (Hintroduces x Hmem Hnot) as (Hnot_terms & _).
        exact (Hnot_terms Hx).
      * rewrite (FlambdaMeetScopesProofs.unknown_not_in_terms te' x Hmem)
          in Hx.
        discriminate Hx.
Qed.

Theorem model_joinable_holds
    : Contract.law_joinable model_functions model_meaning.
Proof.
  intros fork use cut_after _ _ Hsymbols Hkinds.
  split; [ exact Hsymbols | ].
  intros n kind ty Hmem Hfind.
  assert (Hfork :
    Contract.kind_in model_meaning fork n kind).
  { destruct n as [x | sym]; cbn; exists ty; exact Hfind. }
  pose proof (Hkinds n kind Hmem Hfork) as Huse.
  destruct n as [x | sym]; exact Huse.
Qed.

(* A meet of types of two kinds does not answer in an environment that
   is not bottom ([meet_of_types_kinds], FlambdaMeetKeepsProofs.v). *)
Theorem model_meet_one_kind
    : Contract.law_meet_one_kind model_functions model_meaning.
Proof.
  intros te t1 t2 k1 k2 answer statics valuation Hadmits Hk1 Hk2 Hanswer.
  cbn in Hk1, Hk2. injection Hk1 as <-. injection Hk2 as <-.
  destruct Hadmits as ((Hnot_bottom & _) & _).
  destruct (meet_call te t1 t2 answer Hanswer) as (r & Hmeet & _).
  destruct (FlambdaKind.kind_eq_dec (kind t1) (kind t2)) as [Heq | Hne];
    [ exact Heq | ].
  rewrite (proj1 (meet_of_types_kinds join choices fuel) te t1 t2
             Hnot_bottom Hne)
    in Hmeet.
  discriminate Hmeet.
Qed.

(* The model's meet answers bottom in an environment that is bottom, so
   a meet that answers a type was in one that is not bottom
   ([meet_of_types_kinds], FlambdaMeetKeepsProofs.v). *)
Theorem model_meet_ok_one_kind
    : Contract.law_meet_ok_one_kind model_functions.
Proof.
  intros te te' t1 t2 t k1 k2 Hk1 Hk2 Hanswer.
  cbn in Hk1, Hk2. injection Hk1 as <-. injection Hk2 as <-.
  destruct (meet_call te t1 t2 _ Hanswer) as (r & Hmeet & Hr).
  destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
  destruct (Typing_env.is_bottom te) eqn:Hbottom.
  - rewrite (proj2 (meet_of_types_kinds join choices fuel) te t1 t2 Hbottom)
      in Hmeet.
    discriminate Hmeet.
  - destruct (FlambdaKind.kind_eq_dec (kind t1) (kind t2)) as [Heq | Hne];
      [ exact Heq | ].
    rewrite (proj1 (meet_of_types_kinds join choices fuel) te t1 t2 Hbottom
               Hne)
      in Hmeet.
    discriminate Hmeet.
Qed.

(* ======================================================================== *)
(* An equation on a new variable, and what is plain                         *)
(* ======================================================================== *)

(* An environment that has no new variable, in the contract's words. *)
Lemma no_new_variable_holds (te te' : Typing_env.t) :
  no_new_variable_b te te' = true ->
  Contract.no_new_variable model_functions model_meaning te te'.
Proof.
  intros Hnew. split; intros x Hx.
  - exact (no_new_variable te te' x Hnew Hx).
  - left. exact (no_new_variable te te' x Hnew Hx).
Qed.

Theorem model_new_variable_equation
    : Contract.law_new_variable_equation model_functions model_meaning.
Proof.
  intros te te1 te' x k t Hfits Hfresh Hx Htype Hkind Hadd.
  destruct (model_add_variable te te1 x k empty_static_env []
              (Value_const (Tagged_immediate 0%Z)) Hfits Hfresh Hx)
    as (Hfits1 & _ & Hx_kind & _).
  pose proof (steady_no_new_variable te1 te' Hfits1
                (MeetEnvSteady.add_equation_steady join choices fuel
                   meet_steady_ te1 te' (Name_var x) t Hadd))
    as Hnew.
  destruct (model_add_variable_names te te1 x k Hx) as (Honly & _).
  split.
  - intros [y | sym] Hn.
    + exact (Honly _ (no_new_variable te1 te' y Hnew Hn)).
    + exact (Honly _
               (model_add_equation_symbols te1 te' (Name_var x) t k Hfits1
                  Htype Hkind Hx_kind Hadd sym Hn)).
  - intros y Hy.
    destruct (Honly _ (no_new_variable te1 te' y Hnew Hy))
      as [Heq | Hbefore].
    + left. injection Heq as ->. reflexivity.
    + right. left. exact Hbefore.
Qed.

(* For this witness every environment is plain, and every type is plain
   and mild: its meet brings no variable in ([meet_steady]). *)
Theorem model_plain_mild
    : Contract.law_plain_mild model_functions model_meaning.
Proof. intros t _. exact I. Qed.

Theorem model_plain_creators
    : Contract.law_plain_creators model_functions model_meaning.
Proof. repeat (split; [ intros; exact I | ]). intros. exact I. Qed.

Theorem model_create_plain
    : Contract.law_create_plain model_functions model_meaning.
Proof. intros _ te _. exact I. Qed.

Theorem model_plain_env_kept
    : Contract.law_plain_env_kept model_functions model_meaning.
Proof. split; intros; exact I. Qed.

Theorem model_add_equation_plain
    : Contract.law_add_equation_plain model_functions model_meaning.
Proof.
  intros te te' n t k Hfits _ _ _ _ _ Hadd.
  split; [ | intros _; exact I ].
  exact (no_new_variable_holds te te'
           (steady_no_new_variable te te' Hfits
              (MeetEnvSteady.add_equation_steady join choices fuel
                 meet_steady_ te te' n t Hadd))).
Qed.

Theorem model_meet_plain
    : Contract.law_meet_plain model_functions model_meaning.
Proof.
  intros te te' t1 t2 t k Hfits _ _ _ _ _ _ Hanswer.
  destruct (meet_call te t1 t2 _ Hanswer) as (r & Hmeet & Hr).
  destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
  injection Hr as <- <-.
  split; [ | intros _ _; split; exact I ].
  exact (no_new_variable_holds te te''
           (steady_no_new_variable te te'' Hfits
              (MeetEnvSteady.meet_steady_of_types join choices fuel
                 meet_steady_ te te'' t1 t2 t' Hmeet))).
Qed.

Theorem model_meet_binder_states_nothing
    : Contract.law_meet_binder_states_nothing model_functions model_meaning.
Proof.
  intros te te' binder other t k Hfits _ _ _ _ _ [Hanswer | Hanswer].
  - destruct (meet_call te binder other _ Hanswer) as (r & Hmeet & Hr).
    destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
    injection Hr as <- <-.
    exact (no_new_variable_holds te te''
             (steady_no_new_variable te te'' Hfits
                (MeetEnvSteady.meet_steady_of_types join choices fuel
                   meet_steady_ te te'' binder other t' Hmeet))).
  - destruct (meet_call te other binder _ Hanswer) as (r & Hmeet & Hr).
    destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
    injection Hr as <- <-.
    exact (no_new_variable_holds te te''
             (steady_no_new_variable te te'' Hfits
                (MeetEnvSteady.meet_steady_of_types join choices fuel
                   meet_steady_ te te'' other binder t' Hmeet))).
Qed.

Theorem model_untyped_equation
    : Contract.law_untyped_equation model_functions model_meaning.
Proof.
  intros te te' x k t Hfits _ _ _ Hadd.
  exact (no_new_variable_holds te te'
           (steady_no_new_variable te te' Hfits
              (MeetEnvSteady.add_equation_steady join choices fuel
                 meet_steady_ te te' (Name_var x) t Hadd))).
Qed.

(* ======================================================================== *)
(* The shape of a tagged immediate, and [meet_shape]                        *)
(* ======================================================================== *)

(* The model's [meet_shape] answers what the model's meet answers, with
   the type dropped: both answer bottom for an environment that is
   marked bottom (FlambdaMeet.v). *)
Lemma meet_shape_is_meet (te : Typing_env.t) (t shape : flambda_type) :
  Meet.meet_shape join choices fuel te t shape
  = match Meet.meet join choices fuel te t shape with
    | Some (Or_bottom.Ok (_, te')) => Some (Or_bottom.Ok te')
    | Some Or_bottom.Bottom => Some Or_bottom.Bottom
    | None => None
    end.
Proof.
  unfold Meet.meet_shape.
  destruct (Typing_env.is_bottom te) eqn:Hbottom.
  - unfold Meet.meet. rewrite Hbottom. reflexivity.
  - destruct (Meet.meet join choices fuel te t shape)
      as [[[t' te'] | ] | ]; reflexivity.
Qed.

Theorem model_meet_shape : Contract.law_meet_shape model_functions.
Proof.
  intros te t shape.
  assert (Hcall : forall answer : Contract.or_bottom Typing_env.t,
            Contract.meet_shape model_functions te t shape answer ->
            option_map shape_answer_of
              (Meet.meet_shape join choices fuel te t shape)
            = Some answer)
    by (intros answer Hanswer; exact Hanswer).
  split.
  - intros te' Hanswer. apply Hcall in Hanswer.
    rewrite meet_shape_is_meet in Hanswer.
    change (exists t' : flambda_type,
              option_map answer_of (Meet.meet join choices fuel te t shape)
              = Some (Contract.Ok (t', te'))).
    destruct (Meet.meet join choices fuel te t shape)
      as [[[t' te''] | ] | ]; cbn in Hanswer; try discriminate Hanswer.
    injection Hanswer as <-. exists t'. reflexivity.
  - intros Hanswer. apply Hcall in Hanswer.
    rewrite meet_shape_is_meet in Hanswer.
    change (option_map answer_of (Meet.meet join choices fuel te t shape)
            = Some Contract.Bottom).
    destruct (Meet.meet join choices fuel te t shape)
      as [[[t' te''] | ] | ]; cbn in Hanswer; try discriminate Hanswer.
    reflexivity.
Qed.

Theorem model_tagged_immediate_alias_to
    : Contract.law_tagged_immediate_alias_to model_functions model_meaning.
Proof.
  intros u t statics valuation v Ht. cbn in Ht. injection Ht as <-.
  exact (tagged_immediate_alias_to_satisfied statics valuation v u).
Qed.

Theorem model_tagged_immediate_alias_to_kind
    : Contract.law_tagged_immediate_alias_to_kind model_functions.
Proof.
  intros u t k Ht Hk. cbn in Ht, Hk. injection Ht as <-.
  injection Hk as <-. reflexivity.
Qed.

(* The model's test of a type made by [tag_immediate]
   ([tag_immediate_fits], FlambdaMeetHeadsProofs.v): the type inside is
   of the kind of the naked immediates, and it may be given. *)
Theorem model_tagged_immediate_alias_to_usable
    : Contract.law_tagged_immediate_alias_to_usable model_functions
        model_meaning.
Proof.
  intros te u t statics valuation _ [Hknows Hkind] Ht. cbn in Ht.
  injection Ht as <-.
  split; [ | exact I ].
  unfold tagged_immediate_alias_to.
  apply (proj2 (FlambdaMeetHeadsProofs.tag_immediate_fits te _)).
  split; [ reflexivity | ].
  apply type_fits_alias; [ exact Hknows | exact Hkind ].
Qed.

Theorem model_tagged_immediate_alias_to_plain
    : Contract.law_tagged_immediate_alias_to_plain model_functions
        model_meaning.
Proof. intros u t _. exact I. Qed.

(* ----- [tag_immediate]. -------------------------------------------------- *)

(* A call of [tag_immediate] that returns was of a type of the kind of
   the naked immediates, and returns the model's type. *)
Lemma tag_immediate_call (t tagged : flambda_type) :
  Contract.tag_immediate model_functions t tagged ->
  kind t = Naked_number Kind_naked_immediate /\ tagged = tag_immediate t.
Proof.
  intros Ht. cbn in Ht.
  destruct (kind_eqb (kind t) (Naked_number Kind_naked_immediate)) eqn:Hkind;
    [ | discriminate Ht ].
  injection Ht as <-.
  split; [ | reflexivity ].
  exact (FlambdaMeetAliasUnknownProofs.kind_eqb_true _ _ Hkind).
Qed.

Theorem model_tag_immediate
    : Contract.law_tag_immediate model_functions model_meaning.
Proof.
  intros t tagged statics valuation v Ht.
  destruct (tag_immediate_call t tagged Ht) as [_ ->].
  exact (tag_immediate_satisfied statics valuation v t).
Qed.

Theorem model_tag_immediate_kind
    : Contract.law_tag_immediate_kind model_functions.
Proof.
  intros t tagged k Ht Hk.
  destruct (tag_immediate_call t tagged Ht) as [_ ->].
  cbn in Hk. injection Hk as <-. reflexivity.
Qed.

Theorem model_tag_immediate_usable
    : Contract.law_tag_immediate_usable model_functions model_meaning.
Proof.
  intros te t tagged statics valuation _ _ [Hfits _] Ht.
  destruct (tag_immediate_call t tagged Ht) as [Hkind ->].
  split; [ | exact I ].
  exact (proj2 (FlambdaMeetHeadsProofs.tag_immediate_fits te t)
           (conj Hkind Hfits)).
Qed.

Theorem model_tag_immediate_plain
    : Contract.law_tag_immediate_plain model_functions model_meaning.
Proof. intros k s t tagged _ _. exact I. Qed.

(* ----- [agree]. ---------------------------------------------------------- *)

(* For this witness every static environment agrees: the model has no
   other unit. So the witness is no evidence for this law. *)
Theorem model_agree_quiet
    : Contract.law_agree_quiet model_functions model_meaning.
Proof. intros _ statics. exact I. Qed.

(* ======================================================================== *)
(* What an environment holds equal                                          *)
(* ======================================================================== *)

Theorem model_equal_forces
    : Contract.law_equal_forces model_functions model_meaning.
Proof.
  intros te s1 s2 statics valuation Hequal (Hadmits & _).
  exact (HoldsAliased.holds_aliased_forces statics valuation te s1 s2 Hequal
           Hadmits).
Qed.

(* ======================================================================== *)
(* The meet with an alias type                                              *)
(* ======================================================================== *)

Lemma get_alias_opt_alias_type (k : flambda_kind) (s : simple) :
  get_alias_opt (alias_type_of k s) = Some s.
Proof. destruct k as [ | [] | | ]; reflexivity. Qed.

Lemma get_alias_opt_unknown_with_subkind (k : flambda_kind) :
  get_alias_opt (unknown_with_subkind k) = None.
Proof. destruct k as [ | [] | | ]; reflexivity. Qed.

(* Where the first type is not an alias and the second is, the type
   that [Meet_env.meet_type] answers is the second type. The model has
   the lemma for an alias on the left ([meet_type_alias_left],
   FlambdaMeetAliasUnknownProofs.v). *)
Lemma meet_type_alias_right (menv menv' : Meet_env.t)
    (t1 t2 : flambda_type) (mh : meet_expanded_head)
    (r : meet_return_value flambda_type) (s : simple) :
  get_alias_opt t1 = None ->
  get_alias_opt t2 = Some s ->
  Meet_env.meet_type menv t1 t2 mh = Some (Meet_result.Ok r menv') ->
  extract_value r t1 t2 = t2.
Proof.
  intros Hnone Halias Hmeet. unfold Meet_env.meet_type in Hmeet.
  destruct (Meet_env.meet menv t1 t2 mh) as [ [ r_bottom | r0 menv0 ] | ]
    eqn:Hmeet_env; [ discriminate Hmeet | | discriminate Hmeet ].
  assert (Hr0 : r0 = Right_input).
  { unfold Meet_env.meet in Hmeet_env. cbv zeta in Hmeet_env.
    destruct (negb (kind_eqb (kind t1) (kind t2)));
      [ discriminate Hmeet_env | ].
    destruct (Typing_env.get_alias_then_canonical_simple_exn
                (Meet_env.typing_env menv) (Some Name_mode.in_types) None t1)
      as [ simple1 | ] eqn:Hcanonical1; [ | discriminate Hmeet_env ].
    destruct (alias_then_canonical_cases _ _ _ Hcanonical1)
      as [ [_ ->] | (alias & Habsurd & _) ]; [ | congruence ].
    destruct (Typing_env.get_alias_then_canonical_simple_exn
                (Meet_env.typing_env menv) (Some Name_mode.in_types) None t2)
      as [ simple2 | ] eqn:Hcanonical2; [ | discriminate Hmeet_env ].
    destruct (alias_then_canonical_cases _ _ _ Hcanonical2)
      as [ [Habsurd _] | (alias & _ & ->) ]; [ congruence | ].
    cbv beta iota in Hmeet_env.
    repeat (match type of Hmeet_env with
            | context [ match ?x with _ => _ end ] =>
              destruct x; cbv beta iota in Hmeet_env;
              try discriminate Hmeet_env
            end).
    injection Hmeet_env as Hr _. symmetry. exact Hr. }
  subst r0. cbn in Hmeet. injection Hmeet as <- _. reflexivity.
Qed.

(* The type that the model's meet answers is [extract_value] of what
   [Meet_env.meet_type] answers. *)
Lemma meet_answer_type (te te' : Typing_env.t) (t1 t2 t : flambda_type) :
  Meet.meet join choices fuel te t1 t2 = Some (Or_bottom.Ok (t, te')) ->
  exists (r : meet_return_value flambda_type) (menv' : Meet_env.t),
    Meet_env.meet_type (Meet_env.create te) t1 t2
      (Meet.meet_expanded_head join choices fuel)
    = Some (Meet_result.Ok r menv')
    /\ t = extract_value r t1 t2.
Proof.
  unfold Meet.meet. intros Hmeet.
  destruct (Typing_env.is_bottom te); [ discriminate Hmeet | ].
  destruct (Meet_env.meet_type (Meet_env.create te) t1 t2
              (Meet.meet_expanded_head join choices fuel))
    as [ [ r0 | r menv' ] | ]; try discriminate Hmeet.
  cbv beta iota zeta in Hmeet.
  destruct (is_obviously_bottom (extract_value r t1 t2));
    [ discriminate Hmeet | ].
  cbn in Hmeet. injection Hmeet as <- _.
  exists r, menv'. split; reflexivity.
Qed.

Theorem model_meet_of_alias
    : Contract.law_meet_of_alias model_functions model_meaning.
Proof.
  intros te te' k a t1 t2 t _ _ Halias Hanswer.
  cbn in Halias. injection Halias as <-.
  destruct (meet_call te _ t2 _ Hanswer) as (r & Hmeet & Hr).
  destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
  injection Hr as <- <-.
  destruct (meet_answer_type te te'' _ t2 t' Hmeet)
    as (r & menv' & Htype & ->).
  exact (FlambdaMeetAliasUnknownProofs.meet_type_alias_left _ menv' _ t2 _ r
           a (get_alias_opt_alias_type k a) Htype).
Qed.

Theorem model_meet_with_alias
    : Contract.law_meet_with_alias model_functions model_meaning.
Proof.
  intros te te' w k k' ps a t1 t2 t _ _ Hbinder Halias Hanswer.
  cbn in Hbinder, Halias. injection Hbinder as <-. injection Halias as <-.
  destruct (meet_call te _ _ _ Hanswer) as (r & Hmeet & Hr).
  destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
  injection Hr as <- <-.
  destruct (meet_answer_type te te'' _ _ t' Hmeet)
    as (r & menv' & Htype & ->).
  exact (meet_type_alias_right _ menv' _ _ _ r a
           (get_alias_opt_unknown_with_subkind k)
           (get_alias_opt_alias_type k' a) Htype).
Qed.

(* ======================================================================== *)
(* The laws of an alias and of what is passed over, for a join inside the  *)
(* meet with which the meet keeps what is aliased and what is passed over  *)
(* ======================================================================== *)

Hypothesis meet_aliased_ : HoldsAliasedMeet.aliased_at_every_fuel join choices.
Hypothesis meet_passed_ : PassedOverMeet.passed_at_every_fuel join choices.

(* The witness does not use the premise on the classes. *)
Theorem model_alias_made
    : Contract.law_alias_made model_functions model_meaning.
Proof.
  intros te te' n a k t Hfits _ Halias Hadd.
  cbn in Halias. injection Halias as <-.
  exact (HoldsAliasedMeet.add_equation_alias_made join choices fuel
           meet_aliased_ te te' n k a (proj1 Hfits) Hadd).
Qed.

Theorem model_call_keeps_equal
    : Contract.law_call_keeps_equal model_functions model_meaning.
Proof.
  intros te0 te0' Hfits Hstep.
  pose proof (proj1 Hfits) as Hinvariant.
  destruct Hstep
    as [ te te' x k _ Hadd
       | te te' sym Hadd
       | te te' n t Hadd
       | te te' n scrutinee Hadd
       | te te' n scrutinee Hadd
       | te te' t1 t2 t Hcall
       | te te' equations Hcall
       | te te' cut_after us a _ Hcall ].
  - cbn in Hadd. injection Hadd as <-. intros s1 s2 Hequal.
    exact (proj2 (HoldsAliased.add_variable_definition_holds_aliased te x k
                    Name_mode.normal s1 s2) Hequal).
  - cbn in Hadd. injection Hadd as <-. intros s1 s2 Hequal.
    exact (proj2 (HoldsAliased.add_symbol_definition_holds_aliased te sym s1
                    s2) Hequal).
  - exact (HoldsAliasedMeet.add_equation_keeps_aliased join choices fuel
             meet_aliased_ te te' n t Hinvariant Hadd).
  - exact (HoldsAliasedMeet.add_get_tag_relation_keeps_aliased join choices
             fuel meet_aliased_ te te' n scrutinee Hinvariant Hadd).
  - exact (HoldsAliasedMeet.add_is_int_relation_keeps_aliased join choices
             fuel meet_aliased_ te te' n scrutinee Hinvariant Hadd).
  - destruct (meet_call te t1 t2 _ Hcall) as (r & Hmeet & Hr).
    destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
    injection Hr as <- <-.
    exact (HoldsAliasedMeet.meet_keeps_aliased join choices fuel
             meet_aliased_ te te'' t1 t2 t' Hinvariant Hmeet).
  - exact (HoldsAliasedMeet.add_env_extension_keeps_aliased join choices
             fuel meet_aliased_ te te' (Env_extension equations) Hinvariant
             Hcall).
  - exact (HoldsAliasedJoin.join_keeps_aliased join choices fuel
             meet_aliased_ A join_choices join_depth join_fuel
             (model_avoid te us) (model_join_inputs te cut_after us) te' a
             Hinvariant (join_call te te' cut_after us a Hcall)).
Qed.

(* ======================================================================== *)
(* A variable that is passed over, for choices that do not define a known  *)
(* variable again                                                           *)
(* ======================================================================== *)

Hypothesis defines_once_ : define_again choices = false.

(* A variable that the environment does not have, in the model's
   words. *)
Lemma not_known (te : Typing_env.t) (x : variable) :
  ~ Contract.knows model_meaning te (Name_var x) ->
  Typing_env.mem None te (Name_var x) = false.
Proof.
  intros Hfresh. destruct (Typing_env.mem None te (Name_var x)) eqn:Hmem;
    [ | reflexivity ].
  exfalso. exact (Hfresh Hmem).
Qed.

Theorem model_passed_over_made
    : Contract.law_passed_over_made model_functions model_meaning.
Proof.
  intros te te1 te2 s c t x k statics valuation Hfits Hadmits Hfresh Hterm
    Hkind Hx Hadd.
  cbn in Hkind. injection Hkind as <-.
  cbn in Hx. injection Hx as <-.
  assert (Hquery :
    Typing_env.type_simple_in_term_exn te (Some Name_mode.normal) s
    = Some (Some (t, c))).
  { cbn in Hterm.
    destruct (Typing_env.type_simple_in_term_exn te (Some Name_mode.normal)
                s)
      as [[r | ] | ]; try discriminate Hterm.
    injection Hterm as ->. reflexivity. }
  destruct Hadmits as ((Hnot_bottom & _) & _).
  exact (PassedOver.let_of_simple_made join choices fuel te te2 x
           Name_mode.normal s c t (proj1 Hfits)
           (proj2 (proj2 (proj2 (proj2 Hfits)))) Hnot_bottom
           (not_known te x Hfresh) Hquery Hadd).
Qed.

Theorem model_call_keeps_passed_over
    : Contract.law_call_keeps_passed_over model_functions model_meaning.
Proof.
  intros te0 te0' x0 Hfits Hstep.
  pose proof (proj1 Hfits) as Hinvariant.
  destruct Hstep
    as [ te te' x k Hfresh Hadd
       | te te' sym Hadd
       | te te' n t Hadd
       | te te' n scrutinee Hadd
       | te te' n scrutinee Hadd
       | te te' t1 t2 t Hcall
       | te te' equations Hcall
       | te te' cut_after us a Hfit Hcall ].
  - cbn in Hadd. injection Hadd as <-.
    exact (PassedOver.passed_kept_passed_over te _ x0
             (PassedOver.add_variable_definition_passed_kept te x k
                Name_mode.normal (not_known te x Hfresh))).
  - cbn in Hadd. injection Hadd as <-.
    exact (PassedOver.passed_kept_passed_over te _ x0
             (PassedOver.add_symbol_definition_passed_kept te sym)).
  - exact (PassedOverMeet.add_equation_keeps_passed_over join choices fuel
             defines_once_ meet_passed_ te te' n t x0 Hinvariant Hadd).
  - exact (PassedOverMeet.add_get_tag_relation_keeps_passed_over join
             choices fuel defines_once_ meet_passed_ te te' n scrutinee x0
             Hinvariant Hadd).
  - exact (PassedOverMeet.add_is_int_relation_keeps_passed_over join choices
             fuel defines_once_ meet_passed_ te te' n scrutinee x0
             Hinvariant Hadd).
  - destruct (meet_call te t1 t2 _ Hcall) as (r & Hmeet & Hr).
    destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
    injection Hr as <- <-.
    exact (PassedOverMeet.meet_keeps_passed_over join choices fuel
             defines_once_ meet_passed_ te te'' t1 t2 t' x0 Hinvariant
             Hmeet).
  - exact (PassedOverMeet.add_env_extension_keeps_passed_over join choices
             fuel defines_once_ meet_passed_ te te' (Env_extension equations)
             x0 Hinvariant Hcall).
  - destruct (inputs_of_fit te cut_after us Hfit)
      as (Hinputs & Hkinded & Hagree & _).
    exact (PassedOverJoin.join_keeps_passed_over join choices fuel
             defines_once_ meet_passed_ A join_choices join_depth join_fuel
             (model_avoid te us) (model_join_inputs te cut_after us) te' a
             x0 Hinputs Hkinded Hagree (join_call te te' cut_after us a
                                          Hcall)).
Qed.

Theorem model_passed_over_not_answered
    : Contract.law_passed_over_not_answered model_functions model_meaning.
Proof.
  intros te x Hfits Hpassed. split.
  - intros s c t Hterm.
    assert (Hquery :
      Typing_env.type_simple_in_term_exn te (Some Name_mode.normal) s
      = Some (Some (t, c))).
    { cbn in Hterm.
      destruct (Typing_env.type_simple_in_term_exn te
                  (Some Name_mode.normal) s)
        as [[r | ] | ]; try discriminate Hterm.
      injection Hterm as ->. reflexivity. }
    exact (PassedOver.passed_over_not_typed te x s c t (proj1 Hfits) Hpassed
             Hquery).
  - intros s c Hcanonical.
    exact (PassedOver.passed_over_not_canonical te x s c (proj1 Hfits)
             Hpassed Hcanonical).
Qed.

(* ======================================================================== *)
(* The range of the numbers                                                 *)
(* ======================================================================== *)

(* The two predicates of the witness (NumbersInRange.v), with a flag. A
   type may be stored if it is the unknown type or the bottom type of
   its kind, [any_tagged_immediate], a set of naked immediates in range
   with no relation to a name, the tagged immediates of such a set, or
   the type that [tag_immediate] makes of the alias type, at the kind
   of the naked immediates, of a simple in range;
   with the flag, also if it is the type that the model's binder gives
   for a value. The numbers of a type are in range if it may be stored,
   or it is an alias type of a simple in range. The numbers of an
   environment are in range if the constants that its aliases have for
   canonical elements are in range, each type that it answers for a
   name has its numbers in range, and each type that it answers for a
   canonical name may be stored. The last condition is narrow: it does
   not hold after an equation of a type that does not have the
   predicate of types, and not after the definition of a symbol. *)
Definition model_range_meaning_with (b : bool)
    : Contract.range_meaning model_functions :=
  Contract.Build_range_meaning model_functions
    (NumbersInRange.env_numbers_in_range b)
    (NumbersInRange.type_numbers_in_range b).

(* The predicates of the first record: without the flag. *)
Definition model_range_meaning : Contract.range_meaning model_functions :=
  model_range_meaning_with false.

(* Without the flag nothing is asked of the join. *)
Lemma no_flag_no_premise
    : false = true -> NumbersInRange.joins_two_of_nothing join.
Proof. intros Hflag. discriminate Hflag. Qed.

(* The laws of the first record, at the predicates with any flag. With
   the two predicates of the witness, the meet that an equation calls
   answers at once, or is a meet of two heads that NumbersInRange.v
   reads. One of them calls the join: the type that the binder gives
   for a value with itself, which is there only with the flag. So the
   law of an equation is for any join without the flag, and with the
   flag for a join that has [joins_two_of_nothing]. Its domain is not
   used. *)
Theorem model_range_create_with (b : bool)
    : Contract.law_range_create model_functions (model_range_meaning_with b).
Proof.
  intros te Hte. cbn in Hte. injection Hte as <-.
  exact (NumbersInRange.create_numbers_in_range b).
Qed.

Theorem model_range_add_variable_with (b : bool)
    : Contract.law_range_add_variable model_functions model_meaning
        (model_range_meaning_with b).
Proof.
  intros te te' x k _ _ Hrange Hadd. cbn in Hadd. injection Hadd as <-.
  exact (NumbersInRange.add_variable_definition_numbers_in_range b te x k
           Name_mode.normal Hrange).
Qed.

Theorem model_range_add_equation_with (b : bool)
    : (b = true -> NumbersInRange.joins_two_of_nothing join) ->
      Contract.law_range_add_equation model_functions model_meaning
        (model_range_meaning_with b).
Proof.
  intros Hjoins te te' n t Hfits _ _ Hrange Htype Hadd.
  destruct Hfits as (Hinvariant & _).
  destruct (proj1 (typing_env_well_formed_iff te) (proj1 Hinvariant))
    as [_ [_ [Hconsistent _]]].
  exact (NumbersInRange.add_equation_numbers_in_range b join choices fuel te
           te' n t Hjoins Hconsistent Hrange Htype Hadd).
Qed.

Theorem model_range_type_simple_in_term_with (b : bool)
    : Contract.law_range_type_simple_in_term model_functions model_meaning
        (model_range_meaning_with b).
Proof.
  intros te s c t _ Hrange Hterm Hs. cbn in Hterm.
  destruct (Typing_env.type_simple_in_term_exn te (Some Name_mode.normal) s)
    as [ [r | ] | ] eqn:Hcall; try discriminate Hterm.
  injection Hterm as ->.
  exact (NumbersInRange.type_simple_in_term_in_range b te
           (Some Name_mode.normal) s c t Hrange Hs Hcall).
Qed.

Theorem model_range_alias_type_of_with (b : bool)
    : Contract.law_range_alias_type_of model_functions
        (model_range_meaning_with b).
Proof.
  intros k s t Ht Hs. cbn in Ht. injection Ht as <-.
  exact (NumbersInRange.alias_type_of_numbers_in_range b k s Hs).
Qed.

Theorem model_range_get_canonical_simple_with (b : bool)
    : Contract.law_range_get_canonical_simple model_functions model_meaning
        (model_range_meaning_with b).
Proof.
  intros te s c _ Hrange Hcanonical Hs.
  exact (NumbersInRange.get_canonical_simple_in_range b te
           (Some Name_mode.normal) None s c Hrange Hs Hcanonical).
Qed.

Theorem model_range_unknown_with (b : bool)
    : Contract.law_range_unknown model_functions (model_range_meaning_with b).
Proof.
  intros k t Ht. cbn in Ht. injection Ht as <-.
  exact (NumbersInRange.unknown_numbers_in_range b k).
Qed.

Theorem model_range_bottom_with (b : bool)
    : Contract.law_range_bottom model_functions (model_range_meaning_with b).
Proof.
  intros k t Ht. cbn in Ht. injection Ht as <-.
  exact (NumbersInRange.bottom_numbers_in_range b k).
Qed.

Theorem model_range_unknown_with_subkind_with (b : bool)
    : Contract.law_range_unknown_with_subkind model_functions
        (model_range_meaning_with b).
Proof.
  intros w k ps t Hk Ht. cbn in Ht. injection Ht as <-.
  exact (NumbersInRange.unknown_with_subkind_numbers_in_range b k Hk).
Qed.

Theorem model_range_this_tagged_immediate_with (b : bool)
    : Contract.law_range_this_tagged_immediate model_functions
        (model_range_meaning_with b).
Proof.
  intros i t Ht Hi. cbn in Ht. injection Ht as <-.
  exact (NumbersInRange.this_tagged_immediate_numbers_in_range b i Hi).
Qed.

Theorem model_range_this_naked_immediate_with (b : bool)
    : Contract.law_range_this_naked_immediate model_functions
        (model_range_meaning_with b).
Proof.
  intros i t Ht Hi. cbn in Ht. injection Ht as <-.
  exact (NumbersInRange.this_naked_immediate_numbers_in_range b i Hi).
Qed.

Theorem model_range_any_tagged_immediate_with (b : bool)
    : Contract.law_range_any_tagged_immediate model_functions
        (model_range_meaning_with b).
Proof.
  intros t Ht. cbn in Ht. injection Ht as <-.
  exact (NumbersInRange.any_tagged_immediate_numbers_in_range b).
Qed.

Theorem model_range_these_naked_immediates_with (b : bool)
    : Contract.law_range_these_naked_immediates model_functions
        (model_range_meaning_with b).
Proof.
  intros imms t Ht Hrange. cbn in Ht. injection Ht as <-.
  exact (NumbersInRange.these_naked_immediates_numbers_in_range b imms
           Hrange).
Qed.

Theorem model_range_these_tagged_immediates_with (b : bool)
    : Contract.law_range_these_tagged_immediates model_functions
        (model_range_meaning_with b).
Proof.
  intros imms t Ht Hrange. cbn in Ht. injection Ht as <-.
  exact (NumbersInRange.these_tagged_immediates_numbers_in_range b imms
           Hrange).
Qed.

(* Each number of a set that a prover of the tagged immediates answers
   is in range. The provers call no meet and no join: the two laws are
   for any flag and any join. *)
Theorem model_range_meet_equals_tagged_immediates_with (b : bool)
    : Contract.law_range_meet_equals_tagged_immediates model_functions
        model_meaning (model_range_meaning_with b).
Proof.
  intros te t imms _ Hrange Htype Hcall i Hi. cbn in Hcall.
  destruct (Provers.meet_equals_tagged_immediates te t) as [[known | | ] | ]
    eqn:Hprover; cbn in Hcall; try discriminate Hcall.
  injection Hcall as ->.
  exact (NumbersInRange.meet_equals_tagged_immediates_in_range b te t imms
           Hrange Htype Hprover i Hi).
Qed.

Theorem model_range_prove_equals_tagged_immediates_with (b : bool)
    : Contract.law_range_prove_equals_tagged_immediates model_functions
        model_meaning (model_range_meaning_with b).
Proof.
  intros te t imms _ Hrange Htype Hcall i Hi. cbn in Hcall.
  destruct (Provers.prove_equals_tagged_immediates te t) as [[proved | ] | ]
    eqn:Hprover; cbn in Hcall; try discriminate Hcall.
  injection Hcall as ->.
  exact (NumbersInRange.prove_equals_tagged_immediates_in_range b te t imms
           Hrange Htype Hprover i Hi).
Qed.

(* The type that [tagged_immediate_alias_to] makes, and the type that
   [tag_immediate] makes of the alias type of a simple in range, may
   be stored. The model's [tag_immediate] answers for a type of the
   kind of the naked immediates only ([tag_immediate_call]). *)
Theorem model_range_tagged_immediate_alias_to_with (b : bool)
    : Contract.law_range_tagged_immediate_alias_to model_functions
        (model_range_meaning_with b).
Proof.
  intros u t Ht. cbn in Ht. injection Ht as <-.
  exact (NumbersInRange.tagged_immediate_alias_to_numbers_in_range b u).
Qed.

Theorem model_range_tag_immediate_with (b : bool)
    : Contract.law_range_tag_immediate model_functions
        (model_range_meaning_with b).
Proof.
  intros k s t tagged Halias Hs Htagged. cbn in Halias.
  injection Halias as <-.
  destruct (tag_immediate_call _ tagged Htagged) as [Hkind ->].
  rewrite kind_alias_type_of in Hkind. subst k.
  exact (NumbersInRange.tag_immediate_of_alias_numbers_in_range b s Hs).
Qed.

Theorem model_range_laws_with (b : bool)
    : (b = true -> NumbersInRange.joins_two_of_nothing join) ->
      Contract.range_laws model_functions model_meaning
        (model_range_meaning_with b).
Proof.
  intros Hjoins. split.
  - exact (model_range_create_with b).
  - exact (model_range_add_variable_with b).
  - exact (model_range_add_equation_with b Hjoins).
  - exact (model_range_type_simple_in_term_with b).
  - exact (model_range_alias_type_of_with b).
  - exact (model_range_get_canonical_simple_with b).
  - exact (model_range_unknown_with b).
  - exact (model_range_bottom_with b).
  - exact (model_range_unknown_with_subkind_with b).
  - exact (model_range_this_tagged_immediate_with b).
  - exact (model_range_this_naked_immediate_with b).
  - exact (model_range_any_tagged_immediate_with b).
  - exact (model_range_these_naked_immediates_with b).
  - exact (model_range_these_tagged_immediates_with b).
  - exact (model_range_meet_equals_tagged_immediates_with b).
  - exact (model_range_prove_equals_tagged_immediates_with b).
  - exact (model_range_tagged_immediate_alias_to_with b).
  - exact (model_range_tag_immediate_with b).
Qed.

(* The laws of the first record at the predicates without the flag, for
   any join, choices and fuel of the meet. *)
Theorem model_range_create
    : Contract.law_range_create model_functions model_range_meaning.
Proof. exact (model_range_create_with false). Qed.

Theorem model_range_add_variable
    : Contract.law_range_add_variable model_functions model_meaning
        model_range_meaning.
Proof. exact (model_range_add_variable_with false). Qed.

Theorem model_range_add_equation
    : Contract.law_range_add_equation model_functions model_meaning
        model_range_meaning.
Proof. exact (model_range_add_equation_with false no_flag_no_premise). Qed.

Theorem model_range_type_simple_in_term
    : Contract.law_range_type_simple_in_term model_functions model_meaning
        model_range_meaning.
Proof. exact (model_range_type_simple_in_term_with false). Qed.

Theorem model_range_alias_type_of
    : Contract.law_range_alias_type_of model_functions model_range_meaning.
Proof. exact (model_range_alias_type_of_with false). Qed.

Theorem model_range_get_canonical_simple
    : Contract.law_range_get_canonical_simple model_functions model_meaning
        model_range_meaning.
Proof. exact (model_range_get_canonical_simple_with false). Qed.

Theorem model_range_unknown
    : Contract.law_range_unknown model_functions model_range_meaning.
Proof. exact (model_range_unknown_with false). Qed.

Theorem model_range_bottom
    : Contract.law_range_bottom model_functions model_range_meaning.
Proof. exact (model_range_bottom_with false). Qed.

Theorem model_range_unknown_with_subkind
    : Contract.law_range_unknown_with_subkind model_functions
        model_range_meaning.
Proof. exact (model_range_unknown_with_subkind_with false). Qed.

Theorem model_range_this_tagged_immediate
    : Contract.law_range_this_tagged_immediate model_functions
        model_range_meaning.
Proof. exact (model_range_this_tagged_immediate_with false). Qed.

Theorem model_range_this_naked_immediate
    : Contract.law_range_this_naked_immediate model_functions
        model_range_meaning.
Proof. exact (model_range_this_naked_immediate_with false). Qed.

Theorem model_range_any_tagged_immediate
    : Contract.law_range_any_tagged_immediate model_functions
        model_range_meaning.
Proof. exact (model_range_any_tagged_immediate_with false). Qed.

Theorem model_range_these_naked_immediates
    : Contract.law_range_these_naked_immediates model_functions
        model_range_meaning.
Proof. exact (model_range_these_naked_immediates_with false). Qed.

Theorem model_range_these_tagged_immediates
    : Contract.law_range_these_tagged_immediates model_functions
        model_range_meaning.
Proof. exact (model_range_these_tagged_immediates_with false). Qed.

Theorem model_range_meet_equals_tagged_immediates
    : Contract.law_range_meet_equals_tagged_immediates model_functions
        model_meaning model_range_meaning.
Proof. exact (model_range_meet_equals_tagged_immediates_with false). Qed.

Theorem model_range_prove_equals_tagged_immediates
    : Contract.law_range_prove_equals_tagged_immediates model_functions
        model_meaning model_range_meaning.
Proof. exact (model_range_prove_equals_tagged_immediates_with false). Qed.

Theorem model_range_tagged_immediate_alias_to
    : Contract.law_range_tagged_immediate_alias_to model_functions
        model_range_meaning.
Proof. exact (model_range_tagged_immediate_alias_to_with false). Qed.

Theorem model_range_tag_immediate
    : Contract.law_range_tag_immediate model_functions model_range_meaning.
Proof. exact (model_range_tag_immediate_with false). Qed.

(* The model's library has the laws of the range, with these two
   predicates, for any join, choices and fuel of its meet. *)
Theorem model_range_laws
    : Contract.range_laws model_functions model_meaning model_range_meaning.
Proof. exact (model_range_laws_with false no_flag_no_premise). Qed.

(* ----- The second record. ------------------------------------------------ *)

(* A new scope, the scope of the current level raised, another code age
   relation, and the extension with no equation: the aliases and the
   types found are those of the first environment. *)
Theorem model_range_increment_scope (b : bool)
    : Contract.law_range_increment_scope model_functions model_meaning
        (model_range_meaning_with b).
Proof.
  intros te te' _ Hrange Hcall. cbn in Hcall. injection Hcall as <-.
  exact (NumbersInRange.increment_scope_numbers_in_range b te Hrange).
Qed.

Theorem model_range_bump_current_level_scope (b : bool)
    : Contract.law_range_bump_current_level_scope model_functions
        model_meaning (model_range_meaning_with b).
Proof.
  intros te te' _ Hrange Hcall. cbn in Hcall. injection Hcall as <-.
  exact (NumbersInRange.bump_current_level_scope_numbers_in_range b te
           Hrange).
Qed.

Theorem model_range_with_code_age_relation (b : bool)
    : Contract.law_range_with_code_age_relation model_functions
        model_meaning (model_range_meaning_with b).
Proof.
  intros te te' ages _ Hrange Hcall. cbn in Hcall. injection Hcall as <-.
  exact (NumbersInRange.with_code_age_relation_numbers_in_range b te ages
           Hrange).
Qed.

Theorem model_range_add_env_extension_empty (b : bool)
    : Contract.law_range_add_env_extension_empty model_functions
        model_meaning (model_range_meaning_with b).
Proof.
  intros te te' _ Hrange Hcall. cbn in Hcall. injection Hcall as <-.
  exact Hrange.
Qed.

(* The model's binder gives one type at the kind of values, whatever
   the binder states. With the flag that type may be stored. *)
Theorem model_range_unknown_with_subkind_value
    : Contract.law_range_unknown_with_subkind_value model_functions
        (model_range_meaning_with true).
Proof.
  intros w ps t Ht. cbn in Ht. injection Ht as <-.
  exact (NumbersInRange.binder_type_numbers_in_range true Value eq_refl).
Qed.

(* The meet of two types that have the predicate. *)
Theorem model_range_meet (b : bool)
    : (b = true -> NumbersInRange.joins_two_of_nothing join) ->
      Contract.law_range_meet model_functions model_meaning
        (model_range_meaning_with b).
Proof.
  intros Hjoins te te' t1 t2 t Hfits _ _ Hrange Ht1 Ht2 Hmeet.
  destruct (meet_call te t1 t2 _ Hmeet) as (r & Hcall & Hanswer).
  destruct r as [[t0 te0] | ]; cbn in Hanswer; [ | discriminate Hanswer ].
  injection Hanswer as <- <-.
  destruct Hfits as (Hinvariant & _).
  destruct (proj1 (typing_env_well_formed_iff te) (proj1 Hinvariant))
    as [_ [_ [Hconsistent _]]].
  exact (NumbersInRange.meet_numbers_in_range b join choices fuel te te0 t1
           t2 t0 Hjoins Hconsistent Hrange Ht1 Ht2 Hcall).
Qed.

Theorem model_range_find (b : bool)
    : Contract.law_range_find model_functions model_meaning
        (model_range_meaning_with b).
Proof.
  intros te n k t _ Hrange Hfind.
  exact (NumbersInRange.find_numbers_in_range b te n k t Hrange Hfind).
Qed.

(* The join of one use, of a fork and a use that have the invariant
   and whose numbers are in range. Of the invariant the proof uses
   that the aliases of the fork are consistent and that the levels of
   the use agree with its types. *)
Theorem model_range_join_one_use_no_domain (b : bool)
    : (b = true -> NumbersInRange.joins_two_of_nothing join) ->
      Contract.law_range_join_one_use_no_domain model_functions
        model_meaning (model_range_meaning_with b).
Proof.
  intros Hjoins fork te' use context id a Hfork Huse Hrange_fork Hrange_use
    Hcall.
  apply join_call in Hcall.
  destruct Hfork as (Hinvariant & _).
  destruct (proj1 (typing_env_well_formed_iff fork) (proj1 Hinvariant))
    as [_ [_ [Hconsistent _]]].
  destruct Huse as (Hinvariant_use & _).
  exact (RangeJoinOneUse.model_join_one_use_numbers_in_range b join choices
           fuel A join_choices join_depth join_fuel _ context fork use te' id
           a Hjoins Hconsistent (proj2 Hinvariant_use) Hrange_fork Hrange_use
           Hcall).
Qed.

(* The model's library has the laws of the second record of the range,
   at the predicates with the flag, for any choices and fuel of its
   meet, and for a join inside the meet that answers the typing
   environment that it was given where it is given two environments to
   which nothing was added. *)
Theorem model_second_range_laws
    : NumbersInRange.joins_two_of_nothing join ->
      Contract.second_range_laws model_functions model_meaning
        (model_range_meaning_with true).
Proof.
  intros Hjoins. split.
  - exact (model_range_laws_with true (fun _ => Hjoins)).
  - exact (model_range_increment_scope true).
  - exact (model_range_bump_current_level_scope true).
  - exact (model_range_with_code_age_relation true).
  - exact (model_range_add_env_extension_empty true).
  - exact model_range_unknown_with_subkind_value.
  - exact (model_range_meet true (fun _ => Hjoins)).
  - exact (model_range_find true).
  - exact (model_range_join_one_use_no_domain true (fun _ => Hjoins)).
Qed.

End Model.

(* ======================================================================== *)
(* The witness                                                              *)
(* ======================================================================== *)

(* The model's meet of expanded types brings no variable in, for every
   join inside the meet that answers the environment that it is given.
   The step is [meet_expanded_head_step_steady] (MeetStepSteady.v); the
   functions of the meet's environment and the induction on the fuel are
   in MeetEnvSteady.v. *)
Theorem meet_expanded_head_is_steady
    : MeetSteadyInterface1.meet_expanded_head_steady_statement.
Proof.
  exact (MeetEnvSteady.meet_expanded_head_steady_of_step
           (MeetStepSteady.meet_expanded_head_step_steady
              MeetEnvSteady.steady_refl MeetEnvSteady.steady_trans
              MeetEnvSteady.increment_scope_steady
              MeetEnvSteady.cut_variables_known
              MeetEnvSteady.add_definition_steady
              MeetEnvSteady.meet_env_functions_steady)).
Qed.

(* The join that forgets answers the environment that it is given. *)
Lemma forgetful_join_answers_its_env
    : MeetSteadyInterface1.join_answers_its_env forgetful_join.
Proof.
  intros mh cut_after initial_env result initial_tenv scoped_envs Hjoin.
  injection Hjoin as <-. reflexivity.
Qed.

(* Under the three contracts of its meet of expanded types, and where
   the meet keeps what is aliased and what is passed over at every
   fuel, the model's library has the laws of the three records, for
   choices that do not define a known variable again: the laws in
   their domains, from the laws with no domain. *)
Theorem model_laws_under_contracts (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (target_width : Contract.width) :
  meet_expanded_head_keeps (Meet.meet_expanded_head join choices fuel) ->
  meet_expanded_head_sound (Meet.meet_expanded_head join choices fuel) ->
  MeetSteadyInterface1.meet_steady
    (Meet.meet_expanded_head join choices fuel) ->
  HoldsAliasedMeet.aliased_at_every_fuel join choices ->
  PassedOverMeet.passed_at_every_fuel join choices ->
  define_again choices = false ->
  Contract.first_slice
    (model_functions join choices fuel A join_choices join_depth join_fuel
       target_width)
    (model_meaning join choices fuel A join_choices join_depth join_fuel
       target_width)
  /\ Contract.join_slice
       (model_functions join choices fuel A join_choices join_depth join_fuel
          target_width)
       (model_meaning join choices fuel A join_choices join_depth join_fuel
          target_width)
  /\ Contract.unrestricted_slice
       (model_functions join choices fuel A join_choices join_depth join_fuel
          target_width)
       (model_meaning join choices fuel A join_choices join_depth join_fuel
          target_width).
Proof.
  intros Hk Hs Hst Haliased Hpassed Honce.
  assert (Hmeet :
    Contract.law_meet_unrestricted
      (model_functions join choices fuel A join_choices join_depth join_fuel
         target_width)
      (model_meaning join choices fuel A join_choices join_depth join_fuel
         target_width))
    by exact (model_meet_unrestricted join choices fuel A join_choices
                join_depth join_fuel target_width Hk Hs Hst).
  split; [ | split ].
  - constructor.
    + apply model_start.
    + apply model_create_returns.
    + apply model_unknown_returns.
    + apply model_create.
    + apply model_unknown.
    + apply model_bottom.
    + apply model_alias_type_of.
    + apply model_this_tagged_immediate.
    + apply model_creators_usable.
    + apply model_kind.
    + apply model_kind_determined.
    + apply model_creators_kind.
    + apply model_add_variable.
    + apply model_mem.
    + apply model_find.
    + apply model_find_fits.
    + apply model_find_kind.
    + apply model_type_simple_in_term.
    + exact (Contract.add_equation_of_unrestricted _ _
               (model_add_equation_unrestricted join choices fuel A
                  join_choices join_depth join_fuel target_width Hk Hs
                  Hst)).
    + exact (model_add_equation_keeps join choices fuel A join_choices
               join_depth join_fuel target_width Hk).
    + exact (model_add_get_tag_relation_keeps join choices fuel A
               join_choices join_depth join_fuel target_width Hk).
    + exact (model_add_is_int_relation_keeps join choices fuel A
               join_choices join_depth join_fuel target_width Hk).
    + exact (Contract.meet_of_unrestricted _ _ Hmeet).
    + exact (Contract.meet_bottom_of_meet _ _
               (Contract.meet_of_unrestricted _ _ Hmeet)).
    + exact (model_meet_keeps join choices fuel A join_choices join_depth
               join_fuel target_width Hk Hs).
    + apply model_prove_equals_tagged_immediates.
    + apply model_meet_equals_tagged_immediates.
    + apply model_these_tagged_immediates.
    + apply model_any_tagged_immediate.
    + apply model_these_naked_immediates.
    + apply model_unknown_with_subkind.
    + apply model_more_creators_usable.
    + apply model_more_creators_kind.
    + apply model_arity_of_list.
    + apply model_add_symbol_definition.
    + apply model_machine_width.
    + apply model_admits_valid_statics.
    + apply model_in_terms_known.
    + apply model_create_in_terms.
    + apply model_add_variable_in_terms.
    + apply model_add_symbol_definition_in_terms.
    + exact (model_add_equation_in_terms join choices fuel A join_choices
               join_depth join_fuel target_width Hk).
    + exact (model_add_get_tag_relation_in_terms join choices fuel A
               join_choices join_depth join_fuel target_width Hk).
    + exact (model_add_is_int_relation_in_terms join choices fuel A
               join_choices join_depth join_fuel target_width Hk).
    + exact (model_meet_in_terms join choices fuel A join_choices join_depth
               join_fuel target_width Hk).
    + apply model_type_simple_in_term_in_terms.
    + apply model_admits_extended.
    + apply model_stored_known.
    + apply model_create_no_variable.
    + apply model_add_variable_stores.
    + apply model_add_symbol_definition_stores.
    + exact (model_add_env_extension_empty join choices fuel A join_choices
               join_depth join_fuel target_width).
    + apply model_type_simple_in_term_alias.
    + apply model_this_naked_immediate.
    + apply model_add_variable_names.
    + exact (model_add_equation_symbols join choices fuel A join_choices
               join_depth join_fuel target_width Hk).
    + exact (model_add_get_tag_relation_symbols join choices fuel A
               join_choices join_depth join_fuel target_width Hk).
    + exact (model_add_is_int_relation_symbols join choices fuel A
               join_choices join_depth join_fuel target_width Hk).
    + exact (model_meet_names join choices fuel A join_choices join_depth
               join_fuel target_width Hk).
    + apply model_increment_scope.
    + apply model_bump_current_level_scope.
    + apply model_with_code_age_relation.
    + apply model_add_definitions_of_params.
    + apply model_find_params.
    + exact (Contract.add_env_extension_of_unrestricted _ _
               (model_add_env_extension_unrestricted join choices fuel A
                  join_choices join_depth join_fuel target_width Hk Hs
                  Hst)).
    + exact (model_add_env_extension_keeps join choices fuel A join_choices
               join_depth join_fuel target_width Hk).
    + apply model_get_canonical_simple.
    + apply model_get_canonical_simple_in_terms.
    + apply model_in_terms_stored.
    + apply model_meet_of_alias.
    + apply model_meet_with_alias.
    + apply model_equal_forces.
    + exact (model_alias_made join choices fuel A join_choices join_depth
               join_fuel target_width Haliased).
    + exact (model_call_keeps_equal join choices fuel A join_choices
               join_depth join_fuel target_width Haliased).
    + exact (model_new_variable_equation join choices fuel A join_choices
               join_depth join_fuel target_width Hk Hst).
    + apply model_plain_mild.
    + apply model_plain_creators.
    + apply model_create_plain.
    + apply model_plain_env_kept.
    + exact (model_add_equation_plain join choices fuel A join_choices
               join_depth join_fuel target_width Hst).
    + exact (model_meet_plain join choices fuel A join_choices join_depth
               join_fuel target_width Hst).
    + exact (model_meet_binder_states_nothing join choices fuel A
               join_choices join_depth join_fuel target_width Hst).
    + exact (model_untyped_equation join choices fuel A join_choices
               join_depth join_fuel target_width Hst).
    + apply model_passed_over_made.
    + exact (model_call_keeps_passed_over join choices fuel A join_choices
               join_depth join_fuel target_width Hpassed Honce).
    + apply model_passed_over_not_answered.
    + apply model_meet_one_kind.
    + apply model_meet_ok_one_kind.
    + apply model_kind_returns.
    + apply model_machine_width_returns.
    + apply model_create_at.
    + apply model_create_at_width.
    + apply model_untyped_alone.
    + apply model_find_kind_stored.
    + apply model_meet_shape.
    + apply model_tagged_immediate_alias_to.
    + apply model_tagged_immediate_alias_to_kind.
    + apply model_tagged_immediate_alias_to_usable.
    + apply model_tagged_immediate_alias_to_plain.
    + apply model_tag_immediate.
    + apply model_tag_immediate_kind.
    + apply model_tag_immediate_usable.
    + apply model_tag_immediate_plain.
    + apply model_agree_quiet.
  - constructor.
    + apply model_join_answers_analysis.
    + exact (Contract.join_of_unrestricted _ _
               (model_join_unrestricted join choices fuel A join_choices
                  join_depth join_fuel target_width Hk Hs Hst)).
    + exact (model_join_keeps join choices fuel A join_choices join_depth
               join_fuel target_width Hk).
    + exact (model_created_defined_at_uses join choices fuel A join_choices
               join_depth join_fuel target_width Hk).
    + exact (model_created_in_terms_at_uses join choices fuel A join_choices
               join_depth join_fuel target_width Hk).
    + exact (model_join_names join choices fuel A join_choices join_depth
               join_fuel target_width Hk).
    + apply model_joinable_holds.
    + apply model_kept_defined_at_one_use.
    + apply model_one_use_reports_nothing.
    + exact (model_join_one_use_variables join choices fuel A join_choices
               join_depth join_fuel target_width Hst).
    + apply model_join_one_use_plain.
  - constructor.
    + exact (model_add_equation_unrestricted join choices fuel A join_choices
               join_depth join_fuel target_width Hk Hs Hst).
    + exact Hmeet.
    + exact (Contract.meet_bottom_of_meet_unrestricted _ _ Hmeet).
    + exact (model_add_env_extension_unrestricted join choices fuel A
               join_choices join_depth join_fuel target_width Hk Hs Hst).
    + exact (model_join_unrestricted join choices fuel A join_choices
               join_depth join_fuel target_width Hk Hs Hst).
    + exact (model_add_get_tag_relation join choices fuel A join_choices
               join_depth join_fuel target_width Hk Hs Hst).
    + exact (model_add_is_int_relation join choices fuel A join_choices
               join_depth join_fuel target_width Hk Hs Hst).
Qed.

(* So the model's library is a witness that has the laws with no domain
   besides, and a witness. *)
Theorem model_is_an_unrestricted_witness_under_contracts
    (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (join_fuel : fuels) (target_width : Contract.width) :
  meet_expanded_head_keeps (Meet.meet_expanded_head join choices fuel) ->
  meet_expanded_head_sound (Meet.meet_expanded_head join choices fuel) ->
  MeetSteadyInterface1.meet_steady
    (Meet.meet_expanded_head join choices fuel) ->
  HoldsAliasedMeet.aliased_at_every_fuel join choices ->
  PassedOverMeet.passed_at_every_fuel join choices ->
  define_again choices = false ->
  Contract.unrestricted_witness
    (model_implementation join choices fuel A join_choices join_depth
       join_fuel target_width).
Proof.
  intros Hk Hs Hst Haliased Hpassed Honce.
  exists (model_meaning join choices fuel A join_choices join_depth
            join_fuel target_width).
  exact (model_laws_under_contracts join choices fuel A join_choices
           join_depth join_fuel target_width Hk Hs Hst Haliased Hpassed
           Honce).
Qed.

Theorem model_is_a_witness_under_contracts (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (target_width : Contract.width) :
  meet_expanded_head_keeps (Meet.meet_expanded_head join choices fuel) ->
  meet_expanded_head_sound (Meet.meet_expanded_head join choices fuel) ->
  MeetSteadyInterface1.meet_steady
    (Meet.meet_expanded_head join choices fuel) ->
  HoldsAliasedMeet.aliased_at_every_fuel join choices ->
  PassedOverMeet.passed_at_every_fuel join choices ->
  define_again choices = false ->
  Contract.witness
    (model_implementation join choices fuel A join_choices join_depth
       join_fuel target_width).
Proof.
  intros Hk Hs Hst Haliased Hpassed Honce.
  exact (Contract.unrestricted_witness_is_a_witness _
           (model_is_an_unrestricted_witness_under_contracts join choices
              fuel A join_choices join_depth join_fuel target_width Hk Hs
              Hst Haliased Hpassed Honce)).
Qed.

Section Forgetful.

Variable fuel : nat.
Variable A : Type.
Variable join_choices : Join_env.choices.
Variable join_depth : nat.
Variable join_fuel : fuels.
Variable target_width : Contract.width.

(* The model's library with, inside the meet, the join that forgets and
   the repaired choices, and at a join point the model's n-way join over
   the meet of expanded types of that meet. *)
Definition forgetful_implementation : Contract.implementation model_calls :=
  model_implementation forgetful_join repaired_choices fuel A join_choices
    join_depth join_fuel target_width.

Definition forgetful_functions : Contract.functions :=
  Contract.graph forgetful_implementation.

Definition forgetful_meaning : Contract.meaning forgetful_functions :=
  model_meaning forgetful_join repaired_choices fuel A join_choices
    join_depth join_fuel target_width.

(* The width of that witness is the width that it was made at. *)
Lemma forgetful_target_width
    : Contract.target_width forgetful_meaning = target_width.
Proof. reflexivity. Qed.

(* The model's library, with these parameters of its meet, has the laws
   of the three records, for every fuel of the meet, every type of
   identifiers of uses, and every test for recovering relations, depth
   and fuel of the join. *)
Theorem forgetful_laws
    : Contract.first_slice forgetful_functions forgetful_meaning
      /\ Contract.join_slice forgetful_functions forgetful_meaning
      /\ Contract.unrestricted_slice forgetful_functions forgetful_meaning.
Proof.
  destruct (meet_with_forgetful_join_has_contracts fuel) as (Hk & Hs).
  exact (model_laws_under_contracts forgetful_join repaired_choices fuel A
           join_choices join_depth join_fuel target_width Hk Hs
           (meet_expanded_head_is_steady forgetful_join repaired_choices fuel
              forgetful_join_answers_its_env)
           (HoldsAliasedMeet.answering_join_keeps_aliased forgetful_join
              repaired_choices forgetful_join_answers_its_env)
           (PassedOverMeet.answering_join_keeps_passed forgetful_join
              repaired_choices eq_refl forgetful_join_answers_its_env)
           eq_refl).
Qed.

(* The laws in their domains, of the meaning of this file. *)
Theorem forgetful_slices
    : Contract.first_slice forgetful_functions forgetful_meaning
      /\ Contract.join_slice forgetful_functions forgetful_meaning.
Proof.
  destruct forgetful_laws as (Hfirst & Hjoin & _).
  exact (conj Hfirst Hjoin).
Qed.

(* The guarded records, which are the contract. The witness has each
   of the six laws with no premise on the resolver. *)
Theorem forgetful_guarded_slices
    : Contract.guarded_first_slice forgetful_functions forgetful_meaning
      /\ Contract.guarded_join_slice forgetful_functions forgetful_meaning.
Proof.
  destruct forgetful_slices as (Hfirst & Hjoin).
  exact (conj (Contract.guarded_of_first_slice _ _ Hfirst)
           (Contract.guarded_of_join_slice _ _ Hjoin)).
Qed.

(* The meaning of the witness has the premise of the six guarded laws:
   the model has no resolver. *)
Lemma model_resolves_nothing : Contract.resolves_nothing forgetful_meaning.
Proof. exact I. Qed.

(* The laws with no domain, of the meaning of this file. *)
Theorem forgetful_unrestricted
    : Contract.unrestricted_slice forgetful_functions forgetful_meaning.
Proof. exact (proj2 (proj2 forgetful_laws)). Qed.

(* So it is a witness of the contract, and a witness that has the laws
   with no domain besides. *)
Theorem model_is_an_unrestricted_witness
    : Contract.unrestricted_witness forgetful_implementation.
Proof. exists forgetful_meaning. exact forgetful_laws. Qed.

Theorem model_is_a_witness : Contract.witness forgetful_implementation.
Proof.
  exact (Contract.unrestricted_witness_is_a_witness _
           model_is_an_unrestricted_witness).
Qed.

(* It is a witness of the contract of the guarded records. *)
Theorem model_is_a_guarded_witness
    : Contract.guarded_witness forgetful_implementation.
Proof. exact (Contract.witness_is_guarded _ model_is_a_witness). Qed.

(* The witness has the laws of the first class. *)
Theorem model_has_the_first_class
    : Contract.first_class_slice forgetful_functions forgetful_meaning.
Proof.
  exact (Contract.first_class_of_first_slice forgetful_functions
           forgetful_meaning (proj1 forgetful_slices)).
Qed.

(* And the guarded record of the first class. *)
Theorem model_has_the_guarded_first_class
    : Contract.guarded_first_class_slice forgetful_functions
        forgetful_meaning.
Proof.
  exact (Contract.guarded_of_first_class_slice _ _
           model_has_the_first_class).
Qed.

(* The resolver of an environment, for the witness, and its laws. *)
Definition forgetful_resolver_meaning
    : Contract.resolver_meaning forgetful_functions :=
  model_resolver_meaning forgetful_join repaired_choices fuel A join_choices
    join_depth join_fuel target_width.

Theorem model_has_the_quiet_slice
    : Contract.quiet_slice forgetful_functions forgetful_meaning
        forgetful_resolver_meaning.
Proof.
  exact (model_quiet_slice forgetful_join repaired_choices fuel A
           join_choices join_depth join_fuel target_width).
Qed.

(* The witness has the laws of the second class. *)
Theorem model_has_the_second_class
    : Contract.second_class_slice forgetful_functions forgetful_meaning.
Proof.
  exact (Contract.second_class_of_slices forgetful_functions
           forgetful_meaning (proj1 forgetful_slices)
           (proj2 forgetful_slices)).
Qed.

(* And the guarded record of the second class. *)
Theorem model_has_the_guarded_second_class
    : Contract.guarded_second_class_slice forgetful_functions
        forgetful_meaning.
Proof.
  exact (Contract.guarded_of_second_class_slice _ _
           model_has_the_second_class).
Qed.

(* The two predicates of the range, of the witness. *)
Definition forgetful_range_meaning
    : Contract.range_meaning forgetful_functions :=
  model_range_meaning forgetful_join repaired_choices fuel A join_choices
    join_depth join_fuel target_width.

(* The witness has the laws of the range. *)
Theorem model_has_the_range_laws
    : Contract.range_laws forgetful_functions forgetful_meaning
        forgetful_range_meaning.
Proof.
  exact (model_range_laws forgetful_join repaired_choices fuel A
           join_choices join_depth join_fuel target_width).
Qed.

(* The join that forgets answers the environment that it is given, so
   it has the premise of the second record. *)
Lemma forgetful_join_joins_two_of_nothing
    : NumbersInRange.joins_two_of_nothing forgetful_join.
Proof.
  intros mh env result Hjoin. injection Hjoin as <-. reflexivity.
Qed.

(* The two predicates of the second record of the range, of the
   witness: those with the flag. *)
Definition forgetful_second_range_meaning
    : Contract.range_meaning forgetful_functions :=
  model_range_meaning_with forgetful_join repaired_choices fuel A
    join_choices join_depth join_fuel target_width true.

(* The witness has the laws of the second record of the range. *)
Theorem model_has_the_second_range_laws
    : Contract.second_range_laws forgetful_functions forgetful_meaning
        forgetful_second_range_meaning.
Proof.
  exact (model_second_range_laws forgetful_join repaired_choices fuel A
           join_choices join_depth join_fuel target_width
           forgetful_join_joins_two_of_nothing).
Qed.

(* Every static environment agrees, so the witness admits the empty
   valuation, in the environment that [create] returns, under every valid
   static environment. *)
Theorem model_admits_the_start (statics : static_env) :
  statics_valid statics ->
  exists te : Typing_env.t,
    Contract.create forgetful_functions te
    /\ typing_env_satisfied_strictly statics [] te.
Proof.
  intros Hvalid.
  destruct (Contract.something_is_admitted forgetful_functions
              forgetful_meaning (proj1 forgetful_slices) statics Hvalid I)
    as (te & Hte & Hadmits & _).
  exists te. split; [ exact Hte | exact Hadmits ].
Qed.

(* The inputs of the laws of the join exist: an environment that has the
   invariant is a fork, at its scope, of uses that are the fork one scope
   further, with identifiers that differ. *)
Theorem model_join_inputs_exist (fork : Typing_env.t) (ids : list A) :
  typing_env_fits fork ->
  NoDup ids ->
  Contract.join_inputs_fit forgetful_functions forgetful_meaning fork
    (Typing_env.current_scope fork)
    (map (fun id => (Typing_env.increment_scope fork, id)) ids).
Proof.
  intros Hfits Hnodup.
  split; [ exact Hfits | ]. split.
  { rewrite map_map. cbn. rewrite map_id. exact Hnodup. }
  intros use id Hin. apply in_map_iff in Hin.
  destruct Hin as (id' & Heq & _). injection Heq as <- <-.
  split;
    [ exact (FlambdaMeetScopesProofs.increment_scope_fits fork Hfits) | ].
  split.
  - intros sym Hsym. exact Hsym.
  - intros n kind ty _ Hfind. exists ty. exact Hfind.
Qed.

End Forgetful.

(* ======================================================================== *)
(* The model's n-way join inside the meet                                   *)
(* ======================================================================== *)

Section N_way.

Variable A : Type.
Variable join_choices : Join_env.choices.
Variable choices : meet_choices.
Variable join_depth : nat.
Variable fuel : fuels.
Variable target_width : Contract.width.

(* The model's library with, inside the meet, the model's n-way join
   ([model_join_scoped_envs], FlambdaJoinMeet.v). *)
Definition n_way_implementation : Contract.implementation model_calls :=
  model_implementation (model_join_scoped_envs join_choices join_depth fuel)
    choices (fuel_of_meet fuel) A join_choices join_depth fuel target_width.

(* Its meet is the model's [model_meet], and its join at a join point is
   the model's [model_join] (FlambdaJoinMeet.v). *)
Lemma n_way_meet_is_model_meet (te : Typing_env.t) (t1 t2 : flambda_type) :
  Contract.i_meet model_calls n_way_implementation te t1 t2
  = option_map answer_of
      (FlambdaJoinMeet.model_meet join_choices choices join_depth fuel te t1
         t2).
Proof. reflexivity. Qed.

Lemma n_way_join_is_model_join (fork : Typing_env.t) (cut_after : Scope.t)
    (us : list (Typing_env.t * A)) :
  Contract.i_cut_and_n_way_join model_calls n_way_implementation fork
    cut_after us
  = match
      FlambdaJoinMeet.model_join join_choices choices join_depth fuel
        (model_avoid A fork us) (model_join_inputs A fork cut_after us)
    with
    | Some (te', a) => Some (te', Some a)
    | None => None
    end.
Proof. reflexivity. Qed.

Definition n_way_functions : Contract.functions :=
  Contract.graph n_way_implementation.

Definition n_way_meaning : Contract.meaning n_way_functions :=
  model_meaning (model_join_scoped_envs join_choices join_depth fuel) choices
    (fuel_of_meet fuel) A join_choices join_depth fuel target_width.

(* The width of that meaning is the width that it was made at. *)
Lemma n_way_target_width
    : Contract.target_width n_way_meaning = target_width.
Proof. reflexivity. Qed.

(* With choices of the meet that have [get_tag_choice_sound] and the two
   other values of [repaired_choices], that implementation has the laws
   that say what is kept, with no premise on its meet. *)
Theorem n_way_laws_of_what_is_kept :
  get_tag_choice_sound choices ->
  define_again choices = false ->
  lift_variables_of_single_case choices = true ->
  Contract.law_add_equation_keeps n_way_functions n_way_meaning
  /\ Contract.law_add_get_tag_relation_keeps n_way_functions n_way_meaning
  /\ Contract.law_add_is_int_relation_keeps n_way_functions n_way_meaning
  /\ Contract.law_join_keeps n_way_functions n_way_meaning
  /\ Contract.law_created_defined_at_uses n_way_functions n_way_meaning.
Proof.
  intros Hget_tag Hdefine Hlift.
  pose proof (model_meet_expanded_head_keeps join_choices choices join_depth
                fuel Hget_tag Hdefine Hlift) as Hk.
  split; [ | split; [ | split; [ | split ] ] ].
  - exact (model_add_equation_keeps _ _ _ A join_choices join_depth fuel
             target_width Hk).
  - exact (model_add_get_tag_relation_keeps _ _ _ A join_choices join_depth
             fuel target_width Hk).
  - exact (model_add_is_int_relation_keeps _ _ _ A join_choices join_depth
             fuel target_width Hk).
  - exact (model_join_keeps _ _ _ A join_choices join_depth fuel
             target_width Hk).
  - exact (model_created_defined_at_uses _ _ _ A join_choices join_depth fuel
             target_width Hk).
Qed.

End N_way.

(* ======================================================================== *)
(* An example: the join on the arms of a [Switch]                           *)
(* ======================================================================== *)

(* The two uses of [arms_block_and_immediate_statement]
   (FlambdaJoinInTermsSpec.v), with the identifiers 0 and 1: the
   parameter [Arms.p] is the block [Arms.y1] in the arm of 0 and the
   immediate 0 in the arm of 1. *)
Definition arms_uses : option (list (Typing_env.t * nat)) :=
  match
    Arms.use true 0 (Var Arms.y1) (Var Arms.z1),
    Arms.use true 1 (Const (Tagged_immediate 0)) (Var Arms.z1)
  with
  | Some use0, Some use1 => Some [(use0, 0%nat); (use1, 1%nat)]
  | _, _ => None
  end.

(* What the witness answers on them, at the fuel 20 of the meet and the
   depth 5 and the fuel [Arms.fuel] of the join: the answer of the test
   of the analysis, and what the folds report. *)
Definition arms_answer
    : option
        (option bool
         * option (list (name * flambda_kind * list (nat * simple)))) :=
  match arms_uses with
  | None => None
  | Some us =>
    match
      model_cut_and_n_way_join forgetful_join repaired_choices 20 nat
        Join_env.repaired_choices 5 Arms.fuel Arms.source_env
        (Typing_env.current_scope Arms.source_env) us
    with
    | Some (_, Some a) =>
      Some
        (model_kept_defined_at_uses nat Arms.source_env
           (Typing_env.current_scope Arms.source_env) us a,
         model_created_at_join nat a)
    | Some (_, None) | None => None
    end
  end.

(* The join returns, the test answers [true], and the folds report the
   scrutinee and [Arms.p], each with a definition at both uses. *)
Theorem arms_join_reports :
  arms_answer
  = Some
      (Some true,
       Some
         [(Name_var Arms.s, Naked_number Kind_naked_immediate,
           [(1%nat, Const (Naked_immediate 1));
            (0%nat, Const (Naked_immediate 0))]);
          (Name_var Arms.p, Value,
           [(1%nat, Const (Tagged_immediate 0)); (0%nat, Var Arms.y1)])]).
Proof. vm_compute. reflexivity. Qed.
