(* THE EXAMPLE FOR THE LAWS OF THE RANGE, AT THE WITNESS, WITH TWO
   RUNS. A file in scratch, beside draft 32 of the types contract.
   Nothing here is in the tree.

   RangeExamples.v takes two records of laws as hypotheses. The witness
   of draft 32 has the two (TypesContractDraft32Model.v,
   [model_has_the_first_class] and [model_has_the_range_laws]), so the
   results of the example hold of it, at every fuel, test of the join,
   depth and width ([witness_walk_in_range],
   [witness_walk_from_create]).

   THE RUN (module [Run]). The five steps are run on the witness, at
   the fuel 20 of the meet: [x] gets the type of every tagged
   immediate, [y] the type of the two booleans, [v] the type of the
   set {2, 3}, and [z] the type answered for [x]; then the type of [z]
   in a term is asked. Every call returns ([calls_return], by
   computation). The witness answers [x] for [x] and for [z]
   ([witness_answers]), the last environment is not bottom, and it has
   for [v] the type of the set ([run_is_not_empty]). By the laws, the
   two simples answered are in range and the last environment has the
   invariant of the walk ([run_in_range]). The first environment is
   made at the width of 64 bits ([created_at_the_width], by
   computation); by the laws, [machine_width] answers that width for
   the last environment of the five steps ([width_after_the_walk]).

   Then a sixth step is run: [u] gets the type of the set of one
   number, {5}. The calls return ([one_result_returns]), the witness
   answers the constant 5 for [u] ([witness_answers_the_constant]),
   and by the laws the constant is in range and the environment has
   the invariant of the walk ([one_result_in_range]).

   Then the prover of the tagged immediates is run for the type
   answered for [v] and for the type answered for [u]: it answers the
   set {2, 3} and the set {5} ([prover_returns], by computation). The
   second type is an alias type of a constant. By the laws each number
   of the two sets is in range ([sets_proved_in_range]).

   THE SECOND RUN (module [Run_continuation]) goes on from the last
   environment of the five steps, with the predicates of the second
   record. The fork enters a scope. At a use, the type of the argument
   [z] is met with the type that a binder gives for a value: the type
   of the argument is the first, as where Simplify records a use. A
   parameter [p] is defined and gets the binder's type, as where
   Simplify makes no join. At a second use the binder's type is met
   with the type of the argument [p]: the binder's type is the first,
   as where the parameters get their types in the environment of a
   use. THAT MEET IS OF THE BINDER'S TYPE WITH ITSELF, and calls the
   join inside the meet. Then the environment gets a code age
   relation, the scope of its level is raised, and the types of [p] in
   a term and by [find] are asked.
   Every call returns ([calls_return], by computation); the witness
   answers [x] for [z] and [p] for [p], the first meet answers the type
   of the argument, and the type found for [p] is the binder's type
   ([witness_answers]). With a join that never answers, the first
   meet answers as before and the second does not answer: only the
   second calls the join ([only_the_second_meet_calls_the_join]). By
   the laws the last environment has the invariant of the walk, the
   simples answered are in range, and the type found has its numbers
   in range ([handler_in_range]).

   Then the join of one use is run. The fork is the last environment
   of the five steps. The use is the environment of the first use
   after [p] got its type: it is one scope further than the fork. The
   cut is after the scope of the fork. The join returns an environment
   that is not bottom ([join_returns], by computation). By the law of
   the second record, the numbers of the answer are in range
   ([join_of_one_use_in_range]).

   The runs are of the witness, at one fuel. They are not runs of
   Simplify, and not runs of the compiler's library. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaWellFormedSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetExamplesSpec
  FlambdaJoinEnv FlambdaJoinMeet FlambdaJoinMeetSpec FlambdaProvers
  TypesContractDraft32Spec TypesContractDraft32Model RangeExamples.
Import ListNotations.

(* The first environment of the witness has the invariant of the
   walk. *)
Definition witness_walked_at_create fuel A join_choices join_depth
    join_fuel target_width :=
  walked_at_create _ _ _
    (model_has_the_first_class fuel A join_choices join_depth join_fuel
       target_width)
    (model_has_the_range_laws fuel A join_choices join_depth join_fuel
       target_width).

(* The five steps, at the witness. *)
Definition witness_walk_in_range fuel A join_choices join_depth join_fuel
    target_width :=
  walk_in_range _ _ _
    (model_has_the_first_class fuel A join_choices join_depth join_fuel
       target_width)
    (model_has_the_range_laws fuel A join_choices join_depth join_fuel
       target_width).

(* The five steps from the first environment, at the witness. *)
Definition witness_walk_from_create fuel A join_choices join_depth
    join_fuel target_width :=
  walk_from_create _ _ _
    (model_has_the_first_class fuel A join_choices join_depth join_fuel
       target_width)
    (model_has_the_range_laws fuel A join_choices join_depth join_fuel
       target_width).

Module Run.

Definition fuel : nat := 20.
Definition join_fuel : fuels :=
  {| fuel_of_env := 20; fuel_of_types := 20; fuel_of_meet := 20 |}.

(* The witness, at these fuels, the repaired test of the join and the
   depth 5, with numbers for the identifiers of the uses, at the width
   of 64 bits. *)
Definition F : Contract.functions :=
  forgetful_functions fuel nat Join_env.repaired_choices 5 join_fuel
    Contract.Width_sixty_four.

Definition M : Contract.meaning F :=
  forgetful_meaning fuel nat Join_env.repaired_choices 5 join_fuel
    Contract.Width_sixty_four.

Definition R : Contract.range_meaning F :=
  forgetful_range_meaning fuel nat Join_env.repaired_choices 5 join_fuel
    Contract.Width_sixty_four.

Definition x : variable := 1%positive.
Definition y : variable := 2%positive.
Definition v : variable := 3%positive.
Definition z : variable := 4%positive.
Definition u : variable := 5%positive.

(* The calls of the witness. Where a call does not return, the
   environment stays as it was; [calls_return] says that each call
   returns. *)
Definition define (te : Typing_env.t) (var : variable) (k : flambda_kind)
    : Typing_env.t :=
  Typing_env.add_variable_definition te var k Name_mode.normal.

Definition equation (te : Typing_env.t) (var : variable) (t : flambda_type)
    : Typing_env.t :=
  match
    Flambda2_types.add_equation forgetful_join repaired_choices fuel te
      (Name_var var) t
  with
  | Some te' => te'
  | None => te
  end.

Definition in_term (te : Typing_env.t) (s : simple) : flambda_type * simple :=
  match Typing_env.type_simple_in_term_exn te (Some Name_mode.normal) s with
  | Some (Some r) => r
  | Some None | None => (unknown Value, s)
  end.

Definition naked_immediate : flambda_kind := Naked_number Kind_naked_immediate.

Definition te0 : Typing_env.t := Typing_env.create.
Definition tx : flambda_type := any_tagged_immediate.
Definition te1 : Typing_env.t := define te0 x Value.
Definition te2 : Typing_env.t := equation te1 x tx.
Definition ty : flambda_type := these_naked_immediates [0%Z; 1%Z].
Definition te3 : Typing_env.t := define te2 y naked_immediate.
Definition te4 : Typing_env.t := equation te3 y ty.
Definition tv : flambda_type := these_tagged_immediates [2%Z; 3%Z].
Definition te5 : Typing_env.t := define te4 v Value.
Definition te6 : Typing_env.t := equation te5 v tv.
Definition asked : flambda_type * simple := in_term te6 (Var x).
Definition te7 : Typing_env.t := define te6 z Value.
Definition te8 : Typing_env.t := equation te7 z (fst asked).
Definition answer : flambda_type * simple := in_term te8 (Var z).

(* Every call of the five steps returns. *)
Lemma calls_return :
  Contract.create F te0
  /\ Contract.any_tagged_immediate F tx
  /\ Contract.add_variable F te0 x Value te1
  /\ Contract.add_equation F te1 (Name_var x) tx te2
  /\ Contract.these_naked_immediates F [0%Z; 1%Z] ty
  /\ Contract.add_variable F te2 y naked_immediate te3
  /\ Contract.add_equation F te3 (Name_var y) ty te4
  /\ Contract.these_tagged_immediates F [2%Z; 3%Z] tv
  /\ Contract.add_variable F te4 v Value te5
  /\ Contract.add_equation F te5 (Name_var v) tv te6
  /\ Contract.type_simple_in_term F te6 (Var x) (fst asked, snd asked)
  /\ Contract.kind F (fst asked) Value
  /\ Contract.add_variable F te6 z Value te7
  /\ Contract.add_equation F te7 (Name_var z) (fst asked) te8
  /\ Contract.type_simple_in_term F te8 (Var z) (fst answer, snd answer).
Proof. repeat split; vm_compute; reflexivity. Qed.

(* The witness answers [x] for [x], and [x] for [z]. *)
Theorem witness_answers : snd asked = Var x /\ snd answer = Var x.
Proof. split; vm_compute; reflexivity. Qed.

(* The last environment is not bottom, and the type that it has for
   [v] is the type of the set. *)
Theorem run_is_not_empty :
  Typing_env.is_bottom te8 = false
  /\ Typing_env.find te8 (Name_var v) None = Some tv.
Proof. split; vm_compute; reflexivity. Qed.

Lemma not_imported (n : name) : ~ Contract.imported M n.
Proof. intros Himported. exact Himported. Qed.

Lemma results_in_range (i : Z) :
  In i [2%Z; 3%Z] ->
  FlambdaWellFormedSpec.simple_in_range (Const (Tagged_immediate i)) = true.
Proof. intros [<- | [<- | []]]; reflexivity. Qed.

(* By the laws: the two simples answered are in range, and the last
   environment has the invariant of the walk. *)
Theorem run_in_range :
  FlambdaWellFormedSpec.simple_in_range (snd asked) = true
  /\ FlambdaWellFormedSpec.simple_in_range (snd answer) = true
  /\ walked F M R te8.
Proof.
  destruct calls_return
    as (Hcreate & Htx & Hdefx & Heqx & Hty & Hdefy & Heqy & Htv & Hdefv
        & Heqv & Hasked & Hkind & Hdefz & Heqz & Hanswer).
  exact (witness_walk_from_create fuel nat Join_env.repaired_choices 5
           join_fuel Contract.Width_sixty_four te0 te1 te2 te3 te4 te5 te6
           te7 te8 x y v z Value [2%Z; 3%Z] tx ty tv (fst asked) (fst answer)
           (Var x) (snd asked) (Var z) (snd answer) Hcreate
           (not_imported _) (not_imported _) (not_imported _)
           (not_imported _) ltac:(discriminate) ltac:(discriminate)
           ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
           ltac:(discriminate) Htx Hdefx Heqx Hty Hdefy Heqy Htv
           results_in_range Hdefv Heqv Hasked eq_refl Hkind Hdefz Heqz
           Hanswer eq_refl).
Qed.

(* The first environment is made at the width of 64 bits. *)
Lemma created_at_the_width :
  Contract.create_at F Contract.Width_sixty_four te0.
Proof. vm_compute. reflexivity. Qed.

(* The walk starts at the width of the witness: the witness was made
   at the width of 64 bits. *)
Lemma starts_at_the_width_of_the_witness :
  Contract.Width_sixty_four = Contract.target_width M.
Proof. reflexivity. Qed.

(* By the laws of the first class: [machine_width] answers the width at
   which the walk started, for the last environment of the five steps. *)
Theorem width_after_the_walk :
  Contract.machine_width F te8 Contract.Width_sixty_four.
Proof.
  pose proof (model_has_the_first_class fuel nat Join_env.repaired_choices
                5 join_fuel Contract.Width_sixty_four)
    as Hclass.
  destruct (Contract.class_machine_width_returns F M Hclass te8)
    as (w & Hw).
  pose proof (Contract.class_create_at F M Hclass _ _ created_at_the_width
                starts_at_the_width_of_the_witness)
    as Hcreate.
  pose proof (Contract.class_create_at_width F M Hclass _ _
                created_at_the_width)
    as Hw0.
  destruct (Contract.class_create F M Hclass te0 Hcreate) as (Hfits0 & _).
  rewrite (Contract.machine_width_kept F M
             (Contract.class_machine_width F M Hclass) te0 te8
             Contract.Width_sixty_four w Hfits0
             (proj1 (proj2 (proj2 run_in_range))) Hw0 Hw).
  exact Hw.
Qed.

(* A sixth step: a sum of one known result. *)
Definition tu : flambda_type := these_tagged_immediates [5%Z].
Definition te9 : Typing_env.t := define te8 u Value.
Definition te10 : Typing_env.t := equation te9 u tu.
Definition answer_u : flambda_type * simple := in_term te10 (Var u).

Lemma one_result_returns :
  Contract.these_tagged_immediates F [5%Z] tu
  /\ Contract.add_variable F te8 u Value te9
  /\ Contract.add_equation F te9 (Name_var u) tu te10
  /\ Contract.type_simple_in_term F te10 (Var u) (fst answer_u, snd answer_u).
Proof. repeat split; vm_compute; reflexivity. Qed.

(* The witness answers the constant for [u]. *)
Theorem witness_answers_the_constant :
  snd answer_u = Const (Tagged_immediate 5).
Proof. vm_compute. reflexivity. Qed.

(* By the laws: the simple answered for [u] is in range, and the
   environment has the invariant of the walk. That [u] is new in the
   environment of the five steps is by computation. *)
Theorem one_result_in_range :
  FlambdaWellFormedSpec.simple_in_range (snd answer_u) = true
  /\ walked F M R te10.
Proof.
  destruct one_result_returns as (Htu & Hdefu & Hequ & Hanswer).
  pose proof (model_has_the_first_class fuel nat Join_env.repaired_choices
                5 join_fuel Contract.Width_sixty_four)
    as Hclass.
  pose proof (model_has_the_range_laws fuel nat Join_env.repaired_choices 5
                join_fuel Contract.Width_sixty_four)
    as Hrange.
  assert (Hfresh : ~ Contract.knows M te8 (Name_var u))
    by (intros Hknown; vm_compute in Hknown; discriminate Hknown).
  destruct (let_of_a_sum_of_sets F M R Hclass Hrange te8 te9 te10 u [5%Z] tu
              (proj2 (proj2 run_in_range)) Hfresh Htu
              ltac:(intros i [<- | []]; reflexivity) Hdefu Hequ)
    as (Hwalked & _).
  split; [ | exact Hwalked ].
  exact (return_of_a_simple F M R Hrange te10 (Var u) (snd answer_u)
           (fst answer_u) Hwalked Hanswer eq_refl).
Qed.

(* The prover of the tagged immediates, for the types answered for
   [v] and for [u]. *)
Definition asked_v : flambda_type * simple := in_term te10 (Var v).

Lemma prover_returns :
  Contract.type_simple_in_term F te10 (Var v) (fst asked_v, snd asked_v)
  /\ Contract.meet_equals_tagged_immediates F te10 (fst asked_v)
       (Contract.Known_result [2%Z; 3%Z])
  /\ Contract.meet_equals_tagged_immediates F te10 (fst answer_u)
       (Contract.Known_result [5%Z]).
Proof. repeat split; vm_compute; reflexivity. Qed.

(* By the laws: each number of the two sets that the prover answers is
   in range. *)
Theorem sets_proved_in_range :
  (forall i : Z,
     In i [2%Z; 3%Z] ->
     FlambdaWellFormedSpec.simple_in_range (Const (Tagged_immediate i))
     = true)
  /\ forall i : Z,
       In i [5%Z] ->
       FlambdaWellFormedSpec.simple_in_range (Const (Tagged_immediate i))
       = true.
Proof.
  destruct prover_returns as (Hasked_v & Hproved_v & Hproved_u).
  destruct one_result_returns as (_ & _ & _ & Hanswer_u).
  pose proof (model_has_the_first_class fuel nat Join_env.repaired_choices
                5 join_fuel Contract.Width_sixty_four)
    as Hclass.
  pose proof (model_has_the_range_laws fuel nat Join_env.repaired_choices 5
                join_fuel Contract.Width_sixty_four)
    as Hrange.
  pose proof (proj2 one_result_in_range) as Hwalked.
  split.
  - exact (set_proved_in_range F M R Hclass Hrange te10 (Var v)
             (snd asked_v) (fst asked_v) [2%Z; 3%Z] Hwalked Hasked_v eq_refl
             Hproved_v).
  - exact (set_proved_in_range F M R Hclass Hrange te10 (Var u)
             (snd answer_u) (fst answer_u) [5%Z] Hwalked Hanswer_u eq_refl
             Hproved_u).
Qed.

End Run.

Module Run_continuation.

Import Run.

(* The predicates of the second record, and the laws of the witness. *)
Definition R2 : Contract.range_meaning F :=
  forgetful_second_range_meaning fuel nat Join_env.repaired_choices 5
    join_fuel Contract.Width_sixty_four.

Lemma second_class : Contract.second_class_slice F M.
Proof.
  exact (model_has_the_second_class fuel nat Join_env.repaired_choices 5
           join_fuel Contract.Width_sixty_four).
Qed.

Lemma second_range : Contract.second_range_laws F M R2.
Proof.
  exact (model_has_the_second_range_laws fuel nat Join_env.repaired_choices
           5 join_fuel Contract.Width_sixty_four).
Qed.

(* The last environment of the five steps has the invariant of the
   walk at these predicates too. *)
Lemma walked_after_the_five_steps : walked F M R2 te8.
Proof.
  destruct calls_return
    as (Hcreate & Htx & Hdefx & Heqx & Hty & Hdefy & Heqy & Htv & Hdefv
        & Heqv & Hasked & Hkind & Hdefz & Heqz & Hanswer).
  exact (proj2
           (proj2
              (walk_from_create F M R2
                 (Contract.second_first_class F M second_class)
                 (Contract.second_range_first F M R2 second_range) te0 te1
                 te2 te3 te4 te5 te6 te7 te8 x y v z Value [2%Z; 3%Z] tx ty
                 tv (fst asked) (fst answer) (Var x) (snd asked) (Var z)
                 (snd answer) Hcreate (not_imported _) (not_imported _)
                 (not_imported _) (not_imported _) ltac:(discriminate)
                 ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                 ltac:(discriminate) ltac:(discriminate) Htx Hdefx Heqx Hty
                 Hdefy Heqy Htv results_in_range Hdefv Heqv Hasked eq_refl
                 Hkind Hdefz Heqz Hanswer eq_refl))).
Qed.

Definition p : variable := 6%positive.

(* The type that a binder gives for a value. The model's binder gives
   the same type whatever it states; here it states a tagged
   immediate. *)
Definition binder : flambda_type := unknown_with_subkind Value.
Definition states : param_subkind := (false, Subkind_tagged_immediate).

(* The meet of the witness. Where it does not answer a type and an
   environment, the first type and the environment stand for the
   answer; [calls_return] says that each meet below answers. *)
Definition meet_of (te : Typing_env.t) (t1 t2 : flambda_type)
    : flambda_type * Typing_env.t :=
  match Meet.meet forgetful_join repaired_choices fuel te t1 t2 with
  | Some (Or_bottom.Ok r) => r
  | Some Or_bottom.Bottom | None => (t1, te)
  end.

Definition fork : Typing_env.t := Typing_env.increment_scope te8.
Definition argument : flambda_type * simple := in_term fork (Var z).
Definition met : flambda_type * Typing_env.t :=
  meet_of fork (fst argument) binder.
Definition use : Typing_env.t := snd met.
Definition use1 : Typing_env.t := define use p Value.
Definition use2 : Typing_env.t := equation use1 p binder.
Definition argument_p : flambda_type * simple := in_term use2 (Var p).
Definition met_p : flambda_type * Typing_env.t :=
  meet_of use2 binder (fst argument_p).
Definition use3 : Typing_env.t := snd met_p.
Definition handler1 : Typing_env.t :=
  Typing_env.with_code_age_relation use3 (Typing_env.code_age_relation use3).
Definition handler : Typing_env.t :=
  Typing_env.bump_current_level_scope handler1.
Definition answer_p : flambda_type * simple := in_term handler (Var p).
Definition found : flambda_type :=
  match Typing_env.find handler (Name_var p) (Some Value) with
  | Some t => t
  | None => unknown Value
  end.

(* Every call of the second run returns. *)
Lemma calls_return :
  Contract.increment_scope F te8 fork
  /\ Contract.type_simple_in_term F fork (Var z) (fst argument, snd argument)
  /\ Contract.kind F (fst argument) Value
  /\ Contract.unknown_with_subkind F Contract.Width_sixty_four Value states
       binder
  /\ Contract.meet F fork (fst argument) binder (Contract.Ok (fst met, use))
  /\ Contract.add_variable F use p Value use1
  /\ Contract.add_equation F use1 (Name_var p) binder use2
  /\ Contract.type_simple_in_term F use2 (Var p)
       (fst argument_p, snd argument_p)
  /\ Contract.kind F (fst argument_p) Value
  /\ Contract.meet F use2 binder (fst argument_p)
       (Contract.Ok (fst met_p, use3))
  /\ Contract.with_code_age_relation F use3
       (Typing_env.code_age_relation use3) handler1
  /\ Contract.bump_current_level_scope F handler1 handler
  /\ Contract.type_simple_in_term F handler (Var p)
       (fst answer_p, snd answer_p)
  /\ Contract.find F handler (Name_var p) (Some Value) found.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* The witness answers [x] for [z] and [p] for [p]; the first meet
   answers the type of the argument; the type found for [p] is the
   binder's type; the last environment is not bottom. *)
Theorem witness_answers :
  snd argument = Var x
  /\ fst met = fst argument
  /\ snd answer_p = Var p
  /\ found = binder
  /\ Typing_env.is_bottom handler = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* A join that never answers. With it inside the meet, the first meet
   answers what it answers with the join that forgets, and the second
   meet does not answer. So the first meet does not call the join, and
   the second does. *)
Definition no_join : join_scoped_envs := fun _ _ _ _ _ => None.

Theorem only_the_second_meet_calls_the_join :
  Meet.meet no_join repaired_choices fuel fork (fst argument) binder
  = Some (Or_bottom.Ok met)
  /\ Meet.meet no_join repaired_choices fuel use2 binder (fst argument_p)
     = None.
Proof. split; vm_compute; reflexivity. Qed.

(* By the laws of the second class and of the second record of the
   range: the last environment has the invariant of the walk, the two
   simples answered are in range, and the type found has its numbers in
   range. That [p] is new at the use is by computation. *)
Theorem handler_in_range :
  walked F M R2 handler
  /\ FlambdaWellFormedSpec.simple_in_range (snd argument) = true
  /\ FlambdaWellFormedSpec.simple_in_range (snd answer_p) = true
  /\ Contract.type_numbers_in_range R2 found.
Proof.
  destruct calls_return
    as (Hscope & Hargument & Hkind & Hbinder & Hmeet & Hdefp & Heqp
        & Hargument_p & Hkind_p & Hmeet_p & Hages & Hbump & Hanswer
        & Hfound).
  pose proof (Contract.second_first_class F M second_class) as Hclass.
  pose proof (Contract.second_range_first F M R2 second_range) as Hrange.
  pose proof (scope_entered F M R2 second_class second_range te8 fork
                walked_after_the_five_steps Hscope)
    as Hfork.
  destruct (type_answered_in_range F M R2 Hclass Hrange fork (Var z)
              (snd argument) (fst argument) Hfork Hargument eq_refl)
    as (Hc & Hfits_argument & Hnumbers_argument).
  destruct (argument_met_with_binder_in_range F M R2 second_class
              second_range fork use Value states binder (fst argument)
              (fst met) Hfork Hbinder Hfits_argument Hnumbers_argument
              Hkind Hmeet)
    as (Huse & _ & _).
  assert (Hfresh : ~ Contract.knows M use (Name_var p))
    by (intros Hknown; vm_compute in Hknown; discriminate Hknown).
  destruct (let_of_a_binder_type F M R2 second_class second_range use use1
              use2 p Value states binder Huse Hfresh Hbinder Hdefp Heqp)
    as (Huse2 & _).
  destruct (type_answered_in_range F M R2 Hclass Hrange use2 (Var p)
              (snd argument_p) (fst argument_p) Huse2 Hargument_p eq_refl)
    as (_ & Hfits_argument_p & Hnumbers_argument_p).
  destruct (binder_met_with_argument_in_range F M R2 second_class
              second_range use2 use3 Value states binder (fst argument_p)
              (fst met_p) Huse2 Hbinder Hfits_argument_p Hnumbers_argument_p
              Hkind_p Hmeet_p)
    as (Huse3 & _ & _).
  pose proof (handler_entered F M R2 second_class second_range use3
                handler1 handler _ Huse3 Hages Hbump)
    as Hhandler.
  split; [ exact Hhandler | ]. split; [ exact Hc | ]. split.
  - exact (return_of_a_simple F M R2 Hrange handler (Var p) (snd answer_p)
             (fst answer_p) Hhandler Hanswer eq_refl).
  - exact (Contract.range_find F M R2 second_range handler (Name_var p)
             (Some Value) found (proj1 Hhandler) (proj2 Hhandler) Hfound).
Qed.

(* The join of one use. The fork is the last environment of the five
   steps; the use is the environment of the first use after [p] got
   its type; the cut is after the scope of the fork. *)
Definition cut_after : Scope.t := Typing_env.current_scope te8.

Definition joined : option (Typing_env.t * option (Analysis.t nat)) :=
  model_cut_and_n_way_join forgetful_join repaired_choices fuel nat
    Join_env.repaired_choices 5 join_fuel te8 cut_after [(use2, 0%nat)].

Definition joined_env : Typing_env.t :=
  match joined with
  | Some (te', _) => te'
  | None => te8
  end.

Definition joined_analysis : Analysis.t nat :=
  match joined with
  | Some (_, Some a) => a
  | Some (_, None) | None => Analysis.empty
  end.

(* The join returns, and its answer is not bottom. *)
Lemma join_returns :
  Contract.cut_and_n_way_join F te8 cut_after [(use2, 0%nat)]
    (joined_env, Some joined_analysis)
  /\ Typing_env.is_bottom joined_env = false.
Proof. split; vm_compute; reflexivity. Qed.

(* By the law of the range of the join of one use: the numbers of the
   answer are in range. The fork and the use have the invariant of the
   walk by the laws, as in [handler_in_range]. *)
Theorem join_of_one_use_in_range :
  Contract.env_numbers_in_range R2 joined_env.
Proof.
  destruct calls_return
    as (Hscope & Hargument & Hkind & Hbinder & Hmeet & Hdefp & Heqp & _).
  pose proof (Contract.second_first_class F M second_class) as Hclass.
  pose proof (Contract.second_range_first F M R2 second_range) as Hrange.
  pose proof (scope_entered F M R2 second_class second_range te8 fork
                walked_after_the_five_steps Hscope)
    as Hfork.
  destruct (type_answered_in_range F M R2 Hclass Hrange fork (Var z)
              (snd argument) (fst argument) Hfork Hargument eq_refl)
    as (_ & Hfits_argument & Hnumbers_argument).
  destruct (argument_met_with_binder_in_range F M R2 second_class
              second_range fork use Value states binder (fst argument)
              (fst met) Hfork Hbinder Hfits_argument Hnumbers_argument
              Hkind Hmeet)
    as (Huse & _ & _).
  assert (Hfresh : ~ Contract.knows M use (Name_var p))
    by (intros Hknown; vm_compute in Hknown; discriminate Hknown).
  destruct (let_of_a_binder_type F M R2 second_class second_range use use1
              use2 p Value states binder Huse Hfresh Hbinder Hdefp Heqp)
    as (Huse2 & _).
  exact (Contract.range_join_one_use F M R2 second_range te8 joined_env
           use2 cut_after 0%nat joined_analysis
           (proj1 walked_after_the_five_steps) (proj1 Huse2)
           (proj2 walked_after_the_five_steps) (proj2 Huse2)
           (proj1 join_returns)).
Qed.

End Run_continuation.
