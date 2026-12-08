(* A join that forgets only where two or more environments are joined,
   by computation.

   [one_or_forget]: where one environment is joined, the model's n-way
   join of that environment; otherwise the environment of the meet as
   it was given. The meet has that join inside; the join of
   environments is the model's with that meet.

   - [second_route_kept], [third_route_kept]: on the inputs of
     SecondRoute.v and of ThirdRoute.v, for three pairs of choices,
     every environment has for [p] the cases of tag 0 and 1 and has its
     types at the run: the reports are those of the join that forgets.
   - [one_case_adds_the_level]: [p] is given a block of tag 0 whose
     field is a block of tag 0, and then [y] is 3 or 4; and then a
     block of tag 0 or 1 whose field, in the case of tag 0, is a block
     of tag 0 or 1. One case is kept at each depth. With
     [one_or_forget], as with the model's n-way join, the answer has
     for [y] the type "3 or 4"; with the join that forgets, [y] is
     unknown. The three answers have their types at the run.
   - [tree_instances]: the three inputs on which the tree shows that
     the model's meet with its n-way join inside is not sound
     (FlambdaJoinMeetTagRangeSpec.v, FlambdaJoinMeetCarriedSpec.v). With
     the n-way join the environment answered does not have its types,
     or the value does not have the type answered. With [one_or_forget]
     both hold on the three inputs. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningBoolSpec
  FlambdaBindingTime FlambdaEnvAliases FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetExamplesSpec FlambdaMeetChoicesSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinTypesExamplesSpec
  FlambdaJoinMeet FlambdaJoinMeetSpec FlambdaJoinMeetExamplesSpec
  FlambdaJoinMeetCarriedSpec FlambdaJoinMeetTagRangeSpec SecondRoute
  ThirdRoute.
Import ListNotations.
Local Open Scope Z_scope.

Module One_case.

Definition one_or_forget (join_choices : Join_env.choices)
    : join_scoped_envs :=
  fun mh cut initial_env initial_tenv scoped_envs =>
    match scoped_envs with
    | [_] =>
      model_join_scoped_envs join_choices 5 example_fuel mh cut initial_env
        initial_tenv scoped_envs
    | _ => Some initial_env
    end.

Definition add (join_choices : Join_env.choices) (choices : meet_choices)
    : add_equation_function :=
  Flambda2_types.add_equation (one_or_forget join_choices) choices 20.

Definition join (join_choices : Join_env.choices) (choices : meet_choices)
    : join_of_environments unit :=
  model_join_with join_choices 5 example_fuel
    (Meet.meet_expanded_head (one_or_forget join_choices) choices 20).

Definition second (join_choices : Join_env.choices) (choices : meet_choices) :=
  Second_route.reports (add join_choices choices) (join join_choices choices).

Definition third (join_choices : Join_env.choices) (choices : meet_choices) :=
  Third_route.reports (add join_choices choices) (join join_choices choices).

Lemma second_route_kept :
  second Join_env.compiler_choices only_get_tag_of_blocks = Second_route.kept
  /\ second Join_env.compiler_choices compiler_choices = Second_route.kept
  /\ second Join_env.repaired_choices repaired_choices = Second_route.kept.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma third_route_kept :
  third Join_env.compiler_choices only_get_tag_of_blocks = Third_route.kept
  /\ third Join_env.compiler_choices compiler_choices = Third_route.kept
  /\ third Join_env.repaired_choices repaired_choices = Third_route.kept.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* One case is kept, and its environment has an equation. *)
Definition p : variable := 20%positive.

Definition small : flambda_type := these_tagged_immediates [3; 4].

Definition inner : flambda_type :=
  Carried.blocks
    [(0,
      Carried.case (unknown Value)
        (Env_extension [(Name_var Carried.y, small)]))].

Definition one_case : flambda_type :=
  Carried.blocks [(0, Carried.plain inner)].

Definition two_cases : flambda_type :=
  Carried.blocks
    [(0,
      Carried.plain
        (Carried.blocks
           [(0, Carried.plain (unknown Value));
            (1, Carried.plain (unknown Value))]));
     (1, Carried.plain (unknown Value))].

Definition start : Typing_env.t :=
  Typing_env.add_variable_definition Carried.tenv p Value Name_mode.normal.

Definition the_value : value :=
  Value_block 0 [Value_block 0 [Value_const (Tagged_immediate 0)]].

Definition run : env := (p, the_value) :: Carried.valuation 2.

(* After the two equations on [p]: whether the environment is bottom,
   the type that it has for [y], and whether it has its types at the
   run. *)
Definition answer (add : add_equation_function)
    : option bool * option (option flambda_type) * option bool :=
  let tenv :=
    let* tenv := add start (Name_var p) one_case in
    add tenv (Name_var p) two_cases
  in
  (option_map Typing_env.is_bottom tenv,
   option_map (fun tenv => Typing_env.find tenv (Name_var Carried.y) None)
     tenv,
   option_map (Second_route.has_types run) tenv).

Lemma one_case_adds_the_level :
  type_satisfied_b empty_static_env run the_value one_case = true
  /\ type_satisfied_b empty_static_env run the_value two_cases = true
  /\ answer (add Join_env.compiler_choices only_get_tag_of_blocks)
     = (Some false, Some (Some small), Some true)
  /\ answer
       (model_add_equation Join_env.compiler_choices only_get_tag_of_blocks
          5 example_fuel)
     = (Some false, Some (Some small), Some true)
  /\ answer (Flambda2_types.add_equation forgetful_join repaired_choices 20)
     = (Some false, Some (Some (unknown Value)), Some true).
Proof. repeat split; vm_compute; reflexivity. Qed.

(* The meet of two expanded types that answers an environment: whether
   that environment has its types at the valuation, and whether the
   value has the type answered. *)
Definition shown (mh : meet_expanded_head) (tenv : Typing_env.t)
    (left right : Expanded_type.t) (valuation : env) (v : value)
    : option (option (bool * bool)) :=
  let* result := mh (Meet_env.create tenv) left right in
  match result with
  | Meet_result.Bottom _ => Some None
  | Meet_result.Ok r menv' =>
    Some
      (Some
         (Second_route.has_types valuation (Meet_env.typing_env menv'),
          type_satisfied_b empty_static_env valuation v
            (Expanded_type.to_type (extract_value r left right))))
  end.

Definition instances (mh : meet_expanded_head) :=
  (shown mh range_env range_left range_right range_valuation range_value,
   shown mh Carried.tenv Carried.left (Carried.right Carried.flagged)
     (Carried.valuation 7) Carried.value,
   shown mh Carried.tenv Carried.left (Carried.right Carried.tagged)
     (Carried.valuation 2) Carried.value).

Definition both :=
  (Some (Some (true, true)), Some (Some (true, true)),
   Some (Some (true, true))).

Lemma tree_instances :
  instances
    (model_meet_expanded_head Join_env.compiler_choices
       only_get_tag_of_blocks 5 example_fuel)
  = (Some (Some (false, true)), Some (Some (true, false)),
     Some (Some (true, false)))
  /\ instances
       (Meet.meet_expanded_head (one_or_forget Join_env.compiler_choices)
          only_get_tag_of_blocks 20)
     = both
  /\ instances
       (Meet.meet_expanded_head (one_or_forget Join_env.compiler_choices)
          compiler_choices 20)
     = both
  /\ instances
       (Meet.meet_expanded_head (one_or_forget Join_env.repaired_choices)
          repaired_choices 20)
     = both.
Proof. repeat split; vm_compute; reflexivity. Qed.

End One_case.
