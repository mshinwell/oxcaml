(* The domain of the meet: the meet of two things that are each one
   of two alternatives ([meet_disjunction]), where neither has an
   extension.

   [meet_disjunction_simulated]: with a join that answers the
   environment of the meet where it joins two copies of it, the meet
   of a disjunction answers as it does with the join that forgets, if
   the meets of the two sides do, and if, where both sides are left,
   neither has changed its environment. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetExamplesSpec FlambdaMeetEnvAliasOfBlockProofs.
From OxCamlFlambda2Types Require Import
  Domain DomainSim DomainWalk.
Import ListNotations.

(* ----- The variables that a level defines. ------------------------------ *)

Lemma define_in_types_erase (choices : meet_choices) (env : Meet_env.t)
    (var : variable) (k : flambda_kind) :
  define_in_types choices (erase env) var k
  = option_map erase (define_in_types choices env var k).
Proof.
  unfold define_in_types, Meet_env.add_definition.
  rewrite typing_env_erase.
  destruct (define_again choices || _); reflexivity.
Qed.

Lemma define_in_types_plain (choices : meet_choices) (env env' : Meet_env.t)
    (var : variable) (k : flambda_kind) :
  inv env -> define_in_types choices env var k = Some env' -> inv env'.
Proof.
  unfold define_in_types, Meet_env.add_definition. intros Hinv H.
  destruct (define_again choices || _).
  - cbn in H. injection H as <-. unfold inv. cbn.
    apply plain_add_variable_definition. exact Hinv.
  - injection H as <-. exact Hinv.
Qed.

Lemma add_defined_vars_erase (choices : meet_choices) (env : Meet_env.t)
    (level : Typing_env_level.t) :
  add_defined_vars choices (erase env) level
  = option_map erase (add_defined_vars choices env level).
Proof.
  unfold add_defined_vars, Typing_env_level.fold_on_defined_vars.
  change (Some (Some (erase env)))
    with (option_map (option_map erase) (Some (Some env))).
  generalize (Some (Some env)) as acc.
  generalize (Typing_env_level.variables_in_order level) as vars.
  match goal with
  | |- context [List.fold_left ?f _ _] => set (step := f)
  end.
  induction vars as [ | var vars IH]; intros acc.
  - destruct acc as [[env0 | ] | ]; reflexivity.
  - cbn [List.fold_left].
    replace (step (option_map (option_map erase) acc) var)
      with (option_map (option_map erase) (step acc var)); [ apply IH | ].
    unfold step. destruct acc as [[env0 | ] | ]; cbn; try reflexivity;
      destruct (Typing_env_level.find_kind level var); cbn;
      rewrite ?define_in_types_erase; reflexivity.
Qed.

Lemma add_defined_vars_plain (choices : meet_choices) (env env' : Meet_env.t)
    (level : Typing_env_level.t) :
  inv env -> add_defined_vars choices env level = Some env' -> inv env'.
Proof.
  unfold add_defined_vars, Typing_env_level.fold_on_defined_vars.
  intros Hinv.
  assert (Hacc : forall e : Meet_env.t, Some (Some env) = Some (Some e) ->
                                        inv e)
    by (intros e He; injection He as <-; exact Hinv).
  revert Hacc. generalize (Some (Some env)) as acc.
  generalize (Typing_env_level.variables_in_order level) as vars.
  match goal with
  | |- context [List.fold_left ?f _ _] => set (step := f)
  end.
  induction vars as [ | var vars IH]; intros acc Hacc H.
  - cbn in H. destruct acc as [[env0 | ] | ]; try discriminate H.
    injection H as <-. exact (Hacc env0 eq_refl).
  - cbn [List.fold_left] in H. apply (IH (step acc var)); [ | exact H ].
    intros e He. unfold step in He.
    destruct acc as [[env0 | ] | ]; cbn in He; try discriminate He;
      destruct (Typing_env_level.find_kind level var); cbn in He;
      try discriminate He.
    injection He as He.
    exact (define_in_types_plain _ _ _ _ _ (Hacc env0 eq_refl) He).
Qed.

Lemma add_defined_vars_empty (choices : meet_choices) (env : Meet_env.t) :
  add_defined_vars choices env Typing_env_level.empty = Some env.
Proof. reflexivity. Qed.

(* ----- One alternative is left. ----------------------------------------- *)

(* What [meet_disjunction] answers where one alternative is bottom:
   what the other added, one scope further, goes to the environment of
   the meet. *)
Definition direct_return {A : Type} (choices : meet_choices)
    (mh : meet_expanded_head) (initial_env : Meet_env.t)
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

Lemma direct_return_simulated {A : Type} (choices : meet_choices)
    (mh1 mh2 : meet_expanded_head) (initial_env : Meet_env.t)
    (join_scope : Scope.t) (result : meet_return_value A)
    (scoped_env : Meet_env.t) (answer : Meet_result.t A) :
  simulated mh1 mh2 -> inv initial_env -> inv scoped_env ->
  direct_return choices mh1 initial_env join_scope result scoped_env
  = Some answer ->
  direct_return choices mh2 (erase initial_env) join_scope result
    (erase scoped_env)
  = Some (erase_result answer)
  /\ forall (r : meet_return_value A) (env' : Meet_env.t),
       answer = Meet_result.Ok r env' -> inv env' /\ r = result.
Proof.
  unfold direct_return. intros Hmh Hinv Hscoped H.
  rewrite typing_env_erase.
  destruct (Typing_env.cut (Meet_env.typing_env scoped_env) join_scope)
    as [level | ] eqn:Hcut; [ | discriminate H ].
  destruct (add_defined_vars choices
              (Meet_env.with_names_to_avoid initial_env
                 (Meet_env.names_to_avoid scoped_env))
              level) as [initial1 | ] eqn:Hdefined; [ | discriminate H ].
  assert (Hdefined2 :
            add_defined_vars choices
              (Meet_env.with_names_to_avoid (erase initial_env)
                 (Meet_env.names_to_avoid (erase scoped_env)))
              level
            = Some (erase initial1)).
  { change (Meet_env.with_names_to_avoid (erase initial_env)
              (Meet_env.names_to_avoid (erase scoped_env)))
      with (erase
              (Meet_env.with_names_to_avoid initial_env
                 (Meet_env.names_to_avoid scoped_env))).
    rewrite add_defined_vars_erase, Hdefined. reflexivity. }
  rewrite Hdefined2.
  assert (Hinv1 : inv initial1)
    by exact (add_defined_vars_plain choices
                (Meet_env.with_names_to_avoid initial_env
                   (Meet_env.names_to_avoid scoped_env))
                initial1 level Hinv Hdefined).
  assert (Hflat : flat_extension (extension_of_level level) = true)
    by exact (flat_equations_compact _ (cut_flat _ _ _ Hscoped Hcut)).
  destruct (Meet_env.add_env_extension_strict initial1
              (extension_of_level level) mh1) as [added | ] eqn:Hadded;
    [ | discriminate H ].
  destruct (add_env_extension_strict_simulated mh1 mh2 Hmh _ _ _ Hinv1 Hflat
              Hadded) as [Hadded2 Hpost].
  rewrite Hadded2.
  destruct added as [env1 | ]; injection H as <-; (split; [ reflexivity | ]).
  - intros r env' Hr. injection Hr as <- <-.
    split; [ exact (Hpost I env1 eq_refl) | reflexivity ].
  - intros r env' Hr. discriminate Hr.
Qed.

(* ----- The disjunction. ------------------------------------------------- *)

(* The meet of one side answers alike with the two meets, and what it
   answers has a property. *)
Definition side_simulated {A : Type}
    (meet1 meet2 : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (P : A -> Prop) (x1 x2 : A) : Prop :=
  forall (env : Meet_env.t) (answer : Meet_result.t A),
    inv env ->
    meet1 env x1 x2 = Some answer ->
    meet2 (erase env) x1 x2 = Some (erase_result answer)
    /\ forall (r : meet_return_value A) (env' : Meet_env.t),
         answer = Meet_result.Ok r env' ->
         inv env' /\ P (extract_value r x1 x2).

Lemma meet_disjunction_simulated {A B : Type} (join : join_scoped_envs)
    (choices : meet_choices) (mh1 mh2 : meet_expanded_head)
    (meet_a1 meet_a2 : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (meet_b1 meet_b2 : Meet_env.t -> B -> B -> option (Meet_result.t B))
    (bottom_a : unit -> A) (bottom_b : unit -> B) (Pa : A -> Prop)
    (Pb : B -> Prop) (Q : A -> B -> Prop) (initial_env : Meet_env.t)
    (a1 a2 : A) (b1 b2 : B)
    (result : Meet_result.t (A * B * variant_extensions)) :
  join_keeps_two_scoped join -> simulated mh1 mh2 -> inv initial_env ->
  side_simulated meet_a1 meet_a2 Pa a1 a2 ->
  side_simulated meet_b1 meet_b2 Pb b1 b2 ->
  (* Only the first side is left. *)
  (forall (env env_a : Meet_env.t) (ra : meet_return_value A),
     inv env ->
     meet_a1 env a1 a2 = Some (Meet_result.Ok ra env_a) ->
     Q (extract_value ra a1 a2) (bottom_b tt)) ->
  (* Only the second side is left. *)
  (forall (env env_b : Meet_env.t) (rb : meet_return_value B),
     inv env ->
     meet_b1 env b1 b2 = Some (Meet_result.Ok rb env_b) ->
     Q (bottom_a tt) (extract_value rb b1 b2)) ->
  (* Both sides are left: neither has changed its environment. *)
  (forall (env env_a env_b : Meet_env.t) (ra : meet_return_value A)
     (rb : meet_return_value B),
     inv env ->
     meet_a1 env a1 a2 = Some (Meet_result.Ok ra env_a) ->
     meet_b1
       (Meet_env.with_names_to_avoid env (Meet_env.names_to_avoid env_a))
       b1 b2
     = Some (Meet_result.Ok rb env_b) ->
     Meet_env.typing_env env_a = Meet_env.typing_env env
     /\ Meet_env.typing_env env_b = Meet_env.typing_env env
     /\ Q (extract_value ra a1 a2) (extract_value rb b1 b2)) ->
  meet_disjunction join choices mh1 meet_a1 meet_b1 bottom_a bottom_b
    initial_env a1 b1 No_extensions a2 b2 No_extensions
  = Some result ->
  meet_disjunction forgetful_join choices mh2 meet_a2 meet_b2 bottom_a
    bottom_b (erase initial_env) a1 b1 No_extensions a2 b2 No_extensions
  = Some (erase_result result)
  /\ forall (r : meet_return_value (A * B * variant_extensions))
       (env' : Meet_env.t),
       result = Meet_result.Ok r env' ->
       inv env'
       /\ forall (a : A) (b : B) (extensions : variant_extensions),
            r = New_result (a, b, extensions) ->
            Q a b /\ extensions = No_extensions.
Proof.
  intros Hjoin Hmh Hinv Ha Hb HQa HQb Hstill H.
  unfold meet_disjunction in H |- *.
  cbv beta iota zeta
    delta [Meet_env.enter_scope Meet_env.final_typing_env_strict
             Meet_env.final_typing_env] in H |- *.
  destruct (meet_a1 _ a1 a2) as [a_answer | ] eqn:Ha1 in H;
    [ | discriminate H ].
  match type of Ha1 with
  | meet_a1 ?sc _ _ = _ => set (scoped := sc) in *
  end.
  assert (Hscoped : inv scoped) by exact Hinv.
  destruct (Ha scoped a_answer Hscoped Ha1) as [Ha2 Hposta].
  run2 Ha2.
  destruct a_answer as [ra | ra env_a]; cbn [erase_result];
    cbv beta iota in H |- *.
  - (* The first side is bottom. *)
    destruct (meet_b1 _ b1 b2) as [b_answer | ] eqn:Hb1 in H;
      [ | discriminate H ].
    destruct (Hb scoped b_answer Hscoped Hb1) as [Hb2 Hpostb].
    run2 Hb2.
    destruct b_answer as [rb | rb env_b]; cbn [erase_result];
      cbv beta iota in H |- *.
    + injection H as <-. split; [ reflexivity | ].
      intros r env' Hr. discriminate Hr.
    + destruct (Hpostb rb env_b eq_refl) as [Hinvb _].
      pose proof (HQb scoped env_b rb Hscoped Hb1) as HQ.
      destruct (direct_return_simulated choices mh1 mh2 initial_env _ _ env_b
                  result Hmh Hinv Hinvb H) as [H2 Hpost].
      split; [ exact H2 | ].
      intros r env' Hr. destruct (Hpost r env' Hr) as [Hinv' ->].
      split; [ exact Hinv' | ].
      intros a b extensions Hnew.
      destruct ra, rb; cbn in Hnew; try discriminate Hnew;
        injection Hnew as <- <- <-; (split; [ exact HQ | reflexivity ]).
  - (* The first side is left. *)
    destruct (Hposta ra env_a eq_refl) as [Hinva _].
    destruct (meet_b1 _ b1 b2) as [b_answer | ] eqn:Hb1 in H;
      [ | discriminate H ].
    match type of Hb1 with
    | meet_b1 ?e _ _ = _ =>
      destruct (Hb e b_answer Hscoped Hb1) as [Hb2 Hpostb]
    end.
    run2 Hb2.
    destruct b_answer as [rb | rb env_b]; cbn [erase_result];
      cbv beta iota in H |- *.
    + pose proof (HQa scoped env_a ra Hscoped Ha1) as HQ.
      destruct (direct_return_simulated choices mh1 mh2 initial_env _ _ env_a
                  result Hmh Hinv Hinva H) as [H2 Hpost].
      split; [ exact H2 | ].
      intros r env' Hr. destruct (Hpost r env' Hr) as [Hinv' ->].
      split; [ exact Hinv' | ].
      intros a b extensions Hnew.
      destruct ra, rb; cbn in Hnew; try discriminate Hnew;
        injection Hnew as <- <- <-; (split; [ exact HQ | reflexivity ]).
    + (* Both sides are left. *)
      destruct (Hstill scoped env_a env_b ra rb Hscoped Ha1 Hb1)
        as [Hta [Htb HQ]].
      rewrite !typing_env_erase.
      rewrite Hta, Htb in H |- *.
      subst scoped. cbn [Meet_env.typing_env] in H |- *.
      destruct (join mh1 _ _ _ _) as [result_env | ] eqn:Hj in H;
        [ | discriminate H ].
      pose proof (Hjoin mh1
                    (Meet_env.with_names_to_avoid initial_env
                       (Meet_env.names_to_avoid env_b))
                    result_env Hj) as Herase.
      rewrite cut_increment_scope in H |- *. cbv beta iota in H |- *.
      rewrite !add_defined_vars_empty in H. cbv beta iota in H.
      cbn [Typing_env_level.is_empty Typing_env_level.empty
             Typing_env_level.defined_vars Typing_env_level.binding_times
             Typing_env_level.equations Keyed.is_empty andb] in H.
      injection H as <-.
      unfold forgetful_join. cbv beta iota.
      rewrite !add_defined_vars_empty. cbv beta iota.
      cbn [Typing_env_level.is_empty Typing_env_level.empty
             Typing_env_level.defined_vars Typing_env_level.binding_times
             Typing_env_level.equations Keyed.is_empty andb erase_result].
      split.
      * rewrite Herase. reflexivity.
      * intros r env' Hr. injection Hr as <- <-. split.
        -- apply (f_equal Meet_env.typing_env) in Herase. cbn in Herase.
           unfold inv. rewrite Herase. exact Hinv.
        -- intros a b extensions Hnew.
           destruct ra, rb; cbn in Hnew; try discriminate Hnew;
             injection Hnew as <- <- <-; (split; [ exact HQ | reflexivity ]).
Qed.
