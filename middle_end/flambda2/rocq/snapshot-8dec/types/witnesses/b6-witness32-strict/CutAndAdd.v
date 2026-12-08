(* The meet that joins nothing: one case is cut and added; two or more
   cases are forgotten.

   [cut_and_add]: the join that the meet is given. Where ONE
   environment is joined, the level is cut out of it
   ([Typing_env.cut]), the variables of the level are defined in the
   environment of the meet ([add_defined_vars]) and the extension made
   of the level is added ([Meet_env.add_env_extension], which answers
   the environment made bottom where the extension has no value).
   Otherwise the answer is the environment of the meet as it was given.

   By computation ([computed]): for three choices of the meet, on the
   inputs of SecondRoute.v and of ThirdRoute.v every environment keeps
   the two cases of [p] and has its types at the run; on the input of
   [One_case.answer] (OneCase.v) the equation of the one case reaches
   the answer; and on the three inputs on which the tree shows that the
   meet with the n-way join is not sound, the environment answered has
   its types and the value has the type answered.

   Proved ([cut_and_add_sound_where]): the answer of this join has
   what the contract of the join asks ([join_scoped_envs_sound],
   FlambdaMeetSpec.v), written here as [join_answer_sound], under one
   premise more where one environment is joined ([one_scope_on]): that
   environment is the environment of the meet one scope further, with
   more in its last level. The choices do not define a variable again.
   For two or more environments there is no premise more. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningBoolSpec
  FlambdaTypeWellFormedSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetEnvSpec FlambdaMeetEnvProofs FlambdaMeetValidity
  FlambdaMeetExamplesSpec FlambdaMeetExamplesProofs FlambdaMeetChoicesSpec
  FlambdaMeetScopesSpec FlambdaMeetStepsProofs FlambdaMeetScopesProofs
  FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinTypesExamplesSpec FlambdaJoinMeet
  FlambdaJoinMeetSpec FlambdaJoinMeetExamplesSpec FlambdaJoinMeetCarriedSpec
  FlambdaJoinMeetTagRangeSpec SecondRoute ThirdRoute OneCase.
Import ListNotations.
Local Open Scope Z_scope.


(* ======================================================================== *)
(* The join                                                                 *)
(* ======================================================================== *)

Definition cut_and_add (choices : meet_choices) : join_scoped_envs :=
  fun mh cut_after initial_env initial_tenv scoped_envs =>
    match scoped_envs with
    | [scoped_env] =>
      let* level := Typing_env.cut scoped_env cut_after in
      let* defined := add_defined_vars choices initial_env level in
      Meet_env.add_env_extension defined (extension_of_level level) mh
    | _ => Some initial_env
    end.

(* ======================================================================== *)
(* By computation                                                           *)
(* ======================================================================== *)

Module Cut_and_add.

Definition add (choices : meet_choices) : add_equation_function :=
  Flambda2_types.add_equation (cut_and_add choices) choices 20.

Definition mh (choices : meet_choices) : meet_expanded_head :=
  Meet.meet_expanded_head (cut_and_add choices) choices 20.

Definition join (join_choices : Join_env.choices) (choices : meet_choices)
    : join_of_environments unit :=
  model_join_with join_choices 5 example_fuel (mh choices).

(* The reports of the second and of the third route, the answer where
   one case is kept, and the three inputs of the tree. *)
Definition all (join_choices : Join_env.choices) (choices : meet_choices) :=
  (Second_route.reports (add choices) (join join_choices choices),
   Third_route.reports (add choices) (join join_choices choices),
   One_case.answer (add choices),
   One_case.instances (mh choices)).

Definition expected :=
  (Second_route.kept, Third_route.kept,
   (Some false, Some (Some One_case.small), Some true), One_case.both).

Lemma computed :
  all Join_env.compiler_choices only_get_tag_of_blocks = expected
  /\ all Join_env.compiler_choices compiler_choices = expected
  /\ all Join_env.repaired_choices repaired_choices = expected.
Proof. repeat split; vm_compute; reflexivity. Qed.

End Cut_and_add.

(* ======================================================================== *)
(* What the contract of the join asks of an answer                          *)
(* ======================================================================== *)

Definition join_answer_sound (initial_env result : Meet_env.t)
    (scoped_envs : list Typing_env.t) : Prop :=
  let initial_tenv := Meet_env.typing_env initial_env in
    (∀ (scoped_env : Typing_env.t) (statics : static_env) (valuation : env),
      scoped_env ∈ scoped_envs ->
      statics_valid statics ->
      typing_env_satisfied_strictly statics valuation initial_tenv ->
      typing_env_satisfied_strictly statics valuation scoped_env ->
      equations_valued scoped_env (Typing_env.current_scope initial_tenv)
        valuation ->
      ∃ valuation' : env,
        extended_from scoped_env valuation valuation'
        ∧ typing_env_satisfied_strictly statics valuation'
            (Meet_env.typing_env result)
        ∧ keeps_equations_valued initial_tenv (Meet_env.typing_env result)
            valuation valuation')
    ∧ meet_env_extends initial_env result
    ∧ typing_env_fits (Meet_env.typing_env result)
    ∧ (∀ x : variable,
        Typing_env.mem None (Meet_env.typing_env result) (Name_var x)
        = true ->
        Typing_env.mem None initial_tenv (Name_var x) = false ->
        (∀ scoped_env : Typing_env.t,
          scoped_env ∈ scoped_envs ->
          Typing_env.mem None scoped_env (Name_var x) = false) ->
        among x (Meet_env.names_to_avoid initial_env) = false
        ∧ among x (Meet_env.names_to_avoid result) = true)
    ∧ (∀ x : variable,
        Typing_env.mem None (Meet_env.typing_env result) (Name_var x)
        = true ->
        Typing_env.mem None initial_tenv (Name_var x) = false ->
        Typing_env.mem (Some Name_mode.normal) (Meet_env.typing_env result)
          (Name_var x)
        = false)
    ∧ ∀ (scoped_env : Typing_env.t) (s : simple) (kind : flambda_kind),
        scoped_env ∈ scoped_envs ->
        Typing_env.mem_simple None (Meet_env.typing_env result) s = true ->
        simple_of_kind scoped_env s kind ->
        simple_of_kind (Meet_env.typing_env result) s kind.

(* ======================================================================== *)
(* The answer has what the contract asks                                    *)
(* ======================================================================== *)

(* The environment of the meet as it was given has what the contract
   asks: the proof of [forgetful_join_sound]. *)
Lemma forgotten_answer_sound (initial_env : Meet_env.t)
    (scoped_envs : list Typing_env.t) :
  typing_env_fits (Meet_env.typing_env initial_env) ->
  (forall scoped_env : Typing_env.t,
     scoped_env ∈ scoped_envs ->
     scoped_env_of (Meet_env.typing_env initial_env) scoped_env) ->
  join_answer_sound initial_env initial_env scoped_envs.
Proof.
  intros Hfits Hscoped. unfold join_answer_sound. cbv zeta.
  split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
  - intros scoped_env statics valuation Hin _ Hinitial Hscoped_env _.
    exists valuation. split; [ intros x _; reflexivity | ].
    split; [ exact Hinitial | ]. intros cut_after Hvalued. exact Hvalued.
  - repeat split; try reflexivity.
    + intros s kind Hkind. exact Hkind.
    + intros x Hamong. exact Hamong.
    + intros n ty binding_time_and_mode Hlookup. exists ty.
      split; [ exact Hlookup | reflexivity ].
  - exact Hfits.
  - intros x Hknown Hunknown. rewrite Hknown in Hunknown.
    discriminate Hunknown.
  - intros x Hknown Hunknown. rewrite Hknown in Hunknown.
    discriminate Hunknown.
  - intros scoped_env s kind Hin Hknown Hkind.
    exact (scoped_env_of_kind _ scoped_env s kind (Hscoped scoped_env Hin)
             Hknown Hkind).
Qed.

(* Where one environment is joined: it is the environment of the meet
   one scope further, with more in its last level. *)
Definition one_scope_on (initial_tenv : Typing_env.t)
    (scoped_envs : list Typing_env.t) : Prop :=
  forall scoped_env : Typing_env.t,
    scoped_envs = [scoped_env] ->
    tenv_extends (Typing_env.increment_scope initial_tenv) scoped_env.

Section Sound.

Variable choices : meet_choices.
Hypothesis define_once : define_again choices = false.

Theorem cut_and_add_sound_where (mh : meet_expanded_head)
    (initial_env result : Meet_env.t) (scoped_envs : list Typing_env.t) :
  let initial_tenv := Meet_env.typing_env initial_env in
  one_scope_on initial_tenv scoped_envs ->
  meet_expanded_head_sound mh ->
  meet_expanded_head_keeps mh ->
  typing_env_fits initial_tenv ->
  (forall scoped_env : Typing_env.t,
     scoped_env ∈ scoped_envs -> scoped_env_of initial_tenv scoped_env) ->
  scoped_envs_agree scoped_envs ->
  cut_and_add choices mh (Typing_env.current_scope initial_tenv)
    initial_env initial_tenv scoped_envs
  = Some result ->
  join_answer_sound initial_env result scoped_envs.
Proof.
  intros initial_tenv Hfurther Hsound Hkeeps Hfits Hscoped _ Hjoin.
  destruct scoped_envs as [ | s [ | s' rest]].
  - injection Hjoin as <-.
    exact (forgotten_answer_sound initial_env [] Hfits Hscoped).
  - pose proof (Hfurther s eq_refl) as Hextends_s.
    assert (Hs_of : scoped_env_of initial_tenv s).
    { apply Hscoped. left. reflexivity. }
    assert (Hs_fits : typing_env_fits s) by exact (proj1 Hs_of).
    cbn [cut_and_add] in Hjoin.
    rewrite (scoped_cut initial_tenv s Hextends_s) in Hjoin.
    cbv beta iota in Hjoin.
    set (level := Typing_env.One_level.level (Typing_env.current_level s))
      in *.
    assert (Hindexed : level_indexed level).
    { exact (scoped_level_indexed initial_tenv s Hs_fits Hextends_s). }
    destruct (add_defined_vars choices initial_env level) as [ menv1 | ]
      eqn:Hdefined; [ | discriminate Hjoin ].
    cbv beta iota in Hjoin.
    assert (Hdef :=
      add_defined_vars_defined (V := standard_validity) choices define_once
        initial_env menv1 level Hfits Hindexed Hdefined).
    assert (Hknows1 : knows_at_kinds s (Meet_env.typing_env menv1)).
    { apply (scoped_knows_after (V := standard_validity) initial_tenv s Hfits
               Hs_fits Hextends_s initial_env menv1); [ | | exact Hdef ].
      - split; [ intros n Hn; exact Hn | intros s0 kind Hs; exact Hs ].
      - intros s0 kind Hknown Hs.
        exact (scoped_env_of_kind initial_tenv s s0 kind Hs_of Hknown Hs). }
    destruct Hdef as (Hextends01 & Hfits1 & Havoid01 & Hmem01 & _ & _
                      & Hsatisfied01 & Hvalued01).
    destruct (extension_fits_kept _ _ _ Hknows1
                (scoped_extension_fits initial_tenv s Hs_fits Hextends_s))
      as (_ & Hextension & Hkinded).
    destruct (add_env_extension_keeps mh menv1 result _ Hkeeps Hfits1
                Hextension Hkinded Hjoin) as [[Hextends12 Hfits2] Hnames12].
    unfold join_answer_sound. cbv zeta. fold initial_tenv.
    split; [ | split; [ | split; [ exact Hfits2 | split; [ | split ] ] ] ].
    + intros scoped_env statics valuation Hin Hstatics Hinitial Hsat_s
        Hvalued.
      destruct Hin as [<- | []].
      assert (Hsatisfied1 :
        typing_env_satisfied_strictly statics valuation
          (Meet_env.typing_env menv1)).
      { apply (Hsatisfied01 statics valuation Hinitial).
        intros y k v _ Hk _ Hv.
        exact (scoped_defined_value_vouched (V := standard_validity)
                 initial_tenv s Hs_fits Hextends_s statics valuation y k v
                 Hsat_s Hk Hv). }
      assert (Htrue :
        env_extension_satisfied statics valuation (extension_of_level level)).
      { exact (scoped_extension_satisfied initial_tenv s Hs_fits Hextends_s
                 statics valuation Hsat_s Hvalued). }
      destruct (meet_env_add_env_extension_sound mh statics valuation menv1
                  result _ Hkeeps Hsound Hfits1 Hextension Hkinded Hstatics
                  Hsatisfied1 Htrue Hjoin)
        as (valuation' & Hextended' & Hsatisfied' & Hvalued').
      exists valuation'.
      split; [ exact (extended_from_knows _ _ _ _ Hknows1 Hextended') | ].
      split; [ exact Hsatisfied' | ].
      intros cut_after Hv.
      exact (Hvalued' cut_after (Hvalued01 valuation cut_after Hv)).
    + exact (meet_env_extends_trans _ _ _ Hextends01 Hextends12).
    + intros x Hknown Hunknown Hnone.
      destruct (Typing_env.mem None (Meet_env.typing_env menv1) (Name_var x))
        eqn:Hx.
      * exfalso. destruct (Hmem01 x Hx) as [ Hold | [Hin Hsome] ].
        { change (Typing_env.mem None initial_tenv (Name_var x) = true)
            in Hold.
          rewrite Hold in Hunknown. discriminate Hunknown. }
        destruct (Typing_env_level.find_kind level x) as [ k | ] eqn:Hk;
          [ | apply Hsome; reflexivity ].
        pose proof (scoped_in_order_known initial_tenv s Hs_fits Hextends_s
                      x k Hk) as Hs_known.
        rewrite (Hnone s (or_introl eq_refl)) in Hs_known.
        discriminate Hs_known.
      * destruct (Hnames12 x Hknown Hx) as (Hnot & Hamong & _).
        rewrite Havoid01 in Hnot. split; assumption.
    + intros x Hknown Hunknown.
      destruct (Typing_env.mem None (Meet_env.typing_env menv1) (Name_var x))
        eqn:Hx.
      * rewrite (meet_env_extends_mode _ _ _ x Hextends12 Hx).
        apply (add_defined_vars_not_in_terms choices initial_env menv1 level
                 x Hindexed Hdefined).
        exact (unknown_not_in_terms initial_tenv x Hunknown).
      * exact (proj2 (proj2 (Hnames12 x Hknown Hx))).
    + intros scoped_env s0 kind Hin _ Hkind. destruct Hin as [<- | []].
      exact (proj2 (knows_at_kinds_trans _ _ _ Hknows1
                      (meet_env_extends_knows _ _ Hextends12))
               s0 kind Hkind).
  - injection Hjoin as <-.
    exact (forgotten_answer_sound initial_env _ Hfits Hscoped).
Qed.

End Sound.
