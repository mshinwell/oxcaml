(******************************************************************************
 *                                  OxCaml                                    *
 * -------------------------------------------------------------------------- *
 *                               MIT License                                  *
 *                                                                            *
 * Copyright (c) 2026 Jane Street Group LLC                                   *
 * opensource-contacts@janestreet.com                                         *
 *                                                                            *
 * Permission is hereby granted, free of charge, to any person obtaining a    *
 * copy of this software and associated documentation files (the "Software"), *
 * to deal in the Software without restriction, including without limitation  *
 * the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
 * and/or sell copies of the Software, and to permit persons to whom the      *
 * Software is furnished to do so, subject to the following conditions:       *
 *                                                                            *
 * The above copyright notice and this permission notice shall be included    *
 * in all copies or substantial portions of the Software.                     *
 *                                                                            *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
 * THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
 * FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
 * DEALINGS IN THE SOFTWARE.                                                  *
 ******************************************************************************)


(* Proofs of the statements of FlambdaMeetEnvAliasStepSpec.v. Nothing
   here needs review.

   The function is unfolded along the path that the premises fix: the
   two canonical elements differ, [Typing_env.add_alias] demotes the
   variable, whose type is the unknown one, and the unknown head is met
   with the head of the type of the simple. The environment of
   [add_alias] differs from the one it is given in its aliases only, so
   the types that it finds are those of the environment before the
   definition of the variable, but for the variable itself. A step of
   the meet whose left head is unknown and whose right head is not
   bottom answers the environment that it is given, and calls neither
   the join nor the choices. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetEnvAliasStepSpec.
Import ListNotations.

(* ======================================================================== *)
(* Types                                                                    *)
(* ======================================================================== *)

Lemma alias_step_kind_eqb_refl (k : flambda_kind) : kind_eqb k k = true.
Proof.
  unfold kind_eqb. destruct (kind_eq_dec k k); [ reflexivity | contradiction ].
Qed.

Lemma alias_step_kind_unknown (k : flambda_kind) : kind (unknown k) = k.
Proof.
  destruct k as [ | nk | | ]; [ | destruct nk | | ]; reflexivity.
Qed.

Lemma alias_step_kind_alias_type_of (k : flambda_kind) (s : simple) :
  kind (alias_type_of k s) = k.
Proof.
  destruct k as [ | nk | | ]; [ | destruct nk | | ]; reflexivity.
Qed.

Lemma alias_step_get_alias_opt_alias_type_of (k : flambda_kind)
    (s : simple) :
  get_alias_opt (alias_type_of k s) = Some s.
Proof.
  destruct k as [ | nk | | ]; [ | destruct nk | | ]; reflexivity.
Qed.

Lemma alias_step_get_alias_opt_unknown (k : flambda_kind) :
  get_alias_opt (unknown k) = None.
Proof.
  destruct k as [ | nk | | ]; [ | destruct nk | | ]; reflexivity.
Qed.

(* The unknown type expands to the unknown head of its kind. *)
Lemma alias_step_of_non_alias_type_unknown (k : flambda_kind) :
  Expanded_type.of_non_alias_type (unknown k)
  = Some (Expanded_type.create_unknown k).
Proof.
  destruct k as [ | nk | | ]; [ | destruct nk | | ]; reflexivity.
Qed.

(* The head of a constant is never bottom. *)
Lemma create_const_not_bottom (c : const) :
  Expanded_type.descr (Expanded_type.create_const c) <> Bottom.
Proof. destruct c; cbn; discriminate. Qed.

(* ======================================================================== *)
(* One step of the meet                                                     *)
(* ======================================================================== *)

(* A step of the meet whose left head is unknown and whose right head is
   not bottom answers the right input, or both, with the environment
   that it is given. It calls no meet of less fuel, no join and no
   choice. *)
Lemma step_of_unknown_left (join : join_scoped_envs)
    (choices : meet_choices) (m : meet_expanded_head) (env : Meet_env.t)
    (e1 e2 : Expanded_type.t) :
  Expanded_type.descr e1 = Unknown ->
  Expanded_type.descr e2 <> Bottom ->
  meet_expanded_head_step join choices m env e1 e2
  = Some (Meet_result.Ok Right_input env)
  ∨ meet_expanded_head_step join choices m env e1 e2
    = Some (Meet_result.Ok Both_inputs env).
Proof.
  intros Hunknown Hnot_bottom.
  unfold meet_expanded_head_step, meet_or_unknown_or_bottom.
  rewrite Hunknown.
  destruct (Expanded_type.descr e2); [ auto | auto | contradiction ].
Qed.

(* The same of the meet with fuel that is not zero. *)
Lemma meet_of_unknown_left (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (env : Meet_env.t)
    (e1 e2 : Expanded_type.t) :
  fuel <> 0%nat ->
  Expanded_type.descr e1 = Unknown ->
  Expanded_type.descr e2 <> Bottom ->
  Meet.meet_expanded_head join choices fuel env e1 e2
  = Some (Meet_result.Ok Right_input env)
  ∨ Meet.meet_expanded_head join choices fuel env e1 e2
    = Some (Meet_result.Ok Both_inputs env).
Proof.
  intros Hfuel Hunknown Hnot_bottom.
  destruct fuel as [ | fuel ]; [ contradiction | ].
  exact (step_of_unknown_left join choices _ env e1 e2 Hunknown Hnot_bottom).
Qed.

(* ======================================================================== *)
(* The environment                                                          *)
(* ======================================================================== *)

(* [Typing_env.add_alias] changes the aliases of the environment and
   nothing else. *)
Lemma add_alias_changes_aliases (tenv : Typing_env.t) (s1 s2 : simple)
    (result : Typing_env.add_alias_result) :
  Typing_env.add_alias tenv s1 s2 = Some (Ok result) ->
  ∃ aliases : Aliases.t,
    Typing_env.add_alias_result_t result = Typing_env.with_aliases tenv aliases.
Proof.
  intros Hadd. unfold Typing_env.add_alias in Hadd.
  destruct (Typing_env.aliases_add tenv s1 s2) as [r | ]; [ | discriminate ].
  destruct r as [r | ]; [ | discriminate ].
  injection Hadd as Hresult. subst result. eexists. reflexivity.
Qed.

(* The definition of a variable keeps the canonical elements. *)
Lemma add_variable_definition_canonical (tenv : Typing_env.t)
    (x : variable) (k : flambda_kind) (name_mode : Name_mode.t)
    (s : simple) :
  Typing_env.get_canonical_simple_ignoring_name_mode
    (Typing_env.add_variable_definition tenv x k name_mode) s
  = Typing_env.get_canonical_simple_ignoring_name_mode tenv s.
Proof. destruct s; reflexivity. Qed.

(* The environment after the definition of [x], a change of the
   aliases and the replacement of the equation of [x]: it binds [x]
   first, and then as [tenv] does. *)
Lemma alias_step_names_to_types (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (name_mode : Name_mode.t) (aliases : Aliases.t)
    (ty : flambda_type) :
  Typing_env.names_to_types
    (Typing_env.replace_equation
       (Typing_env.with_aliases
          (Typing_env.add_variable_definition tenv x k name_mode) aliases)
       (Name_var x) ty)
  = (Name_var x,
     (ty, Binding_time.With_name_mode.create
            (Typing_env.next_binding_time tenv) name_mode))
    :: (Name_var x,
        (unknown k, Binding_time.With_name_mode.create
                      (Typing_env.next_binding_time tenv) name_mode))
    :: Typing_env.names_to_types tenv.
Proof.
  unfold Typing_env.replace_equation, Cached_level.replace_variable_binding.
  cbn. rewrite Pos.eqb_refl. reflexivity.
Qed.

(* In that environment a name other than [x] has the type that it has in
   [tenv]. *)
Lemma alias_step_find_other (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (name_mode : Name_mode.t) (aliases : Aliases.t)
    (ty : flambda_type) (n : name) (kind_opt : option flambda_kind) :
  name_eqb n (Name_var x) = false ->
  Typing_env.find
    (Typing_env.replace_equation
       (Typing_env.with_aliases
          (Typing_env.add_variable_definition tenv x k name_mode) aliases)
       (Name_var x) ty)
    n kind_opt
  = Typing_env.find tenv n kind_opt.
Proof.
  intros Hother.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  rewrite alias_step_names_to_types. cbn [Keyed.lookup].
  rewrite Hother. reflexivity.
Qed.

(* After the definition of [x] and a change of the aliases, [x] has the
   unknown type, if the environment is not bottom. *)
Lemma alias_step_find_defined (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (name_mode : Name_mode.t) (aliases : Aliases.t) :
  Typing_env.is_bottom tenv = false ->
  Typing_env.find
    (Typing_env.with_aliases
       (Typing_env.add_variable_definition tenv x k name_mode) aliases)
    (Name_var x) (Some k)
  = Some (unknown k).
Proof.
  intros Hbottom.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  cbn. rewrite Pos.eqb_refl.
  unfold Typing_env.check_optional_kind_matches.
  rewrite alias_step_kind_unknown, alias_step_kind_eqb_refl.
  cbn. rewrite Hbottom. reflexivity.
Qed.

(* Where the type of the simple is found in [tenv], which does not bind
   [x], the simple is not [x]. *)
Lemma simple_type_found_not_variable (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (s : simple) :
  Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
  = None ->
  simple_type_found tenv k s ->
  simple_equal (Var x) s = false.
Proof.
  intros Hunbound Hfound.
  destruct s as [y | sym | c]; [ | reflexivity | reflexivity ].
  cbn. destruct (Pos.eqb x y) eqn:Hxy; [ | reflexivity ].
  apply Pos.eqb_eq in Hxy. subst y.
  destruct Hfound as (ty & e & Hfind & _).
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'
    in Hfind.
  rewrite Hunbound in Hfind. discriminate.
Qed.

(* The type of the simple, found in [tenv], is found in the environment
   after the definition of [x], the change of the aliases and the
   replacement of the equation of [x]. *)
Lemma simple_type_found_carried (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) (name_mode : Name_mode.t) (aliases : Aliases.t)
    (ty : flambda_type) (s : simple) :
  Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
  = None ->
  simple_type_found tenv k s ->
  simple_type_found
    (Typing_env.replace_equation
       (Typing_env.with_aliases
          (Typing_env.add_variable_definition tenv x k name_mode) aliases)
       (Name_var x) ty)
    k s.
Proof.
  intros Hunbound Hfound.
  pose proof (simple_type_found_not_variable tenv x k s Hunbound Hfound)
    as Hdiffer.
  destruct s as [y | sym | c]; [ | | exact I ]; cbn in Hfound |- *;
    unfold name_type_found in Hfound |- *;
    rewrite alias_step_find_other; [ exact Hfound | | exact Hfound | ];
    cbn in Hdiffer |- *;
    [ rewrite Pos.eqb_sym; exact Hdiffer | reflexivity ].
Qed.

(* ======================================================================== *)
(* The equation on the canonical element                                    *)
(* ======================================================================== *)

(* The unknown head, added to a canonical element whose type is found
   and is not bottom, leaves the environment as it is. *)
Lemma unknown_on_canonical (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (tenv : Typing_env.t)
    (k : flambda_kind) (s : simple) :
  fuel <> 0%nat ->
  simple_type_found tenv k s ->
  Meet_env.add_or_delay_concrete_equation_on_canonical true
    (Meet_env.create tenv) s (Expanded_type.create_unknown k)
    (Meet.meet_expanded_head join choices fuel)
  = Some (Or_bottom.Ok (Meet_env.create tenv)).
Proof.
  intros Hfuel Hfound.
  assert (Hname :
    ∀ n : name,
      name_type_found tenv k n ->
      Meet_env.add_or_delay_concrete_equation_on_canonical_name true
        (Meet_env.create tenv) n (Expanded_type.create_unknown k)
        (Meet.meet_expanded_head join choices fuel)
      = Some (Or_bottom.Ok (Meet_env.create tenv))).
  { intros n (ty & e & Hfind & Hexpand & Hnot_bottom).
    unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name,
      Meet_env.add_or_delay_concrete_equation_on_canonical_name_with,
      Meet_env.adding_equation_for_name,
      Meet_env.add_concrete_equation_on_canonical_name_with.
    cbn [Meet_env.adding_equations_for_names Meet_env.create Keyed.among
      existsb Meet_env.typing_env Expanded_type.kind
      Expanded_type.create_unknown].
    rewrite Hfind. cbv iota. rewrite Hexpand. cbv iota.
    match goal with
    | |- context [Meet.meet_expanded_head join choices fuel ?env1 _ _] =>
      destruct
        (meet_of_unknown_left join choices fuel env1
           (Expanded_type.create_unknown k) e Hfuel eq_refl Hnot_bottom)
        as [-> | ->]
    end; reflexivity. }
  destruct s as [y | sym | c]; [ exact (Hname _ Hfound)
                               | exact (Hname _ Hfound) | ].
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical.
  cbn [Meet_env.add_or_delay_concrete_equation_on_canonical_fuel].
  unfold Meet_env.add_concrete_equation_on_const.
  destruct
    (meet_of_unknown_left join choices fuel (Meet_env.create tenv)
       (Expanded_type.create_unknown k) (Expanded_type.create_const c) Hfuel
       eq_refl (create_const_not_bottom c))
    as [-> | ->]; reflexivity.
Qed.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Theorem add_equation_alias_of_new_variable :
  add_equation_alias_of_new_variable_statement.
Proof.
  intros join choices fuel tenv x k s result defined Hfuel Hbottom Hunbound
    Hcanonical_x Hcanonical_s Hadd Hdemoted Hcanonical_element Hfound.
  unfold defined in *. clear defined.
  destruct (add_alias_changes_aliases _ (Var x) s result Hadd)
    as [aliases Hresult].
  unfold Meet_env.add_equation, Meet_env.add_equation0,
    Meet_env.add_equation_on_simple0.
  cbn [simple_of_name Meet_env.typing_env Meet_env.create].
  rewrite alias_step_get_alias_opt_alias_type_of.
  rewrite !add_variable_definition_canonical, Hcanonical_x, Hcanonical_s.
  rewrite alias_step_kind_alias_type_of.
  unfold Meet_env.add_alias_between_canonicals.
  rewrite (simple_type_found_not_variable tenv x k s Hunbound Hfound).
  cbn [Meet_env.typing_env Meet_env.create].
  rewrite Hadd. cbv iota.
  rewrite Hdemoted, Hcanonical_element, Hresult.
  unfold Meet_env.record_demotion.
  cbn [Meet_env.typing_env Meet_env.with_typing_env Meet_env.create].
  rewrite (alias_step_find_defined tenv x k Name_mode.normal aliases Hbottom).
  cbv iota.
  unfold expand_head0.
  rewrite alias_step_get_alias_opt_unknown,
    alias_step_of_non_alias_type_unknown.
  cbv iota.
  unfold Meet_env.map_typing_env, Meet_env.with_typing_env.
  cbn [Meet_env.typing_env Meet_env.adding_equations_for_names
    Meet_env.names_to_avoid Meet_env.create].
  change
    {| Meet_env.typing_env :=
         Typing_env.replace_equation
           (Typing_env.with_aliases
              (Typing_env.add_variable_definition tenv x k Name_mode.normal)
              aliases)
           (Name_var x) (alias_type_of k s);
       Meet_env.adding_equations_for_names := [];
       Meet_env.names_to_avoid := [] |}
  with
    (Meet_env.create
       (Typing_env.replace_equation
          (Typing_env.with_aliases
             (Typing_env.add_variable_definition tenv x k Name_mode.normal)
             aliases)
          (Name_var x) (alias_type_of k s))).
  rewrite unknown_on_canonical;
    [ reflexivity | exact Hfuel
    | exact (simple_type_found_carried tenv x k Name_mode.normal aliases
               (alias_type_of k s) s Hunbound Hfound) ].
Qed.

Theorem types_add_equation_alias_of_new_variable :
  types_add_equation_alias_of_new_variable_statement.
Proof.
  intros join choices fuel tenv x k s result defined Hfuel Hbottom Hunbound
    Hcanonical_x Hcanonical_s Hadd Hdemoted Hcanonical_element Hfound.
  unfold defined in *. clear defined.
  unfold Flambda2_types.add_equation, Meet_env.use_meet_env.
  cbv beta.
  rewrite (add_equation_alias_of_new_variable join choices fuel tenv x k s
             result Hfuel Hbottom Hunbound Hcanonical_x Hcanonical_s Hadd
             Hdemoted Hcanonical_element Hfound).
  reflexivity.
Qed.
