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


(* The contracts of the meet, with two parameters: what it is for a
   static environment to be valid, and what is said of the equations
   that a meet adds.

   Nothing here is a statement, and nothing here is to be reviewed
   for what it says of the compiler: the definitions below are made
   from definitions of FlambdaMeetSpec.v, FlambdaMeetStepsSpec.v and
   FlambdaMeetEnvSpec.v by a tactic that puts a parameter where they
   have [statics_valid] (FlambdaClosuresSpec.v) and one where they
   have [keeps_equations_valued] (FlambdaMeetSpec.v), and at those two
   each is the definition it was made from, by computation
   ([..._at_standard] below).

   What it is for. Every clause of those contracts that speaks of
   values supposes a valid static environment. The proofs of the
   functions of the meet never look into that supposition: they hand
   it on, and to the facts about closures that need it. So they hold
   as they are for any predicate on static environments that implies
   validity ([validity]). With [statics_valid] and
   [keeps_equations_valued], the generalized contracts are the signed
   contracts ([standard_validity]). At the predicate that is false of
   every static environment ([no_validity]) the clauses about values
   say nothing,
   and what is left is the half that speaks of environments and
   types only: what a meet keeps. That is how
   FlambdaMeetKeepsSpec.v gets, for a join that has only the half of
   its contract that is not about values, that the meet keeps what
   it keeps.

   The second parameter. The proofs of the functions of the meet use
   of [keeps_equations_valued] only seven laws ([keeps_valued_gives]
   to [keeps_valued_add_variable_definition] below). So they hold as
   they are for any relation that has the laws ([keeps_valued]). With
   the first parameter fixed to [statics_valid], choosing
   [keeps_equations_valued] gives the signed contracts. At the
   relation of FlambdaMeetValuedSpec.v ([precise_validity]) they say
   of a meet what that file states. The laws of the two relations are
   proved in FlambdaMeetValuedLaws.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaMeetStepsSpec FlambdaMeetEnvSpec
  FlambdaMeetScopesSpec FlambdaMeetHeadsSpec FlambdaMeetRowLikeSpec
  FlambdaMeetFuelSpec FlambdaMeetValuedSpec FlambdaMeetValuedLaws.
Import ListNotations.

(* A predicate on static environments that implies validity; and a
   relation between an environment and a valuation before a step and
   after it, with the laws that the proofs of the meet use of
   [keeps_equations_valued]. *)
Class validity : Type := {
  valid : static_env -> Prop;
  valid_statics :
    ∀ statics : static_env, valid statics -> statics_valid statics;
  keeps_valued : Typing_env.t -> Typing_env.t -> env -> env -> Prop;
  (* It gives what the contract says of the equations. *)
  keeps_valued_gives :
    ∀ (tenv tenv' : Typing_env.t) (valuation valuation' : env),
      keeps_valued tenv tenv' valuation valuation' ->
      keeps_equations_valued tenv tenv' valuation valuation';
  keeps_valued_refl :
    ∀ (tenv : Typing_env.t) (valuation : env),
      keeps_valued tenv tenv valuation valuation;
  keeps_valued_trans :
    ∀ (tenv1 tenv2 tenv3 : Typing_env.t)
      (valuation1 valuation2 valuation3 : env),
      keeps_valued tenv1 tenv2 valuation1 valuation2 ->
      keeps_valued tenv2 tenv3 valuation2 valuation3 ->
      keeps_valued tenv1 tenv3 valuation1 valuation3;
  (* A name that has a value is given a type. *)
  keeps_valued_replace_equation :
    ∀ (tenv : Typing_env.t) (n : name) (ty : flambda_type) (valuation : env)
      (v : value),
      value_of_name valuation n = Some v ->
      keeps_valued tenv (Typing_env.replace_equation tenv n ty) valuation
        valuation;
  (* Two canonical elements are made aliases, and the name demoted has
     a value. *)
  keeps_valued_add_alias :
    ∀ (tenv : Typing_env.t) (canonical_element1 canonical_element2 : simple)
      (result : Typing_env.add_alias_result) (valuation : env) (v : value),
      aliases_consistent (Typing_env.aliases tenv) ->
      is_canonical (Typing_env.aliases tenv) canonical_element1 ->
      is_canonical (Typing_env.aliases tenv) canonical_element2 ->
      canonical_element1 <> canonical_element2 ->
      Typing_env.add_alias tenv canonical_element1 canonical_element2
      = Some (Ok result) ->
      value_of_name valuation (Typing_env.demoted_name result) = Some v ->
      keeps_valued tenv (Typing_env.add_alias_result_t result) valuation
        valuation;
  (* The same environment, under a valuation extended from the first. *)
  keeps_valued_same_env :
    ∀ (tenv : Typing_env.t) (valuation valuation' : env),
      typing_env_invariant tenv ->
      extended_from tenv valuation valuation' ->
      keeps_valued tenv tenv valuation valuation';
  (* A variable that the environment does not know is defined. *)
  keeps_valued_add_variable_definition :
    ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind)
      (name_mode : Name_mode.t) (valuation : env),
      Typing_env.mem None tenv (Name_var x) = false ->
      keeps_valued tenv (Typing_env.add_variable_definition tenv x k name_mode)
        valuation valuation
}.

(* The laws of [keeps_equations_valued], with a predicate on static
   environments. *)
Definition validity_of (valid : static_env -> Prop)
    (valid_statics :
       ∀ statics : static_env, valid statics -> statics_valid statics)
    : validity :=
  {| valid := valid;
     valid_statics := valid_statics;
     keeps_valued := keeps_equations_valued;
     keeps_valued_gives := fun _ _ _ _ H => H;
     keeps_valued_refl := valued_refl;
     keeps_valued_trans := valued_trans;
     keeps_valued_replace_equation := valued_replace_equation;
     keeps_valued_add_alias :=
       fun tenv canonical_element1 canonical_element2 result valuation _ _ _
           _ _ Hadd _ =>
         valued_add_alias tenv canonical_element1 canonical_element2 result
           valuation Hadd;
     keeps_valued_same_env := valued_same_env;
     keeps_valued_add_variable_definition :=
       fun tenv x k name_mode valuation _ =>
         valued_add_variable_definition tenv x k name_mode valuation |}.

(* Validity itself, and what the contract says of the equations. The
   proofs that are made for any [validity] are read at this one for
   the signed statements. *)
#[global] Instance standard_validity : validity | 100 :=
  validity_of statics_valid (fun _ H => H).

(* No static environment. *)
Definition no_validity : validity :=
  validity_of (fun _ => False) (fun _ (H : False) => match H with end).

(* Validity itself, and the precise relation of
   FlambdaMeetValuedSpec.v. *)
Definition precise_validity : validity :=
  {| valid := statics_valid;
     valid_statics := fun _ H => H;
     keeps_valued := keeps_precisely;
     keeps_valued_gives := precisely_gives;
     keeps_valued_refl := precisely_refl;
     keeps_valued_trans := precisely_trans;
     keeps_valued_replace_equation := precisely_replace_equation;
     keeps_valued_add_alias := precisely_add_alias;
     keeps_valued_same_env := precisely_same_env;
     keeps_valued_add_variable_definition :=
       precisely_add_variable_definition |}.

(* [meet_expanded_head_sound], [join_scoped_envs_sound]
   (FlambdaMeetSpec.v), [meet_call_ok] and [part_meet_ok]
   (FlambdaMeetStepsSpec.v), with [valid] where they have
   [statics_valid] and [keeps_valued] where they have
   [keeps_equations_valued], using the corresponding parameterized
   contracts where they are nested. *)
Definition meet_expanded_head_sound_for {V : validity}
    : meet_expanded_head -> Prop :=
  ltac:(let t :=
          eval cbv delta [meet_expanded_head_sound] in meet_expanded_head_sound
        in
        let f := eval pattern statics_valid, keeps_equations_valued in t in
        lazymatch f with
        | ?F _ _ => exact (F valid keeps_valued)
        end).

Definition join_scoped_envs_sound_for {V : validity}
    : join_scoped_envs -> Prop :=
  ltac:(let t :=
          eval cbv delta [join_scoped_envs_sound] in join_scoped_envs_sound
        in
        let f :=
          eval pattern statics_valid, keeps_equations_valued,
            meet_expanded_head_sound
          in t
        in
        lazymatch f with
        | ?F _ _ _ => exact (F valid keeps_valued meet_expanded_head_sound_for)
        end).

Definition meet_call_ok_for {V : validity} :=
  ltac:(let t := eval cbv delta [meet_call_ok] in (@meet_call_ok) in
        let f := eval pattern statics_valid, keeps_equations_valued in t in
        lazymatch f with
        | ?F _ _ => exact (F valid keeps_valued)
        end).

Definition part_meet_ok_for {V : validity} :=
  ltac:(let t := eval cbv delta [part_meet_ok] in (@part_meet_ok) in
        let f := eval pattern (@meet_call_ok) in t in
        lazymatch f with
        | ?F _ => exact (F (@meet_call_ok_for V))
        end).

Arguments meet_call_ok_for {V A}%_type_scope fits satisfied menv a1 a2 result.
Arguments part_meet_ok_for {V A}%_type_scope fits satisfied meet.

(* [meet_env_added] and [meet_env_sound] (FlambdaMeetEnvSpec.v), with
   [keeps_valued] where the first has [keeps_equations_valued]. *)
Definition meet_env_added_for {V : validity} :=
  ltac:(let t := eval cbv delta [meet_env_added] in meet_env_added in
        let f := eval pattern keeps_equations_valued in t in
        lazymatch f with
        | ?F _ => exact (F keeps_valued)
        end).

Definition meet_env_sound_for {V : validity} :=
  ltac:(let t := eval cbv delta [meet_env_sound] in meet_env_sound in
        let f := eval pattern meet_env_added in t in
        lazymatch f with
        | ?F _ => exact (F (@meet_env_added_for V))
        end).

(* Four definitions of the other files of statements are made of those:
   [meet_disjunction_right] (FlambdaMeetScopesSpec.v),
   [type_part_meet_ok] (FlambdaMeetHeadsSpec.v),
   [meet_row_like_for_closures_right] (FlambdaMeetRowLikeSpec.v) and
   [value_heads_right] (FlambdaMeetFuelSpec.v). The same is done to
   them. *)
Definition meet_disjunction_right_for {V : validity} : Prop :=
  ltac:(let t :=
          eval cbv delta [meet_disjunction_right] in meet_disjunction_right
        in
        let f :=
          eval pattern statics_valid, (@part_meet_ok), (@meet_call_ok),
            meet_expanded_head_sound, join_scoped_envs_sound
          in t
        in
        lazymatch f with
        | ?F _ _ _ _ _ =>
          exact
            (F valid (@part_meet_ok_for V) (@meet_call_ok_for V)
               meet_expanded_head_sound_for join_scoped_envs_sound_for)
        end).

Definition type_part_meet_ok_for {V : validity} :=
  ltac:(let t := eval cbv delta [type_part_meet_ok] in (@type_part_meet_ok) in
        let f := eval pattern (@part_meet_ok) in t in
        lazymatch f with
        | ?F _ => exact (F (@part_meet_ok_for V))
        end).

Arguments type_part_meet_ok_for {V X}%_type_scope to_type v meet.

Definition meet_row_like_for_closures_right_for {V : validity} : Prop :=
  ltac:(let t :=
          eval cbv delta [meet_row_like_for_closures_right] in
            meet_row_like_for_closures_right
        in
        let f :=
          eval pattern (@type_part_meet_ok), meet_expanded_head_sound,
            join_scoped_envs_sound
          in t
        in
        lazymatch f with
        | ?F _ _ _ =>
          exact
            (F (@type_part_meet_ok_for V) meet_expanded_head_sound_for
               join_scoped_envs_sound_for)
        end).

Definition value_heads_right_for {V : validity} :=
  ltac:(let t := eval cbv delta [value_heads_right] in value_heads_right in
        let f := eval pattern (@part_meet_ok) in t in
        lazymatch f with
        | ?F _ => exact (F (@part_meet_ok_for V))
        end).

(* A statement of the files of the meet, with the ten definitions
   above where it has those of the signed files, [valid] where it has
   [statics_valid] and [keeps_valued] where it has
   [keeps_equations_valued]. *)
Ltac generalise_validity X :=
  let t := eval cbv delta [X] in X in
  let f :=
    eval pattern statics_valid, keeps_equations_valued, (@part_meet_ok),
      (@meet_call_ok), meet_expanded_head_sound, join_scoped_envs_sound,
      meet_disjunction_right, (@type_part_meet_ok),
      meet_row_like_for_closures_right, value_heads_right, meet_env_added,
      meet_env_sound
    in t
  in
  lazymatch f with
  | ?F _ _ _ _ _ _ _ _ _ _ _ _ =>
    lazymatch goal with
    | V : validity |- _ =>
      let g :=
        eval cbv beta in
          (F (@valid V) (@keeps_valued V) (@part_meet_ok_for V)
             (@meet_call_ok_for V) (@meet_expanded_head_sound_for V)
             (@join_scoped_envs_sound_for V) (@meet_disjunction_right_for V)
             (@type_part_meet_ok_for V)
             (@meet_row_like_for_closures_right_for V)
             (@value_heads_right_for V) (@meet_env_added_for V)
             (@meet_env_sound_for V))
      in
      exact g
    end
  end.

Notation "'for_validity' X" := (ltac:(generalise_validity X))
  (at level 10, X at level 9, only parsing).

(* At validity itself, the four are the signed definitions. *)
Lemma meet_expanded_head_sound_at_standard (meet_head : meet_expanded_head) :
  meet_expanded_head_sound_for (V := standard_validity) meet_head
  = meet_expanded_head_sound meet_head.
Proof. reflexivity. Qed.

Lemma join_scoped_envs_sound_at_standard (join : join_scoped_envs) :
  join_scoped_envs_sound_for (V := standard_validity) join
  = join_scoped_envs_sound join.
Proof. reflexivity. Qed.

Lemma meet_call_ok_at_standard {A : Type} (fits : Typing_env.t -> A -> Prop)
    (satisfied : static_env -> env -> A -> Prop) (menv : Meet_env.t)
    (a1 a2 : A) (result : Meet_result.t A) :
  meet_call_ok_for (V := standard_validity) fits satisfied menv a1 a2 result
  = meet_call_ok fits satisfied menv a1 a2 result.
Proof. reflexivity. Qed.

Lemma part_meet_ok_at_standard {A : Type} (fits : Typing_env.t -> A -> Prop)
    (satisfied : static_env -> env -> A -> Prop)
    (meet : Meet_env.t -> A -> A -> option (Meet_result.t A)) :
  part_meet_ok_for (V := standard_validity) fits satisfied meet
  = part_meet_ok fits satisfied meet.
Proof. reflexivity. Qed.

(* With no valid static environment, every meet of expanded types has
   the contract that speaks of values. *)
Lemma meet_expanded_head_sound_at_none (meet_head : meet_expanded_head) :
  meet_expanded_head_sound_for (V := no_validity) meet_head.
Proof.
  unfold meet_expanded_head_sound_for.
  intros statics valuation menv expanded1 expanded2 v result. cbv zeta.
  intros Hwf Hvalid. destruct Hvalid.
Qed.
