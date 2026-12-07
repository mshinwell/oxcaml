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



(* A WITNESS, NOT A RESULT ABOUT SIMPLIFY. Proofs of the statements of
   FlambdaModelTagsJoinInstanceSpec.v, by computation of the model's
   functions. Nothing here needs review but that each theorem has the
   statement of its name. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypeMeaningBoolSpec
  FlambdaTypeMeaningBoolProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinEnvSpec
  FlambdaJoinTypesExamplesSpec FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetExamplesSpec
  FlambdaJoinRepairProofs.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelTagsJoinInstanceSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* What the functions answer, computed once                                 *)
(* ======================================================================== *)

Definition the_use : Typing_env.t :=
  Eval vm_compute in nth 0 tags_instance_uses Typing_env.create.

Definition the_target : Typing_env.t :=
  Eval vm_compute in
    match tags_instance_joined with
    | Some (target, _) => target
    | None => Typing_env.create
    end.

Definition the_analysis : Analysis.t unit :=
  Eval vm_compute in
    match tags_instance_joined with
    | Some (_, analysis) => analysis
    | None => Analysis.empty
    end.

Lemma joined_answer : tags_instance_joined = Some (the_target, the_analysis).
Proof. vm_compute. reflexivity. Qed.

Lemma use_at_first : use_at tags_instance_inputs 0%nat the_use.
Proof. exists tt. vm_compute. reflexivity. Qed.

(* ======================================================================== *)
(* Tests, and what each gives                                               *)
(* ======================================================================== *)

Definition is_immediate_b (w : value) : bool :=
  match w with
  | Value_const (Tagged_immediate _) => true
  | _ => false
  end.

Lemma is_immediate_b_true (w : value) :
  is_immediate w -> is_immediate_b w = true.
Proof. intros [i ->]. reflexivity. Qed.

(* No name under a [Get_tag] relation in the type holds an immediate. *)
Definition type_tags_b (valuation : env) (ty : flambda_type) : bool :=
  forallb
    (fun x =>
       match value_of_name valuation x with
       | Some w => negb (is_immediate_b w)
       | None => true
       end)
    (tag_names ty).

Lemma type_tags_b_sound (valuation : env) (ty : flambda_type) :
  type_tags_b valuation ty = true -> type_tags_of_blocks valuation ty.
Proof.
  intros Htest x w Hin Hvalue Himmediate.
  unfold type_tags_b in Htest. rewrite forallb_forall in Htest.
  specialize (Htest x Hin). rewrite Hvalue in Htest.
  rewrite (is_immediate_b_true w Himmediate) in Htest. discriminate Htest.
Qed.

(* The same of every type that the environment has. *)
Definition env_tags_b (valuation : env) (tenv : Typing_env.t) : bool :=
  forallb (fun entry => type_tags_b valuation (fst (snd entry)))
    (Typing_env.names_to_types tenv).

Lemma env_tags_b_sound (valuation : env) (tenv : Typing_env.t) :
  env_tags_b valuation tenv = true -> tags_of_blocks valuation tenv.
Proof.
  intros Htest n ty mode Hlookup.
  apply (keyed_lookup_in name_eqb name_eqb_decides_equality) in Hlookup.
  unfold env_tags_b in Htest. rewrite forallb_forall in Htest.
  exact (type_tags_b_sound valuation ty (Htest (n, (ty, mode)) Hlookup)).
Qed.

(* Every variable that the environment has a type for has a value in
   range. *)
Definition valued_b (tenv : Typing_env.t) (valuation : env) : bool :=
  forallb
    (fun entry =>
       match fst entry with
       | Name_var x =>
         match lookup x valuation with
         | Some v => value_in_range v
         | None => false
         end
       | Name_symbol _ => true
       end)
    (Typing_env.names_to_types tenv).

Lemma valued_b_sound (tenv : Typing_env.t) (valuation : env) :
  valued_b tenv valuation = true -> tags_instance_valued tenv valuation.
Proof.
  intros Htest x Hx. unfold knows, Typing_env.mem in Hx.
  destruct
    (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv))
    as [[ty mode] | ] eqn:Hlookup; [ | discriminate Hx ].
  apply (keyed_lookup_in name_eqb name_eqb_decides_equality) in Hlookup.
  unfold valued_b in Htest. rewrite forallb_forall in Htest.
  specialize (Htest _ Hlookup). cbn [fst] in Htest.
  destruct (lookup x valuation) as [v | ]; [ | discriminate Htest ].
  exists v. split; [ reflexivity | exact Htest ].
Qed.

(* The definitions hold at an index. *)
Definition definitions_b
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) (valuation valuation' : env) : bool :=
  forallb
    (fun definition =>
       match Simples_in_joined_envs.find index (fst (snd definition)) with
       | None => true
       | Some simple =>
         match eval_simple valuation simple with
         | None => true
         | Some v =>
           match lookup (fst definition) valuation' with
           | Some v' => value_eqb v' v
           | None => false
           end
         end
       end)
    definitions.

Lemma definitions_b_sound
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) (valuation valuation' : env) :
  definitions_b definitions index valuation valuation' = true ->
  definitions_hold definitions index valuation valuation'.
Proof.
  intros Htest x simples kind simple v Hlookup Hfind Heval.
  apply lookup_in in Hlookup.
  unfold definitions_b in Htest. rewrite forallb_forall in Htest.
  specialize (Htest _ Hlookup). cbn [fst snd] in Htest.
  rewrite Hfind, Heval in Htest.
  destruct (lookup x valuation') as [v' | ]; [ | discriminate Htest ].
  apply (proj1 (value_eqb_decides_equality v' v)) in Htest.
  rewrite Htest. reflexivity.
Qed.

(* Two more variables, that the environment does not know, change
   nothing of what it knows. *)
Lemma agrees_with_two_more (tenv : Typing_env.t) (a b : variable)
    (va vb : value) (valuation : env) :
  Typing_env.mem None tenv (Name_var a) = false ->
  Typing_env.mem None tenv (Name_var b) = false ->
  agrees_on_known tenv valuation ((a, va) :: (b, vb) :: valuation).
Proof.
  intros Ha Hb x Hx. unfold knows in Hx. simpl.
  destruct (Pos.eqb x a) eqn:Hxa.
  { apply Pos.eqb_eq in Hxa. subst x. rewrite Ha in Hx. discriminate Hx. }
  destruct (Pos.eqb x b) eqn:Hxb.
  { apply Pos.eqb_eq in Hxb. subst x. rewrite Hb in Hx. discriminate Hx. }
  reflexivity.
Qed.

(* ======================================================================== *)
(* The three environments are satisfied                                     *)
(* ======================================================================== *)

Lemma use_satisfied (statics : static_env) :
  typing_env_satisfied_strictly statics tags_instance_valuation_of_use
    the_use.
Proof.
  apply entries_give_strict_satisfaction.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - change (aliases_respected Aliases.empty tags_instance_valuation_of_use).
    apply empty_respected.
Qed.

Lemma source_satisfied (statics : static_env) :
  typing_env_satisfied_strictly statics tags_instance_valuation_of_use
    (source tags_instance_inputs).
Proof.
  apply entries_give_strict_satisfaction.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - change (aliases_respected Aliases.empty tags_instance_valuation_of_use).
    apply empty_respected.
Qed.

Lemma target_satisfied (statics : static_env) :
  typing_env_satisfied_strictly statics tags_instance_valuation_of_target
    the_target.
Proof.
  apply entries_give_strict_satisfaction.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - change
      (aliases_respected Aliases.empty tags_instance_valuation_of_target).
    apply empty_respected.
Qed.

(* ======================================================================== *)
(* The parameter is under its own tag                                       *)
(* ======================================================================== *)

Lemma target_type_of_p :
  ∃ mode : Binding_time.With_name_mode.t,
    Keyed.lookup name_eqb (Name_var example_p)
      (Typing_env.names_to_types the_target)
    = Some (tags_instance_type_of_p, mode).
Proof. eexists. lazy. reflexivity. Qed.

Lemma p_under_get_tag : Name_var example_p ∈ tag_names tags_instance_type_of_p.
Proof. vm_compute. left. reflexivity. Qed.

Lemma no_tags_at_target (valuation'' : env) :
  agrees_on_known the_use tags_instance_valuation_of_use valuation'' ->
  ~ tags_of_blocks valuation'' the_target.
Proof.
  intros Hagree Htags.
  destruct target_type_of_p as [mode Hlookup].
  assert (Hknows : knows the_use example_p) by (vm_compute; reflexivity).
  pose proof (Hagree example_p Hknows) as Hp.
  apply
    (Htags (Name_var example_p) tags_instance_type_of_p mode Hlookup
       (Name_var example_p) (Value_const (Tagged_immediate 0))
       p_under_get_tag).
  - exact Hp.
  - exists 0. reflexivity.
Qed.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Theorem tags_instance_target : tags_instance_target_statement.
Proof.
  destruct target_type_of_p as [mode Hlookup].
  exists the_target, the_analysis, mode.
  split; [ vm_compute; reflexivity | ].
  split; [ exact joined_answer | ].
  split; [ vm_compute; reflexivity | ].
  split; [ exact Hlookup | exact p_under_get_tag ].
Qed.

Theorem tags_do_not_pass_join : tags_do_not_pass_join_statement.
Proof.
  intros statics. exists the_use, the_target, the_analysis.
  unfold tags_instance_valuation_of_target.
  split; [ exact use_at_first | ].
  split; [ exact joined_answer | ].
  split; [ exact (use_satisfied statics) | ].
  split; [ exact (source_satisfied statics) | ].
  split; [ apply env_tags_b_sound; vm_compute; reflexivity | ].
  split; [ apply valued_b_sound; vm_compute; reflexivity | ].
  split; [ exact (target_satisfied statics) | ].
  split; [ apply agrees_with_two_more; vm_compute; reflexivity | ].
  split; [ apply agrees_with_two_more; vm_compute; reflexivity | ].
  split; [ apply definitions_b_sound; vm_compute; reflexivity | ].
  split; [ apply definitions_b_sound; vm_compute; reflexivity | ].
  split; [ apply valued_b_sound; vm_compute; reflexivity | ].
  exact no_tags_at_target.
Qed.
