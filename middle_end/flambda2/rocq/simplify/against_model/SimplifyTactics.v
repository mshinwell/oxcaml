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


(* THE RULES OF THE MONAD THAT A PROOF ABOUT A FUNCTION OF SIMPLIFY STEPS
   BY, and tactics that apply them. AT THE END, two lemmas on the type
   that the variable of a result gets, for every such proof. No
   statement of this folder is here, and nothing here needs review: a
   lemma of this file is proved, and a tactic proves nothing that Rocq
   does not check. Nothing is assumed.

   [if_returns m Q] (FlambdaPortIntArithInvalidSpec.v): on every run, if
   [m] returns, what it returns has [Q].

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaSimplifyPassSpec.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Bound_var Downwards_acc Flambda2_types.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyContractsSpec.
Import ListNotations.

(* Two computations with the same runs. *)
Lemma if_returns_as_run {A : Type} (m m' : M A) (Q : A -> Prop) :
  (forall (n : nat) (s : ocaml_state), run m n s = run m' n s) ->
  if_returns m' Q -> if_returns m Q.
Proof. intros Hrun H n s. unfold wp. rewrite Hrun. exact (H n s). Qed.

(* A fact that holds under a premise, of what is returned. *)
Lemma if_returns_under {A : Type} (P : Prop) (m : M A) (Q : A -> Prop) :
  (P -> if_returns m Q) -> if_returns m (fun a => P -> Q a).
Proof.
  intros H n s. unfold wp, ends. destruct (run m n s) as [a s' | e s' | ] eqn:E;
    [ | exact I | exact I].
  intro HP. specialize (H HP n s). unfold wp, ends in H. rewrite E in H.
  exact H.
Qed.

(* A value that is returned, then the rest. *)
Lemma if_returns_ret_bind {A B : Type} (a : A) (k : A -> M B)
    (Q : B -> Prop) :
  if_returns (k a) Q -> if_returns (bind (ret a) k) Q.
Proof. intros H n s. exact (H n s). Qed.

(* Two steps, then the rest: the first step first. *)
Lemma if_returns_bind_assoc {A B C : Type} (m : M A) (f : A -> M B)
    (k : B -> M C) (Q : C -> Prop) :
  if_returns (bind m (fun a => bind (f a) k)) Q ->
  if_returns (bind (bind m f) k) Q.
Proof.
  apply if_returns_as_run. intros n s. rewrite !run_bind.
  destruct (run m n s); reflexivity.
Qed.

(* The fold of a list: what holds of the start and is kept by each call
   holds of what is returned. [inv] is of the elements gone through and
   of the value reached. *)
Lemma if_returns_fold_of_list {E A : Type} (f : E -> A -> M A)
    (inv : list E -> A -> Prop) :
  forall l : list E,
    (forall (e : E) (seen : list E) (a : A),
       In e l -> inv seen a -> if_returns (f e a) (inv (seen ++ [e]))) ->
    forall (seen : list E) (a : A),
      inv seen a -> if_returns (fold_of_list f l a) (inv (seen ++ l)).
Proof.
  induction l as [ | e l IH]; intros Hstep seen a Hinv; cbn [fold_of_list].
  - rewrite app_nil_r. apply if_returns_ret. exact Hinv.
  - eapply if_returns_bind;
      [exact (Hstep e seen a (or_introl eq_refl) Hinv) | ].
    intros a' Ha'. change (e :: l) with ([e] ++ l). rewrite app_assoc.
    apply IH; [ | exact Ha'].
    intros e' seen' a'' He'. exact (Hstep e' seen' a'' (or_intror He')).
Qed.

(* THE TACTICS. Each is for a goal [if_returns m Q]. *)

(* [m] is [ret a]. *)
Ltac m_ret := apply if_returns_ret.

(* [m] is a step and the rest, and nothing is known of the step. *)
Tactic Notation "m_any" simple_intropattern(x) :=
  apply if_returns_bind_any; intros x.

(* [m] is a step and the rest, and [H] says what the step returns. *)
Tactic Notation "m_with" constr(H) "as" simple_intropattern(x)
    simple_intropattern(Hx) :=
  eapply if_returns_bind; [exact H | intros x Hx].

(* [m] is [ret a] and the rest: the rest on [a]. *)
Ltac m_pure := apply if_returns_ret_bind; cbv beta iota.

(* [m] is two steps and the rest: the first step is taken out. *)
Ltac m_assoc := apply if_returns_bind_assoc.

(* What is known of what [m] returns gives [Q]. *)
Tactic Notation "m_weaken" constr(H) "as" simple_intropattern(x)
    simple_intropattern(Hx) :=
  eapply if_returns_weaken; [exact H | intros x Hx].

(* THE TYPE THAT THE VARIABLE OF A RESULT GETS. *)

(* The term stays with a type that says less: a type that every value
   of a type that is right satisfies is right too. *)
Lemma stays_with_a_weaker_type (tenv : FlambdaTypingEnv.Typing_env.t)
    (d : FlambdaTermLanguage.named) (ty ty' : FlambdaTypeGrammar.flambda_type) :
  outcome_correct tenv d (FlambdaSimplifyPassSpec.Stays_with_type ty) ->
  (forall statics vars v,
     FlambdaTypeMeaningSpec.type_satisfied statics vars v ty ->
     FlambdaTypeMeaningSpec.type_satisfied statics vars v ty') ->
  outcome_correct tenv d (FlambdaSimplifyPassSpec.Stays_with_type ty').
Proof.
  intros H Hweaker statics hp hp' rd rd' vars v Hsat Hexec.
  exact (Hweaker statics vars v (H statics hp hp' rd rd' vars v Hsat Hexec)).
Qed.

(* The two claims of [DA.add_variable] together ([makers]), for a type
   whose reading is a type of the model that is no alias and for which
   the model's [must_be_singleton] has an answer: the accumulator
   returned has, for the variable, a type whose reading is a type of
   the model that every value of the type given satisfies. It is the
   type given where that shows no constant, and the alias type of the
   constant where it shows one: by the model, the constant is then the
   only value of the type given. *)
Lemma variable_gets_a_type (R : readings) (HM : makers R) (dacc : DA.t)
    (x : Bound_var.t) (ty : T.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (ty_m : FlambdaTypeGrammar.flambda_type) :
  accumulator_reads R dacc tenv ->
  FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
  type_of_variable R dacc x = None ->
  type_reads R ty ty_m ->
  FlambdaTypeGrammar.get_alias_opt ty_m = None ->
  FlambdaTypeGrammar.must_be_singleton ty_m <> None ->
  if_returns (DA.add_variable dacc x ty)
    (fun dacc' =>
       exists (ty' : T.t) (ty_m' : FlambdaTypeGrammar.flambda_type),
         type_of_variable R dacc' x = Some ty'
         /\ type_reads R ty' ty_m'
         /\ forall statics vars v,
              FlambdaTypeMeaningSpec.type_satisfied statics vars v ty_m ->
              FlambdaTypeMeaningSpec.type_satisfied statics vars v ty_m').
Proof.
  intros Hacc Hbottom Hfresh Hty Halias Hanswer.
  destruct (FlambdaTypeGrammar.must_be_singleton ty_m) as [[c | ] | ]
    eqn:Hone;
    [ | | exfalso; exact (Hanswer eq_refl)].
  - m_weaken
      (make_variable_of_one_constant R HM dacc x ty tenv ty_m c Hacc Hbottom
         Hfresh Hty Halias Hone)
      as dacc' (ty' & Hvar & Hty').
    exists ty', (FlambdaTypeGrammar.this_const c).
    split; [exact Hvar | split; [exact Hty' | ]].
    intros statics vars v Hv.
    apply
      (proj2 (FlambdaTypeMeaningProofs.this_const_satisfied statics vars v c)).
    exact
      (FlambdaTypeMeaningProofs.must_be_singleton_satisfied statics vars v
         ty_m c Hone Hv).
  - m_weaken
      (make_variable R HM dacc x ty tenv ty_m Hacc Hbottom Hfresh Hty Halias
         Hone)
      as dacc' (ty' & Hvar & Hty').
    exists ty', ty_m. split; [exact Hvar | split; [exact Hty' | ]].
    intros statics vars v Hv. exact Hv.
Qed.
