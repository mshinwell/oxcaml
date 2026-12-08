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

(* THE ORIGIN OF THIS FILE. The proof of [let_static_bindings_rebuilt]
   goes as the proof of [let_static_rebuilt] of
   FlambdaModelLetStaticProofs.v goes, a file of this folder, and
   applies two lemmas of that file ([let_static_alone],
   [no_code_keeps_closed]). The proof that a group with [Simple]s
   replaced gives what the group gives ([static_bindings_replaced_eval])
   goes by induction on the group and by the cases of a binding and
   of a constant, each list of [Simple]s of the rebuilt constant
   rewritten to that of the constant: so goes the proof of a lemma of
   the model, [canonical_static_bindings_sound] of
   types/naive/FlambdaAliasesProofs.v (its lines 258 to 293), a file
   of this project that has the same notice. That lemma is of another
   environment and of a function; it and its proof were read before
   this file was written, and it is not applied here. The canonical
   element is had from [simple_as_canonical] of
   FlambdaModelExitsProofs.v, which applies the model's
   [canonical_in_terms_sound]. No file of the compiler was read for
   this file. *)

(* The proofs of the statements of FlambdaModelLetStaticBindingsSpec.v.
   Nothing here needs review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaSemanticsLawsProofs FlambdaExitWorldSpec FlambdaRunUnderSpec
  FlambdaWellFormedSpec FlambdaRangeSpec FlambdaRangeProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelLetStaticSpec FlambdaModelLetStaticProofs
  FlambdaModelLetStaticBindingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A group that gives what another gives                                    *)
(* ======================================================================== *)

Theorem static_bindings_as_same : static_bindings_as_same_statement.
Proof.
  intros good tenv bindings statics statics' vars valuation _ _ Heval.
  exact Heval.
Qed.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

Theorem let_static_bindings_rebuilt : let_static_bindings_rebuilt_statement.
Proof.
  intros good good' tenv tenv' after bindings bindings' body body' Hno Has
    Hstarts Hbody vars statics hp rd valuation Hstart Hstatics Hrange.
  pose proof (let_static_alone bindings body vars statics hp rd) as Halone.
  pose proof (let_static_alone bindings' body' vars statics hp rd)
    as Halone'.
  destruct (eval_static_bindings vars bindings statics) as [statics' | ]
    eqn:Heval.
  2: { apply wrong_rebuilt_here. exact (proj2 (Halone Fails) eq_refl). }
  destruct
    (let_static_run_in_range bindings body vars statics statics' hp Hrange
       Heval)
    as [Hrun Hrange'].
  rewrite (Has statics statics' vars valuation Hstart Hrun Heval) in Halone'.
  destruct (Hstarts statics statics' vars valuation Hstart Hrun Heval)
    as [valuation' Hstart'].
  destruct
    (Hbody vars statics' hp rd valuation' Hstart'
       (no_code_keeps_closed vars bindings statics statics' Hno Heval
          Hstatics)
       Hrange')
    as [Hprogress Hends].
  split.
  - intros w Hw Hsome Hnot. apply (Halone (Leaves w)) in Hw.
    destruct (Hprogress w Hw Hsome Hnot) as [o Ho].
    exists o. apply (Halone' o). exact Ho.
  - intros o Ho. apply (Halone' o) in Ho.
    destruct (Hends o Ho) as [Hwrong | (w & Hw & Hafter)].
    + left. apply (Halone Fails). exact Hwrong.
    + right. exists w.
      split; [ apply (Halone (Leaves w)); exact Hw | exact Hafter ].
Qed.

Theorem let_static_starts_as : let_static_starts_as_statement.
Proof.
  intros good good' tenv bindings bindings' tenv' Has Hstarts statics statics'
    vars valuation Hstart Hrun Heval.
  exact (Hstarts statics statics' vars valuation Hstart Hrun
           (Has statics statics' vars valuation Hstart Hrun Heval)).
Qed.

(* ======================================================================== *)
(* A group with [Simple]s replaced                                          *)
(* ======================================================================== *)

Lemma static_const_replaced_included
    (replaced replaced' : simple -> simple -> Prop)
    (const const' : static_const) :
  (∀ s s' : simple, replaced s s' -> replaced' s s') ->
  static_const_replaced replaced const const' ->
  static_const_replaced replaced' const const'.
Proof.
  intros Hincl Hconst.
  assert
    (Hslots : ∀ slots slots' : list (value_slot * simple),
      value_slots_replaced replaced slots slots' ->
      value_slots_replaced replaced' slots slots').
  { intros slots slots' Hslots. unfold value_slots_replaced in *.
    induction Hslots as [ | slot slot' slots slots' [Hfst Hsnd] _ IH];
      constructor; [ | exact IH ].
    split; [ exact Hfst | exact (Hincl _ _ Hsnd) ]. }
  assert
    (Hsimples : ∀ ss ss' : list simple,
      Forall2 replaced ss ss' -> Forall2 replaced' ss ss').
  { intros ss ss' Hss.
    induction Hss as [ | s s' ss ss' Hs _ IH]; constructor;
      [ exact (Hincl _ _ Hs) | exact IH ]. }
  destruct Hconst
    as [code slots slots' Hreplaced
       | slot symbols decls slots slots' Hreplaced
       | tag fields fields' Hreplaced
       | contents contents' Hreplaced
       | bytes
       | elements elements' Hreplaced];
    constructor; auto.
Qed.

Theorem binding_replaced_included : binding_replaced_included_statement.
Proof.
  intros replaced replaced' binding binding' Hincl Hbinding.
  destruct Hbinding as [id c | id | s const const' Hconst]; constructor.
  exact (static_const_replaced_included replaced replaced' const const' Hincl
           Hconst).
Qed.

(* From a start under [tenv], [Simple]s that are replaced each by one
   that has its value have the same values, ... *)
Lemma simples_replaced_eval
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (statics : static_env) (vars valuation : env) (ss ss' : list simple) :
  starts good tenv statics vars valuation ->
  Forall2 (simple_as good tenv) ss ss' ->
  eval_simples vars ss' = eval_simples vars ss.
Proof.
  intros Hstart Hss.
  induction Hss as [ | s s' ss ss' Hs _ IH]; simpl; [ reflexivity | ].
  rewrite (Hs statics vars valuation Hstart), IH. reflexivity.
Qed.

(* ... so have value slots, ... *)
Lemma value_slots_replaced_eval
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (statics : static_env) (vars valuation : env)
    (slots slots' : list (value_slot * simple)) :
  starts good tenv statics vars valuation ->
  value_slots_replaced (simple_as good tenv) slots slots' ->
  eval_value_slots vars slots' = eval_value_slots vars slots.
Proof.
  intros Hstart Hslots.
  induction Hslots
    as [ | [slot s] [slot' s'] slots slots' [Hfst Hsnd] _ IH]; simpl;
    [ reflexivity | ].
  simpl in Hfst, Hsnd. subst slot'.
  rewrite (Hsnd statics vars valuation Hstart), IH. reflexivity.
Qed.

(* ... and a constant has the same value. *)
Lemma static_const_replaced_eval
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (statics : static_env) (vars valuation : env)
    (const const' : static_const) :
  starts good tenv statics vars valuation ->
  static_const_replaced (simple_as good tenv) const const' ->
  eval_static_const vars const' = eval_static_const vars const.
Proof.
  intros Hstart Hconst.
  destruct Hconst
    as [code slots slots' Hreplaced
       | slot symbols decls slots slots' Hreplaced
       | tag fields fields' Hreplaced
       | contents contents' Hreplaced
       | bytes
       | elements elements' Hreplaced];
    simpl.
  - rewrite (value_slots_replaced_eval good tenv statics vars valuation slots
               slots' Hstart Hreplaced).
    reflexivity.
  - rewrite (value_slots_replaced_eval good tenv statics vars valuation slots
               slots' Hstart Hreplaced).
    reflexivity.
  - rewrite (simples_replaced_eval good tenv statics vars valuation fields
               fields' Hstart Hreplaced).
    reflexivity.
  - rewrite (Hreplaced statics vars valuation Hstart). reflexivity.
  - reflexivity.
  - rewrite (simples_replaced_eval good tenv statics vars valuation elements
               elements' Hstart Hreplaced).
    reflexivity.
Qed.

(* The two groups do the same to every static environment: the
   static environment of the start is one, and those that the group
   makes on its way are others. *)
Lemma static_bindings_replaced_eval
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (statics0 : static_env) (vars valuation : env)
    (bindings bindings' : list static_binding) :
  starts good tenv statics0 vars valuation ->
  Forall2 (static_binding_replaced (simple_as good tenv)) bindings
    bindings' ->
  ∀ statics : static_env,
    eval_static_bindings vars bindings' statics
    = eval_static_bindings vars bindings statics.
Proof.
  intros Hstart Hbindings.
  induction Hbindings as [ | binding binding' bindings bindings' Hbinding _ IH];
    intros statics; [ reflexivity | ].
  destruct Hbinding as [id c | id | s const const' Hconst]; simpl.
  - destruct (lookup id (static_code statics)); [ reflexivity | apply IH ].
  - apply IH.
  - destruct (lookup s (static_values statics)); [ reflexivity | ].
    rewrite (static_const_replaced_eval good tenv statics0 vars valuation
               const const' Hstart Hconst).
    destruct (eval_static_const vars const); simpl;
      [ apply IH | reflexivity ].
Qed.

Theorem static_bindings_as_replaced : static_bindings_as_replaced_statement.
Proof.
  intros good tenv bindings bindings' Hbindings statics statics' vars
    valuation Hstart _ Heval.
  rewrite (static_bindings_replaced_eval good tenv statics vars valuation
             bindings bindings' Hstart Hbindings statics).
  exact Heval.
Qed.

Theorem static_bindings_as_canonical : static_bindings_as_canonical_statement.
Proof.
  intros good tenv bindings bindings' Hbindings.
  apply static_bindings_as_replaced.
  induction Hbindings as [ | binding binding' bindings bindings' Hbinding _ IH];
    constructor; [ | exact IH ].
  apply
    (binding_replaced_included (canonical_in_terms tenv)
       (simple_as good tenv) binding binding');
    [ | exact Hbinding ].
  intros s s' Hcanonical.
  exact (simple_as_canonical good tenv s s' Hcanonical).
Qed.
