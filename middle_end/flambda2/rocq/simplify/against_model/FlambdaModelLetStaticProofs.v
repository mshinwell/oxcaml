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

(* THE ORIGIN OF THIS FILE. The proofs of [let_static_rebuilt] and of
   [let_static_exits_shown] go as the proofs of [let_rebuilt_as] and
   of [let_exits_shown] of FlambdaModelExitsProofs.v go, a file of this
   folder: the term run alone is read off its first step
   ([let_static_alone], as [let_alone] there), and the two parts of
   the judgement are carried over that step. Lemmas of the model are
   applied by name and not followed: [step_let_static] of
   semantics/FlambdaSemanticsLawsProofs.v, [step_in_range] of
   wellformed/FlambdaRangeProofs.v, and
   [add_static_bindings_env_satisfies] of
   deprecated/simplify/FlambdaSimplifyStaticsProofs.v, files of this project.
   The first of the three has the head of the compiler's licence; the
   lemma applied is one line that Rocq computes. No file of the
   compiler was read for this file. *)

(* The proofs of the statements of FlambdaModelLetStaticSpec.v.
   Nothing here needs review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaSemanticsLawsProofs FlambdaExitWorldSpec FlambdaRunUnderSpec
  FlambdaWellFormedSpec FlambdaRangeSpec FlambdaRangeProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaSimplifyStaticsSpec FlambdaSimplifyStaticsProofs.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelLetStaticSpec.
Import ListNotations.

(* ======================================================================== *)
(* A group that binds no code                                               *)
(* ======================================================================== *)

Theorem no_code_keeps_code : no_code_keeps_code_statement.
Proof.
  intros vars bindings.
  induction bindings as [ | binding bindings IH];
    intros statics statics' Hno Heval.
  - injection Heval as <-. reflexivity.
  - simpl in Hno. apply andb_true_iff in Hno as [Hbinding Hno].
    destruct binding as [id c | id | s const]; simpl in Heval.
    + discriminate Hbinding.
    + exact (IH statics statics' Hno Heval).
    + destruct (lookup s (static_values statics)); [ discriminate Heval | ].
      destruct (eval_static_const vars const) as [allocated | ];
        [ | discriminate Heval ].
      simpl in Heval. rewrite (IH _ statics' Hno Heval). reflexivity.
Qed.

(* ======================================================================== *)
(* A [Let_static] run alone                                                 *)
(* ======================================================================== *)

(* It ends as its body does from the static environment that the group
   makes; where the group makes none, it goes wrong. *)
Lemma let_static_alone (bindings : list static_binding) (body : expr)
    (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (o : ending) :
  ends (alone (Let_static bindings body) vars statics hp rd) o
  <-> match eval_static_bindings vars bindings statics with
      | Some statics' => ends (alone body vars statics' hp rd) o
      | None => o = Fails
      end.
Proof.
  rewrite ends_step. unfold alone. rewrite step_let_static.
  destruct (eval_static_bindings vars bindings statics); reflexivity.
Qed.

Theorem let_static_run_in_range : let_static_run_in_range_statement.
Proof.
  intros bindings body vars statics statics' hp Hrange Heval.
  pose proof
    (proj1
       (start_in_range_alone (Let_static bindings body) vars statics hp
          no_reads)
       Hrange)
    as Hstate.
  assert
    (Hstep :
      step (alone (Let_static bindings body) vars statics hp no_reads)
      = Step (alone body vars statics' hp no_reads)).
  { unfold alone. rewrite step_let_static, Heval. reflexivity. }
  pose proof (step_in_range _ _ Hstate Hstep) as Hstate'.
  apply (start_in_range_alone body vars statics' hp no_reads) in Hstate'.
  destruct Hrange as (_ & Hvars & Hstatics & _).
  pose proof Hstate' as (_ & _ & Hstatics' & _).
  split; [ | exact Hstate' ].
  split; [ exact Hvars | split; [ exact Hstatics | exact Hstatics' ] ].
Qed.

(* The code of the static environment that such a group makes is
   closed, where the code before was. *)
Lemma no_code_keeps_closed (vars : env) (bindings : list static_binding)
    (statics statics' : static_env) :
  bindings_bind_no_code bindings = true ->
  eval_static_bindings vars bindings statics = Some statics' ->
  static_code_closed statics ->
  static_code_closed statics'.
Proof.
  intros Hno Heval Hclosed. unfold static_code_closed.
  rewrite (no_code_keeps_code vars bindings statics statics' Hno Heval).
  exact Hclosed.
Qed.

(* ======================================================================== *)
(* The way up and the way down                                              *)
(* ======================================================================== *)

Theorem let_static_rebuilt : let_static_rebuilt_statement.
Proof.
  intros good good' tenv tenv' after bindings body body' Hno Hstarts Hbody
    vars statics hp rd valuation Hstart Hstatics Hrange.
  pose proof (let_static_alone bindings body vars statics hp rd) as Halone.
  pose proof (let_static_alone bindings body' vars statics hp rd) as Halone'.
  destruct (eval_static_bindings vars bindings statics) as [statics' | ]
    eqn:Heval.
  2: { apply wrong_rebuilt_here. exact (proj2 (Halone Fails) eq_refl). }
  destruct
    (let_static_run_in_range bindings body vars statics statics' hp Hrange
       Heval)
    as [Hrun Hrange'].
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

Theorem let_static_exits_shown : let_static_exits_shown_statement.
Proof.
  intros good tenv tenv' bindings body k metadata uses Hno Hstarts Hbody vars
    statics hp rd w valuation Hstart Hstatics Hrange Hw Hk Hkinds Hsubkinds.
  apply
    (proj1 (let_static_alone bindings body vars statics hp rd (Leaves w)))
    in Hw.
  destruct (eval_static_bindings vars bindings statics) as [statics' | ]
    eqn:Heval; [ | discriminate Hw ].
  destruct
    (let_static_run_in_range bindings body vars statics statics' hp Hrange
       Heval)
    as [Hrun Hrange'].
  destruct (Hstarts statics statics' vars valuation Hstart Hrun Heval)
    as [valuation' Hstart'].
  exact (Hbody vars statics' hp rd w valuation' Hstart'
           (no_code_keeps_closed vars bindings statics statics' Hno Heval
              Hstatics)
           Hrange' Hw Hk Hkinds Hsubkinds).
Qed.

(* ======================================================================== *)
(* One way in which the environment follows a [Let_static]                  *)
(* ======================================================================== *)

Theorem let_static_starts_typed : let_static_starts_typed_statement.
Proof.
  intros good tenv bindings statics statics' vars valuation Hstart _ Heval.
  apply (proj2 (starts_always (add_static_bindings tenv bindings) statics'
                  vars)).
  apply
    (add_static_bindings_env_satisfies tenv statics statics' vars bindings
       Heval).
  exact (starts_satisfies good tenv statics vars valuation Hstart).
Qed.
