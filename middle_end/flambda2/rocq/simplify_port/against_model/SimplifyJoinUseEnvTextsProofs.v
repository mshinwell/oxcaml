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



(* THE TWO STATEMENTS OF
   SimplifyJoinUseEnvTextsSpec.v, PROVED: each of the two claims of
   text of the environment of a use gives, at the states of record,
   the form that the composition with the equations on the
   parameters uses of it ([with_replay_text_gives],
   [use_map_text_gives]).

   WHAT EACH PROOF USES.
   - The claim of text, AT THE STATE AFTER THE CALL (the reading of the
     text is of that state) and at the fuel and the state of the
     call.
   - That the call keeps the states of record: it is in the list of
     record ([DE.with_replay_history] among the declared calls of
     its module; [DE.map_typing_env] at the function of the text at
     its call site, [Use_env_sites.site_use_env]). Of what the
     keeping gives, only that the state after follows the state of
     the call.
   - The law that the text of an environment held follows the states
     ([de_text_follows] of [expr_state_laws]), to read the text of
     the environment given at the state of the call.
   - The Rocq text of the two functions, by unfolding: the text of
     [with_replay_history] answers the record with one field
     changed, which is not the typing environment; the text of
     [map_typing_env] runs the function on the typing environment of
     the record and answers the record with that one field
     changed.
   NOTHING IS USED of a run that raises or runs out of fuel.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env
  SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Bound_parameters Downwards_env
  Flambda2_types One_continuation_use Replay_history.
From SimplifyPortAgainstModel Require Import SimplifyExprContractsSpec
  SimplifyExprReadingsSpec SimplifyExprUpReadingsSpec
  SimplifyExprRewriteReadingsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec
  SimplifyReachedProofs SimplifyDeclCallsSpec SimplifyTextValuesSpec
  SimplifyCallSites SimplifyTextCallsSpec SimplifyListTactics
  SimplifyExprStateLawsSpec SimplifyJoinUseEnvPremiseSpec
  SimplifyJoinUseEnvTextsSpec.
Import ListNotations.

Module DEd := SimplifyPort.decl.Downwards_env.
Module DEt := SimplifyPort.env.Downwards_env.
Module Ud := SimplifyPort.decl.One_continuation_use.

(* A run at the machine of the text returns where the run of the monad
   returns. *)
Lemma port_run_returned {A : Type} (m : M A) (n : nat) (s : ocaml_state)
    (a : A) (s' : ocaml_state) :
  m_run port_machine A m n s = GReturned a s' -> run m n s = Returned a s'.
Proof.
  cbn [m_run port_machine].
  destruct (run m n s) as [a0 s0 | e s0 | ]; simpl; intro H;
    [ | discriminate H | discriminate H ].
  injection H as -> ->. reflexivity.
Qed.

Lemma port_run_of_returned {A : Type} (m : M A) (n : nat) (s : ocaml_state)
    (a : A) (s' : ocaml_state) :
  run m n s = Returned a s' -> m_run port_machine A m n s = GReturned a s'.
Proof.
  intro H. cbn [m_run port_machine]. rewrite H. reflexivity.
Qed.

(* What holds of the end of a run holds of the answer and the state
   in which it returns. *)
Lemma wp_returned {A : Type} (m : M A) (Q : A -> ocaml_state -> Prop)
    (E : exn -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) (a : A)
    (s' : ocaml_state) :
  wp m Q E n s -> run m n s = Returned a s' -> Q a s'.
Proof. unfold wp. intros H Hr. rewrite Hr in H. exact H. Qed.

(* Where a computation that runs as a text returns, the text returns
   the reading of its answer, at the same state. *)
Lemma text_of_returned {A C : Type} (m : M A) (read : A -> C) (text : M C)
    (n : nat) (s : ocaml_state) (a : A) (s' : ocaml_state) :
  run (bind m (fun a => ret (read a))) n s = run text n s ->
  run m n s = Returned a s' -> run text n s = Returned (read a) s'.
Proof.
  intros H Hr. rewrite run_bind, Hr, run_ret in H. symmetry. exact H.
Qed.

(* ======================================================================== *)
(* 1. The replay history                                                    *)
(* ======================================================================== *)

Theorem with_replay_text_gives : with_replay_text_gives_statement.
Proof.
  intros starts Xs Us Ws L Htext replay denv n s Hok Hheld.
  unfold gwp. cbn [m_run port_machine].
  match goal with
  | |- context [port_result ?r] =>
      destruct r as [denv' s' | e s' | ] eqn:Hm
  end; [ | exact I | exact I ].
  cbn [port_result].
  assert
    (Hk :
       call_keeps (record_states starts) (replay, denv)
         (DEd.with_replay_history replay denv)).
  { keeps_by (mk_call _ _ (fun p => DEd.with_replay_history (F p) (S p)))
      (replay, denv)
      using (in_list calls_Downwards_env). }
  pose proof (wp_returned _ _ _ _ _ _ _ (Hk n s Hok Hheld) Hm) as Hq.
  destruct Hq as (_ & _ & _ & Hstays).
  assert (Hd : held (record_states starts) s denv) by exact (proj2 Hheld).
  pose proof (de_text_follows _ _ _ _ L s s' denv Hstays Hd) as Hfollow.
  cbv beta in Hfollow.
  pose proof (text_of_returned _ _ _ _ _ _ _ (Htext s' replay denv n s) Hm)
    as Ht.
  unfold DEt.with_replay_history in Ht. rewrite run_bind in Ht.
  match type of Ht with
  | match ?r with _ => _ end = _ =>
      destruct r as [rh s1 | e s1 | ]
  end; [ | discriminate Ht | discriminate Ht ].
  rewrite run_ret in Ht. injection Ht as Ht _.
  unfold port_de_te, denv_typing_env. rewrite <- Ht, Hfollow. reflexivity.
Qed.

(* ======================================================================== *)
(* 2. The call that is given the function                                   *)
(* ======================================================================== *)

Theorem use_map_text_gives : use_map_text_gives_statement.
Proof.
  intros starts Xs Us Ws L Htext is_recursive params' use denv denv' n s s'
    Hok Hheld Hm.
  apply port_run_returned in Hm.
  destruct Hheld as [[Hp Hu] Hd].
  assert
    (Hk :
       call_keeps (record_states starts) (is_recursive, params', use, denv)
         (DEd.map_typing_env denv
            (Use_env_sites.add_or_meet is_recursive params' use))).
  { keeps_by Use_env_sites.site_use_env (is_recursive, params', use, denv)
      using (in_text Use_env_sites.text_calls_use_env). }
  pose proof
    (wp_returned _ _ _ _ _ _ _
       (Hk n s Hok (conj (conj (conj I Hp) Hu) Hd)) Hm) as Hq.
  destruct Hq as (_ & _ & _ & Hstays).
  pose proof (de_text_follows _ _ _ _ L s s' denv Hstays Hd) as Hfollow.
  cbv beta in Hfollow.
  pose proof
    (text_of_returned _ _ _ _ _ _ _
       (Htext s' is_recursive params' use denv n s) Hm) as Ht.
  unfold DEt.map_typing_env in Ht. rewrite run_bind in Ht.
  unfold Use_env_sites.add_or_meet in Ht. rewrite run_bind in Ht.
  match type of Ht with
  | match match ?r with _ => _ end with _ => _ end = _ =>
      destruct r as [tys s4 | e s4 | ] eqn:Htys
  end; [ | discriminate Ht | discriminate Ht ].
  match type of Ht with
  | match ?r with _ => _ end = _ =>
      destruct r as [te' s5 | e s5 | ] eqn:Heqs
  end; [ | discriminate Ht | discriminate Ht ].
  unfold DEt.with_typing_env in Ht. rewrite run_ret in Ht.
  injection Ht as Ht Hs. subst s5.
  rewrite Hfollow in Heqs.
  exists tys, s4, te'.
  split; [exact (port_run_of_returned _ _ _ _ _ Htys) | ].
  split; [exact (port_run_of_returned _ _ _ _ _ Heqs) | ].
  unfold port_de_te, denv_typing_env. rewrite <- Ht. reflexivity.
Qed.
