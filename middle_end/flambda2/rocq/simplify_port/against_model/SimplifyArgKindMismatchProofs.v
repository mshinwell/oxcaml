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

(* THE PROOF OF THE STATEMENT OF SimplifyArgKindMismatchSpec.v: under
   three contracts of references and of [List.iter], and the group
   [writes_no_reference], [arg_kind_mismatch] of the text of Simplify
   answers by the tests of the kinds.

   HOW. The run of [mk_ref false] returns a reference that holds false
   ([mk_ref_holds]). [List.iter] runs as the text of [iter]
   ([iter_is_its_text]), and the rule [wp_iter] of contracts/List.v
   walks it with an invariant over the part of the list that is done
   ([done_so_far]): either the reference holds false and every test of
   that part returned that the kinds are equal, or it holds true and
   some test of that part returned that they differ. A test keeps the
   invariant: its three calls keep what every reference holds (the
   group); where the kinds differ and the checks are on, the fatal
   error never returns; where they are off, the reference holds true
   after [:=]
   ([set_holds]). At the end the read of the reference returns what it
   holds, which is the answer.

   USED: of contracts/Port_monad.v, [mk_ref_holds] (the reference
   starts false) and [set_holds] (true after the write); of
   contracts/List.v, [iter_is_its_text] (through [wp_iter]); the three
   fields of the group, each where its call runs. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_primitive.
From SimplifyPort.contracts Require List Port_monad.
From SimplifyPort.decl Require Flambda2_types Flambda_features
  Flambda_kind Flambda_primitive.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyArgKindMismatchSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The invariant                                                         *)
(* ======================================================================== *)

(* Over the part [pre] of the list that is done, in the state [s]: the
   reference [r] holds false and every test of [pre] returned that the
   kinds are equal, or it holds true and some test of [pre] returned
   that they differ. *)
Definition done_so_far (r : ref bool) (pre : list (T.t * K.t))
    (s : ocaml_state) : Prop :=
  (SimplifyPort.contracts.Port_monad.holds r s false
   /\ Forall (fun test => kind_tested (fst test) (snd test) true) pre)
  \/ (SimplifyPort.contracts.Port_monad.holds r s true
      /\ Exists (fun test => kind_tested (fst test) (snd test) false) pre).

(* A call that keeps what every reference holds keeps the invariant, if
   it returns. *)
Lemma done_so_far_kept {B : Type} (m : M B) (r : ref bool)
    (pre : list (T.t * K.t)) (n : nat) (s : ocaml_state) (b : B)
    (s' : ocaml_state) :
  SimplifyPort.contracts.Port_monad.keeps_references m ->
  SimplifyPort.Port_monad.run m n s = Returned b s' ->
  done_so_far r pre s -> done_so_far r pre s'.
Proof.
  intros Hkeeps Hrun [[Hh Hall] | [Hh Hex]].
  - left. split; [ | exact Hall].
    pose proof (Hkeeps bool r false n s Hh) as H.
    rewrite Hrun in H. exact H.
  - right. split; [ | exact Hex].
    pose proof (Hkeeps bool r true n s Hh) as H.
    rewrite Hrun in H. exact H.
Qed.

(* One more test that returned that the kinds are equal: the invariant
   holds of the longer part. *)
Lemma done_so_far_equal (r : ref bool) (pre : list (T.t * K.t))
    (test : T.t * K.t) (s : ocaml_state) :
  done_so_far r pre s ->
  kind_tested (fst test) (snd test) true ->
  done_so_far r (pre ++ [test]) s.
Proof.
  intros [[Hh Hall] | [Hh Hex]] Htest.
  - left. split; [exact Hh | ].
    apply Forall_app. split; [exact Hall | constructor; [exact Htest | ]].
    constructor.
  - right. split; [exact Hh | ].
    apply Exists_app. left. exact Hex.
Qed.

(* One more test that returned that the kinds differ, in a state in
   which the reference holds true: the invariant holds of the longer
   part. *)
Lemma done_so_far_differ (r : ref bool) (pre : list (T.t * K.t))
    (test : T.t * K.t) (s : ocaml_state) :
  SimplifyPort.contracts.Port_monad.holds r s true ->
  kind_tested (fst test) (snd test) false ->
  done_so_far r (pre ++ [test]) s.
Proof.
  intros Hh Htest. right. split; [exact Hh | ].
  apply Exists_app. right. constructor. exact Htest.
Qed.

(* Two values that one reference holds in one state are one value. *)
Lemma holds_one_value {A : Type} (r : ref A) (s : ocaml_state) (v w : A) :
  SimplifyPort.contracts.Port_monad.holds r s v ->
  SimplifyPort.contracts.Port_monad.holds r s w -> v = w.
Proof.
  intros Hv Hw. pose proof (Hv 0) as H. rewrite (Hw 0) in H.
  injection H as H. symmetry. exact H.
Qed.

(* ======================================================================== *)
(* 2. The theorem                                                           *)
(* ======================================================================== *)

Theorem arg_kind_mismatch_answer : arg_kind_mismatch_answer_statement.
Proof.
  intros Hmk Hset Hiter Hkeep prim tests n s.
  unfold SimplifyPort.Simplify_primitive.arg_kind_mismatch.
  apply wp_bind. unfold wp at 1.
  destruct (SimplifyPort.Port_monad.run (mk_ref false) n s)
    as [r s1 | e s1 | ] eqn:Hr; cbn [ends]; [ | exact I | exact I].
  pose proof (Hmk bool false n s r s1 Hr) as Hfalse.
  unfold seq. apply wp_bind.
  match goal with
  | |- wp (SimplifyPort.decl.List.iter ?f tests) _ _ _ _ =>
      assert (Hw :
        wp (SimplifyPort.decl.List.iter f tests)
          (fun _ => done_so_far r tests) any_exn n s1)
  end.
  - apply (SimplifyPort.contracts.List.wp_iter Hiter).
    + intros pre [ty expected] post s2 _ HI. cbn beta iota.
      apply wp_bind. unfold wp at 1.
      destruct (SimplifyPort.Port_monad.run (T.kind ty) n s2)
        as [k s3 | e s3 | ] eqn:Hk; cbn [ends]; [ | exact I | exact I].
      pose proof (done_so_far_kept _ r pre n s2 k s3
                    (kind_keeps Hkeep ty) Hk HI) as HI3.
      apply wp_bind. unfold wp at 1.
      destruct (SimplifyPort.Port_monad.run (K.equal k expected) n s3)
        as [same s4 | e s4 | ] eqn:He; cbn [ends]; [ | exact I | exact I].
      pose proof (done_so_far_kept _ r pre n s3 same s4
                    (equal_keeps Hkeep k expected) He HI3) as HI4.
      assert (Htest : kind_tested ty expected same).
      { exists k. split.
        - exists n, s2, s3. exact Hk.
        - exists n, s3, s4. exact He. }
      destruct same; cbn [negb].
      * apply wp_ret. exact (done_so_far_equal r pre (ty, expected) s4 HI4
                               Htest).
      * apply wp_bind. unfold wp at 1.
        destruct (SimplifyPort.Port_monad.run
                    (SimplifyPort.decl.Flambda_features.kind_checks tt) n s4)
          as [checks s5 | e s5 | ] eqn:Hc; cbn [ends];
          [ | exact I | exact I].
        pose proof (done_so_far_kept _ r pre n s4 checks s5
                      (kind_checks_keeps Hkeep) Hc HI4) as HI5.
        destruct checks.
        -- apply wp_never_returns; [ | intros; exact I].
           intros a s'. unfold fatal_errorf8.
           apply fatal_errorf_args_never_returns.
        -- unfold wp.
           destruct (SimplifyPort.Port_monad.run (set r true) n s5)
             as [u s6 | e s6 | ] eqn:Hs; cbn [ends]; try exact I.
           exact (done_so_far_differ r pre (ty, expected) s6
                    (Hset bool r true n s5 u s6 Hs) Htest).
    + left. split; [exact Hfalse | constructor].
  - eapply wp_weaken; [exact Hw | | intros; exact I].
    intros u s2 HI. unfold wp.
    destruct HI as [[Hh Hall] | [Hh Hex]]; rewrite (Hh n); cbn [ends].
    + exact Hall.
    + exact Hex.
Qed.
