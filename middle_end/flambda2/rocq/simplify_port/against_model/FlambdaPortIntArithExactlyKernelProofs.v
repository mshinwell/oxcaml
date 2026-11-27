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


(* Proofs of the statement of FlambdaPortIntArithExactlyKernelSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. This file follows no file of the compiler.

   Nothing is assumed in this file. The two contracts and the five
   claims are premises of the theorem, as the statement has them: they
   are not theorems, and a list of what a theorem rests on does not show
   them. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.contracts Require List.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Simple Simplify_primitive_result.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithTableSpec
  FlambdaPortIntArithInvalidSpec FlambdaPortIntArithInvalidProofs
  FlambdaPortIntArithOtherSideResultSpec
  FlambdaPortIntArithExactlyKernelSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* Two small facts about runs                                               *)
(* ======================================================================== *)

(* A computation that returns one value with every fuel and from every
   state: if it returns, it returns that value. The form in which the
   theorems of contracts/List.v are used. *)
Lemma if_returns_of_run {A : Type} (m : M A) (v : A) :
  (forall (n : nat) (s : ocaml_state), run m n s = Returned v s) ->
  if_returns m (fun a => a = v).
Proof. intros H n s. unfold wp. rewrite (H n s). exact eq_refl. Qed.

(* Two calls one after the other and then the rest end as the first
   call, then the second and the rest. By cases on the end of the first
   call. *)
Lemma if_returns_bind_bind {A B C : Type} (m : M A) (f : A -> M B)
    (k : B -> M C) (Q : C -> Prop) :
  if_returns (bind (bind m f) k) Q ->
  if_returns (bind m (fun a => bind (f a) k)) Q.
Proof.
  intros H n s. generalize (H n s). unfold wp.
  rewrite (run_bind (bind m f) k n s), (run_bind m f n s),
    (run_bind m (fun a => bind (f a) k) n s).
  destruct (run m n s) as [a s' | e s' | ]; intro H'; exact H'.
Qed.

(* ======================================================================== *)
(* The kernel: the set of the one element [Exactly i]                       *)
(* ======================================================================== *)

(* The port's definition on the list of the one element, call by call.
   What the port's own functions on its list return, Rocq computes. The
   contracts and the claims are used where the declared functions are
   called: the term of the number, the filter, the two lengths, the set
   of the one number, the constant, and the two makers at the end. *)
Theorem check_of_one_number : check_of_one_number_statement.
Proof.
  intros num_simple Hlength Hfilter Hcreate_simple Hcreate Hset Hterm
    Hconst op dacc original_term dbg result_var denv kind result_invalid
    i.
  unfold Tagged_arith.simplify_check_possible_results.
  (* The set is not empty. *)
  cbn [Possible_result.Set_.is_empty].
  apply (if_returns_bind_value _ _ false);
    [apply if_returns_ret; reflexivity | ].
  cbv beta iota.
  (* The first term: the named [Simple] of a simple of the number. *)
  apply (if_returns_bind _ _
           (fun named : Named.t =>
              exists s : Simple.t,
                named = SimplifyPort.decl.Flambda.Simple s
                /\ num_simple i s)).
  - cbn [Possible_result.Set_.get_singleton].
    apply (if_returns_bind_value _ _ (Some (Possible_result.Exactly i)));
      [apply if_returns_ret; reflexivity | ].
    cbv beta iota.
    exact (Hterm i).
  - intros named1 Hnamed1.
    (* The type and the simple: no simple, or a simple of the number. *)
    apply (if_returns_bind _ _
             (fun p : T.t * option Simple.t =>
                snd p = None
                \/ exists s : Simple.t, snd p = Some s /\ num_simple i s)).
    + (* The numbers of the set: the list of [i]. *)
      apply (if_returns_bind _ _ (fun is_ : list Num.t => is_ = [i])).
      * cbn [Possible_result.Set_.elements].
        apply (if_returns_bind_value _ _ [Possible_result.Exactly i]);
          [apply if_returns_ret; reflexivity | ].
        cbv beta.
        apply if_returns_of_run. intros n s.
        (* The contract: the declared filter runs as its text. Of the
           text on the port's own function and the list of the one
           element, Rocq computes what it returns. *)
        rewrite (Hfilter _ _ _ [Possible_result.Exactly i] n s).
        reflexivity.
      * intros is_ ->.
        (* The two lengths: 1 and 1. *)
        cbn [Possible_result.Set_.cardinal].
        apply (if_returns_bind_value _ _ 1).
        { apply if_returns_of_run. intros n s.
          exact
            (SimplifyPort.contracts.List.length_returns_the_length Hlength
               _ [Possible_result.Exactly i] n s). }
        cbv beta.
        apply (if_returns_bind_value _ _ 1).
        { apply if_returns_of_run. intros n s.
          exact
            (SimplifyPort.contracts.List.length_returns_the_length Hlength
               Num.t [i] n s). }
        cbv beta.
        change (1 =? 1) with true. cbv beta iota.
        (* The set of the one number, and the port's [these]. *)
        apply (if_returns_bind _ _
                 (fun nums : Num.Set_.t =>
                    if_returns (Num.Set_.get_singleton nums)
                      (fun answer : option Num.t =>
                         answer = None \/ answer = Some i)));
          [exact (Hset i) | ].
        intros nums Hnums.
        unfold Tagged.these.
        (* The type: whatever it is. *)
        apply if_returns_bind_any. intro ty.
        apply (if_returns_bind _ _
                 (fun simple_opt : option Simple.t =>
                    simple_opt = None
                    \/ exists s : Simple.t,
                         simple_opt = Some s /\ num_simple i s)).
        -- apply (if_returns_bind _ _
                    (fun answer : option Num.t =>
                       answer = None \/ answer = Some i));
             [exact Hnums | ].
           intros answer [-> | ->]; cbv beta iota.
           ++ apply if_returns_ret. left. reflexivity.
           ++ (* The constant of the number, and its simple. *)
              apply (if_returns_bind_bind (Num.to_const i)
                       SimplifyPort.decl.Simple.const).
              apply (if_returns_bind _ _
                       (fun s : Simple.t => num_simple i s));
                [exact (Hconst i) | ].
              intros s Hs. apply if_returns_ret. right. exists s.
              split; [reflexivity | exact Hs].
        -- intros simple_opt Hsimple_opt. apply if_returns_ret.
           exact Hsimple_opt.
    + intros [ty simple_opt] Hsimple. cbn [snd] in Hsimple.
      cbv beta iota.
      (* The type of the result variable: whatever comes back. *)
      apply if_returns_bind_any. intro dacc'.
      destruct Hsimple as [-> | (s & -> & Hs)]; cbv beta iota.
      * (* No simple: the term that the first call returned. *)
        destruct Hnamed1 as (s & -> & Hs).
        eapply if_returns_weaken; [exact (Hcreate s false dacc') | ].
        intros r Hr. exists s. split; [exact Hs | exact Hr].
      * (* A simple: the two makers. *)
        eapply if_returns_bind; [exact (Hcreate_simple s) | ].
        intros named2 ->.
        eapply if_returns_weaken; [exact (Hcreate s false dacc') | ].
        intros r Hr. exists s. split; [exact Hs | exact Hr].
Qed.
