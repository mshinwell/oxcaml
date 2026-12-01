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


(* The proofs of the two statements of SimplifySimpleSpec.v. Nothing
   here needs review but that each theorem has the statement of its
   name. Nothing is assumed in this file: the readings, the two groups
   of contracts and the premises of the statements are premises of the
   theorems, as the statements have them. This file follows no file of
   the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_simple.
From SimplifyPort.decl Require Coercion Downwards_acc Flambda2_types List
  Name_mode Simple.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyReadingsSpec
  SimplifyContractsSpec SimplifyTactics SimplifyAccumulatorContractsSpec
  SimplifySimpleContractsSpec SimplifySimpleSpec.
Import ListNotations.

(* ======================================================================== *)
(* The rules of the monad for exceptions                                    *)
(* ======================================================================== *)

(* A body that is matched for an exception, then the rest: what the body
   returns, then what the rest returns; the handler, of what it is
   given. *)
Lemma if_returns_match_exn {P A B : Type} {C : Carried P}
    (body : unit -> M A) (e : exception P) (handler : P -> M B)
    (k : A -> M B) (Pa : A -> Prop) (Q : B -> Prop) :
  if_returns (body tt) Pa ->
  (forall a : A, Pa a -> if_returns (k a) Q) ->
  (forall p : P, if_returns (handler p) Q) ->
  if_returns (match_exn body e handler k) Q.
Proof.
  intros Hbody Hk Hhandler n s. apply wp_match_exn.
  specialize (Hbody n s). unfold wp, ends in Hbody |- *. unfold handled.
  destruct (run (body tt) n s) as [a s' | x s' | ];
    [exact (Hk a Hbody n s') | | exact I].
  destruct (exn_match e x) as [p | ]; [exact (Hhandler p n s') | exact I].
Qed.

(* A computation that never returns. *)
Lemma if_returns_of_none {A : Type} (m : M A) (Q : A -> Prop) :
  (forall (n : nat) (s : ocaml_state) (a : A) (s' : ocaml_state),
     run m n s <> Returned a s') ->
  if_returns m Q.
Proof.
  intros H n s. apply wp_never_returns; [exact (H n s) | intros e s'; exact I].
Qed.

(* A raise never returns. *)
Lemma if_returns_raise {P A : Type} {C : Carried P} (e : exception P)
    (p : P) (Q : A -> Prop) :
  if_returns (raise_ e p) Q.
Proof.
  apply if_returns_of_none. intros n s a s'. rewrite run_raise. discriminate.
Qed.

(* A fatal error never returns. *)
Lemma if_returns_fatal {A : Type} (format : string) (args : fmt_args)
    (Q : A -> Prop) :
  if_returns (fatal_errorf_args format args) Q.
Proof.
  apply if_returns_of_none. intros n s a s'.
  apply fatal_errorf_args_never_returns.
Qed.

(* ======================================================================== *)
(* The two theorems                                                         *)
(* ======================================================================== *)

Theorem simplify_simple_correct : simplify_simple_correct_statement.
Proof.
  intros R HA HS dacc simple mode tenv arg_m Hacc Hs Hknown.
  unfold SimplifyPort.Simplify_simple.simplify_simple.
  apply (if_returns_match_exn _ _ _ _ (fun answer : T.t * Simple.t =>
           exists (ty_m : FlambdaTypeGrammar.flambda_type)
             (c_m : FlambdaModel.simple),
             type_reads R (fst answer) ty_m
             /\ simple_reads R (snd answer) c_m
             /\ FlambdaTypingEnv.Typing_env.type_simple_in_term_exn tenv
                  (Some (name_mode_of mode)) arg_m
                = Some (Some (ty_m, c_m))
             /\ (mode = SimplifyPort.decl.Name_mode.normal ->
                 FlambdaTypingEnv.Typing_env.mem_simple
                   (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                 = true ->
                 FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m
                 /\ FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv
                      arg_m c_m))).
  - unfold SimplifyPort.Simplify_simple.simplify_simple0.
    m_with (typing_env_of_accumulator R HA dacc tenv Hacc) as te Hte.
    apply (if_returns_match_exn _ _ _ _ _ _
             (type_simple_in_term R HS te tenv simple arg_m mode Hte Hs
                Hknown)).
    + intros [ty s'] (ty_m & c_m & Hmodel & Hty & Hs').
      cbn [fst snd] in Hty, Hs'. cbv beta iota.
      m_with (coercion_of_reading R HS s' c_m Hs') as coercion Hcoercion.
      m_with Hcoercion as b ->. m_ret.
      exists ty_m, c_m.
      split; [exact Hty | split; [exact Hs' | split; [exact Hmodel | ]]].
      intros Hmode Hmem. rewrite Hmode, (normal_is_normal R HS) in Hmodel.
      split.
      * split; [exact Hmem | exists c_m; exact Hmodel].
      * split; [exact Hmem | exists ty_m; exact Hmodel].
    + intros p. apply if_returns_raise.
  - intros answer Hanswer. m_ret. exact Hanswer.
  - intros p. apply if_returns_fatal.
Qed.

(* A simple bound at the normal mode is in the environment. A lemma of
   the model. *)
Lemma mem_normal_mem_none (tenv : FlambdaTypingEnv.Typing_env.t)
    (s : FlambdaModel.simple) :
  FlambdaTypingEnv.Typing_env.mem_simple
    (Some FlambdaBindingTime.Name_mode.normal) tenv s = true ->
  FlambdaTypingEnv.Typing_env.mem_simple None tenv s = true.
Proof.
  destruct s;
    unfold FlambdaTypingEnv.Typing_env.mem_simple,
      FlambdaTypingEnv.Typing_env.mem;
    intros H; try reflexivity; try exact H.
  match goal with
  | |- (match ?l with _ => _ end) = true =>
    destruct l as [[ty bt] | ]; [reflexivity | discriminate H]
  end.
Qed.

Theorem simplify_simples_correct : simplify_simples_correct_statement.
Proof.
  intros R HA HS dacc args tenv args_m Hacc Hargs Hmem.
  unfold SimplifyPort.Simplify_simple.simplify_simples.
  eapply if_returns_as_run; [intros n s; apply (list_fold_right R HS) | ].
  revert args_m Hargs Hmem.
  induction args as [ | arg args IH]; intros args_m Hargs Hmem;
    inversion Hargs as [ | arg' arg_m args' args_m' Harg Hrest];
    subst; cbn [fold_right_text].
  - m_ret. exists [], []. cbn.
    split; [constructor | split; [constructor | split; constructor]].
  - inversion Hmem as [ | arg_m' args_m'' Hmem_arg Hmem_rest]; subst.
    m_with (IH args_m' Hrest Hmem_rest) as result
      (tys_m & canonicals_m & Htys & Hsimples & Htypes & Hcanonicals).
    destruct result as [simples0 tys0]. cbv beta iota.
    m_with (simplify_simple_correct R HA HS dacc arg
              SimplifyPort.decl.Name_mode.normal tenv arg_m Hacc Harg
              (mem_normal_mem_none tenv arg_m Hmem_arg))
      as [ty s] (ty_m & c_m & Hty & Hs & _ & Hnormal).
    m_ret. destruct (Hnormal eq_refl Hmem_arg) as [Htype Hcanonical].
    exists (ty_m :: tys_m), (c_m :: canonicals_m). cbn in *.
    split; [constructor; assumption | ].
    split; [constructor; assumption | ].
    split; constructor; assumption.
Qed.
