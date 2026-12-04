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


(* THE PROOFS OF THE STATEMENTS OF SimplifySimplesReadStatesSpec.v: WHAT
   THE DECLARED [simplify_simples] AND [simplify_simple] RETURN, IN THE
   FORM OF THE STATES.

   WHAT IS PROVED. Four theorems, each the statement of its name in
   SimplifySimplesReadStatesSpec.v. The head of that file says each
   premise, what may not hold of the compiler, and what the
   statements do not say.
   - [simplify_simples_read_states]: the declared [simplify_simples].
   - [simplify_simple_declared_states]: the declared
     [simplify_simple].
   - [texts_give_simplify_simples_text_claim],
     [switches_give_simplify_simple_text_claim]: each group gives
     its claim of text.

   HOW.
   - A CONTRACT OF TEXT WITH THE STATES ([text_claim_wp]): where a
     declared computation runs as a text through a reading, what
     the text ends in, of the value and the state, the declared
     computation ends in through the reading. It is the landed
     [rat_if_returns] (SimplifyApplyContProofs.v) with the state in
     the condition after.
   - [simplify_simple_declared_states]: that law on the theorem
     [simplify_simple_states] of SimplifySimplesCallsPortProofs.v.
   - [simplify_simples_read_states]: that law on the theorem
     [simplify_simples_states] of the same file, which gives the
     readings of the types and of the simples returned at the state
     after; then the landed lemma [kinds_of_args]
     (SimplifyApplyContProofs.v) at the reading of the state after,
     for the kinds and for the elements that may occur in terms; and
     [aliases_of_canonicals], the induction at the end of the proof
     of the landed [simplify_simples_read], for the aliases.
   - The two theorems of the groups: the field of each group is the
     claim.

   NOT A STATEMENT OF THE Spec: [simplify_simples_keeps] and
   [simplify_simple_keeps], that each declared function keeps the
   states of a record of runs (each is a call of the list of the
   record). They are for the unit that walks the way down.

   WHAT IS ASSUMED: the premises of the four statements. The two
   theorems of the forms are of the port: what Print Assumptions
   prints for them are names that the port declares.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_simple.
From SimplifyPort.decl Require Downwards_acc Flambda2_types Name_mode Simple
  Simplify_simple.
From SimplifyPortAgainstModel Require Import SimplifyExprContractsSpec
  SimplifyApplyContSpec SimplifyApplyContProofs SimplifySwitchContractsSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs SimplifyDeclCallsSpec SimplifyTextCallsSpec
  SimplifyListTactics SimplifySimplesCallsPortSpec
  SimplifySimplesCallsPortProofs SimplifySimplesReadStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. A contract of text, with the states                                   *)
(* ======================================================================== *)

(* Where [m] runs as [text] through [read], what [text] ends in where
   it returns, [m] ends in through [read]. *)
Lemma text_claim_wp {A C : Type} (m : M A) (read : A -> C) (text : M C)
    (Q : C -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  runs_as_text m read text -> wp text Q any_exn n s ->
  wp m (fun a s' => Q (read a) s') any_exn n s.
Proof.
  intros H HQ. specialize (H n s). unfold wp, ends in *.
  rewrite <- H in HQ. rewrite run_bind in HQ.
  destruct (run m n s) as [a s' | e s' | ]; [ | exact I | exact I].
  rewrite run_ret in HQ. exact HQ.
Qed.

(* ======================================================================== *)
(* 2. The two declared functions keep the states of the record              *)
(* ======================================================================== *)

Lemma simplify_simples_keeps (starts : run_start -> Prop)
    (dacc : SimplifyPort.decl.Downwards_acc.t)
    (args : list SimplifyPort.decl.Simple.t) :
  call_keeps (record_states starts) (dacc, args)
    (SimplifyPort.decl.Simplify_simple.simplify_simples dacc args).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          SimplifyPort.decl.Simplify_simple.simplify_simples (F p) (S p)))
    (dacc, args) using (in_list calls_Simplify_simple).
Qed.

Lemma simplify_simple_keeps (starts : run_start -> Prop)
    (dacc : SimplifyPort.decl.Downwards_acc.t)
    (smp : SimplifyPort.decl.Simple.t)
    (mode : SimplifyPort.decl.Name_mode.t) :
  call_keeps (record_states starts) (dacc, smp, mode)
    (SimplifyPort.decl.Simplify_simple.simplify_simple dacc smp mode).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          SimplifyPort.decl.Simplify_simple.simplify_simple (F (F p))
            (S (F p)) (S p)))
    (dacc, smp, mode) using (in_list calls_Simplify_simple).
Qed.

(* ======================================================================== *)
(* 3. The aliases                                                           *)
(* ======================================================================== *)

(* The types of the arguments read as aliases of their canonical
   elements: the induction at the end of the proof of
   [simplify_simples_read] (SimplifyApplyContProofs.v). *)
Lemma aliases_of_canonicals (R : readings) (tenv : Typing_env.t) :
  forall (args_m : list simple)
    (tys : list SimplifyPort.decl.Flambda2_types.t)
    (tys_m : list flambda_type) (cs_m : list simple),
    Forall2 (type_reads R) tys tys_m ->
    Forall2 (FlambdaSimplifyPrimitivesSpec.argument_type tenv) args_m tys_m ->
    Forall2 (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv) args_m
      cs_m ->
    Forall2 (alias_read R) tys cs_m.
Proof.
  induction args_m as [ | a args_m IH]; intros tys tys_m cs_m Htys Harg Hcan.
  - inversion Harg; subst. inversion Htys; subst. inversion Hcan; subst.
    constructor.
  - inversion Harg as [ | ? ty_m ? tys_m' Ha Harg']; subst.
    inversion Hcan as [ | ? c_m ? cs_m' Hc Hcan']; subst.
    inversion Htys as [ | ty ? tys' ? Hty Htys']; subst.
    constructor; [ | exact (IH tys' tys_m' cs_m' Htys' Harg' Hcan')].
    destruct Ha as [_ (c1 & E1)]. destruct Hc as [_ (ty2 & E2)].
    rewrite E1 in E2. injection E2 as <- <-.
    exists ty_m. split; [exact Hty | ].
    exact (type_simple_in_term_alias _ _ _ _ _ E1).
Qed.

(* ======================================================================== *)
(* 4. The two forms                                                         *)
(* ======================================================================== *)

Theorem simplify_simples_read_states : simplify_simples_read_states_statement.
Proof.
  intros starts Rs Fl Hn Hfr Ht dacc args tenv ks_m n s Hok Hcalls Hheld.
  pose proof
    (text_claim_wp _ _ _ _ n s (Ht dacc args)
       (simplify_simples_states starts Rs Fl Hn Hfr dacc args tenv n s Hok
          Hcalls Hheld))
    as W.
  eapply wp_weaken; [exact W | | intros e s' _; exact I].
  cbv beta. intros r s' H args_m Hargs Hmem Hks.
  destruct (H args_m Hargs Hmem) as (tys_m & cs_m & Htys & Hcs & Harg & Hcan).
  destruct
    (kinds_of_args (Rs s') tenv args_m
       (SimplifyPort.decl.Simplify_simple.simple_tys r) tys_m cs_m ks_m Htys
       Harg Hcan Hks)
    as [Hk Hm].
  exists cs_m. split; [exact Hcs | split; [exact Hcan | ]].
  split; [ | exact (conj Hk Hm)].
  exact
    (aliases_of_canonicals (Rs s') tenv args_m
       (SimplifyPort.decl.Simplify_simple.simple_tys r) tys_m cs_m Htys Harg
       Hcan).
Qed.

Theorem simplify_simple_declared_states : simplify_simple_declared_states_statement.
Proof.
  intros starts Rs Fl Hn Ht dacc smp mode tenv n s Hok Hcalls Hheld.
  exact
    (text_claim_wp _ _ _ _ n s (Ht dacc smp mode)
       (simplify_simple_states starts Rs Fl Hn dacc smp mode tenv n s Hok
          Hcalls Hheld)).
Qed.

(* ======================================================================== *)
(* 5. From the groups                                                       *)
(* ======================================================================== *)

Theorem texts_give_simplify_simples_text_claim : texts_give_simplify_simples_text_claim_statement.
Proof.
  intros X Tx dacc simples. exact (text_simplify_simples X Tx dacc simples).
Qed.

Theorem switches_give_simplify_simple_text_claim : switches_give_simplify_simple_text_claim_statement.
Proof.
  intros R X S0 W dacc smp mode.
  exact
    (SimplifySwitchContractsSpec.text_simplify_simple R X S0 W dacc smp mode).
Qed.
