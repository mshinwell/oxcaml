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

(* THE PROOFS OF THE STATEMENTS OF SimplifyLetContKeptJoinContractSpec.v
   ([join_contract_of_uses_admits],
   [join_contract_of_uses_reversed_admits]).

   They are the proofs of [join_of_uses_admits] and
   [join_of_uses_reversed_admits] (SimplifyLetContKeptJoinProofs.v),
   by their steps, with the model's [contract_exits_admit] in the
   place of [joined_exits_admit] and
   [target_good_of_contract_within_all] (a lemma here, by the model's
   [within_target_good_of_contract]) in the place of
   [target_good_within_all]. The other lemmas of
   SimplifyLetContKeptJoinProofs.v are applied by their names.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec FlambdaModelExitsProofs FlambdaModelJoinExitsSpec
  FlambdaModelJoinExitsProofs FlambdaModelJoinContractSpec
  FlambdaModelJoinContractExitsSpec FlambdaModelJoinContractExitsProofs.
From SimplifyAgainstModel Require Import SimplifyJoinDefineSpec
  SimplifyJoinUseEnvSpec SimplifyJoinUseEnvProofs
  SimplifyJoinHandlerNoJoinSpec SimplifyJoinHandlerNoJoinProofs
  SimplifyExprFormsSpec SimplifyLetContKeptJoinSpec
  SimplifyLetContKeptJoinProofs SimplifyLetContKeptJoinContractSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The property of the target, with a list kept                          *)
(* ======================================================================== *)

(* What the contract gives of the valuation of the target gives the
   property with a list of outer places kept, if it gives the
   property: once for each place of the list, by the model's
   [within_target_good_of_contract]. The variables that a place
   mentions it knows
   (it is well formed), so [tenv] knows them; and the source and each
   application know what [tenv] knows, which is no parameter. *)
Lemma target_good_of_contract_within_all (A : Type)
    (good good_use : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t) (tenv : Typing_env.t)
    (outers : list (Typing_env.t * env)) :
  (forall x : variable, knows tenv x -> knows (source inputs) x) ->
  (forall (application : Typing_env.t * list simple) (x : variable),
     In application applications -> knows tenv x ->
     knows (fst application) x) ->
  (forall x : variable, knows tenv x -> among x params = false) ->
  outers_known tenv outers ->
  target_good_of_contract good good_use good params applications inputs
    target ->
  target_good_of_contract (within_all good outers) good_use
    (within_all good outers) params applications inputs target.
Proof.
  intros Hs Ha Hp Hok Htg.
  induction outers as [ | [outer vars_outer] rest IH]; [exact Htg | ].
  cbn [within_all].
  pose proof (proj1 (outers_known_parts tenv _) Hok) as Hparts.
  destruct (Hparts outer vars_outer (or_introl eq_refl)) as [Hwfo Hko].
  apply
    (within_target_good_of_contract A (within_all good rest) good_use
       (within_all good rest) outer vars_outer params applications inputs
       target).
  - intros x Hm. exact (Hs x (Hko x (mentions_knows outer x Hwfo Hm))).
  - intros application x Hin Hm.
    exact (Ha application x Hin (Hko x (mentions_knows outer x Hwfo Hm))).
  - intros x Hm. exact (Hp x (Hko x (mentions_knows outer x Hwfo Hm))).
  - apply IH. apply (proj2 (outers_known_parts tenv rest)).
    intros o v Hin. exact (Hparts o v (or_intror Hin)).
Qed.

(* ======================================================================== *)
(* 2. The exits and a join that has the contract                            *)
(* ======================================================================== *)

Theorem join_contract_of_uses_admits : join_contract_of_uses_admits_statement.
Proof.
  intros good A avoid tenv k params kinds metadata body applications inputs
    target outers Hwf Hnodup Hfresh Hmk Hmsk Hexits Hknow Hdef Hwfs Huses
    Hjoin Htg Hok.
  pose proof Hdef as (_ & Hnames_s & _ & _).
  (* What [tenv] knows: each application and the source know it, and
     it is no parameter. *)
  assert
    (Happ_knows :
       forall (application : Typing_env.t * list simple) (x : variable),
         In application applications -> knows tenv x ->
         knows (fst application) x).
  { intros application x Hin Hx. unfold uses_know in Hknow.
    rewrite Forall_forall in Hknow.
    destruct (Hknow application Hin) as [(_ & _ & _ & Hkm) _].
    exact (Hkm (Name_var x) Hx). }
  assert
    (Hsrc_knows : forall x : variable, knows tenv x -> knows (source inputs) x).
  { intros x Hx. apply (proj2 (Hnames_s (Name_var x))). right. exact Hx. }
  assert
    (Hnot_param : forall x : variable, knows tenv x -> among x params = false).
  { intros x Hx. destruct (among x params) eqn:E; [ | reflexivity].
    apply (proj1 (among_In x params)) in E.
    rewrite Forall_forall in Hfresh. unfold knows in Hx.
    rewrite (Hfresh x E) in Hx. discriminate Hx. }
  apply
    (contract_exits_admit (within_all good outers) use_good
       (within_all good outers)
       (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
       typing_env_invariant A avoid tenv k params metadata body applications
       inputs target).
  - (* The exits, seen from every start of the body. *)
    exact
      (exits_shown_all_within good tenv body k metadata applications outers
         Hwf Hok Hexits).
  - (* The source is shown. *)
    apply params_defined_source_shown; [exact Hnodup | ].
    rewrite Hmk. exact Hdef.
  - (* The source mentions what each application knows, or a
       parameter. *)
    intros application x Hin Hm.
    pose proof (mentions_knows (source inputs) x Hwfs Hm) as Hk.
    apply (proj1 (Hnames_s (Name_var x))) in Hk.
    destruct Hk as [(y & Hy & Heq) | Hk].
    + right. injection Heq as ->. exact (proj2 (among_In y params) Hy).
    + left. exact (Happ_knows application x Hin Hk).
  - (* The uses are shown. *)
    intros index application Hnth.
    destruct (Forall2_nth_left _ applications (uses inputs) Huses index
                application Hnth)
      as ([id use] & Hnth' & Hmade).
    exists use. split; [exists id; exact Hnth' | ].
    cbn [snd] in Hmade. destruct Hmade as (_ & _ & _ & Hshown).
    intros statics vars_use valuation vs valuation' Hstarts.
    apply (Hshown metadata Hmk Hmsk statics vars_use valuation vs valuation').
    destruct Hstarts as (Hb & Hs & Ha & Hg).
    exact
      (conj Hb
         (conj Hs
            (conj Ha
               (within_all_good good outers (fst application) statics
                  valuation Hg)))).
  - (* The join. *)
    exact Hjoin.
  - (* The valuations of the uses are of the runs with values. *)
    apply good_runs_in_range. intros use statics valuation (Hv & _ & Hk).
    exact (conj Hv Hk).
  - (* The property of the target, with the list kept. *)
    exact
      (target_good_of_contract_within_all A good use_good params applications
         inputs target tenv outers Hsrc_knows Happ_knows Hnot_param Hok Htg).
Qed.

Theorem join_contract_of_uses_reversed_admits : join_contract_of_uses_reversed_admits_statement.
Proof.
  intros good A avoid tenv k params kinds metadata body applications ids use_ms
    inputs target outers Hwf Hnodup Hfresh Hmk Hmsk Hexits Hknow Hdef Hwfs
    Huses Hlen Einputs Hjoin Htg Hok.
  apply
    (join_contract_of_uses_admits good A avoid tenv k params kinds metadata
       body (rev applications) inputs target outers Hwf Hnodup Hfresh Hmk
       Hmsk Hexits);
    [ | exact Hdef | exact Hwfs | | exact Hjoin | exact Htg | exact Hok].
  - unfold uses_know in Hknow |- *. exact (Forall_rev Hknow).
  - rewrite Einputs. apply Forall2_rev_both.
    exact
      (Forall2_combine_snd
         (fun application use_m =>
            use_made good (fst application) params kinds (snd application)
              use_m)
         applications use_ms Huses ids Hlen).
Qed.
