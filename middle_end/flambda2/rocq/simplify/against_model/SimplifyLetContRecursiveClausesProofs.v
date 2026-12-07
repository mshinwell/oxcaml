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

(* THE PROOF OF THE STATEMENT OF SimplifyLetContRecursiveClausesSpec.v:
   the clause of [asks] at a recursive [Let_cont] gives more of a
   larger predicate ([let_cont_rec_asks_monotone]). The asks of the
   loop are by recursion on the loop's fuel, and so is their
   monotonicity ([rec_loop_asks_mono], by recursion on that fuel).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec
  FlambdaNominalSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Simplify_common.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRecursiveCallsSpec SimplifyLetContRecursiveClausesSpec.
(* The names of the states, last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.
Local Abbreviation LCSt := Simplify.decl.Lifted_constant_state.t.
Local Abbreviation CUEt := Simplify.decl.Continuation_uses_env.t.
Local Abbreviation HADT := LCx.handler_after_downwards_traversal.
Local Abbreviation asks_type :=
  (ocaml_state -> DAt -> Typing_env.t -> (Kc -> handler_metadata) -> FlE ->
   FlambdaTermLanguage.expr -> Prop).
Local Abbreviation next_type :=
  (list rec_turn -> LCSt -> CUEt -> KSx.t -> KSx.t -> KMx.t HADT -> DAt ->
   ocaml_state -> Prop).

(* The asks of a turn give more of a larger [A] and of a larger
   [next]. *)
Lemma rec_turn_asks_mono (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : ocaml_state -> DAt -> Kc -> uses_type -> Prop)
    (kept : ocaml_state -> DAt -> ocaml_state -> DAt -> Prop)
    (reads : ocaml_state -> FlE -> FlambdaTermLanguage.expr -> Prop)
    (A A' : asks_type) :
  (forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
     (metadata_of : Kc -> handler_metadata) (expr : FlE)
     (e_m : FlambdaTermLanguage.expr),
     A s dacc tenv metadata_of expr e_m ->
     A' s dacc tenv metadata_of expr e_m) ->
  forall (s : ocaml_state) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (n : nat) (o : rec_opening)
    (cx : rec_context) (hist : list rec_turn) (c : LCSt) (cue : CUEt)
    (reach done : KSx.t) (hs : KMx.t HADT) (dacc_l : DAt) (xl : ocaml_state)
    (next next' : next_type),
    (forall (h : list rec_turn) (c0 : LCSt) (cue0 : CUEt) (r d : KSx.t)
       (hs0 : KMx.t HADT) (dl : DAt) (x : ocaml_state),
       next h c0 cue0 r d hs0 dl x -> next' h c0 cue0 r d hs0 dl x) ->
    rec_turn_asks St Rs Xs Ss Wks good covered uses_of kept reads A s tenv
      metadata_of n o cx hist c cue reach done hs dacc_l xl next ->
    rec_turn_asks St Rs Xs Ss Wks good covered uses_of kept reads A' s tenv
      metadata_of n o cx hist c cue reach done hs dacc_l xl next'.
Proof.
  intros HA s tenv metadata_of n o cx hist c cue reach done hs dacc_l xl next
    next' Hn H cont reach1 hp hh hc x1 cold decisions dacc_h x2 Hp He.
  destruct (H cont reach1 hp hh hc x1 cold decisions dacc_h x2 Hp He)
    as (params & metadata & h_m & target & md_h & H1 & H2 & H3 & H4 & H5 & H6
        & H7 & H8 & H9 & HAh & H11 & H12 & H13).
  exists params, metadata, h_m, target, md_h.
  refine
    (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8
       (conj H9 (conj (HA _ _ _ _ _ _ HAh) (conj H11 (conj H12 _)))))))))))).
  intros y0 dacc_ah se_h h'' t Hok Hst Hpost dacc_x cue1 used1 y1 c1 reach2
    done1 hs1 dacc_l1 y Hex Hnx.
  destruct (H13 y0 dacc_ah se_h h'' Hok Hst Hpost dacc_x cue1 used1 y1 c1
              reach2 done1 hs1 dacc_l1 y Hex Hnx)
    as (K1 & K2 & K3).
  exact (conj K1 (conj K2 (Hn _ _ _ _ _ _ _ _ K3))).
Qed.

(* The asks of the loop give more of a larger [A]: by recursion on the
   loop's fuel. *)
Lemma rec_loop_asks_mono (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : ocaml_state -> DAt -> Kc -> uses_type -> Prop)
    (kept : ocaml_state -> DAt -> ocaml_state -> DAt -> Prop)
    (reads : ocaml_state -> FlE -> FlambdaTermLanguage.expr -> Prop)
    (A A' : asks_type) :
  (forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
     (metadata_of : Kc -> handler_metadata) (expr : FlE)
     (e_m : FlambdaTermLanguage.expr),
     A s dacc tenv metadata_of expr e_m ->
     A' s dacc tenv metadata_of expr e_m) ->
  forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (n : nat) (o : rec_opening)
    (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt)
    (body'' : FlambdaTermLanguage.expr) (cx : rec_context)
    (fl : fuel) (hist : list rec_turn) (c : LCSt) (cue : CUEt)
    (reach done : KSx.t) (hs : KMx.t HADT) (dacc_l : DAt) (xl : ocaml_state),
    rec_loop_asks St Rs Xs Ss Wks good covered uses_of kept reads A s dacc
      tenv metadata_of n o s0 dacc0 se0 body'' cx fl hist c cue reach done hs
      dacc_l xl ->
    rec_loop_asks St Rs Xs Ss Wks good covered uses_of kept reads A' s dacc
      tenv metadata_of n o s0 dacc0 se0 body'' cx fl hist c cue reach done hs
      dacc_l xl.
Proof.
  intros HA s dacc tenv metadata_of n o s0 dacc0 se0 body'' cx.
  fix IH 1.
  intros fl hist c cue reach done hs dacc_l xl H.
  destruct fl as [ | g']; [exact H | ].
  cbn [rec_loop_asks] in H |- *.
  destruct H as (H1 & H2 & H3 & H4).
  refine (conj H1 (conj H2 (conj _ H4))).
  exact
    (rec_turn_asks_mono St Rs Xs Ss Wks good covered uses_of kept reads A A'
       HA s tenv metadata_of n o cx hist c cue reach done hs dacc_l xl _ _
       (fun h c0 cue0 r d hs0 dl x K => IH g' h c0 cue0 r d hs0 dl x K) H3).
Qed.

Theorem let_cont_rec_asks_monotone : let_cont_rec_asks_monotone_statement.
Proof.
  intros St Rs Xs Ss Wks good covered uses_of kept reads A A' HA s dacc tenv
    metadata_of expr handlers_m body_m [Hnouse Hnest].
  split; [exact Hnouse | ].
  intros n0 s0 Hok0 Hst0 Hx0. specialize (Hnest n0 s0 Hok0 Hst0 Hx0).
  unfold wp, ends in Hnest |- *.
  destruct (run (Simplify.decl.Flambda.Expr.descr expr) n0 s0)
    as [d s1 | e s1 | ]; [ | exact I | exact I].
  intros handlers n Ed.
  destruct (Hnest handlers n Ed) as [Hrec Hst].
  split; [exact Hrec | ].
  intros ip body chs dacc1 plc cbl dj denv_b rh v dacc_b vb Hp Hb.
  destruct (Hst ip body chs dacc1 plc cbl dj denv_b rh v dacc_b vb Hp Hb)
    as (o & Hba & Hab).
  exists o. split.
  - destruct Hba
      as (b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & bA & b12).
    exact
      (conj b1 (conj b2 (conj b3 (conj b4 (conj b5 (conj b6 (conj b7
         (conj b8 (conj b9 (conj b10 (conj (HA _ _ _ _ _ _ bA) b12))))))))))).
  - intros s0' dacc0 se0 body'' Hok Hst' Hpost.
    destruct (Hab s0' dacc0 se0 body'' Hok Hst' Hpost) as [c1 Hl].
    split; [exact c1 | ].
    intros g dacc_c consts_b cue_b alc_prev all_conts used iepa common
      dacc_h0 w Hhs.
    destruct (Hl g dacc_c consts_b cue_b alc_prev all_conts used iepa common
                dacc_h0 w Hhs)
      as (l1 & l2 & l3).
    refine (conj l1 (conj l2 _)).
    exact
      (rec_loop_asks_mono St Rs Xs Ss Wks good covered uses_of kept reads A
         A' HA s dacc tenv metadata_of n o s0' dacc0 se0 body'' _ g []
         consts_b cue_b used KSx.empty KMx.empty dacc_h0 w l3).
Qed.
