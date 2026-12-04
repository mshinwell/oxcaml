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

(* The proof of the statement of
   SimplifyNamedPrimitiveBindsFullySpec.v. Nothing here needs review
   but that the theorem has the statement of its name. Nothing is
   assumed in this file: the readings, the groups of contracts and
   the premises of the statement are premises of the theorem, as the
   statement has them. This file follows no file of the compiler: it
   steps through the Rocq text of Simplify by the names of that text,
   and writes out no function of it.

   The way. [simplify_named] runs [simplify_named0] under a handler of
   the fatal error; the handler raises the error again, so it never
   returns (the group [library]). In [simplify_named0] the pattern is
   at the normal mode and is the one variable (the premise). The cost
   of specialization is noted: by the two texts, the accumulator
   returned has the typing environment of the one given, so it reads
   as the same environment of the model; and [kept] holds from the
   one given to it (the closure of [DA.map_denv] with a function that
   keeps the typing environment). The premise then says, of what the
   declared [simplify_primitive] returns, [result_binds_fully] with
   that accumulator, and that the result does not ask for
   reification or reifies by keeping. A result that is rewritten is
   rejected. An Invalid result gives the answer Invalid. For a result
   with a term, the check of the invariants returns nothing or is a
   fatal error, which never returns; and what the form says of the
   accumulator of the result is said from the accumulator given, by
   the transitivity of [kept]. Then, by the flag.
   - False: the one binding is made of the term of the result, and
     the two getters return what the group [named_results] says.
   - True: the declared [try_to_reify], at whatever kind and flag the
     calls before it return, returns the pair given: it runs as its
     text, and the theorem of SimplifyReifyKeepsProofs.v says that
     the text returns the pair. THE REST OF THE TEXT AFTER THE FLAG
     [allow_lifting] IS TAKEN FROM THE GOAL, not written: it is
     stepped through once, for both answers of
     [P.only_generative_effects]. [Or_invalid.map] is stepped by its
     two claims, with the function that the text gives it taken from
     the goal.
   [simplify_named] then counts the operations removed, of which
   nothing is needed.

   THE STEPS THROUGH THE TEXT ARE IN TWO LEMMAS THAT ARE OF MORE THAN
   THE THEOREM (sections 4 and 5): of a reading [rd'] of the answer
   that contains the reading [rd] of the result, and of ANY WAY IN
   WHICH THE RESULT REIFIES, said as what the declared
   [try_to_reify] returns at the calls before it
   ([result_reifies_to], section 3: a pair that is Invalid where,
   from a start under the environment, no run of the defining
   expression that is in range gives a value of the kind
   ([named_no_value]), or that has a term that reads by [rd'] and an
   accumulator of which [binding_after] holds). The theorem is their
   case where [rd'] is [rd] and the result reifies by keeping
   (section 6). So the lemmas step through
   the text also where what [try_to_reify] returns is Invalid, which
   the way of keeping never returns: THERE the second claim of
   [or_invalid_map] is used. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.contracts.Printexc.
Require SimplifyPort.Simplify_named SimplifyPort.lifting.Reification.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda2_types Flambda_kind
  Flambda_primitive Name Name_mode Or_invalid Reification
  Removed_operations Simple Simplified_named Simplify_common
  Simplify_named_result Simplify_primitive Simplify_primitive_result
  Specialization_cost Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaMeetSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics SimplifyApplyContProofs SimplifySimpleProofs
  SimplifyBindingProofs SimplifyReifyKeepsProofs
  SimplifyNamedPrimitiveBindsFullySpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The cost of specialization is noted                                   *)
(* ======================================================================== *)

(* [DE.map_specialization_cost] keeps the typing environment. *)
Lemma cost_keeps (X : expr_readings) :
  cost_texts X ->
  forall
    (f : SimplifyPort.decl.Specialization_cost.t ->
         M SimplifyPort.decl.Specialization_cost.t)
    (denv : SimplifyPort.decl.Downwards_env.t),
    if_returns
      (SimplifyPort.decl.Downwards_env.map_specialization_cost f denv)
      (fun denv' => denv_typing_env X denv' = denv_typing_env X denv).
Proof.
  intros HC f denv.
  apply
    (via_text _ _ _ _
       (fun t : SimplifyPort.env.Downwards_env.t =>
          SimplifyPort.env.Downwards_env.typing_env t
          = SimplifyPort.env.Downwards_env.typing_env (de_text X denv))
       (map_specialization_cost_is_its_text X HC f denv));
    [ | intros denv' H; exact H].
  unfold SimplifyPort.env.Downwards_env.map_specialization_cost.
  m_any cost. m_ret. reflexivity.
Qed.

(* [DA.map_denv] with [DE.map_specialization_cost] keeps the typing
   environment of the accumulator. *)
Lemma denv_cost_keeps (X : expr_readings) :
  cost_texts X ->
  forall (dacc : DA.t)
    (f : SimplifyPort.decl.Specialization_cost.t ->
         M SimplifyPort.decl.Specialization_cost.t),
    if_returns
      (SimplifyPort.decl.Downwards_acc.map_denv dacc
         (SimplifyPort.decl.Downwards_env.map_specialization_cost f))
      (fun dacc' =>
         accumulator_typing_env X dacc' = accumulator_typing_env X dacc).
Proof.
  intros HC dacc f.
  apply
    (via_text _ _ _ _
       (fun t : SimplifyPort.env.Downwards_acc.t =>
          denv_typing_env X (SimplifyPort.env.Downwards_acc.denv t)
          = accumulator_typing_env X dacc)
       (map_denv_is_its_text X HC dacc _));
    [ | intros dacc' H; exact H].
  unfold SimplifyPort.env.Downwards_acc.map_denv.
  m_with
    (cost_keeps X HC f (SimplifyPort.env.Downwards_acc.denv (da_text X dacc)))
    as denv' Hdenv'.
  m_ret. exact Hdenv'.
Qed.

(* ======================================================================== *)
(* 2. The calls before [try_to_reify]                                       *)
(* ======================================================================== *)

(* What is asked of the kind and of the flag may be weakened. *)
Lemma reify_calls_weaken (prim : P.t) (x : Bound_var.t)
    (asks asks' : K.t -> bool -> Prop) :
  (forall (kind_c : K.t) (allow : bool),
     asks kind_c allow -> asks' kind_c allow) ->
  reify_calls prim x asks -> reify_calls prim x asks'.
Proof.
  intros Himp H. unfold reify_calls in *.
  m_weaken H as generative Hgen. destruct Hgen as [Htrue Hfalse]. split.
  - intros Hg. m_weaken (Htrue Hg) as mode Hmode.
    m_weaken Hmode as normal Hnormal. m_weaken Hnormal as kind_c Hk.
    exact (Himp _ _ Hk).
  - intros Hg. m_weaken (Hfalse Hg) as kind_c Hk. exact (Himp _ _ Hk).
Qed.

(* ======================================================================== *)
(* 3. What the pair that [try_to_reify] returns gives                       *)
(* ======================================================================== *)

(* What the answer of [simplify_named] needs of the pair, [dacc] being
   an accumulator before: Invalid, and, from a start under [tenv], no
   run of [d] that is in range gives a value of the kind
   ([named_no_value]); or a term that reads by the reading given as
   a term that does as [d] does and whose free names read, with an
   accumulator of which [binding_after] holds from [dacc]. *)
Definition pair_gives_fully
    (rd : SimplifyPort.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (U : up_readings) (kept : DA.t -> DA.t -> Prop) (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (dacc : DA.t)
    (out :
       SimplifyPort.decl.Or_invalid.t SimplifyPort.decl.Simplified_named.t
       * DA.t)
    : Prop :=
  match fst out with
  | SimplifyPort.decl.Or_invalid.Invalid => named_no_value good tenv kind d
  | SimplifyPort.decl.Or_invalid.Ok sn =>
    (exists d' : named,
       rd (SimplifyPort.decl.Simplified_named.named sn) d'
       /\ named_as good tenv kind d d'
       /\ names_read U (SimplifyPort.decl.Simplified_named.free_names sn)
            (FlambdaBindersSpec.free_variables_of_named d'))
    /\ binding_after kept R good good' tenv x_m kind d dacc (snd out)
  end.

(* It is said from an accumulator before, by the transitivity of
   [kept]. *)
Lemma pair_gives_fully_from
    (rd : SimplifyPort.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (U : up_readings) (kept : DA.t -> DA.t -> Prop) (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (dacc0 dacc1 : DA.t)
    (out :
       SimplifyPort.decl.Or_invalid.t SimplifyPort.decl.Simplified_named.t
       * DA.t) :
  (forall a b c : DA.t, kept a b -> kept b c -> kept a c) ->
  kept dacc0 dacc1 ->
  pair_gives_fully rd U kept R good good' x_m kind tenv d dacc1 out ->
  pair_gives_fully rd U kept R good good' x_m kind tenv d dacc0 out.
Proof.
  intros Htrans Hk01 H. unfold pair_gives_fully in *.
  destruct (fst out) as [sn | ]; [ | exact H].
  destruct H as [Hterm [Hk12 Hex]].
  exact (conj Hterm (conj (Htrans _ _ _ Hk01 Hk12) Hex)).
Qed.

(* WHAT A RESULT OF [simplify_primitive] GIVES WHERE ITS FLAG IS TRUE,
   said as what the declared [try_to_reify] returns: at whatever kind
   and flag the calls before it return ([reify_calls]), and with
   whatever debugging information, if it returns, it returns a pair
   of which [pair_gives_fully] holds, at the reading [rd'] and from
   the accumulator [dacc1]. Of an Invalid result, and of one whose
   flag is false, nothing is asked. *)
Definition result_reifies_to
    (rd' : SimplifyPort.decl.Simplified_named.simplified_named -> named ->
           Prop)
    (U : up_readings) (kept : DA.t -> DA.t -> Prop) (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (dacc1 : DA.t) (prim : P.t) (x : Bound_var.t) (r : SPR.t) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Invalid => True
    | SimplifyPort.decl.Or_invalid.Ok sn =>
      SPR.try_reify simplified = true ->
      forall dbg1 : Debuginfo.t,
        reify_calls prim x
          (fun (kind_c : K.t) (allow : bool) =>
             if_returns
               (SimplifyPort.decl.Reification.try_to_reify
                  (SPR.dacc simplified) dbg1 sn x kind_c allow)
               (pair_gives_fully rd' U kept R good good' x_m kind tenv d
                  dacc1))
    end
  end.

(* The pair is kept (the theorem of SimplifyReifyKeepsSpec.v). *)
Lemma kept_pair_gives_fully
    (rd : SimplifyPort.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (U : up_readings) (kept : DA.t -> DA.t -> Prop) (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (HT : reification_text) (dacc0 dacc : DA.t) (dbg : Debuginfo.t)
    (sn : SimplifyPort.decl.Simplified_named.t) (x : Bound_var.t)
    (kind_c : K.t) (allow : bool) :
  (exists d' : named,
     rd (SimplifyPort.decl.Simplified_named.named sn) d'
     /\ named_as good tenv kind d d'
     /\ names_read U (SimplifyPort.decl.Simplified_named.free_names sn)
          (FlambdaBindersSpec.free_variables_of_named d')) ->
  binding_after kept R good good' tenv x_m kind d dacc0 dacc ->
  reify_keeps dacc x kind_c allow ->
  if_returns
    (SimplifyPort.decl.Reification.try_to_reify dacc dbg sn x kind_c allow)
    (pair_gives_fully rd U kept R good good' x_m kind tenv d dacc0).
Proof.
  intros Hterm Hafter Hkeeps.
  apply
    (via_text _ _ _ _ _ (text_try_to_reify HT dacc dbg sn x kind_c allow)
       (try_to_reify_keeps dacc dbg sn x kind_c allow Hkeeps)).
  intros out Hout. cbv beta in Hout. subst out. unfold pair_gives_fully.
  cbn [fst snd]. exact (conj Hterm Hafter).
Qed.

(* A RESULT THAT DOES NOT ASK FOR REIFICATION, OR THAT REIFIES BY
   KEEPING, GIVES [result_reifies_to] at the reading of the result. *)
Lemma keeping_reifies_to
    (rd : SimplifyPort.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (U : up_readings) (kept : DA.t -> DA.t -> Prop) (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (HT : reification_text) (dacc1 : DA.t) (prim : P.t) (x : Bound_var.t)
    (r : SPR.t) :
  result_binds_fully rd U kept good good' R x_m kind tenv d dacc1 r ->
  does_not_reify r \/ reifies_by_keeping prim x r ->
  result_reifies_to rd U kept R good good' x_m kind tenv d dacc1 prim x r.
Proof.
  intros Hbinds Hwell.
  destruct r as [simplified | f]; [ | exact Hbinds].
  destruct simplified as [simplified_named try_reify dacc2].
  unfold result_binds_fully in Hbinds.
  unfold does_not_reify, reifies_by_keeping in Hwell.
  unfold result_reifies_to.
  cbn [SPR.simplified_named SPR.try_reify SPR.dacc] in Hbinds, Hwell |- *.
  destruct simplified_named as [sn | ]; [ | exact I].
  intros Hflag dbg1. subst try_reify.
  destruct Hbinds as [Hterm Hafter].
  assert (Hkeeps : reify_calls prim x (reify_keeps dacc2 x)).
  { destruct Hwell as [Hfalse | Hk]; [discriminate Hfalse | exact Hk]. }
  exact
    (reify_calls_weaken prim x _ _
       (fun kind_c allow Hk =>
          kept_pair_gives_fully rd U kept R good good' x_m kind tenv d HT
            dacc1 dacc2 dbg1 sn x kind_c allow Hterm Hafter Hk)
       Hkeeps).
Qed.

(* What is asked of the result of [simplify_primitive] in the nest
   may be weakened. *)
Lemma primitive_calls_weaken (R : readings) (dacc : DA.t) (prim : P.t)
    (dbg : Debuginfo.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (holds holds' : DA.t -> SPR.t -> Prop) :
  (forall (dacc1 : DA.t) (r : SPR.t), holds dacc1 r -> holds' dacc1 r) ->
  primitive_calls R dacc prim dbg x tenv holds ->
  primitive_calls R dacc prim dbg x tenv holds'.
Proof.
  intros Himp H. unfold primitive_calls in *.
  m_weaken H as dacc1 H1. intros Hacc1.
  m_weaken (H1 Hacc1) as denv1 H2. m_weaken H2 as dbg1 H3.
  m_weaken H3 as r Hr. exact (Himp _ _ Hr).
Qed.

(* ======================================================================== *)
(* 4. The function under the handler                                        *)
(* ======================================================================== *)

(* [simplify_named0] at a primitive: the answer is not Rewritten, and
   with whatever count of operations removed it is
   [named_binds_fully], AT A READING [rd'] THAT CONTAINS THE READING
   [rd] OF THE RESULT, where the result gives [result_reifies_to] at
   [rd']. *)
Lemma named0_primitive_gives_fully :
  forall
    (rd rd' : SimplifyPort.decl.Simplified_named.simplified_named ->
              named -> Prop)
    (R : readings) (X : expr_readings) (U : up_readings),
    texts X -> named_results -> cost_texts X -> or_invalid_map ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (pattern : SimplifyPort.decl.Bound_pattern.t)
      (prim : P.t) (dbg : Debuginfo.t)
      (simplify_function_body :
         SimplifyPort.decl.Simplify_common.simplify_function_body)
      (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (kind : flambda_kind) (d : named),
      (forall (t : SimplifyPort.decl.Simplified_named.simplified_named)
         (d' : named), rd t d' -> rd' t d') ->
      (forall dacc1 dacc2 dacc3 : DA.t,
         kept dacc1 dacc2 -> kept dacc2 dacc3 -> kept dacc1 dacc3) ->
      kept_by_map_denv X kept ->
      accumulator_reads R dacc tenv ->
      pattern_binds pattern x ->
      primitive_calls R dacc prim dbg x tenv
        (fun (dacc1 : DA.t) (r : SPR.t) =>
           result_binds_fully rd U kept good good' R x_m kind tenv d dacc1
             r
           /\ result_reifies_to rd' U kept R good good' x_m kind tenv d
                dacc1 prim x r) ->
      if_returns
        (SN.simplify_named0 dacc pattern
           (SimplifyPort.decl.Flambda.Prim prim dbg) simplify_function_body)
        (fun answer =>
           match answer with
           | SimplifyPort.decl.Simplified_named.Rewritten _ => False
           | SimplifyPort.decl.Simplified_named.Simplified outcome =>
             forall removed : SimplifyPort.decl.Removed_operations.t,
               named_binds_fully rd' U kept R good good' x_m kind tenv d
                 pattern (SimplifyPort.decl.Flambda.Prim prim dbg) dacc
                 (SimplifyPort.decl.Simplified_named.Simplified
                    (outcome, removed))
           end).
Proof.
  intros rd rd' R X U Ht Hnr Hct Hmap kept good good' dacc pattern prim dbg
    simplify_function_body x tenv x_m kind d Hsub Htrans Hkm Hacc Hpattern
    Hprem.
  apply if_returns_from_state. intros s0.
  pose proof (accumulator_text_env R X Ht dacc tenv s0 Hacc) as Henv.
  fold (accumulator_typing_env X dacc) in Henv.
  unfold primitive_calls in Hprem.
  unfold SN.simplify_named0. cbv zeta.
  (* The machine width: nothing is needed of it. *)
  m_assoc. m_any denv0. m_any machine_width. cbv beta iota.
  (* The pattern is at the normal mode, and is the one variable. *)
  m_with (proj1 Hpattern) as mode Hmode. cbv beta in Hmode.
  m_with Hmode as normal Hnormal. cbv beta in Hnormal. subst normal.
  cbv beta iota delta [negb].
  m_with (proj2 Hpattern) as v Hv. cbv beta in Hv. subst v.
  (* The cost of specialization: the accumulator reads as before, and
     [kept] holds to it. *)
  unfold papp1, papp2. m_assoc. m_pure. m_assoc. m_pure.
  m_with
    (if_returns_both _ _ _
       (if_returns_both _ _ _
          (denv_cost_keeps X Hct dacc
             (SimplifyPort.decl.Specialization_cost.add_prim x prim))
          (Hkm dacc
             (SimplifyPort.decl.Downwards_env.map_specialization_cost
                (SimplifyPort.decl.Specialization_cost.add_prim x prim))
             (cost_keeps X Hct
                (SimplifyPort.decl.Specialization_cost.add_prim x prim))))
       Hprem)
    as dacc1 Hdacc1.
  destruct Hdacc1 as [[Hkeep Hk01] Hprem1]. cbv beta in Hkeep, Hk01, Hprem1.
  assert (Hacc1 : accumulator_reads R dacc1 tenv).
  { apply (text_env_accumulator R X Ht dacc1 tenv). rewrite Hkeep.
    exact Henv. }
  specialize (Hprem1 Hacc1).
  (* The debugging information. *)
  m_assoc. m_with Hprem1 as denv1 Hdenv1. cbv beta in Hdenv1.
  m_with Hdenv1 as dbg1 Hdbg1. cbv beta in Hdbg1.
  (* [simplify_primitive], a declared call: the premise says what its
     result is. *)
  m_with Hdbg1 as r Hr. cbv beta in Hr. destruct Hr as [Hbinds Hwell].
  destruct r as [simplified | f]; [ | exfalso; exact Hbinds].
  destruct simplified as [simplified_named try_reify dacc2].
  unfold result_binds_fully in Hbinds.
  unfold result_reifies_to in Hwell.
  cbn [SPR.simplified_named SPR.try_reify SPR.dacc] in Hbinds, Hwell.
  cbv beta iota.
  destruct simplified_named as [sn | ]; cbv beta iota.
  - (* A result with a term. The check of the invariants returns
       nothing, or is a fatal error. *)
    unfold seq, fatal_errorf4. m_assoc. m_any check. m_assoc.
    m_any missing. cbv beta. destruct missing; cbv beta iota.
    + apply (if_returns_bind _ _ (fun _ : unit => False));
        [apply if_returns_fatal | intros u Hu; contradiction].
    + m_pure.
      destruct Hbinds as [Hterm Hafter12].
      assert
        (Hafter :
           binding_after kept R good good' tenv x_m kind d dacc dacc2).
      { destruct Hafter12 as [Hk12 Hex].
        exact (conj (Htrans dacc dacc1 dacc2 Hk01 Hk12) Hex). }
      destruct try_reify; cbv beta iota delta [negb].
      * (* The flag is true: what [try_to_reify] returns at the calls
           before it, said from the accumulator given. *)
        assert
          (Hcalls :
             reify_calls prim x
               (fun (kind_c : K.t) (allow : bool) =>
                  if_returns
                    (SimplifyPort.decl.Reification.try_to_reify dacc2 dbg1 sn
                       x kind_c allow)
                    (pair_gives_fully rd' U kept R good good' x_m kind tenv d
                       dacc))).
        { refine (reify_calls_weaken prim x _ _ _ (Hwell eq_refl dbg1)).
          intros kind_c allow Hk. cbv beta in Hk |- *.
          m_weaken Hk as out Hout.
          exact
            (pair_gives_fully_from rd' U kept R good good' x_m kind tenv d
               dacc dacc1 out Htrans Hk01 Hout). }
        clear Hwell.
        (* The rest of the text after the flag [allow_lifting], taken
           from the goal: it is stepped through once, for both
           answers of [P.only_generative_effects]. *)
        match goal with
        | |- if_returns (bind _ ?rest) ?Q =>
          assert
            (Htail :
               forall allow : bool,
                 if_returns (P.result_kind' prim)
                   (fun kind_c =>
                      if_returns
                        (SimplifyPort.decl.Reification.try_to_reify dacc2
                           dbg1 sn x kind_c allow)
                        (pair_gives_fully rd' U kept R good good' x_m kind
                           tenv d dacc)) ->
                 if_returns (rest allow) Q)
        end.
        { intros allow Hkind. cbv beta. m_assoc.
          m_with Hkind as kind_c Hout. cbv beta in Hout.
          m_with Hout as out Hpair. destruct out as [o dacc3].
          unfold pair_gives_fully in Hpair. cbn [fst snd] in Hpair.
          cbv beta iota.
          destruct o as [sn' | ].
          - destruct Hpair as [(d2 & Hrd2 & Has2 & Hnames2) Hafter3].
            eapply if_returns_bind.
            { apply (or_invalid_map_ok Hmap).
              exact
                (if_returns_both _ _ _
                   (created_bindings Hnr dacc3
                      (SimplifyPort.decl.Simplified_named.Keep_binding
                         pattern sn'
                         (Some (SimplifyPort.decl.Flambda.Prim prim dbg))))
                   (created_dacc Hnr dacc3
                      (SimplifyPort.decl.Simplified_named.Keep_binding
                         pattern sn'
                         (Some (SimplifyPort.decl.Flambda.Prim prim dbg))))). }
            intros result Hresult. cbv beta in Hresult.
            destruct Hresult as (b & Hb & Hlist & Hdacc). subst result.
            m_ret. intros removed. cbn [named_binds_fully]. split.
            + m_weaken Hlist as bindings Hbindings. cbv beta in Hbindings.
              exists sn', d2.
              exact (conj Hbindings (conj Hrd2 (conj Has2 Hnames2))).
            + m_weaken Hdacc as dacc' Hdacc'. cbv beta in Hdacc'.
              subst dacc'. exact Hafter3.
          - eapply if_returns_bind;
              [apply (or_invalid_map_invalid Hmap) | intros result Hresult].
            cbv beta in Hresult. subst result. m_ret. intros removed.
            exact Hpair. }
        m_assoc. m_with Hcalls as generative Hgen.
        destruct Hgen as [Htrue Hfalse].
        destruct generative; unfold and_then; cbv iota.
        -- m_assoc. m_with (Htrue eq_refl) as mode' Hmode'.
           m_with Hmode' as normal' Hnormal'. exact (Htail normal' Hnormal').
        -- m_pure. exact (Htail false (Hfalse eq_refl)).
      * (* The flag is false: the binding is kept as the result has
           it. *)
        m_with
          (if_returns_both _ _ _
             (created_bindings Hnr dacc2
                (SimplifyPort.decl.Simplified_named.Keep_binding pattern sn
                   (Some (SimplifyPort.decl.Flambda.Prim prim dbg))))
             (created_dacc Hnr dacc2
                (SimplifyPort.decl.Simplified_named.Keep_binding pattern sn
                   (Some (SimplifyPort.decl.Flambda.Prim prim dbg)))))
          as result Hresult.
        destruct Hresult as [Hlist Hdacc]. cbv beta in Hlist, Hdacc.
        m_ret. intros removed. cbn [named_binds_fully]. split.
        -- m_weaken Hlist as bindings Hbindings. cbv beta in Hbindings.
           destruct Hterm as (d' & Hrd & Has & Hnames).
           exists sn, d'.
           exact
             (conj Hbindings (conj (Hsub _ _ Hrd) (conj Has Hnames))).
        -- m_weaken Hdacc as dacc' Hdacc'. cbv beta in Hdacc'. subst dacc'.
           exact Hafter.
  - (* An Invalid result: the answer is Invalid, and what the form
       asks of it ([named_no_value]: from a start under [tenv], no
       run of [d] that is in range gives a value of the kind) is what
       the premise says of the result. *)
    m_ret. intros removed. exact Hbinds.
Qed.

(* ======================================================================== *)
(* 5. [simplify_named], at the reading and the way given                    *)
(* ======================================================================== *)

(* [simplify_named] at a primitive, under its handler: with the
   premises of the lemma above, the answer is [named_binds_fully] at
   the reading [rd']. *)
Lemma simplify_named_primitive_gives_fully :
  forall
    (rd rd' : SimplifyPort.decl.Simplified_named.simplified_named ->
              named -> Prop)
    (R : readings) (X : expr_readings) (U : up_readings),
    texts X -> library -> named_results -> cost_texts X -> or_invalid_map ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (pattern : SimplifyPort.decl.Bound_pattern.t)
      (prim : P.t) (dbg : Debuginfo.t)
      (simplify_function_body :
         SimplifyPort.decl.Simplify_common.simplify_function_body)
      (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (kind : flambda_kind) (d : named),
      (forall (t : SimplifyPort.decl.Simplified_named.simplified_named)
         (d' : named), rd t d' -> rd' t d') ->
      (forall dacc1 dacc2 dacc3 : DA.t,
         kept dacc1 dacc2 -> kept dacc2 dacc3 -> kept dacc1 dacc3) ->
      kept_by_map_denv X kept ->
      accumulator_reads R dacc tenv ->
      pattern_binds pattern x ->
      primitive_calls R dacc prim dbg x tenv
        (fun (dacc1 : DA.t) (r : SPR.t) =>
           result_binds_fully rd U kept good good' R x_m kind tenv d dacc1
             r
           /\ result_reifies_to rd' U kept R good good' x_m kind tenv d
                dacc1 prim x r) ->
      if_returns
        (SN.simplify_named dacc pattern
           (SimplifyPort.decl.Flambda.Prim prim dbg) simplify_function_body)
        (fun answer =>
           named_binds_fully rd' U kept R good good' x_m kind tenv d pattern
             (SimplifyPort.decl.Flambda.Prim prim dbg) dacc answer).
Proof.
  intros rd rd' R X U Ht Hlib Hnr Hct Hmap kept good good' dacc pattern prim
    dbg simplify_function_body x tenv x_m kind d Hsub Htrans Hkm Hacc
    Hpattern Hprem.
  unfold SN.simplify_named.
  apply
    (SimplifySimpleProofs.if_returns_match_exn _ _ _ _ _ _
       (named0_primitive_gives_fully rd rd' R X U Ht Hnr Hct Hmap kept good
          good' dacc pattern prim dbg simplify_function_body x tenv x_m kind
          d Hsub Htrans Hkm Hacc Hpattern Hprem)).
  - (* What is returned: the operations removed are counted. *)
    intros answer Hanswer.
    destruct answer as [result | f]; [ | exfalso; exact Hanswer].
    m_any mode. m_any removed. m_ret. exact (Hanswer removed).
  - (* The handler raises the fatal error again: it never returns. *)
    intros p. m_any bt. m_any u. apply if_returns_of_none.
    intros n s a s'.
    exact
      (SimplifyPort.contracts.Printexc.raise_with_backtrace_never_returns
         (raise_again Hlib) _ _ bt n s a s').
Qed.

(* ======================================================================== *)
(* 6. The theorem                                                           *)
(* ======================================================================== *)

Theorem named_primitive_keeps_fully : named_primitive_keeps_fully_statement.
Proof.
  intros rd R X U Ht Hlib Hnr Hct HT Hmap kept good good' dacc pattern prim
    dbg simplify_function_body x tenv x_m kind d Htrans Hkm Hacc Hpattern
    Hprem.
  apply
    (simplify_named_primitive_gives_fully rd rd R X U Ht Hlib Hnr Hct Hmap
       kept good good' dacc pattern prim dbg simplify_function_body x tenv
       x_m kind d (fun t d' H => H) Htrans Hkm Hacc Hpattern).
  exact
    (primitive_calls_weaken R dacc prim dbg x tenv _ _
       (fun dacc1 r H =>
          conj (proj1 H)
            (keeping_reifies_to rd U kept R good good' x_m kind tenv d HT
               dacc1 prim x r (proj1 H) (proj2 H)))
       Hprem).
Qed.
