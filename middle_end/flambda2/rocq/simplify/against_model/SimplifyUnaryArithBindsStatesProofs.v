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

(* The proofs of SimplifyUnaryArithBindsStatesSpec.v: the text of
   [Unary_int_arith.simplify] is stepped through once, in the branch of
   [Need_meet], with the lemmas [keeps_...] (each call of the walk is in
   the list of record; the prover keeps by the premise of the
   statement) and the laws of [stays] proved of the set reached
   ([reached_stays_laws]).
   THE NEST IS TAKEN LEVEL BY LEVEL, each level at the state where the
   call before ended: its side "the state comes after the anchor" is
   the reflexivity of [stays] there (the kit's walk with a claim). Of
   the theorem, the readings at the start are carried to the state of
   [SPR.create_unknown]: the freedom of the variable by the law of
   [unary_arith_laws], the reading of the typing environment of the text
   of the accumulator by the start, which asks it there; and the
   result is read by the two claims of [unary_arith_claims]. Also: the
   premise on the prover and its form over a machine are one
   ([port_prover_keeps_iff]); a call of the list keeps
   ([prover_keeps_of_list]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStateLawsSpec
  SimplifyUnaryGroupsStatesSpec SimplifyUnaryGroupsStatesProofs
  SimplifyUnaryArithBindsMachineSpec SimplifyUnaryArithBindsStatesSpec.

(* ======================================================================== *)
(* 1. The calls of the walk are in the list of record                       *)
(* ======================================================================== *)

Section The_calls.

  Context (starts : run_start -> Prop).

  #[local] Abbreviation St := (record_states starts).

  Lemma Lr : stays_laws St.
  Proof.
    exact
      (reached_stays_laws list_of_record (simplify_start starts)
         (simplify_seed starts)).
  Qed.

  Lemma keeps_da_typing_env (dacc : DA.t) :
    call_keeps St dacc (DA.typing_env dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => DA.typing_env p)) dacc
      using (in_list calls_Downwards_acc).
  Qed.

  Lemma keeps_to_kind (k : K.Standard_int_or_float.t) :
    call_keeps St k (K.Standard_int_or_float.to_kind k).
  Proof.
    keeps_by (mk_call _ _ (fun p => K.Standard_int_or_float.to_kind p)) k
      using (in_list calls_Flambda_kind).
  Qed.

  Lemma keeps_create_unknown (dacc : DA.t) (x : Bound_var.t) (k : K.t)
      (term : Named.t) :
    call_keeps St (dacc, x, k, term) (SPR.create_unknown dacc x k term).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SPR.create_unknown (F (F (F p))) (S (F (F p))) (S (F p))
                     (S p)))
      (dacc, x, k, term) using (in_list calls_Simplify_primitive_result).
  Qed.

End The_calls.

(* ======================================================================== *)
(* 2. The companion                                                         *)
(* ======================================================================== *)

Theorem unary_arith_keeps : unary_arith_keeps_statement.
Proof.
  intros starts cn cs is_empty map swap_byte_endianness not_ kind prover
    these op dacc term arg arg_ty x Kp n s0 Hok0 Hnest Hheld.
  pose proof (Lr starts) as L.
  held_split L.
  unfold need_meet_answered_calls in Hnest.
  unfold U.Unary_int_arith.simplify.
  walk L (keeps_da_typing_env starts dacc) with Hnest as te s1 Hte.
  walk L (Kp te arg_ty) with Hte as answer s2 Ha.
  subst answer. cbv beta iota.
  walk L (keeps_to_kind starts kind) as rk s3.
  eapply (wp_end _ _ _ _ _ _ _ (keeps_create_unknown starts dacc x rk term));
    [ walk_side L | walk_side L | apply wp_true | ].
  intros r s4 _ Hok4 Hh4 Hg4 Hst4.
  split; [exact Hok4
         | split; [grows_chain | split; [stays_chain L | exact Hh4]]].
Qed.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

Theorem unary_arith_unknown_states : unary_arith_unknown_states_statement.
Proof.
  intros starts Rs Xs HL HC cn cs is_empty map
    swap_byte_endianness not_ kind prover these op dacc term arg arg_ty x
    tenv Kp n s0 Hok0 Hstart Hheld.
  destruct Hstart as (Henv & Hbot & Hnone & Hnest).
  pose proof (Lr starts) as L.
  held_split L.
  unfold need_meet_answered_calls in Hnest.
  unfold U.Unary_int_arith.simplify.
  walk L (keeps_da_typing_env starts dacc) with Hnest as te s1 Hte.
  walk L (Kp te arg_ty) with Hte as answer s2 Ha.
  subst answer. cbv beta iota.
  walk L (keeps_to_kind starts kind) with (uac_to_kind _ _ _ HC kind)
    as rk s3 Hrk.
  assert (Hacc3 : env_reads (Rs s3) (accumulator_typing_env (Xs s3) dacc)
                    tenv)
    by (apply Henv; [assumption | stays_chain L | held_solve L]).
  assert (Hnone3 : type_of_variable (Rs s3) dacc x = None).
  { rewrite (ual_variable_follows _ _ HL s0 s3 dacc x ltac:(stays_chain L)
               ltac:(held_solve L)).
    exact Hnone. }
  eapply (wp_end _ _ _ _ _ _ _ (keeps_create_unknown starts dacc x rk term));
    [ walk_side L | walk_side L
    | eapply (uac_unknown _ _ _ HC dacc tenv x rk term); walk_side L | ].
  intros r s4 Hc _ _ _ _. cbv beta in Hc.
  destruct (Hc Hacc3 Hbot Hnone3) as (dacc' & ty & Hr & Hv & Hty).
  exists dacc', ty. split; [exact Hr | split; [exact Hv | ]].
  rewrite Hrk in Hty. exact Hty.
Qed.

(* ======================================================================== *)
(* 4. The premises over a machine, at the machine of the text              *)
(* ======================================================================== *)

Theorem port_unary_arith_start_iff : port_unary_arith_start_iff_statement.
Proof.
  intros St Rs Xs A prover dacc arg_ty x tenv s.
  unfold port_unary_arith_start, gunary_arith_start, unary_arith_start.
  split; intros (H1 & H2 & H3 & H4); (split; [exact H1 | split;
    [exact H2 | split; [exact H3 | ]]]).
  - exact (proj1 (port_need_meet_answered_iff St A prover dacc arg_ty s) H4).
  - exact (proj2 (port_need_meet_answered_iff St A prover dacc arg_ty s) H4).
Qed.

Theorem port_prover_keeps_iff : port_prover_keeps_iff_statement.
Proof.
  intros St cs prover.
  pose (cx := dcode_of (T.Typing_env.t * T.t)).
  pose (ca := c_opaque1 o_Flambda2_types__meet_shortcut cs).
  split; intros H te ty.
  - apply (proj2 (port_call_keeps_iff St cx ca (te, ty) (prover te ty))).
    exact (H te ty).
  - apply (proj1 (port_call_keeps_iff St cx ca (te, ty) (prover te ty))).
    exact (H te ty).
Qed.

Theorem prover_keeps_of_list : prover_keeps_of_list_statement.
Proof.
  intros starts cs prover Hlist te ty.
  exact
    (reached_call_keeps list_of_record _ _
       (mk_call _ _ (fun p : T.Typing_env.t * T.t => prover (F p) (S p)))
       (te, ty) Hlist).
Qed.
