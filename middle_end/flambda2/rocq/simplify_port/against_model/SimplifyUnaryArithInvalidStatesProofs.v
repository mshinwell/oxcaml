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

(* The proofs of SimplifyUnaryArithInvalidStatesSpec.v: the text of
   [Unary_int_arith.simplify] is stepped through once, in the branch of
   [Invalid], with the lemmas [keeps_...] (each call of the walk is in
   the list of record; the prover by the premise of the statement, or,
   of an instance, by its place in the list) and the laws of [stays]
   proved of the set reached ([reached_stays_laws]). THE NEST IS TAKEN
   LEVEL BY LEVEL, each level at the state where the call before ended.
   The result is read by the claim [im_make_invalid]; of the tagged
   instance, the answer of the prover by the claim [tip_prover_invalid],
   at the state of its call, where the environment reads by the nest
   and the type of the argument by [te_type_follows] from the start.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStateLawsSpec
  SimplifyUnaryGroupsStatesSpec SimplifyUnaryGroupsStatesProofs
  SimplifyUnaryArithBindsStatesProofs SimplifyMakersStatesSpec
  SimplifyUnaryArithInvalidStatesSpec.

(* ======================================================================== *)
(* 1. The calls of the walk are in the list of record                       *)
(* ======================================================================== *)

Section The_calls.

  Context (starts : run_start -> Prop).

  #[local] Abbreviation St := (record_states starts).

  Lemma keeps_create_invalid (dacc : DA.t) :
    call_keeps St dacc (SPR.create_invalid dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => SPR.create_invalid p)) dacc
      using (in_list calls_Simplify_primitive_result).
  Qed.

End The_calls.

(* ======================================================================== *)
(* 2. The walk of the branch, for any prover that keeps                     *)
(* ======================================================================== *)

(* THE WALK, of what the branch returns: from a state with the nest,
   the result is what [SPR.create_invalid] returns, from a state that
   comes after the start and holds the accumulator; it carries the
   facts of [call_keeps] of the last call. *)
Lemma invalid_walk (starts : run_start -> Prop) (cn cs : dcode)
    (is_empty : dEl cs -> M bool)
    (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
    (swap_byte_endianness not_ : dEl cn -> M (dEl cn))
    (kind : K.Standard_int_or_float.t)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (these : dEl cs -> M T.t) (op : P.unary_int_arith_op) (dacc : DA.t)
    (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
    (R : SPR.t -> ocaml_state -> Prop) :
  (forall (te : T.Typing_env.t) (ty : T.t),
     call_keeps (record_states starts) (te, ty) (prover te ty)) ->
  (forall (s : ocaml_state) (n : nat),
     ok (record_states starts) s -> held (record_states starts) s dacc ->
     wp (SPR.create_invalid dacc) R any_exn n s) ->
  if_returns_okp (record_states starts)
    (invalid_answered_calls (record_states starts) prover dacc arg_ty)
    (dacc, arg_ty)
    (U.Unary_int_arith.simplify is_empty map swap_byte_endianness not_
       kind prover these op dacc term arg arg_ty x)
    (fun s r s' =>
       R r s'
       /\ ok (record_states starts) s'
       /\ grows (record_states starts) s s'
       /\ stays (record_states starts) s s'
       /\ held (record_states starts) s' r).
Proof.
  intros Kp Hc n s0 Hok0 Hnest Hheld.
  pose proof (Lr starts) as L.
  held_split L.
  unfold invalid_answered_calls in Hnest.
  unfold U.Unary_int_arith.simplify.
  walk L (keeps_da_typing_env starts dacc) with Hnest as te s1 Hte.
  walk L (Kp te arg_ty) with Hte as answer s2 Ha.
  subst answer. cbv beta iota.
  eapply (wp_end _ _ _ _ _ _ _ (keeps_create_invalid starts dacc));
    [ walk_side L | walk_side L | apply (Hc s2 n); walk_side L | ].
  intros r s3 HR Hok3 Hh3 Hg3 Hst3.
  split; [exact HR | split; [exact Hok3 | split; [grows_chain
    | split; [stays_chain L | exact Hh3]]]].
Qed.

(* ======================================================================== *)
(* 3. The companion and the statement of the function                      *)
(* ======================================================================== *)

Theorem unary_arith_invalid_keeps : unary_arith_invalid_keeps_statement.
Proof.
  intros starts cn cs is_empty map swap_byte_endianness not_ kind prover
    these op dacc term arg arg_ty x Kp n s0 Hok0 Hnest Hheld.
  pose proof
    (invalid_walk starts cn cs is_empty map swap_byte_endianness not_ kind
       prover these op dacc term arg arg_ty x (fun _ _ => True)
       Kp
       (fun s n _ _ => wp_true _ n s) n s0 Hok0 Hnest Hheld) as W.
  eapply wp_weaken; [exact W | | intros; exact I].
  intros r s' (_ & H). exact H.
Qed.

Theorem unary_arith_invalid_states : unary_arith_invalid_states_statement.
Proof.
  intros starts HM cn cs is_empty map swap_byte_endianness not_ kind
    prover these op dacc term arg arg_ty x Kp n s0 Hok0 Hnest Hheld.
  pose proof
    (invalid_walk starts cn cs is_empty map swap_byte_endianness not_ kind
       prover these op dacc term arg arg_ty x (fun r _ => is_invalid_result r)
       Kp) as W.
  eapply wp_weaken;
    [ apply (W ltac:(intros s m Hok Hh;
                     exact (im_make_invalid _ HM dacc m s Hok Hh)) n s0
               Hok0 Hnest Hheld)
    | | intros; exact I].
  intros r s' (H & _). exact H.
Qed.

(* ======================================================================== *)
(* 4. The seven instances                                                   *)
(* ======================================================================== *)

(* EACH INSTANCE BY THE STATEMENT OF THE FUNCTION, at the operations of
   its module given by name; the premise on the prover by its place in
   the list ([in_list], of the declared calls of [Number_adjuncts]). *)
Theorem unary_arith_invalid_instances : unary_arith_invalid_instances_statement.
Proof.
  intros starts HM op dacc term arg arg_ty x St Q.
  split; [ | split; [ | split; [ | split; [ | split; [ | split]]]]].
  - assert (Hl : list_of_record
               (mk_call _ _ (fun p : T.Typing_env.t * T.t =>
                  NA.For_tagged_immediates.unboxed_prover (F p) (S p))))
      by in_list calls_Number_adjuncts.
    exact (unary_arith_invalid_states starts HM
             (dcode_of NA.For_tagged_immediates.Num.t) (dcode_of
             NA.For_tagged_immediates.Num.Set_.t)
             NA.For_tagged_immediates.Num.Set_.is_empty
             NA.For_tagged_immediates.Num.Set_.map
             NA.For_tagged_immediates.Num.swap_byte_endianness
             NA.For_tagged_immediates.Num.not_
             NA.For_tagged_immediates.standard_int_or_float_kind
             NA.For_tagged_immediates.unboxed_prover
             NA.For_tagged_immediates.these_unboxed op dacc term arg arg_ty x
             (prover_keeps_of_list starts _ _ Hl)).
  - assert (Hl : list_of_record
               (mk_call _ _ (fun p : T.Typing_env.t * T.t =>
                  NA.For_naked_immediates.unboxed_prover (F p) (S p))))
      by in_list calls_Number_adjuncts.
    exact (unary_arith_invalid_states starts HM
             (dcode_of NA.For_naked_immediates.Num.t) (dcode_of
             NA.For_naked_immediates.Num.Set_.t)
             NA.For_naked_immediates.Num.Set_.is_empty
             NA.For_naked_immediates.Num.Set_.map
             NA.For_naked_immediates.Num.swap_byte_endianness
             NA.For_naked_immediates.Num.not_
             NA.For_naked_immediates.standard_int_or_float_kind
             NA.For_naked_immediates.unboxed_prover
             NA.For_naked_immediates.these_unboxed op dacc term arg arg_ty x
             (prover_keeps_of_list starts _ _ Hl)).
  - assert (Hl : list_of_record
               (mk_call _ _ (fun p : T.Typing_env.t * T.t =>
                  NA.For_int8s.unboxed_prover (F p) (S p))))
      by in_list calls_Number_adjuncts.
    exact (unary_arith_invalid_states starts HM
             (dcode_of NA.For_int8s.Num.t) (dcode_of NA.For_int8s.Num.Set_.t)
             NA.For_int8s.Num.Set_.is_empty NA.For_int8s.Num.Set_.map
             NA.For_int8s.Num.swap_byte_endianness NA.For_int8s.Num.not_
             NA.For_int8s.standard_int_or_float_kind
             NA.For_int8s.unboxed_prover
             NA.For_int8s.these_unboxed op dacc term arg arg_ty x
             (prover_keeps_of_list starts _ _ Hl)).
  - assert (Hl : list_of_record
               (mk_call _ _ (fun p : T.Typing_env.t * T.t =>
                  NA.For_int16s.unboxed_prover (F p) (S p))))
      by in_list calls_Number_adjuncts.
    exact (unary_arith_invalid_states starts HM
             (dcode_of NA.For_int16s.Num.t) (dcode_of NA.For_int16s.Num.Set_.t)
             NA.For_int16s.Num.Set_.is_empty NA.For_int16s.Num.Set_.map
             NA.For_int16s.Num.swap_byte_endianness NA.For_int16s.Num.not_
             NA.For_int16s.standard_int_or_float_kind
             NA.For_int16s.unboxed_prover
             NA.For_int16s.these_unboxed op dacc term arg arg_ty x
             (prover_keeps_of_list starts _ _ Hl)).
  - assert (Hl : list_of_record
               (mk_call _ _ (fun p : T.Typing_env.t * T.t =>
                  NA.For_int32s.unboxed_prover (F p) (S p))))
      by in_list calls_Number_adjuncts.
    exact (unary_arith_invalid_states starts HM
             (dcode_of NA.For_int32s.Num.t) (dcode_of NA.For_int32s.Num.Set_.t)
             NA.For_int32s.Num.Set_.is_empty NA.For_int32s.Num.Set_.map
             NA.For_int32s.Num.swap_byte_endianness NA.For_int32s.Num.not_
             NA.For_int32s.standard_int_or_float_kind
             NA.For_int32s.unboxed_prover
             NA.For_int32s.these_unboxed op dacc term arg arg_ty x
             (prover_keeps_of_list starts _ _ Hl)).
  - assert (Hl : list_of_record
               (mk_call _ _ (fun p : T.Typing_env.t * T.t =>
                  NA.For_int64s.unboxed_prover (F p) (S p))))
      by in_list calls_Number_adjuncts.
    exact (unary_arith_invalid_states starts HM
             (dcode_of NA.For_int64s.Num.t) (dcode_of NA.For_int64s.Num.Set_.t)
             NA.For_int64s.Num.Set_.is_empty NA.For_int64s.Num.Set_.map
             NA.For_int64s.Num.swap_byte_endianness NA.For_int64s.Num.not_
             NA.For_int64s.standard_int_or_float_kind
             NA.For_int64s.unboxed_prover
             NA.For_int64s.these_unboxed op dacc term arg arg_ty x
             (prover_keeps_of_list starts _ _ Hl)).
  - assert (Hl : list_of_record
               (mk_call _ _ (fun p : T.Typing_env.t * T.t =>
                  NA.For_nativeints.unboxed_prover (F p) (S p))))
      by in_list calls_Number_adjuncts.
    exact (unary_arith_invalid_states starts HM
             (dcode_of NA.For_nativeints.Num.t) (dcode_of
             NA.For_nativeints.Num.Set_.t)
             NA.For_nativeints.Num.Set_.is_empty NA.For_nativeints.Num.Set_.map
             NA.For_nativeints.Num.swap_byte_endianness
             NA.For_nativeints.Num.not_
             NA.For_nativeints.standard_int_or_float_kind
             NA.For_nativeints.unboxed_prover
             NA.For_nativeints.these_unboxed op dacc term arg arg_ty x
             (prover_keeps_of_list starts _ _ Hl)).
Qed.

(* ======================================================================== *)
(* 5. The statement of the tagged instance                                 *)
(* ======================================================================== *)

Lemma keeps_tagged_prover (starts : run_start -> Prop) (te : T.Typing_env.t)
    (ty : T.t) :
  call_keeps (record_states starts) (te, ty)
    (NA.For_tagged_immediates.unboxed_prover te ty).
Proof.
  keeps_by
    (mk_call _ _
       (fun p => NA.For_tagged_immediates.unboxed_prover (F p) (S p)))
    (te, ty) using (in_list calls_Number_adjuncts).
Qed.

Theorem unary_arith_invalid_tagged_states : unary_arith_invalid_tagged_states_statement.
Proof.
  intros starts Rs TE HM HP op dacc term arg arg_ty x tenv
    ty_m n s0 Hok0 Hstart Hheld.
  destruct Hstart as (Hty & Hwf & Hnest).
  pose proof (Lr starts) as L.
  held_split L.
  unfold U.Unary_int_arith_tagged_immediate.simplify,
    U.Unary_int_arith.simplify.
  walk L (keeps_da_typing_env starts dacc) with Hnest as te s1 Hte.
  destruct Hte as [Henv Hte].
  assert (Hty1 : type_reads (Rs s1) arg_ty ty_m).
  { unfold type_reads.
    rewrite (te_type_follows _ _ TE s0 s1 arg_ty ltac:(stays_chain L)
               ltac:(held_solve L)).
    exact Hty. }
  walk2 L (keeps_tagged_prover starts te arg_ty) with Hte
    and (tip_prover_invalid _ _ HP te arg_ty tenv ty_m) as answer s2 Ha Hc.
  pose proof (Hc Henv Hty1 Hwf Ha) as Hnone.
  subst answer. cbv beta iota.
  eapply (wp_end _ _ _ _ _ _ _ (keeps_create_invalid starts dacc));
    [ walk_side L | walk_side L
    | eapply (im_make_invalid _ HM dacc); walk_side L | ].
  intros r s3 Hr _ _ _ _. exact (conj Hr Hnone).
Qed.

(* ======================================================================== *)
(* 6. The premises over a machine, at the machine of the text              *)
(* ======================================================================== *)

Theorem port_invalid_answered_iff : port_invalid_answered_iff_statement.
Proof.
  intros St A prover dacc arg_ty s0. apply iff_sym.
  unfold port_invalid_answered_calls, gneed_meet_answered,
    invalid_answered_calls.
  pose (c1 := dcode_of DA.t).
  apply (port_later_ok_iff St s0 c1 _ dacc). intros _ te s1.
  pose (c2 := dcode_of (T.Typing_env.t * T.t)).
  exact
    (port_later_ok_iff St s1 c2 _ (te, arg_ty) _ _ _
       (fun _ _ _ => iff_refl _)).
Qed.

Theorem port_tagged_invalid_start_iff : port_tagged_invalid_start_iff_statement.
Proof.
  intros St Rs dacc arg_ty tenv ty_m s. apply iff_sym.
  unfold port_tagged_invalid_start, gtagged_invalid_start,
    tagged_invalid_start.
  pose (c1 := dcode_of DA.t).
  pose (c2 := dcode_of (T.Typing_env.t * T.t)).
  split; intros (H1 & H2 & H3); (split; [exact H1 | split; [exact H2 | ]]).
  - apply (proj1 (port_later_ok_iff St s c1 _ dacc _ _ _
                    (fun _ te s1 =>
                       and_iff_compat_l _
                         (port_later_ok_iff St s1 c2 _ (te, arg_ty) _ _ _
                            (fun _ _ _ => iff_refl _))))).
    exact H3.
  - apply (proj2 (port_later_ok_iff St s c1 _ dacc _ _ _
                    (fun _ te s1 =>
                       and_iff_compat_l _
                         (port_later_ok_iff St s1 c2 _ (te, arg_ty) _ _ _
                            (fun _ _ _ => iff_refl _))))).
    exact H3.
Qed.
