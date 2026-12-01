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

(* THE LIST OF RECORD GIVES, AT EACH OF THE SEVEN MODULES OF THE
   INTEGERS, WHAT THE STATEMENT OF THE FUNCTION TAKES AS PREMISES
   (SimplifyUnaryArithSplitStatesSpec.v): its prover is a call of the
   list ([listed_prover_*]); its kind is held at every state with [ok]
   ([held_kind_*], a declared value); and THE FOUR SELECTED KEEPERS OF
   [known_keeps] ([known_keeps_*]): [Num.Set_.is_empty] and
   [these_unboxed], declared calls of [Number_adjuncts]; the map by
   [swap_byte_endianness] and the map by [not_], the call sites of the
   module in [Unary_sites.text_calls_unary] (SimplifyCallSites.v 79 to
   126, entries 2k and 2k+1 of the k-th module), which [text_calls]
   takes (SimplifyTextCallsSpec.v 164). Each by [reached_call_keeps]
   (a call of the list keeps the states of record). Apart from the
   proofs of the rows, as the search of the list is slow.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyTextCallsSpec SimplifyListTactics
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyUnaryArithSplitStatesSpec.

(* The group of the call sites [Unary_sites.text_calls_unary] of the
   list; then the site, by its place there ([do i right; left]). *)
Ltac in_unary_sites :=
  unfold list_of_record; right; right; right; unfold text_calls;
  right; right; left; unfold Unary_sites.text_calls_unary.

(* NAI.For_tagged_immediates. *)
Lemma listed_prover_tagged :
  list_of_record
    (mk_call _ _ (fun p : T.Typing_env.t * T.t =>
       NAI.For_tagged_immediates.unboxed_prover (F p) (S p))).
Proof. in_list calls_Number_adjuncts. Qed.

Lemma held_kind_tagged (starts : run_start -> Prop) (s : ocaml_state) :
  ok (record_states starts) s ->
  held (record_states starts) s
    NAI.For_tagged_immediates.standard_int_or_float_kind.
Proof.
  intros Hok.
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts) (dcode_of K.Standard_int_or_float.t)
       NAI.For_tagged_immediates.standard_int_or_float_kind s
       ltac:(in_values values_Number_adjuncts) Hok).
Qed.

Lemma known_keeps_tagged (starts : run_start -> Prop) :
  known_keeps (record_states starts) (dcode_of NAI.For_tagged_immediates.Num.t)
    (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    NAI.For_tagged_immediates.Num.Set_.is_empty
      NAI.For_tagged_immediates.Num.Set_.map
    NAI.For_tagged_immediates.Num.swap_byte_endianness
      NAI.For_tagged_immediates.Num.not_
    NAI.For_tagged_immediates.these_unboxed.
Proof.
  split; [ | split; [ | split]]; intros set.
  - keeps_by (mk_call _ _ (fun p => NAI.For_tagged_immediates.Num.Set_.is_empty
    p))
      set using (in_list calls_Number_adjuncts).
  - keeps_by
      (mk_call _ _ (fun p =>
         NAI.For_tagged_immediates.Num.Set_.map
           NAI.For_tagged_immediates.Num.swap_byte_endianness p))
      set using (in_unary_sites; left; reflexivity).
  - keeps_by
      (mk_call _ _ (fun p => NAI.For_tagged_immediates.Num.Set_.map
        NAI.For_tagged_immediates.Num.not_ p))
      set
      using (in_unary_sites; do 1 right; left; reflexivity).
  - keeps_by (mk_call _ _ (fun p => NAI.For_tagged_immediates.these_unboxed p))
      set using (in_list calls_Number_adjuncts).
Qed.

(* NAI.For_naked_immediates. *)
Lemma listed_prover_naked_imm :
  list_of_record
    (mk_call _ _ (fun p : T.Typing_env.t * T.t =>
       NAI.For_naked_immediates.unboxed_prover (F p) (S p))).
Proof. in_list calls_Number_adjuncts. Qed.

Lemma held_kind_naked_imm (starts : run_start -> Prop) (s : ocaml_state) :
  ok (record_states starts) s ->
  held (record_states starts) s
    NAI.For_naked_immediates.standard_int_or_float_kind.
Proof.
  intros Hok.
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts) (dcode_of K.Standard_int_or_float.t)
       NAI.For_naked_immediates.standard_int_or_float_kind s
       ltac:(in_values values_Number_adjuncts) Hok).
Qed.

Lemma known_keeps_naked_imm (starts : run_start -> Prop) :
  known_keeps (record_states starts) (dcode_of NAI.For_naked_immediates.Num.t)
    (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    NAI.For_naked_immediates.Num.Set_.is_empty
      NAI.For_naked_immediates.Num.Set_.map
    NAI.For_naked_immediates.Num.swap_byte_endianness
      NAI.For_naked_immediates.Num.not_
    NAI.For_naked_immediates.these_unboxed.
Proof.
  split; [ | split; [ | split]]; intros set.
  - keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.Set_.is_empty
    p))
      set using (in_list calls_Number_adjuncts).
  - keeps_by
      (mk_call _ _ (fun p =>
         NAI.For_naked_immediates.Num.Set_.map
           NAI.For_naked_immediates.Num.swap_byte_endianness p))
      set
      using (in_unary_sites; do 2 right; left; reflexivity).
  - keeps_by
      (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.Set_.map
        NAI.For_naked_immediates.Num.not_ p))
      set
      using (in_unary_sites; do 3 right; left; reflexivity).
  - keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.these_unboxed p))
      set using (in_list calls_Number_adjuncts).
Qed.

(* NAI.For_int8s. *)
Lemma listed_prover_int8 :
  list_of_record
    (mk_call _ _ (fun p : T.Typing_env.t * T.t =>
       NAI.For_int8s.unboxed_prover (F p) (S p))).
Proof. in_list calls_Number_adjuncts. Qed.

Lemma held_kind_int8 (starts : run_start -> Prop) (s : ocaml_state) :
  ok (record_states starts) s ->
  held (record_states starts) s NAI.For_int8s.standard_int_or_float_kind.
Proof.
  intros Hok.
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts) (dcode_of K.Standard_int_or_float.t)
       NAI.For_int8s.standard_int_or_float_kind s
       ltac:(in_values values_Number_adjuncts) Hok).
Qed.

Lemma known_keeps_int8 (starts : run_start -> Prop) :
  known_keeps (record_states starts) (dcode_of NAI.For_int8s.Num.t)
    (dcode_of NAI.For_int8s.Num.Set_.t)
    NAI.For_int8s.Num.Set_.is_empty NAI.For_int8s.Num.Set_.map
    NAI.For_int8s.Num.swap_byte_endianness NAI.For_int8s.Num.not_
    NAI.For_int8s.these_unboxed.
Proof.
  split; [ | split; [ | split]]; intros set.
  - keeps_by (mk_call _ _ (fun p => NAI.For_int8s.Num.Set_.is_empty p))
      set using (in_list calls_Number_adjuncts).
  - keeps_by
      (mk_call _ _ (fun p =>
         NAI.For_int8s.Num.Set_.map NAI.For_int8s.Num.swap_byte_endianness p))
      set
      using (in_unary_sites; do 4 right; left; reflexivity).
  - keeps_by
      (mk_call _ _ (fun p => NAI.For_int8s.Num.Set_.map NAI.For_int8s.Num.not_
        p))
      set
      using (in_unary_sites; do 5 right; left; reflexivity).
  - keeps_by (mk_call _ _ (fun p => NAI.For_int8s.these_unboxed p))
      set using (in_list calls_Number_adjuncts).
Qed.

(* NAI.For_int16s. *)
Lemma listed_prover_int16 :
  list_of_record
    (mk_call _ _ (fun p : T.Typing_env.t * T.t =>
       NAI.For_int16s.unboxed_prover (F p) (S p))).
Proof. in_list calls_Number_adjuncts. Qed.

Lemma held_kind_int16 (starts : run_start -> Prop) (s : ocaml_state) :
  ok (record_states starts) s ->
  held (record_states starts) s NAI.For_int16s.standard_int_or_float_kind.
Proof.
  intros Hok.
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts) (dcode_of K.Standard_int_or_float.t)
       NAI.For_int16s.standard_int_or_float_kind s
       ltac:(in_values values_Number_adjuncts) Hok).
Qed.

Lemma known_keeps_int16 (starts : run_start -> Prop) :
  known_keeps (record_states starts) (dcode_of NAI.For_int16s.Num.t)
    (dcode_of NAI.For_int16s.Num.Set_.t)
    NAI.For_int16s.Num.Set_.is_empty NAI.For_int16s.Num.Set_.map
    NAI.For_int16s.Num.swap_byte_endianness NAI.For_int16s.Num.not_
    NAI.For_int16s.these_unboxed.
Proof.
  split; [ | split; [ | split]]; intros set.
  - keeps_by (mk_call _ _ (fun p => NAI.For_int16s.Num.Set_.is_empty p))
      set using (in_list calls_Number_adjuncts).
  - keeps_by
      (mk_call _ _ (fun p =>
         NAI.For_int16s.Num.Set_.map NAI.For_int16s.Num.swap_byte_endianness p))
      set
      using (in_unary_sites; do 6 right; left; reflexivity).
  - keeps_by
      (mk_call _ _ (fun p => NAI.For_int16s.Num.Set_.map NAI.For_int16s.Num.not_
        p))
      set
      using (in_unary_sites; do 7 right; left; reflexivity).
  - keeps_by (mk_call _ _ (fun p => NAI.For_int16s.these_unboxed p))
      set using (in_list calls_Number_adjuncts).
Qed.

(* NAI.For_int32s. *)
Lemma listed_prover_int32 :
  list_of_record
    (mk_call _ _ (fun p : T.Typing_env.t * T.t =>
       NAI.For_int32s.unboxed_prover (F p) (S p))).
Proof. in_list calls_Number_adjuncts. Qed.

Lemma held_kind_int32 (starts : run_start -> Prop) (s : ocaml_state) :
  ok (record_states starts) s ->
  held (record_states starts) s NAI.For_int32s.standard_int_or_float_kind.
Proof.
  intros Hok.
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts) (dcode_of K.Standard_int_or_float.t)
       NAI.For_int32s.standard_int_or_float_kind s
       ltac:(in_values values_Number_adjuncts) Hok).
Qed.

Lemma known_keeps_int32 (starts : run_start -> Prop) :
  known_keeps (record_states starts) (dcode_of NAI.For_int32s.Num.t)
    (dcode_of NAI.For_int32s.Num.Set_.t)
    NAI.For_int32s.Num.Set_.is_empty NAI.For_int32s.Num.Set_.map
    NAI.For_int32s.Num.swap_byte_endianness NAI.For_int32s.Num.not_
    NAI.For_int32s.these_unboxed.
Proof.
  split; [ | split; [ | split]]; intros set.
  - keeps_by (mk_call _ _ (fun p => NAI.For_int32s.Num.Set_.is_empty p))
      set using (in_list calls_Number_adjuncts).
  - keeps_by
      (mk_call _ _ (fun p =>
         NAI.For_int32s.Num.Set_.map NAI.For_int32s.Num.swap_byte_endianness p))
      set
      using (in_unary_sites; do 8 right; left; reflexivity).
  - keeps_by
      (mk_call _ _ (fun p => NAI.For_int32s.Num.Set_.map NAI.For_int32s.Num.not_
        p))
      set
      using (in_unary_sites; do 9 right; left; reflexivity).
  - keeps_by (mk_call _ _ (fun p => NAI.For_int32s.these_unboxed p))
      set using (in_list calls_Number_adjuncts).
Qed.

(* NAI.For_int64s. *)
Lemma listed_prover_int64 :
  list_of_record
    (mk_call _ _ (fun p : T.Typing_env.t * T.t =>
       NAI.For_int64s.unboxed_prover (F p) (S p))).
Proof. in_list calls_Number_adjuncts. Qed.

Lemma held_kind_int64 (starts : run_start -> Prop) (s : ocaml_state) :
  ok (record_states starts) s ->
  held (record_states starts) s NAI.For_int64s.standard_int_or_float_kind.
Proof.
  intros Hok.
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts) (dcode_of K.Standard_int_or_float.t)
       NAI.For_int64s.standard_int_or_float_kind s
       ltac:(in_values values_Number_adjuncts) Hok).
Qed.

Lemma known_keeps_int64 (starts : run_start -> Prop) :
  known_keeps (record_states starts) (dcode_of NAI.For_int64s.Num.t)
    (dcode_of NAI.For_int64s.Num.Set_.t)
    NAI.For_int64s.Num.Set_.is_empty NAI.For_int64s.Num.Set_.map
    NAI.For_int64s.Num.swap_byte_endianness NAI.For_int64s.Num.not_
    NAI.For_int64s.these_unboxed.
Proof.
  split; [ | split; [ | split]]; intros set.
  - keeps_by (mk_call _ _ (fun p => NAI.For_int64s.Num.Set_.is_empty p))
      set using (in_list calls_Number_adjuncts).
  - keeps_by
      (mk_call _ _ (fun p =>
         NAI.For_int64s.Num.Set_.map NAI.For_int64s.Num.swap_byte_endianness p))
      set
      using (in_unary_sites; do 10 right; left; reflexivity).
  - keeps_by
      (mk_call _ _ (fun p => NAI.For_int64s.Num.Set_.map NAI.For_int64s.Num.not_
        p))
      set
      using (in_unary_sites; do 11 right; left; reflexivity).
  - keeps_by (mk_call _ _ (fun p => NAI.For_int64s.these_unboxed p))
      set using (in_list calls_Number_adjuncts).
Qed.

(* NAI.For_nativeints. *)
Lemma listed_prover_nativeint :
  list_of_record
    (mk_call _ _ (fun p : T.Typing_env.t * T.t =>
       NAI.For_nativeints.unboxed_prover (F p) (S p))).
Proof. in_list calls_Number_adjuncts. Qed.

Lemma held_kind_nativeint (starts : run_start -> Prop) (s : ocaml_state) :
  ok (record_states starts) s ->
  held (record_states starts) s NAI.For_nativeints.standard_int_or_float_kind.
Proof.
  intros Hok.
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts) (dcode_of K.Standard_int_or_float.t)
       NAI.For_nativeints.standard_int_or_float_kind s
       ltac:(in_values values_Number_adjuncts) Hok).
Qed.

Lemma known_keeps_nativeint (starts : run_start -> Prop) :
  known_keeps (record_states starts) (dcode_of NAI.For_nativeints.Num.t)
    (dcode_of NAI.For_nativeints.Num.Set_.t)
    NAI.For_nativeints.Num.Set_.is_empty NAI.For_nativeints.Num.Set_.map
    NAI.For_nativeints.Num.swap_byte_endianness NAI.For_nativeints.Num.not_
    NAI.For_nativeints.these_unboxed.
Proof.
  split; [ | split; [ | split]]; intros set.
  - keeps_by (mk_call _ _ (fun p => NAI.For_nativeints.Num.Set_.is_empty p))
      set using (in_list calls_Number_adjuncts).
  - keeps_by
      (mk_call _ _ (fun p =>
         NAI.For_nativeints.Num.Set_.map
           NAI.For_nativeints.Num.swap_byte_endianness p))
      set
      using (in_unary_sites; do 12 right; left; reflexivity).
  - keeps_by
      (mk_call _ _ (fun p => NAI.For_nativeints.Num.Set_.map
        NAI.For_nativeints.Num.not_ p))
      set
      using (in_unary_sites; do 13 right; left; reflexivity).
  - keeps_by (mk_call _ _ (fun p => NAI.For_nativeints.these_unboxed p))
      set using (in_list calls_Number_adjuncts).
Qed.
