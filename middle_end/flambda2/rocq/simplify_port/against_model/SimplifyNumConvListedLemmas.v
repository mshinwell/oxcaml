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

(* CR mshinwell: [conv_keeps] (lines 58 to 120 at 9e0849ea41) and the
   explicit calls of the fold in the proofs of the lemmas [conv_keeps_*]
   write out the callbacks of a conversion then [Set.add] of
   Simplify_unary_primitive.v, lines 635 to 638
   (simplify_unary_primitive.ml, lines 378 to 381), instantiated at the
   integer conversions. The seven lemma statements instantiate [conv_keeps]
   by name; the literal instances are in their proof terms, not their
   statements. That text is Simplify_unary_primitive.v of the Rocq text,
   which follows middle_end/flambda2/simplify/simplify_unary_primitive.ml
   (Git blob 10de6d9b44969d0e3948ac61e2cbf5fb2ea666fd), a file under the
   compiler's licence. The words of its head that this file follows no file
   of the compiler, or writes out no function of it, are of the file as a
   whole, and not of these parts. It is written for these proofs, and is
   not a transcription of that text as a function (PROVENANCE.md has the
   row). This file has the MIT header of an original file: are more credits
   owed? *)

(* THE CALLS OF [Make_simplify_int_conv.simplify] AT THE SEVEN MODULES
   ARE CALLS OF THE LIST OF RECORD, and so keep its states
   ([reached_call_keeps]). [conv_keeps] (below) gathers those that are
   arguments of the functor's function: [Num.Set_.cardinal] and the six
   folds that [simplify_For_kind_result] makes at the integer kinds
   (to the immediates, int8s, int16s, int32s, int64s, nativeints; the two
   float kinds are not integer kinds, and the landed premise
   [standard_int_of_int_or_float dst = Some dst_m] excludes them). At
   each module ([conv_keeps_*]): [cardinal] by a search of
   [calls_Number_adjuncts] for the name ([fast_list] of
   SimplifyStringLengthListedLemmas.v); each fold BY THE PATH TO ITS
   ENTRY GIVEN EXPLICITLY: the k-th module's (from 0) are the entries
   14+8k+j of [Unary_sites.text_calls_unary] (SimplifyCallSites.v 127 to
   410), j = 0 (immediates), 3 (int8), 4 (int16), 5 (int32), 6 (int64),
   7 (nativeint). Beside them, the declared calls that every module
   shares: the test of the kinds, [Named.create_simple] and the six
   [these_*] (by search).

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyTextCallsSpec SimplifyListTactics
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyStringLengthListedLemmas SimplifyNumConvStatesSpec.

(* THE CALLS OF THE FUNCTOR'S ARGUMENTS IN THE BRANCH OF [Known_result]
   KEEP THE STATES. *)
Definition conv_keeps (St : states) (cn cs : dcode)
    (card : dEl cs -> M int)
    (f_imm : (dEl cn -> Target_ocaml_int.Set_.t ->
              M Target_ocaml_int.Set_.t) ->
             dEl cs -> Target_ocaml_int.Set_.t -> M Target_ocaml_int.Set_.t)
    (f_i8 : (dEl cn -> Numeric_types.Int8.Set_.t ->
             M Numeric_types.Int8.Set_.t) ->
            dEl cs -> Numeric_types.Int8.Set_.t ->
            M Numeric_types.Int8.Set_.t)
    (f_i16 : (dEl cn -> Numeric_types.Int16.Set_.t ->
              M Numeric_types.Int16.Set_.t) ->
             dEl cs -> Numeric_types.Int16.Set_.t ->
             M Numeric_types.Int16.Set_.t)
    (f_i32 : (dEl cn -> Numeric_types.Int32.Set_.t -> M
      Numeric_types.Int32.Set_.t) ->
             dEl cs -> Numeric_types.Int32.Set_.t -> M
               Numeric_types.Int32.Set_.t)
    (f_i64 : (dEl cn -> Numeric_types.Int64.Set_.t -> M
      Numeric_types.Int64.Set_.t) ->
             dEl cs -> Numeric_types.Int64.Set_.t -> M
               Numeric_types.Int64.Set_.t)
    (f_ni : (dEl cn -> Targetint_32_64.Set_.t ->
             M Targetint_32_64.Set_.t) ->
            dEl cs -> Targetint_32_64.Set_.t -> M Targetint_32_64.Set_.t)
    (t_imm : dEl cn -> Target_system.Machine_width.t ->
             M Target_ocaml_int.t)
    (t_i8 : dEl cn -> M Numeric_types.Int8.t)
    (t_i16 : dEl cn -> M Numeric_types.Int16.t)
    (t_i32 : dEl cn -> M Numeric_types.Int32.t) (t_i64 : dEl cn -> M
      Numeric_types.Int64.t)
    (t_ni : dEl cn -> Target_system.Machine_width.t ->
            M Targetint_32_64.t) : Prop :=
  (forall set : dEl cs, call_keeps St set (card set))
  /\ (forall (mw : Target_system.Machine_width.t) (set : dEl cs),
        call_keeps St (mw, set)
          (f_imm (fun n r => let! v := (fun t => t_imm t mw) n in
                             Target_ocaml_int.Set_.add v r)
             set Target_ocaml_int.Set_.empty))
  /\ (forall set : dEl cs,
        call_keeps St set
          (f_i8 (fun n r => let! v := t_i8 n in
                            Numeric_types.Int8.Set_.add v r)
             set Numeric_types.Int8.Set_.empty))
  /\ (forall set : dEl cs,
        call_keeps St set
          (f_i16 (fun n r => let! v := t_i16 n in
                             Numeric_types.Int16.Set_.add v r)
             set Numeric_types.Int16.Set_.empty))
  /\ (forall set : dEl cs,
        call_keeps St set
          (f_i32 (fun n r => let! v := t_i32 n in Numeric_types.Int32.Set_.add v
            r)
             set Numeric_types.Int32.Set_.empty))
  /\ (forall set : dEl cs,
        call_keeps St set
          (f_i64 (fun n r => let! v := t_i64 n in Numeric_types.Int64.Set_.add v
            r)
             set Numeric_types.Int64.Set_.empty))
  /\ (forall (mw : Target_system.Machine_width.t) (set : dEl cs),
        call_keeps St (mw, set)
          (f_ni (fun n r => let! v := (fun n => t_ni n mw) n in
                            Targetint_32_64.Set_.add v r)
             set Targetint_32_64.Set_.empty)).

(* The entries of the group of call sites, by their place. *)
Ltac in_unary_sites_at :=
  unfold list_of_record; right; right; right; unfold text_calls;
  right; right; left; unfold Unary_sites.text_calls_unary.

Section The_calls.

  Context (starts : run_start -> Prop).

  #[local] Abbreviation St := (record_states starts).

  (* By search: [Flambda_kind]. *)
  Lemma keeps_kind_equal (a b : K.Standard_int_or_float.t) :
    call_keeps St (a, b) (K.Standard_int_or_float.equal a b).
  Proof.
    keeps_by (mk_call _ _ (fun p => K.Standard_int_or_float.equal (F p) (S p)))
      (a, b) using (fast_list calls_Flambda_kind K.Standard_int_or_float.equal).
  Qed.

  (* By search: [Flambda]. *)
  Lemma keeps_create_simple (v : Simple.t) :
    call_keeps St v (Named.create_simple v).
  Proof.
    keeps_by (mk_call _ _ (fun p => Named.create_simple p)) v
      using (fast_list calls_Flambda Named.create_simple).
  Qed.

  (* By search: [Flambda2_types]. *)
  Lemma keeps_these_tagged_immediates (set : Target_ocaml_int.Set_.t) :
    call_keeps St set (T.these_tagged_immediates set).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.these_tagged_immediates p)) set
      using (fast_list calls_Flambda2_types T.these_tagged_immediates).
  Qed.

  (* By search: [Flambda2_types]. *)
  Lemma keeps_these_naked_int8s (set : Numeric_types.Int8.Set_.t) :
    call_keeps St set (T.these_naked_int8s set).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.these_naked_int8s p)) set
      using (fast_list calls_Flambda2_types T.these_naked_int8s).
  Qed.

  (* By search: [Flambda2_types]. *)
  Lemma keeps_these_naked_int16s (set : Numeric_types.Int16.Set_.t) :
    call_keeps St set (T.these_naked_int16s set).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.these_naked_int16s p)) set
      using (fast_list calls_Flambda2_types T.these_naked_int16s).
  Qed.

  (* By search: [Flambda2_types]. *)
  Lemma keeps_these_naked_int32s (set : Numeric_types.Int32.Set_.t) :
    call_keeps St set (T.these_naked_int32s set).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.these_naked_int32s p)) set
      using (fast_list calls_Flambda2_types T.these_naked_int32s).
  Qed.

  (* By search: [Flambda2_types]. *)
  Lemma keeps_these_naked_int64s (set : Numeric_types.Int64.Set_.t) :
    call_keeps St set (T.these_naked_int64s set).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.these_naked_int64s p)) set
      using (fast_list calls_Flambda2_types T.these_naked_int64s).
  Qed.

  (* By search: [Flambda2_types]. *)
  Lemma keeps_these_naked_nativeints (set : Targetint_32_64.Set_.t) :
    call_keeps St set (T.these_naked_nativeints set).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.these_naked_nativeints p)) set
      using (fast_list calls_Flambda2_types T.these_naked_nativeints).
  Qed.

End The_calls.

(* NAI.For_tagged_immediates: cardinal by search; the folds, entries 14, 17 to
  20, 21. *)
Lemma conv_keeps_tagged (starts : run_start -> Prop) :
  conv_keeps (record_states starts) (dcode_of NAI.For_tagged_immediates.Num.t)
    (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
      NAI.For_tagged_immediates.Num.Set_.cardinal
    NAI.For_tagged_immediates.Num.Set_.fold
    NAI.For_tagged_immediates.Num.Set_.fold
    NAI.For_tagged_immediates.Num.Set_.fold
    NAI.For_tagged_immediates.Num.Set_.fold
    NAI.For_tagged_immediates.Num.Set_.fold
    NAI.For_tagged_immediates.Num.Set_.fold
    NAI.For_tagged_immediates.Num.to_immediate
    NAI.For_tagged_immediates.Num.to_naked_int8
    NAI.For_tagged_immediates.Num.to_naked_int16
    NAI.For_tagged_immediates.Num.to_naked_int32
    NAI.For_tagged_immediates.Num.to_naked_int64
    NAI.For_tagged_immediates.Num.to_naked_nativeint
    .
Proof.
  split; [ | split; [ | split; [ | split; [ | split; [ | split]]]]].
  - intros set.
    keeps_by (mk_call _ _ (fun p => NAI.For_tagged_immediates.Num.Set_.cardinal
      p)) set
      using (fast_list calls_Number_adjuncts
        NAI.For_tagged_immediates.Num.Set_.cardinal).
  - intros mw set.
    keeps_by
      (mk_call _ _
         (fun p : Target_system.Machine_width.t *
           NAI.For_tagged_immediates.Num.Set_.t =>
            NAI.For_tagged_immediates.Num.Set_.fold
              (fun n r => let! v := (fun t =>
                NAI.For_tagged_immediates.Num.to_immediate t (F p)) n in
                 Target_ocaml_int.Set_.add v r) (S p)
                   Target_ocaml_int.Set_.empty))
      (mw, set)
      using (in_unary_sites_at; do 14 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_tagged_immediates.Num.Set_.t =>
            NAI.For_tagged_immediates.Num.Set_.fold
              (fun n r => let! v :=
                (NAI.For_tagged_immediates.Num.to_naked_int8) n in
                 Numeric_types.Int8.Set_.add v r) p
                   Numeric_types.Int8.Set_.empty))
      set
      using (in_unary_sites_at; do 17 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_tagged_immediates.Num.Set_.t =>
            NAI.For_tagged_immediates.Num.Set_.fold
              (fun n r => let! v :=
                (NAI.For_tagged_immediates.Num.to_naked_int16) n in
                 Numeric_types.Int16.Set_.add v r) p
                   Numeric_types.Int16.Set_.empty))
      set
      using (in_unary_sites_at; do 18 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_tagged_immediates.Num.Set_.t =>
            NAI.For_tagged_immediates.Num.Set_.fold
              (fun n r => let! v :=
                (NAI.For_tagged_immediates.Num.to_naked_int32) n in
                 Numeric_types.Int32.Set_.add v r) p
                   Numeric_types.Int32.Set_.empty))
      set
      using (in_unary_sites_at; do 19 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_tagged_immediates.Num.Set_.t =>
            NAI.For_tagged_immediates.Num.Set_.fold
              (fun n r => let! v :=
                (NAI.For_tagged_immediates.Num.to_naked_int64) n in
                 Numeric_types.Int64.Set_.add v r) p
                   Numeric_types.Int64.Set_.empty))
      set
      using (in_unary_sites_at; do 20 right; left; reflexivity).
  - intros mw set.
    keeps_by
      (mk_call _ _
         (fun p : Target_system.Machine_width.t *
           NAI.For_tagged_immediates.Num.Set_.t =>
            NAI.For_tagged_immediates.Num.Set_.fold
              (fun n r => let! v := (fun n =>
                NAI.For_tagged_immediates.Num.to_naked_nativeint n (F p)) n in
                 Targetint_32_64.Set_.add v r) (S p)
                   Targetint_32_64.Set_.empty))
      (mw, set)
      using (in_unary_sites_at; do 21 right; left; reflexivity).
Qed.

(* NAI.For_naked_immediates: cardinal by search; the folds, entries 22, 25 to
  28, 29. *)
Lemma conv_keeps_naked_imm (starts : run_start -> Prop) :
  conv_keeps (record_states starts) (dcode_of NAI.For_naked_immediates.Num.t)
    (dcode_of NAI.For_naked_immediates.Num.Set_.t)
      NAI.For_naked_immediates.Num.Set_.cardinal
    NAI.For_naked_immediates.Num.Set_.fold
    NAI.For_naked_immediates.Num.Set_.fold
    NAI.For_naked_immediates.Num.Set_.fold
    NAI.For_naked_immediates.Num.Set_.fold
    NAI.For_naked_immediates.Num.Set_.fold
    NAI.For_naked_immediates.Num.Set_.fold
    NAI.For_naked_immediates.Num.to_immediate
    NAI.For_naked_immediates.Num.to_naked_int8
    NAI.For_naked_immediates.Num.to_naked_int16
    NAI.For_naked_immediates.Num.to_naked_int32
    NAI.For_naked_immediates.Num.to_naked_int64
    NAI.For_naked_immediates.Num.to_naked_nativeint
    .
Proof.
  split; [ | split; [ | split; [ | split; [ | split; [ | split]]]]].
  - intros set.
    keeps_by (mk_call _ _ (fun p => NAI.For_naked_immediates.Num.Set_.cardinal
      p)) set
      using (fast_list calls_Number_adjuncts
        NAI.For_naked_immediates.Num.Set_.cardinal).
  - intros mw set.
    keeps_by
      (mk_call _ _
         (fun p : Target_system.Machine_width.t *
           NAI.For_naked_immediates.Num.Set_.t =>
            NAI.For_naked_immediates.Num.Set_.fold
              (fun n r => let! v := (fun t =>
                NAI.For_naked_immediates.Num.to_immediate t (F p)) n in
                 Target_ocaml_int.Set_.add v r) (S p)
                   Target_ocaml_int.Set_.empty))
      (mw, set)
      using (in_unary_sites_at; do 22 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_naked_immediates.Num.Set_.t =>
            NAI.For_naked_immediates.Num.Set_.fold
              (fun n r => let! v := (NAI.For_naked_immediates.Num.to_naked_int8)
                n in
                 Numeric_types.Int8.Set_.add v r) p
                   Numeric_types.Int8.Set_.empty))
      set
      using (in_unary_sites_at; do 25 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_naked_immediates.Num.Set_.t =>
            NAI.For_naked_immediates.Num.Set_.fold
              (fun n r => let! v :=
                (NAI.For_naked_immediates.Num.to_naked_int16) n in
                 Numeric_types.Int16.Set_.add v r) p
                   Numeric_types.Int16.Set_.empty))
      set
      using (in_unary_sites_at; do 26 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_naked_immediates.Num.Set_.t =>
            NAI.For_naked_immediates.Num.Set_.fold
              (fun n r => let! v :=
                (NAI.For_naked_immediates.Num.to_naked_int32) n in
                 Numeric_types.Int32.Set_.add v r) p
                   Numeric_types.Int32.Set_.empty))
      set
      using (in_unary_sites_at; do 27 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_naked_immediates.Num.Set_.t =>
            NAI.For_naked_immediates.Num.Set_.fold
              (fun n r => let! v :=
                (NAI.For_naked_immediates.Num.to_naked_int64) n in
                 Numeric_types.Int64.Set_.add v r) p
                   Numeric_types.Int64.Set_.empty))
      set
      using (in_unary_sites_at; do 28 right; left; reflexivity).
  - intros mw set.
    keeps_by
      (mk_call _ _
         (fun p : Target_system.Machine_width.t *
           NAI.For_naked_immediates.Num.Set_.t =>
            NAI.For_naked_immediates.Num.Set_.fold
              (fun n r => let! v := (fun n =>
                NAI.For_naked_immediates.Num.to_naked_nativeint n (F p)) n in
                 Targetint_32_64.Set_.add v r) (S p)
                   Targetint_32_64.Set_.empty))
      (mw, set)
      using (in_unary_sites_at; do 29 right; left; reflexivity).
Qed.

(* NAI.For_int8s: cardinal by search; the folds, entries 30, 33 to 36, 37. *)
Lemma conv_keeps_int8 (starts : run_start -> Prop) :
  conv_keeps (record_states starts) (dcode_of NAI.For_int8s.Num.t)
    (dcode_of NAI.For_int8s.Num.Set_.t) NAI.For_int8s.Num.Set_.cardinal
    NAI.For_int8s.Num.Set_.fold
    NAI.For_int8s.Num.Set_.fold
    NAI.For_int8s.Num.Set_.fold
    NAI.For_int8s.Num.Set_.fold
    NAI.For_int8s.Num.Set_.fold
    NAI.For_int8s.Num.Set_.fold
    NAI.For_int8s.Num.to_immediate
    NAI.For_int8s.Num.to_naked_int8
    NAI.For_int8s.Num.to_naked_int16
    NAI.For_int8s.Num.to_naked_int32
    NAI.For_int8s.Num.to_naked_int64
    NAI.For_int8s.Num.to_naked_nativeint
    .
Proof.
  split; [ | split; [ | split; [ | split; [ | split; [ | split]]]]].
  - intros set.
    keeps_by (mk_call _ _ (fun p => NAI.For_int8s.Num.Set_.cardinal p)) set
      using (fast_list calls_Number_adjuncts NAI.For_int8s.Num.Set_.cardinal).
  - intros mw set.
    keeps_by
      (mk_call _ _
         (fun p : Target_system.Machine_width.t * NAI.For_int8s.Num.Set_.t =>
            NAI.For_int8s.Num.Set_.fold
              (fun n r => let! v := (fun t => NAI.For_int8s.Num.to_immediate t
                (F p)) n in
                 Target_ocaml_int.Set_.add v r) (S p)
                   Target_ocaml_int.Set_.empty))
      (mw, set)
      using (in_unary_sites_at; do 30 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int8s.Num.Set_.t =>
            NAI.For_int8s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int8s.Num.to_naked_int8) n in
                 Numeric_types.Int8.Set_.add v r) p
                   Numeric_types.Int8.Set_.empty))
      set
      using (in_unary_sites_at; do 33 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int8s.Num.Set_.t =>
            NAI.For_int8s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int8s.Num.to_naked_int16) n in
                 Numeric_types.Int16.Set_.add v r) p
                   Numeric_types.Int16.Set_.empty))
      set
      using (in_unary_sites_at; do 34 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int8s.Num.Set_.t =>
            NAI.For_int8s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int8s.Num.to_naked_int32) n in
                 Numeric_types.Int32.Set_.add v r) p
                   Numeric_types.Int32.Set_.empty))
      set
      using (in_unary_sites_at; do 35 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int8s.Num.Set_.t =>
            NAI.For_int8s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int8s.Num.to_naked_int64) n in
                 Numeric_types.Int64.Set_.add v r) p
                   Numeric_types.Int64.Set_.empty))
      set
      using (in_unary_sites_at; do 36 right; left; reflexivity).
  - intros mw set.
    keeps_by
      (mk_call _ _
         (fun p : Target_system.Machine_width.t * NAI.For_int8s.Num.Set_.t =>
            NAI.For_int8s.Num.Set_.fold
              (fun n r => let! v := (fun n =>
                NAI.For_int8s.Num.to_naked_nativeint n (F p)) n in
                 Targetint_32_64.Set_.add v r) (S p)
                   Targetint_32_64.Set_.empty))
      (mw, set)
      using (in_unary_sites_at; do 37 right; left; reflexivity).
Qed.

(* NAI.For_int16s: cardinal by search; the folds, entries 38, 41 to 44, 45. *)
Lemma conv_keeps_int16 (starts : run_start -> Prop) :
  conv_keeps (record_states starts) (dcode_of NAI.For_int16s.Num.t)
    (dcode_of NAI.For_int16s.Num.Set_.t) NAI.For_int16s.Num.Set_.cardinal
    NAI.For_int16s.Num.Set_.fold
    NAI.For_int16s.Num.Set_.fold
    NAI.For_int16s.Num.Set_.fold
    NAI.For_int16s.Num.Set_.fold
    NAI.For_int16s.Num.Set_.fold
    NAI.For_int16s.Num.Set_.fold
    NAI.For_int16s.Num.to_immediate
    NAI.For_int16s.Num.to_naked_int8
    NAI.For_int16s.Num.to_naked_int16
    NAI.For_int16s.Num.to_naked_int32
    NAI.For_int16s.Num.to_naked_int64
    NAI.For_int16s.Num.to_naked_nativeint
    .
Proof.
  split; [ | split; [ | split; [ | split; [ | split; [ | split]]]]].
  - intros set.
    keeps_by (mk_call _ _ (fun p => NAI.For_int16s.Num.Set_.cardinal p)) set
      using (fast_list calls_Number_adjuncts NAI.For_int16s.Num.Set_.cardinal).
  - intros mw set.
    keeps_by
      (mk_call _ _
         (fun p : Target_system.Machine_width.t * NAI.For_int16s.Num.Set_.t =>
            NAI.For_int16s.Num.Set_.fold
              (fun n r => let! v := (fun t => NAI.For_int16s.Num.to_immediate t
                (F p)) n in
                 Target_ocaml_int.Set_.add v r) (S p)
                   Target_ocaml_int.Set_.empty))
      (mw, set)
      using (in_unary_sites_at; do 38 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int16s.Num.Set_.t =>
            NAI.For_int16s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int16s.Num.to_naked_int8) n in
                 Numeric_types.Int8.Set_.add v r) p
                   Numeric_types.Int8.Set_.empty))
      set
      using (in_unary_sites_at; do 41 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int16s.Num.Set_.t =>
            NAI.For_int16s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int16s.Num.to_naked_int16) n in
                 Numeric_types.Int16.Set_.add v r) p
                   Numeric_types.Int16.Set_.empty))
      set
      using (in_unary_sites_at; do 42 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int16s.Num.Set_.t =>
            NAI.For_int16s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int16s.Num.to_naked_int32) n in
                 Numeric_types.Int32.Set_.add v r) p
                   Numeric_types.Int32.Set_.empty))
      set
      using (in_unary_sites_at; do 43 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int16s.Num.Set_.t =>
            NAI.For_int16s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int16s.Num.to_naked_int64) n in
                 Numeric_types.Int64.Set_.add v r) p
                   Numeric_types.Int64.Set_.empty))
      set
      using (in_unary_sites_at; do 44 right; left; reflexivity).
  - intros mw set.
    keeps_by
      (mk_call _ _
         (fun p : Target_system.Machine_width.t * NAI.For_int16s.Num.Set_.t =>
            NAI.For_int16s.Num.Set_.fold
              (fun n r => let! v := (fun n =>
                NAI.For_int16s.Num.to_naked_nativeint n (F p)) n in
                 Targetint_32_64.Set_.add v r) (S p)
                   Targetint_32_64.Set_.empty))
      (mw, set)
      using (in_unary_sites_at; do 45 right; left; reflexivity).
Qed.

(* NAI.For_int32s: cardinal by search; the folds, entries 46, 49 to 52, 53. *)
Lemma conv_keeps_int32 (starts : run_start -> Prop) :
  conv_keeps (record_states starts) (dcode_of NAI.For_int32s.Num.t)
    (dcode_of NAI.For_int32s.Num.Set_.t) NAI.For_int32s.Num.Set_.cardinal
    NAI.For_int32s.Num.Set_.fold
    NAI.For_int32s.Num.Set_.fold
    NAI.For_int32s.Num.Set_.fold
    NAI.For_int32s.Num.Set_.fold
    NAI.For_int32s.Num.Set_.fold
    NAI.For_int32s.Num.Set_.fold
    NAI.For_int32s.Num.to_immediate
    NAI.For_int32s.Num.to_naked_int8
    NAI.For_int32s.Num.to_naked_int16
    NAI.For_int32s.Num.to_naked_int32
    NAI.For_int32s.Num.to_naked_int64
    NAI.For_int32s.Num.to_naked_nativeint
    .
Proof.
  split; [ | split; [ | split; [ | split; [ | split; [ | split]]]]].
  - intros set.
    keeps_by (mk_call _ _ (fun p => NAI.For_int32s.Num.Set_.cardinal p)) set
      using (fast_list calls_Number_adjuncts NAI.For_int32s.Num.Set_.cardinal).
  - intros mw set.
    keeps_by
      (mk_call _ _
         (fun p : Target_system.Machine_width.t * NAI.For_int32s.Num.Set_.t =>
            NAI.For_int32s.Num.Set_.fold
              (fun n r => let! v := (fun t => NAI.For_int32s.Num.to_immediate t
                (F p)) n in
                 Target_ocaml_int.Set_.add v r) (S p)
                   Target_ocaml_int.Set_.empty))
      (mw, set)
      using (in_unary_sites_at; do 46 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int32s.Num.Set_.t =>
            NAI.For_int32s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int32s.Num.to_naked_int8) n in
                 Numeric_types.Int8.Set_.add v r) p
                   Numeric_types.Int8.Set_.empty))
      set
      using (in_unary_sites_at; do 49 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int32s.Num.Set_.t =>
            NAI.For_int32s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int32s.Num.to_naked_int16) n in
                 Numeric_types.Int16.Set_.add v r) p
                   Numeric_types.Int16.Set_.empty))
      set
      using (in_unary_sites_at; do 50 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int32s.Num.Set_.t =>
            NAI.For_int32s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int32s.Num.to_naked_int32) n in
                 Numeric_types.Int32.Set_.add v r) p
                   Numeric_types.Int32.Set_.empty))
      set
      using (in_unary_sites_at; do 51 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int32s.Num.Set_.t =>
            NAI.For_int32s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int32s.Num.to_naked_int64) n in
                 Numeric_types.Int64.Set_.add v r) p
                   Numeric_types.Int64.Set_.empty))
      set
      using (in_unary_sites_at; do 52 right; left; reflexivity).
  - intros mw set.
    keeps_by
      (mk_call _ _
         (fun p : Target_system.Machine_width.t * NAI.For_int32s.Num.Set_.t =>
            NAI.For_int32s.Num.Set_.fold
              (fun n r => let! v := (fun n =>
                NAI.For_int32s.Num.to_naked_nativeint n (F p)) n in
                 Targetint_32_64.Set_.add v r) (S p)
                   Targetint_32_64.Set_.empty))
      (mw, set)
      using (in_unary_sites_at; do 53 right; left; reflexivity).
Qed.

(* NAI.For_int64s: cardinal by search; the folds, entries 54, 57 to 60, 61. *)
Lemma conv_keeps_int64 (starts : run_start -> Prop) :
  conv_keeps (record_states starts) (dcode_of NAI.For_int64s.Num.t)
    (dcode_of NAI.For_int64s.Num.Set_.t) NAI.For_int64s.Num.Set_.cardinal
    NAI.For_int64s.Num.Set_.fold
    NAI.For_int64s.Num.Set_.fold
    NAI.For_int64s.Num.Set_.fold
    NAI.For_int64s.Num.Set_.fold
    NAI.For_int64s.Num.Set_.fold
    NAI.For_int64s.Num.Set_.fold
    NAI.For_int64s.Num.to_immediate
    NAI.For_int64s.Num.to_naked_int8
    NAI.For_int64s.Num.to_naked_int16
    NAI.For_int64s.Num.to_naked_int32
    NAI.For_int64s.Num.to_naked_int64
    NAI.For_int64s.Num.to_naked_nativeint
    .
Proof.
  split; [ | split; [ | split; [ | split; [ | split; [ | split]]]]].
  - intros set.
    keeps_by (mk_call _ _ (fun p => NAI.For_int64s.Num.Set_.cardinal p)) set
      using (fast_list calls_Number_adjuncts NAI.For_int64s.Num.Set_.cardinal).
  - intros mw set.
    keeps_by
      (mk_call _ _
         (fun p : Target_system.Machine_width.t * NAI.For_int64s.Num.Set_.t =>
            NAI.For_int64s.Num.Set_.fold
              (fun n r => let! v := (fun t => NAI.For_int64s.Num.to_immediate t
                (F p)) n in
                 Target_ocaml_int.Set_.add v r) (S p)
                   Target_ocaml_int.Set_.empty))
      (mw, set)
      using (in_unary_sites_at; do 54 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int64s.Num.Set_.t =>
            NAI.For_int64s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int64s.Num.to_naked_int8) n in
                 Numeric_types.Int8.Set_.add v r) p
                   Numeric_types.Int8.Set_.empty))
      set
      using (in_unary_sites_at; do 57 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int64s.Num.Set_.t =>
            NAI.For_int64s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int64s.Num.to_naked_int16) n in
                 Numeric_types.Int16.Set_.add v r) p
                   Numeric_types.Int16.Set_.empty))
      set
      using (in_unary_sites_at; do 58 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int64s.Num.Set_.t =>
            NAI.For_int64s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int64s.Num.to_naked_int32) n in
                 Numeric_types.Int32.Set_.add v r) p
                   Numeric_types.Int32.Set_.empty))
      set
      using (in_unary_sites_at; do 59 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_int64s.Num.Set_.t =>
            NAI.For_int64s.Num.Set_.fold
              (fun n r => let! v := (NAI.For_int64s.Num.to_naked_int64) n in
                 Numeric_types.Int64.Set_.add v r) p
                   Numeric_types.Int64.Set_.empty))
      set
      using (in_unary_sites_at; do 60 right; left; reflexivity).
  - intros mw set.
    keeps_by
      (mk_call _ _
         (fun p : Target_system.Machine_width.t * NAI.For_int64s.Num.Set_.t =>
            NAI.For_int64s.Num.Set_.fold
              (fun n r => let! v := (fun n =>
                NAI.For_int64s.Num.to_naked_nativeint n (F p)) n in
                 Targetint_32_64.Set_.add v r) (S p)
                   Targetint_32_64.Set_.empty))
      (mw, set)
      using (in_unary_sites_at; do 61 right; left; reflexivity).
Qed.

(* NAI.For_nativeints: cardinal by search; the folds, entries 62, 65 to 68, 69.
  *)
Lemma conv_keeps_nativeint (starts : run_start -> Prop) :
  conv_keeps (record_states starts) (dcode_of NAI.For_nativeints.Num.t)
    (dcode_of NAI.For_nativeints.Num.Set_.t)
      NAI.For_nativeints.Num.Set_.cardinal
    NAI.For_nativeints.Num.Set_.fold
    NAI.For_nativeints.Num.Set_.fold
    NAI.For_nativeints.Num.Set_.fold
    NAI.For_nativeints.Num.Set_.fold
    NAI.For_nativeints.Num.Set_.fold
    NAI.For_nativeints.Num.Set_.fold
    NAI.For_nativeints.Num.to_immediate
    NAI.For_nativeints.Num.to_naked_int8
    NAI.For_nativeints.Num.to_naked_int16
    NAI.For_nativeints.Num.to_naked_int32
    NAI.For_nativeints.Num.to_naked_int64
    NAI.For_nativeints.Num.to_naked_nativeint
    .
Proof.
  split; [ | split; [ | split; [ | split; [ | split; [ | split]]]]].
  - intros set.
    keeps_by (mk_call _ _ (fun p => NAI.For_nativeints.Num.Set_.cardinal p)) set
      using (fast_list calls_Number_adjuncts
        NAI.For_nativeints.Num.Set_.cardinal).
  - intros mw set.
    keeps_by
      (mk_call _ _
         (fun p : Target_system.Machine_width.t * NAI.For_nativeints.Num.Set_.t
           =>
            NAI.For_nativeints.Num.Set_.fold
              (fun n r => let! v := (fun t =>
                NAI.For_nativeints.Num.to_immediate t (F p)) n in
                 Target_ocaml_int.Set_.add v r) (S p)
                   Target_ocaml_int.Set_.empty))
      (mw, set)
      using (in_unary_sites_at; do 62 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_nativeints.Num.Set_.t =>
            NAI.For_nativeints.Num.Set_.fold
              (fun n r => let! v := (NAI.For_nativeints.Num.to_naked_int8) n in
                 Numeric_types.Int8.Set_.add v r) p
                   Numeric_types.Int8.Set_.empty))
      set
      using (in_unary_sites_at; do 65 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_nativeints.Num.Set_.t =>
            NAI.For_nativeints.Num.Set_.fold
              (fun n r => let! v := (NAI.For_nativeints.Num.to_naked_int16) n in
                 Numeric_types.Int16.Set_.add v r) p
                   Numeric_types.Int16.Set_.empty))
      set
      using (in_unary_sites_at; do 66 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_nativeints.Num.Set_.t =>
            NAI.For_nativeints.Num.Set_.fold
              (fun n r => let! v := (NAI.For_nativeints.Num.to_naked_int32) n in
                 Numeric_types.Int32.Set_.add v r) p
                   Numeric_types.Int32.Set_.empty))
      set
      using (in_unary_sites_at; do 67 right; left; reflexivity).
  - intros set.
    keeps_by
      (mk_call _ _
         (fun p : NAI.For_nativeints.Num.Set_.t =>
            NAI.For_nativeints.Num.Set_.fold
              (fun n r => let! v := (NAI.For_nativeints.Num.to_naked_int64) n in
                 Numeric_types.Int64.Set_.add v r) p
                   Numeric_types.Int64.Set_.empty))
      set
      using (in_unary_sites_at; do 68 right; left; reflexivity).
  - intros mw set.
    keeps_by
      (mk_call _ _
         (fun p : Target_system.Machine_width.t * NAI.For_nativeints.Num.Set_.t
           =>
            NAI.For_nativeints.Num.Set_.fold
              (fun n r => let! v := (fun n =>
                NAI.For_nativeints.Num.to_naked_nativeint n (F p)) n in
                 Targetint_32_64.Set_.add v r) (S p)
                   Targetint_32_64.Set_.empty))
      (mw, set)
      using (in_unary_sites_at; do 69 right; left; reflexivity).
Qed.
