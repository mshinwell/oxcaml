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

(* The proof of SimplifyUnaryDispatcherStatesSpec.v. A WALK OF THE ACTUAL
   RUN of [simplify_unary_primitive]: [Bound_var.name_mode] by its keeper;
   [Named.create_prim] by its keeper and the claim [pm_make_prim] (the
   term made is [Prim original_prim dbg]); then THE PRIMITIVE TAKEN
   APART, at the state [s2] after those two calls:
   - not covered by [unary_answer]: its conclusion is [True];
   - Int_arith, at each kind: the theorem of
     SimplifyUnaryArithSplitStatesProofs.v of that module
     ([int_arith_*_correct_fixed], rows 133 to 139), with its field of the
     module's kind from [module_kinds];
   - String_length: [string_length_correct_states] of
     SimplifyStringLengthStatesProofs.v (row 140);
   - Num_conv from an integer kind to an integer kind: the theorem of
     SimplifyNumConvStatesProofs.v of its source
     ([int_conv_*_correct_states], rows 141 to 147),
     the destination held at [s2] as a part of the held primitive
     ([held_unary_parts], [held_num_conv_parts]); a float kind at either
     end is not covered;
   - the six other callees: ONLY the hypothesis [others_answer], at
     [start_other] from the dispatcher's start at [s2].
   Each callee is asked from [s2] with [split_start] there: the reading
   of the accumulator's text from the start's later states, [tenv] not
   bottom, and the variable's freedom carried to [s2] by
   [ual_variable_follows]. No other theorem of
   SimplifyStringLengthStatesProofs.v or of
   SimplifyNumConvStatesProofs.v is applied.

   The numbers of rows are those of a list of statements about Simplify
   which this tree has not; a number with no name beside it names
   nothing in this tree. THE LANDED STATEMENTS of the numbers of this
   file that this file does not name: 140 [string_length_correct]
   (SimplifyUnaryKindsProofs.v).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStateLawsSpec
  SimplifyUnaryArithBindsStatesProofs
  SimplifyUnaryArithSplitStatesProofs SimplifyStringLengthStatesProofs
  SimplifyNumConvStatesProofs SimplifyUnaryDispatcherStatesSpec
  SimplifyUnaryDispatcherListedLemmas.
Import ListNotations.

(* A case that is not covered: nothing is said. *)
Ltac not_covered_case :=
  eapply wp_weaken; [apply wp_true | intros ? ? _; exact I | intros; exact I].

Theorem unary_primitive_correct_states : unary_primitive_correct_states_statement.
Proof.
  intros starts Rs Xs HL HC HI HR HS HP Hnk Hks start Hoth dacc
    original_prim prim arg arg_ty dbg x tenv arg_m -> n s0 Hok0
    (Hsplit & Hother) Hheld.
  destruct Hsplit as (Henv & Hbot & Hnone).
  destruct Hks as (Kt & Kn & K8 & K16 & K32 & K64 & Kni).
  destruct Hoth as (Otag & Obox & Oint & Oget & Oopq & Orei).
  pose proof (Lr starts) as L.
  held_split L.
  match goal with
  | H : held _ s0 (P.Unary prim arg) |- _ =>
      pose proof (held_unary_parts starts s0 prim arg Hok0 H) as Hparts
  end.
  held_split L.
  unfold U.simplify_unary_primitive.
  walk L (keeps_name_mode starts x) as mm s1.
  walk L (keeps_create_prim starts (P.Unary prim arg) dbg)
    with (pm_make_prim _ HP (P.Unary prim arg) dbg) as term s2 Ht.
  subst term. cbv zeta.
  assert (Hok2 : ok (record_states starts) s2) by assumption.
  assert (Hst2 : stays (record_states starts) s0 s2) by stays_chain L.
  assert (Hstart2 :
            split_start (record_states starts) Rs Xs dacc x tenv s2).
  { split; [ | split; [exact Hbot | ]].
    - intros s' Hok' Hst' Hh'.
      apply Henv; [exact Hok' | exact (stays_trans _ L s0 s2 s' Hst2 Hst')
                  | exact Hh'].
    - rewrite (ual_variable_follows _ _ HL s0 s2 dacc x Hst2
                 ltac:(held_solve L)).
      exact Hnone. }
  assert (Hprim :
            term_is_prim
              (SimplifyPort.decl.Flambda.Prim (P.Unary prim arg) dbg))
    by (eexists _, _; reflexivity).
  pose proof (Hother s2 Hok2 Hst2 ltac:(held_solve L)) as Ho2.
  destruct prim; cbv iota.
  (* Block_load: by its mutability. *)
  all: try (lazymatch goal with
            | |- context [P.Block_load _ ?m _] =>
                destruct m; not_covered_case
            end).
  (* The six other callees. *)
  all: try (exact (Otag dacc _ arg arg_ty x arg_m tenv n s2 Hok2 Ho2
                     ltac:(held_solve L))).
  all: try (exact (Obox _ _ dacc _ arg arg_ty x arg_m tenv n s2 Hok2 Ho2
                     ltac:(held_solve L))).
  all: try (exact (Oint _ dacc _ arg arg_ty x arg_m tenv n s2 Hok2 Ho2
                     ltac:(held_solve L))).
  all: try (exact (Oget dacc _ arg arg_ty x arg_m tenv n s2 Hok2 Ho2
                     ltac:(held_solve L))).
  all: try (exact (Oopq _ _ dacc _ arg arg_ty x arg_m tenv n s2 Hok2 Ho2
                     ltac:(held_solve L))).
  all: try (lazymatch goal with
            | |- context [P.Reinterpret_64_bit_word ?w] =>
                destruct w; cbv iota;
                first
                  [ exact (Orei dacc _ arg arg_ty x arg_m tenv n s2 Hok2 Ho2
                             ltac:(held_solve L))
                  | not_covered_case ]
            end).
  (* String_length. *)
  all: try (lazymatch goal with
            | |- context [P.String_length _] =>
                eapply wp_weaken;
                [ exact (string_length_correct_states starts Rs Xs HL HC HI HR
                           Hnk dacc _ arg arg_ty x tenv arg_m Hprim n s2 Hok2
                           Hstart2 ltac:(held_solve L))
                | intros ? ? Ha; exact Ha | intros; exact I ]
            end).
  (* Int_arith, at each kind. *)
  all: try (lazymatch goal with
            | |- context [P.Int_arith ?k ?op] =>
                destruct k; cbv iota;
                (eapply wp_weaken;
                [ first
                    [ exact (int_arith_tagged_correct_fixed Kt starts Rs Xs HL
                               HC HI HR op dacc _ arg arg_ty x tenv arg_m
                               Hprim n s2 Hok2 Hstart2 ltac:(held_solve L))
                    | exact (int_arith_naked_imm_correct_fixed Kn starts Rs Xs
                               HL HC HI HR op dacc _ arg arg_ty x tenv arg_m
                               Hprim n s2 Hok2 Hstart2 ltac:(held_solve L))
                    | exact (int_arith_int8_correct_fixed K8 starts Rs Xs HL
                               HC HI HR op dacc _ arg arg_ty x tenv arg_m
                               Hprim n s2 Hok2 Hstart2 ltac:(held_solve L))
                    | exact (int_arith_int16_correct_fixed K16 starts Rs Xs HL
                               HC HI HR op dacc _ arg arg_ty x tenv arg_m
                               Hprim n s2 Hok2 Hstart2 ltac:(held_solve L))
                    | exact (int_arith_int32_correct_fixed K32 starts Rs Xs HL
                               HC HI HR op dacc _ arg arg_ty x tenv arg_m
                               Hprim n s2 Hok2 Hstart2 ltac:(held_solve L))
                    | exact (int_arith_int64_correct_fixed K64 starts Rs Xs HL
                               HC HI HR op dacc _ arg arg_ty x tenv arg_m
                               Hprim n s2 Hok2 Hstart2 ltac:(held_solve L))
                    | exact (int_arith_nativeint_correct_fixed Kni starts Rs Xs
                               HL HC HI HR op dacc _ arg arg_ty x tenv arg_m
                               Hprim n s2 Hok2 Hstart2 ltac:(held_solve L)) ]
                | intros ? ? Ha; exact Ha | intros; exact I ])
            end).
  (* Num_conv. *)
  all: try (lazymatch goal with
            | |- context [P.Num_conv ?src ?dst] =>
                match goal with
                | H : held _ ?s (P.Num_conv src dst) |- _ =>
                    pose proof (held_num_conv_parts starts s src dst
                                  ltac:(assumption) H) as Hsd
                end;
                held_split L;
                destruct src; cbv iota;
                unfold SimplifyUnaryKindsSpec.unary_answer;
                cbn [standard_int_of_int_or_float];
                try not_covered_case;
                destruct (standard_int_of_int_or_float dst) as [dst_m | ]
                  eqn:Hdst;
                try not_covered_case;
                (eapply wp_weaken;
                [ first
                    [ exact (int_conv_tagged_correct_states starts Rs Xs HL HC
                               HI HR HS dst dst_m dacc _ arg arg_ty x tenv
                               arg_m Hdst Hprim n s2 Hok2 Hstart2
                               ltac:(held_solve L))
                    | exact (int_conv_naked_imm_correct_states starts Rs Xs HL
                               HC HI HR HS dst dst_m dacc _ arg arg_ty x tenv
                               arg_m Hdst Hprim n s2 Hok2 Hstart2
                               ltac:(held_solve L))
                    | exact (int_conv_int8_correct_states starts Rs Xs HL HC HI
                               HR HS dst dst_m dacc _ arg arg_ty x tenv arg_m
                               Hdst Hprim n s2 Hok2 Hstart2
                               ltac:(held_solve L))
                    | exact (int_conv_int16_correct_states starts Rs Xs HL HC
                               HI HR HS dst dst_m dacc _ arg arg_ty x tenv
                               arg_m Hdst Hprim n s2 Hok2 Hstart2
                               ltac:(held_solve L))
                    | exact (int_conv_int32_correct_states starts Rs Xs HL HC
                               HI HR HS dst dst_m dacc _ arg arg_ty x tenv
                               arg_m Hdst Hprim n s2 Hok2 Hstart2
                               ltac:(held_solve L))
                    | exact (int_conv_int64_correct_states starts Rs Xs HL HC
                               HI HR HS dst dst_m dacc _ arg arg_ty x tenv
                               arg_m Hdst Hprim n s2 Hok2 Hstart2
                               ltac:(held_solve L))
                    | exact (int_conv_nativeint_correct_states starts Rs Xs HL
                               HC HI HR HS dst dst_m dacc _ arg arg_ty x tenv
                               arg_m Hdst Hprim n s2 Hok2 Hstart2
                               ltac:(held_solve L)) ]
                | intros ? ? Ha; exact Ha | intros; exact I ])
            end).
  (* What is left is not covered. *)
  all: not_covered_case.
Qed.
