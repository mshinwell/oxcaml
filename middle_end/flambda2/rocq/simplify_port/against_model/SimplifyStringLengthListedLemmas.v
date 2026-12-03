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

(* CR mshinwell: the lemma [keeps_string_fold] (lines 124 to 147 at
   9e0849ea41) writes out, in its statement and its proof, the callback of
   the fold of [simplify_string_length] of Simplify_unary_primitive.v,
   lines 444 to 450 (simplify_unary_primitive.ml, lines 309 to 314). That
   text is Simplify_unary_primitive.v of the Rocq text, which follows
   middle_end/flambda2/simplify/simplify_unary_primitive.ml (Git blob
   10de6d9b44969d0e3948ac61e2cbf5fb2ea666fd), a file under the compiler's
   licence. The words of its head that this file follows no file of the
   compiler, or writes out no function of it, are of the file as a whole,
   and not of these parts. It is written for these proofs, and is not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits owed? *)

(* THE CALLS OF [simplify_string_length] ARE CALLS OF THE LIST OF RECORD,
   and so keep its states ([reached_call_keeps]): those that are not
   already in the proofs of the files beside
   (SimplifyUnaryArithBindsStatesProofs.v,
   SimplifyUnaryArithKnownStatesProofs.v,
   SimplifyUnaryArithInvalidStatesProofs.v). Each found in the list in
   one of two ways, said at each:
   - BY THE PATH TO ITS ENTRY GIVEN EXPLICITLY: the string fold, the
     entry 70 (from 0) of [Unary_sites.text_calls_unary]
     (SimplifyCallSites.v 411 to 416, the 71st entry of the group; the
     group taken by [text_calls], SimplifyTextCallsSpec.v 164);
   - BY A SEARCH OF ITS MODULE FOR THE NAME ([fast_list], [fast_values]
     below): the module's predicate walked as [in_list] walks it, but
     an entry is tried ([is_entry], the kit's) only where the called
     constant occurs in it; the entry found is still checked by
     [is_entry]. It proves the same membership as [in_list].
   Also: the declared kind [K.naked_immediate] is held at every state
   with [ok] (a declared value of [Flambda_kind]).

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyTextCallsSpec SimplifyListTactics
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyStringLengthStatesSpec.

(* The search of a module [P] of the list for the constant [name]. *)
Ltac fast_entries name :=
  repeat match goal with
         | |- ?P \/ _ =>
             lazymatch P with
             | context [name] => first [ left; is_entry | right ]
             | _ => right
             end
         end;
  try is_entry.

Ltac fast_module P name :=
  repeat match goal with
         | |- P _ \/ _ => left
         | |- _ \/ _ => right
         end;
  unfold P; fast_entries name.

Ltac fast_list P name :=
  unfold list_of_record; left; unfold decl_calls; fast_module P name.

Ltac fast_values P name :=
  unfold list_of_record; right; left; unfold decl_values; fast_module P name.

Section The_calls.

  Context (starts : run_start -> Prop).

  #[local] Abbreviation St := (record_states starts).

  (* By search: [Flambda2_types]. *)
  Lemma keeps_meet_strings (te : T.Typing_env.t) (ty : T.t) :
    call_keeps St (te, ty) (T.meet_strings te ty).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.meet_strings (F p) (S p))) (te, ty)
      using (fast_list calls_Flambda2_types T.meet_strings).
  Qed.

  (* By search: [String_info]. *)
  Lemma keeps_strings_is_empty (set : String_info.Set_.t) :
    call_keeps St set (String_info.Set_.is_empty set).
  Proof.
    keeps_by (mk_call _ _ (fun p => String_info.Set_.is_empty p)) set
      using (fast_list calls_String_info String_info.Set_.is_empty).
  Qed.

  (* By search: [Downwards_acc]. *)
  Lemma keeps_da_denv (dacc : DA.t) : call_keeps St dacc (DA.denv dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => DA.denv p)) dacc
      using (fast_list calls_Downwards_acc DA.denv).
  Qed.

  (* By search: [Downwards_env]. *)
  Lemma keeps_machine_width (denv : DE.t) :
    call_keeps St denv (DE.machine_width denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DE.machine_width p)) denv
      using (fast_list calls_Downwards_env DE.machine_width).
  Qed.

  (* By search: [Flambda2_types]. *)
  Lemma keeps_these_naked_immediates (set : Target_ocaml_int.Set_.t) :
    call_keeps St set (T.these_naked_immediates set).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.these_naked_immediates p)) set
      using (fast_list calls_Flambda2_types T.these_naked_immediates).
  Qed.

  (* BY THE PATH: the string fold, entry 70 of the group. *)
  Lemma keeps_string_fold (mw : Target_system.Machine_width.t)
      (set : String_info.Set_.t) :
    call_keeps St (mw, set)
      (String_info.Set_.fold
         (fun str lengths =>
            let! l := String.length str in
            let! i := Target_ocaml_int.of_int mw l in
            Target_ocaml_int.Set_.add i lengths)
         set Target_ocaml_int.Set_.empty).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p : Target_system.Machine_width.t * String_info.Set_.t =>
            String_info.Set_.fold
              (fun str lengths =>
                 let! l := String.length str in
                 let! i := Target_ocaml_int.of_int (F p) l in
                 Target_ocaml_int.Set_.add i lengths)
              (S p) Target_ocaml_int.Set_.empty))
      (mw, set)
      using (unfold list_of_record; right; right; right; unfold text_calls;
             right; right; left; unfold Unary_sites.text_calls_unary;
             do 70 right; left; reflexivity).
  Qed.

  (* By search: a declared value of [Flambda_kind]. *)
  Lemma held_naked_immediate (s : ocaml_state) :
    ok St s -> held St s K.naked_immediate.
  Proof.
    intros Hok.
    exact
      (held_of_constant list_of_record (simplify_start starts)
         (simplify_seed starts) (dcode_of K.t) K.naked_immediate s
         ltac:(fast_values values_Flambda_kind K.naked_immediate) Hok).
  Qed.

End The_calls.
