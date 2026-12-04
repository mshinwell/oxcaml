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


(* THE TACTICS OF THE LIST: that a call is in the list of
   record ([in_list] of a declared call, in the calls of its module
   [P]; [in_values] of a declared value, in the values of its module;
   [in_tvalues] of a value of a type of the text, in the values of its
   file; [in_text] of a call site of the text, in its group), and
   that a call of the list keeps the reached states ([keeps_by]). An
   entry of a call of a polymorphic function is an [exists] over codes:
   [eexists] gives its code, found by unification with the codes of the
   call.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyReachedProofs
  SimplifyDeclCallsSpec SimplifyTextValuesSpec SimplifyTextCallsSpec.

(* Of two calls: their codes first (so that the codes of an entry bound
   over codes are found), then the whole. *)
Ltac codes_then_refl :=
  try match goal with
      | |- @mk_ccall _ _ _ _ _ ?a ?b _ = @mk_ccall _ _ _ _ _ ?a' ?b' _ =>
          unify a a'; unify b b'
      end;
  reflexivity.

(* One entry: bound over up to six codes. *)
Ltac is_entry :=
  solve [ reflexivity
        | eexists; codes_then_refl
        | do 2 eexists; codes_then_refl
        | do 3 eexists; codes_then_refl
        | do 4 eexists; codes_then_refl
        | do 5 eexists; codes_then_refl
        | do 6 eexists; codes_then_refl ].

(* In a disjunction of entries: the first one that is the call. *)
Ltac in_entries :=
  repeat match goal with
         | |- _ \/ _ => first [ left; is_entry | right ]
         end;
  try is_entry.

(* In the union of the predicates of the modules: the one [P]. *)
Ltac in_module P :=
  repeat match goal with
         | |- P _ \/ _ => left
         | |- _ \/ _ => right
         end;
  unfold P; in_entries.

Ltac in_list P :=
  unfold list_of_record; left; unfold decl_calls; in_module P.

Ltac in_values P :=
  unfold list_of_record; right; left; unfold decl_values; in_module P.

Ltac in_tvalues P :=
  unfold list_of_record; right; right; left; unfold text_values;
  in_module P.

(* A call site of the text: in its group [P]. *)
Ltac in_text P :=
  unfold list_of_record; right; right; right; unfold text_calls;
  in_module P.

(* A call of the list keeps the reached states: [c] its entry, [x] its
   input, [by_] the tactic that shows it in the list. *)
Tactic Notation "keeps_by" constr(c) constr(x) "using" tactic(by_) :=
  exact (reached_call_keeps list_of_record _ _ c x ltac:(by_)).
