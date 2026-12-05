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

(* THE FACTS OF THE LIST OF RECORD THAT THE DISPATCHER'S PROOF USES:
   the keepers of its two first calls ([Bound_var.name_mode],
   [Named.create_prim]); and that THE PARTS OF A HELD PRIMITIVE ARE HELD,
   by the kit's law [held_of_inverse] ([held_of_inverse_statement],
   SimplifyHeldLawsSpec.v: where
   the list has the call that answers [Some] of the arguments of a
   constructor, the arguments of a value held at a state with [ok] that
   the constructor made are held there), at the registered inverses of
   [P.Unary] and [P.Num_conv] (declared values of [Flambda_primitive],
   entries of [values_Flambda_primitive] in SimplifyDeclCallsSpec.v). No law is
   added. The two keepers found by a search of their modules for the
   name ([fast_list] of SimplifyStringLengthListedLemmas.v); the two
   inverses by the kit's [in_values] (the name search does not serve
   there: an entry of the module bound over a code is tried first).

   This file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyTextCallsSpec SimplifyListTactics
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyStringLengthListedLemmas SimplifyUnaryDispatcherStatesSpec.

Section The_calls.

  Context (starts : run_start -> Prop).

  #[local] Abbreviation St := (record_states starts).

  (* By search: [Bound_var]. *)
  Lemma keeps_name_mode (x : Bound_var.t) :
    call_keeps St x (Bound_var.name_mode x).
  Proof.
    keeps_by (mk_call _ _ (fun p => Bound_var.name_mode p)) x
      using (fast_list calls_Bound_var Bound_var.name_mode).
  Qed.

  (* By search: [Flambda]. *)
  Lemma keeps_create_prim (prim : P.t)
      (dbg : Simplify.decl.Debuginfo.t) :
    call_keeps St (prim, dbg) (Named.create_prim prim dbg).
  Proof.
    keeps_by (mk_call _ _ (fun p => Named.create_prim (F p) (S p)))
      (prim, dbg) using (fast_list calls_Flambda Named.create_prim).
  Qed.

  (* The parts of a held [P.Unary] are held. *)
  Lemma held_unary_parts (s : ocaml_state) (u : P.unary_primitive)
      (arg : Simple.t) :
    ok St s -> held St s (P.Unary u arg) -> held St s (u, arg).
  Proof.
    intros Hok H.
    exact
      (held_of_inverse list_of_record (simplify_start starts)
         (simplify_seed starts) (dcode_of P.t)
         (dcode_of (P.unary_primitive * Simple.t))
         (fun r => match r with P.Unary x1 x2 => Some (x1, x2) | _ => None end)
         (P.Unary u arg) (u, arg) s
         ltac:(in_values values_Flambda_primitive) Hok H eq_refl).
  Qed.

  (* The parts of a held [P.Num_conv] are held. *)
  Lemma held_num_conv_parts (s : ocaml_state)
      (src dst : K.Standard_int_or_float.t) :
    ok St s -> held St s (P.Num_conv src dst) -> held St s (src, dst).
  Proof.
    intros Hok H.
    exact
      (held_of_inverse list_of_record (simplify_start starts)
         (simplify_seed starts) (dcode_of P.unary_primitive)
         (dcode_of (K.Standard_int_or_float.t * K.Standard_int_or_float.t))
         (fun r => match r with
                   | P.Num_conv x1 x2 => Some (x1, x2)
                   | _ => None
                   end)
         (P.Num_conv src dst) (src, dst) s
         ltac:(in_values values_Flambda_primitive) Hok H
         eq_refl).
  Qed.

End The_calls.
