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

(* The theorems here, proved in SimplifyNamedReachProofs.v, are about the
   arm of [simplify_named0] and [simplify_named] (Simplify_named.v) at a
   primitive. They say at which states the arm calls the declared
   [simplify_primitive] and [try_to_reify], which the text calls only here
   (Simplify_named.v 232), and nothing of what the calls return. README.md
   explains the terms declared function, states of record, held and stays.

   - [primitive_arm_reaches_reify]: from a state of record that holds the
     accumulator, the pattern, the primitive and the debugging information,
     a run of [simplify_named0] that returns satisfies [reaches_reify].
   - [named_primitive_reaches_reify]: if [simplify_named] returns from such
     a start, it catches a fatal error from [simplify_named0] or
     [reaches_reify] holds.
   - [reify_called_holds_three]: the state of the call of [try_to_reify]
     holds the accumulator, the bound variable and the kind.

   The theorems assume no contract, no law of the states and no reading.
   At the call of the arm, they give the premises of
   [try_to_reify_binds_states] (SimplifyReifyBindsStatesSpec.v) that its
   start is a state of record that holds those three values. That theorem is
   about the Rocq text of [try_to_reify]; SimplifyNamedReifyBindsSpec.v
   applies it to the declared call under the claim that the declared
   function runs as its text. Before it calls [simplify_primitive], the arm
   records the cost of specialization (Simplify_named.v 176 to 180;
   simplify/simplify_named.ml 126 to 131). *)

From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_named.
From Simplify.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda_kind Flambda_primitive
  Name_mode Or_invalid Reification Removed_operations Simplified_named
  Simplify_common Simplify_named_result Simplify_primitive
  Simplify_primitive_result Specialization_cost.
From SimplifyAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec
  SimplifyDeclCallsSpec SimplifyTextValuesSpec SimplifyTextCallsSpec.

Module DA := Simplify.decl.Downwards_acc.
Module DE := Simplify.decl.Downwards_env.
Module K := Simplify.decl.Flambda_kind.
Module P := Simplify.decl.Flambda_primitive.
Module BPt := Simplify.decl.Bound_pattern.
Module BV := Simplify.decl.Bound_var.
Module NM := Simplify.decl.Name_mode.
Module SdN := Simplify.decl.Simplified_named.
Module SPR := Simplify.decl.Simplify_primitive_result.
Module SN := Simplify.Simplify_named.

(* ======================================================================== *)
(* 1. What is concluded                                                     *)
(* ======================================================================== *)

(* The result [r] of [simplify_primitive] asks for reification of [term]
   with the accumulator [dacc1]: the case at which the arm calls
   [try_to_reify] (Simplify_named.v 188 to 195 and 211). *)
Definition asks_reify (r : SPR.t) (term : SdN.t) (dacc1 : DA.t) : Prop :=
  r = SdN.Simplified
        {| SPR.simplified_named := Simplify.decl.Or_invalid.Ok term;
           SPR.try_reify := true;
           SPR.dacc := dacc1 |}.

(* [Bound_pattern.name_mode] answers a mode of the pattern after [s], and
   [Name_mode.is_normal] answers false of it (Simplify_named.v 144 and 145):
   a fact of the declared calls, not a statement about the mode. *)
Definition mode_not_normal (St : states) (s : ocaml_state) (n : nat)
    (pattern : BPt.t) : Prop :=
  exists (nm : NM.t) (s1 s2 s3 : ocaml_state),
    stays St s s1
    /\ run (BPt.name_mode pattern) n s1 = Returned nm s2
    /\ run (NM.is_normal nm) n s2 = Returned false s3.

(* [Bound_pattern.must_be_singleton] answers [x] of the pattern
   (Simplify_named.v 174). *)
Definition pattern_variable (n : nat) (pattern : BPt.t) (x : BV.t)
    : Prop :=
  exists s1 s2 : ocaml_state,
    run (BPt.must_be_singleton pattern) n s1 = Returned x s2.

(* The declared [simplify_primitive] returns [r] at [s'], from a state with
   [ok] after [s] that holds its four arguments: an accumulator, the
   primitive, [dbg1] and [x] (Simplify_named.v 185). *)
Definition primitive_called (St : states) (s : ocaml_state) (n : nat)
    (prim : P.t) (x : BV.t) (dbg1 : Simplify.decl.Debuginfo.t)
    (r : SPR.t) (s' : ocaml_state) : Prop :=
  exists (s0 : ocaml_state) (dacc0 : DA.t),
    ok St s0
    /\ held St s0 (dacc0, prim, dbg1, x)
    /\ stays St s s0
    /\ run
         (Simplify.decl.Simplify_primitive.simplify_primitive dacc0 prim
            dbg1 x) n s0
       = Returned r s'.

(* The declared [try_to_reify] returns from a state [s1] with [ok] after [s]
   that holds its six arguments and at which [P.result_kind'] returns the
   kind [kind_c] of the primitive (Simplify_named.v 231 and 232). *)
Definition reify_called (St : states) (s : ocaml_state) (n : nat)
    (prim : P.t) (x : BV.t) (dbg1 : Simplify.decl.Debuginfo.t)
    (term : SdN.t) (dacc1 : DA.t) : Prop :=
  exists (s0 s1 s2 : ocaml_state) (kind_c : K.t) (allow : bool)
    (out : Simplify.decl.Or_invalid.t SdN.t * DA.t),
    ok St s1
    /\ held St s1 (dacc1, dbg1, term, x, kind_c, allow)
    /\ stays St s s1
    /\ run (P.result_kind' prim) n s0 = Returned kind_c s1
    /\ run
         (Simplify.decl.Reification.try_to_reify dacc1 dbg1 term x
            kind_c allow) n s1
       = Returned out s2.

(* A run of the arm that returns from [s] at the fuel [n] either satisfies
   [mode_not_normal], or calls [simplify_primitive] and, where the result
   asks for reification, calls [try_to_reify] after it. *)
Definition reaches_reify (St : states) (s : ocaml_state) (n : nat)
    (pattern : BPt.t) (prim : P.t) : Prop :=
  mode_not_normal St s n pattern
  \/ exists (x : BV.t) (dbg1 : Simplify.decl.Debuginfo.t) (r : SPR.t)
       (s' : ocaml_state),
       pattern_variable n pattern x
       /\ primitive_called St s n prim x dbg1 r s'
       /\ forall (term : SdN.t) (dacc1 : DA.t),
            asks_reify r term dacc1 ->
            reify_called St s' n prim x dbg1 term dacc1.

(* The run of [simplify_named0] from [s] at the fuel [n] raises a fatal
   error, which the handler of [simplify_named] takes (Simplify_named.v 406
   to 408). *)
Definition fatal_caught (dacc : DA.t) (pattern : BPt.t) (prim : P.t)
    (dbg : Simplify.decl.Debuginfo.t)
    (sfb : Simplify.decl.Simplify_common.simplify_function_body)
    (n : nat) (s : ocaml_state) : Prop :=
  exists (e : exn) (s1 : ocaml_state),
    run
      (SN.simplify_named0 dacc pattern
         (Simplify.decl.Flambda.Prim prim dbg) sfb) n s
    = Raised e s1
    /\ exn_match Fatal_error e <> None.

(* ======================================================================== *)
(* 2. The statements                                                        *)
(* ======================================================================== *)

(* [simplify_named0] at a primitive: from a state of record that holds the
   accumulator, the pattern, the primitive and the debugging information, a
   run that returns satisfies [reaches_reify]. *)
Definition primitive_arm_reaches_reify_statement : Prop :=
  forall (starts : run_start -> Prop) (dacc : DA.t) (pattern : BPt.t)
    (prim : P.t) (dbg : Simplify.decl.Debuginfo.t)
    (sfb : Simplify.decl.Simplify_common.simplify_function_body)
    (n : nat) (s s' : ocaml_state)
    (answer :
       SdN.or_rewritten
         (Simplify.decl.Or_invalid.t
            Simplify.decl.Simplify_named_result.t)),
    (* CR-someday mshinwell: That the start of the arm is a state of record
       that holds these four values is not proved of any caller: the text
       calls [simplify_named] at one place, Simplify_let_expr.v 508, and that
       caller is not walked. The next statement has the same premises. *)
    ok (record_states starts) s ->
    held (record_states starts) s (dacc, pattern, prim, dbg) ->
    run
      (SN.simplify_named0 dacc pattern
         (Simplify.decl.Flambda.Prim prim dbg) sfb) n s
    = Returned answer s' ->
    reaches_reify (record_states starts) s n pattern prim.

(* [simplify_named] at a primitive, from the same start: a run that returns
   satisfies [fatal_caught] or [reaches_reify]. *)
Definition named_primitive_reaches_reify_statement : Prop :=
  forall (starts : run_start -> Prop) (dacc : DA.t) (pattern : BPt.t)
    (prim : P.t) (dbg : Simplify.decl.Debuginfo.t)
    (sfb : Simplify.decl.Simplify_common.simplify_function_body)
    (n : nat) (s s' : ocaml_state)
    (answer :
       SdN.or_rewritten
         (Simplify.decl.Or_invalid.t
            Simplify.decl.Simplify_named_result.t
          * Simplify.decl.Removed_operations.t)),
    ok (record_states starts) s ->
    held (record_states starts) s (dacc, pattern, prim, dbg) ->
    run
      (SN.simplify_named dacc pattern
         (Simplify.decl.Flambda.Prim prim dbg) sfb) n s
    = Returned answer s' ->
    fatal_caught dacc pattern prim dbg sfb n s
    \/ reaches_reify (record_states starts) s n pattern prim.

(* At the states of record, where [reify_called] holds, the state of the
   call holds the accumulator, the bound variable and the kind, and the
   declared [try_to_reify] returns from it. *)
Definition reify_called_holds_three_statement : Prop :=
  forall (starts : run_start -> Prop) (s : ocaml_state) (n : nat)
    (prim : P.t) (x : BV.t) (dbg1 : Simplify.decl.Debuginfo.t)
    (term : SdN.t) (dacc1 : DA.t),
    reify_called (record_states starts) s n prim x dbg1 term dacc1 ->
    exists (s1 : ocaml_state) (kind_c : K.t) (allow : bool)
      (out : Simplify.decl.Or_invalid.t SdN.t * DA.t)
      (s2 : ocaml_state),
      ok (record_states starts) s1
      /\ held (record_states starts) s1 (dacc1, x, kind_c)
      /\ stays (record_states starts) s s1
      /\ run
           (Simplify.decl.Reification.try_to_reify dacc1 dbg1 term x
              kind_c allow) n s1
         = Returned out s2.
