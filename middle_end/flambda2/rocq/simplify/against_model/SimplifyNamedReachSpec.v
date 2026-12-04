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

(* ON THE STATES OVER CODES. THE ARM OF A PRIMITIVE OF
   [simplify_named] CALLS [try_to_reify] AT A STATE OF RECORD THAT
   HOLDS WHAT THE CALL TAKES: two statements, of [simplify_named0] and
   of [simplify_named] of Simplify (Simplify_named.v), where the
   defining expression is a primitive, and a third of what they
   conclude. They are proved (SimplifyNamedReachProofs.v).
   THEY SAY WHERE TWO CALLS ARE MADE, AND NOTHING OF WHAT IS RETURNED.
   In the text of Simplify, the declared [try_to_reify] is called at
   one place, in this arm (Simplify_named.v 232).

   THE STATES ARE THE STATES OF RECORD ([record_states starts],
   SimplifyTextCallsSpec.v): those reached from the starts of
   Simplify by the calls of the list of record. ONE CALL OF THE WALK
   TAKES A FUNCTION: the call of [DA.map_denv] by which the arm notes
   the cost of specialization, at the function that the text gives
   it ([DE.map_specialization_cost] at [Specialization_cost.add_prim]
   of the bound variable and the primitive). The list of record has
   it as one call on the accumulator, the bound variable and the
   primitive, among its calls of this arm
   ([Named_sites.text_calls_named]). Text: Simplify_named.v 176 to
   180; the original: simplify/simplify_named.ml 126 to 131. The
   accumulator that this call answers is the one that the arm gives
   to [simplify_primitive].

   NO CLAIM AND NO LAW IS A PREMISE OF THE THREE: no claim of a
   declared call, no law of the states, no reading. The premises of
   the first two: that the start is a state of record that holds the
   accumulator, the pattern, the primitive and the debugging
   information (what a call of the walk takes and no call of the
   walk answers); and that the run returns. That a call of the list
   keeps the states reached, on a return and on a raise, is proved of
   every list (SimplifyReachedProofs.v). The third is of the states
   of record too: what is held of a tuple is what is held of its
   parts, by computation on its code.

   WHAT IS CONCLUDED ([reaches_reify]), of a run that returns, with
   the fuel of that run:
   - a run of the DECLARED [Name_mode.is_normal] RETURNED FALSE of
     what [Bound_pattern.name_mode] answered of the pattern, at
     states after the start ([mode_not_normal]). No reading is
     assumed, so this is not a statement that the mode is not the
     normal one. On that branch the text of the arm has no direct
     call of either function; nothing is said of calls inside the
     functions that it does call; or
   - [Bound_pattern.must_be_singleton] answered a bound variable [x]
     of the pattern ([pattern_variable]), and THE DECLARED
     [simplify_primitive] RETURNED A RESULT [r] FROM A STATE OF
     RECORD, after the start, THAT HOLDS ITS FOUR ARGUMENTS
     ([primitive_called]); and IF [r] ASKS FOR REIFICATION
     ([asks_reify]: it is [Simplified] of a term [Ok], the flag
     [try_reify] true and an accumulator [dacc1]), THE DECLARED
     [try_to_reify] RETURNED FROM A STATE OF RECORD, after the one at
     which [simplify_primitive] returned, THAT HOLDS ITS SIX
     ARGUMENTS ([reify_called]): [dacc1], the debugging information
     that [simplify_primitive] was given, the term, [x], the kind
     that [P.result_kind'] answered of the primitive at the state
     before, and the flag that allows lifting. So that state holds
     the accumulator, the bound variable and the kind (the third
     statement, [reify_called_holds_three]).
   Where [r] does not ask for reification (it is [Rewritten], or its
   term is Invalid, or the flag is false) nothing more is said: the
   arm does not call [try_to_reify] there.

   WHAT THIS IS FOR. The statement about [try_to_reify] over the
   states of record ([try_to_reify_binds_states],
   SimplifyReifyBindsStatesSpec.v) takes as premises that its start
   is a state of record and that it holds the accumulator, the bound
   variable and the kind. These statements give those two premises
   at the call that this arm makes, from the same two premises of
   the start of the arm. THE CALL IS OF THE DECLARED FUNCTION: a
   statement about the text of [try_to_reify]
   (lifting/Reification.v) says something of it under the claim that
   the declared function runs as that text ([text_try_to_reify],
   SimplifyNamedPrimitiveBindsFullySpec.v). THEY DO NOT GIVE THE REST
   OF WHAT THAT STATEMENT ASKS OF ITS START: the reading of the
   typing environment of the text of the accumulator, that the
   environment read fits and has the variable in scope, the reading
   of the bound variable after the start, and the nest of premises
   on the calls (with the reading of the type found and "the
   equation keeps"). The accumulator of the call is the one that the
   DECLARED [simplify_primitive] answered: these statements know of
   it only that it is held. SimplifyNamedReifyBindsSpec.v says what
   follows at this call where a caller gives the rest.

   REACH: NOT CLASSIFIED in the count of the section "Claims that do
   not hold of the compiler" of README.md. That section says: "A
   statement of these files that was added after that reading is not
   classified here."

   REACH IS NOT SHOWN: that the start of the arm is a state of record
   that holds its four values is not proved. The callers above it
   are not walked: in the text the declared [simplify_named] is
   called at one place, Simplify_let_expr.v 508.

   NOT SAID: that the arm returns; what it returns; of which
   primitive the result asks for reification; anything of the states
   after the call of [try_to_reify]; anything where the run raises
   or is out of fuel. NOT WALKED: the arm where the test of the mode
   returns false, and what the arm does after the call of
   [try_to_reify].
   EXCEPTIONS: [simplify_named0] catches none; [simplify_named]
   catches a fatal error of [simplify_named0], and of that run the
   statement of [simplify_named] says only that it is one
   ([fatal_caught]).

   This file follows no file of the compiler: it names the functions
   of the Rocq text of Simplify and of its declarations, and writes
   out the body of none of them. ITS DEFINITIONS OF WHAT IS
   CONCLUDED SAY SIX CALLS OF THE ARM IN THE ORDER OF THAT TEXT
   (Simplify_named.v: [Bound_pattern.name_mode], 144;
   [Name_mode.is_normal], 145; [Bound_pattern.must_be_singleton],
   174; [simplify_primitive], 185; [P.result_kind'], 231;
   [try_to_reify], 232), each applied to variables of the
   definition; the case of the result at which the arm calls
   [try_to_reify] (188 to 195 and 211), which [asks_reify] says as
   an equation with the constructor and the record of that case;
   and the handler of [simplify_named] (406 to 408). *)

From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_named.
From SimplifyPort.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda_kind Flambda_primitive
  Name_mode Or_invalid Reification Removed_operations Simplified_named
  Simplify_common Simplify_named_result Simplify_primitive
  Simplify_primitive_result Specialization_cost.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec
  SimplifyDeclCallsSpec SimplifyTextValuesSpec SimplifyTextCallsSpec.

Module DA := SimplifyPort.decl.Downwards_acc.
Module DE := SimplifyPort.decl.Downwards_env.
Module K := SimplifyPort.decl.Flambda_kind.
Module P := SimplifyPort.decl.Flambda_primitive.
Module BPt := SimplifyPort.decl.Bound_pattern.
Module BV := SimplifyPort.decl.Bound_var.
Module NM := SimplifyPort.decl.Name_mode.
Module SdN := SimplifyPort.decl.Simplified_named.
Module SPR := SimplifyPort.decl.Simplify_primitive_result.
Module SN := SimplifyPort.Simplify_named.

(* ======================================================================== *)
(* 1. What is concluded                                                     *)
(* ======================================================================== *)

(* The result [r] of [simplify_primitive] asks for reification of the
   term [term], with the accumulator [dacc1]. *)
Definition asks_reify (r : SPR.t) (term : SdN.t) (dacc1 : DA.t) : Prop :=
  r = SdN.Simplified
        {| SPR.simplified_named := SimplifyPort.decl.Or_invalid.Ok term;
           SPR.try_reify := true;
           SPR.dacc := dacc1 |}.

(* At states after [s], with the fuel [n]: [Bound_pattern.name_mode]
   answered a mode of the pattern, and [Name_mode.is_normal] answered
   false of it at the state after. *)
Definition mode_not_normal (St : states) (s : ocaml_state) (n : nat)
    (pattern : BPt.t) : Prop :=
  exists (nm : NM.t) (s1 s2 s3 : ocaml_state),
    stays St s s1
    /\ run (BPt.name_mode pattern) n s1 = Returned nm s2
    /\ run (NM.is_normal nm) n s2 = Returned false s3.

(* [Bound_pattern.must_be_singleton] answered [x] of the pattern, with
   the fuel [n]. *)
Definition pattern_variable (n : nat) (pattern : BPt.t) (x : BV.t)
    : Prop :=
  exists s1 s2 : ocaml_state,
    run (BPt.must_be_singleton pattern) n s1 = Returned x s2.

(* THE DECLARED [simplify_primitive] RETURNED [r], at the state [s'],
   with the fuel [n], FROM A STATE REACHED, after [s], THAT HOLDS ITS
   FOUR ARGUMENTS: an accumulator, the primitive, the debugging
   information [dbg1] and the bound variable. *)
Definition primitive_called (St : states) (s : ocaml_state) (n : nat)
    (prim : P.t) (x : BV.t) (dbg1 : SimplifyPort.decl.Debuginfo.t)
    (r : SPR.t) (s' : ocaml_state) : Prop :=
  exists (s0 : ocaml_state) (dacc0 : DA.t),
    ok St s0
    /\ held St s0 (dacc0, prim, dbg1, x)
    /\ stays St s s0
    /\ run
         (SimplifyPort.decl.Simplify_primitive.simplify_primitive dacc0 prim
            dbg1 x) n s0
       = Returned r s'.

(* THE DECLARED [try_to_reify] RETURNED, with the fuel [n], FROM A
   STATE REACHED [s1], after [s], THAT HOLDS ITS SIX ARGUMENTS: the
   accumulator [dacc1], the debugging information [dbg1], the term,
   the bound variable, the kind [kind_c] and the flag. [s1] is the
   state at which [P.result_kind'] answered [kind_c] of the
   primitive. *)
Definition reify_called (St : states) (s : ocaml_state) (n : nat)
    (prim : P.t) (x : BV.t) (dbg1 : SimplifyPort.decl.Debuginfo.t)
    (term : SdN.t) (dacc1 : DA.t) : Prop :=
  exists (s0 s1 s2 : ocaml_state) (kind_c : K.t) (allow : bool)
    (out : SimplifyPort.decl.Or_invalid.t SdN.t * DA.t),
    ok St s1
    /\ held St s1 (dacc1, dbg1, term, x, kind_c, allow)
    /\ stays St s s1
    /\ run (P.result_kind' prim) n s0 = Returned kind_c s1
    /\ run
         (SimplifyPort.decl.Reification.try_to_reify dacc1 dbg1 term x
            kind_c allow) n s1
       = Returned out s2.

(* WHAT A RUN OF THE ARM THAT RETURNS PASSES, from the start [s] with
   the fuel [n]. *)
Definition reaches_reify (St : states) (s : ocaml_state) (n : nat)
    (pattern : BPt.t) (prim : P.t) : Prop :=
  mode_not_normal St s n pattern
  \/ exists (x : BV.t) (dbg1 : SimplifyPort.decl.Debuginfo.t) (r : SPR.t)
       (s' : ocaml_state),
       pattern_variable n pattern x
       /\ primitive_called St s n prim x dbg1 r s'
       /\ forall (term : SdN.t) (dacc1 : DA.t),
            asks_reify r term dacc1 ->
            reify_called St s' n prim x dbg1 term dacc1.

(* The run of [simplify_named0] from [s] with the fuel [n] raises an
   exception that the handler of [simplify_named] takes: a fatal
   error. *)
Definition fatal_caught (dacc : DA.t) (pattern : BPt.t) (prim : P.t)
    (dbg : SimplifyPort.decl.Debuginfo.t)
    (sfb : SimplifyPort.decl.Simplify_common.simplify_function_body)
    (n : nat) (s : ocaml_state) : Prop :=
  exists (e : exn) (s1 : ocaml_state),
    run
      (SN.simplify_named0 dacc pattern
         (SimplifyPort.decl.Flambda.Prim prim dbg) sfb) n s
    = Raised e s1
    /\ exn_match Fatal_error e <> None.

(* ======================================================================== *)
(* 2. The statements                                                        *)
(* ======================================================================== *)

(* [simplify_named0] AT A PRIMITIVE, over the states of record: from a
   state of record that holds the accumulator, the pattern, the
   primitive and the debugging information, a run that returns passes
   what [reaches_reify] says. *)
Definition primitive_arm_reaches_reify_statement : Prop :=
  forall (starts : run_start -> Prop) (dacc : DA.t) (pattern : BPt.t)
    (prim : P.t) (dbg : SimplifyPort.decl.Debuginfo.t)
    (sfb : SimplifyPort.decl.Simplify_common.simplify_function_body)
    (n : nat) (s s' : ocaml_state)
    (answer :
       SdN.or_rewritten
         (SimplifyPort.decl.Or_invalid.t
            SimplifyPort.decl.Simplify_named_result.t)),
    ok (record_states starts) s ->
    held (record_states starts) s (dacc, pattern, prim, dbg) ->
    run
      (SN.simplify_named0 dacc pattern
         (SimplifyPort.decl.Flambda.Prim prim dbg) sfb) n s
    = Returned answer s' ->
    reaches_reify (record_states starts) s n pattern prim.

(* [simplify_named] AT A PRIMITIVE, the same: a run that returns
   caught a fatal error of [simplify_named0], or passes what
   [reaches_reify] says. *)
Definition named_primitive_reaches_reify_statement : Prop :=
  forall (starts : run_start -> Prop) (dacc : DA.t) (pattern : BPt.t)
    (prim : P.t) (dbg : SimplifyPort.decl.Debuginfo.t)
    (sfb : SimplifyPort.decl.Simplify_common.simplify_function_body)
    (n : nat) (s s' : ocaml_state)
    (answer :
       SdN.or_rewritten
         (SimplifyPort.decl.Or_invalid.t
            SimplifyPort.decl.Simplify_named_result.t
          * SimplifyPort.decl.Removed_operations.t)),
    ok (record_states starts) s ->
    held (record_states starts) s (dacc, pattern, prim, dbg) ->
    run
      (SN.simplify_named dacc pattern
         (SimplifyPort.decl.Flambda.Prim prim dbg) sfb) n s
    = Returned answer s' ->
    fatal_caught dacc pattern prim dbg sfb n s
    \/ reaches_reify (record_states starts) s n pattern prim.

(* WHAT [reify_called] GIVES A STATEMENT ABOUT [try_to_reify], at the
   states of record: a state reached, after [s], that holds the
   accumulator, the bound variable and the kind, from which the
   declared [try_to_reify] returned. *)
Definition reify_called_holds_three_statement : Prop :=
  forall (starts : run_start -> Prop) (s : ocaml_state) (n : nat)
    (prim : P.t) (x : BV.t) (dbg1 : SimplifyPort.decl.Debuginfo.t)
    (term : SdN.t) (dacc1 : DA.t),
    reify_called (record_states starts) s n prim x dbg1 term dacc1 ->
    exists (s1 : ocaml_state) (kind_c : K.t) (allow : bool)
      (out : SimplifyPort.decl.Or_invalid.t SdN.t * DA.t)
      (s2 : ocaml_state),
      ok (record_states starts) s1
      /\ held (record_states starts) s1 (dacc1, x, kind_c)
      /\ stays (record_states starts) s s1
      /\ run
           (SimplifyPort.decl.Reification.try_to_reify dacc1 dbg1 term x
              kind_c allow) n s1
         = Returned out s2.
