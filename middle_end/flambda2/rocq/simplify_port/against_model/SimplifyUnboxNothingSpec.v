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

(* THE UNBOXING OF THE PARAMETERS OF A HANDLER, WHERE NOTHING IS
   UNBOXED: statements of [make_decisions] and
   [compute_extra_params_and_args] of the compiler's
   [Unbox_continuation_params], as Simplify's way down of a [Let_cont]
   calls them (Simplify_let_cont_expr.v, [prepare_dacc_for_handlers]
   and [create_handler_to_rebuild]; the OCaml original:
   simplify/simplify_let_cont_expr.ml 1341 to 1437 and 1009 to 1038).

   WHY. Where the handler of a continuation that is not recursive is
   kept, the way down makes its environment by [compute_handler_env],
   then makes the decisions of unboxing at its parameters, which answer
   an environment for the handler; at the end of the way down it makes
   from those decisions the extra parameters and arguments of the
   unboxing. These statements are of the class of runs where NOTHING
   IS UNBOXED: there the environment is the one given and no extra
   parameter is added.

   THE CLASS, READ FROM THE RESULT ([nothing_unboxed]): every decision
   that [make_decisions] answers is [Do_not_unbox]. It is not a flag:
   it is what the decisions answered say, through the reading of the
   declared type of the decisions as the record of the text
   ([decisions_of]).

   THE TWO STATEMENTS. (1) Wherever [make_decisions] returns, IF the
   decisions that it answers are in the class, the environment that it
   answers IS THE ONE GIVEN (an equality of values, not a reading).
   (2) Wherever [compute_extra_params_and_args] returns on decisions in
   the class, it answers the extra parameters and arguments that it was
   given. Both are of the declared functions that Simplify calls, for
   every kind of continuation ([Recursive] and [Non_recursive]), every
   environment, parameters and types.

   OVER THE CONTRACTS OF [unbox_nothing_calls], each ASSUMED and to be
   tested: the two declared functions run as their texts
   (unboxing/Unbox_continuation_params.v), through the reading of the
   decisions; and six calls inside them.

   NOT SAID: that a function returns; anything of the state; anything
   of a run where a parameter is unboxed (OUTSIDE).

   The proofs are in SimplifyUnboxNothingProofs.v. This file writes no
   program of the text: [arg_types_text] is the conversion of a value
   of the declared type of the kind of the continuation to the type of
   the text, constructor for constructor. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.unboxing.Unbox_continuation_params.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Build_unboxing_denv Continuation_extra_params_and_args Continuation_uses
  Downwards_env Flambda2_types List Profile Stdlib_ Target_system
  Unbox_continuation_params Unboxing_epa Unboxing_types Variable_.
From SimplifyPortAgainstModel Require Import SimplifyExprContractsSpec
  SimplifyJoinUnknownTypesContractsSpec.
Import ListNotations.

Module UCPd := SimplifyPort.decl.Unbox_continuation_params.
Module UCPt := SimplifyPort.unboxing.Unbox_continuation_params.

(* ======================================================================== *)
(* 1. The reading, the conversion and the class                             *)
(* ======================================================================== *)

(* The declared type of the decisions is abstract; the compiler's is
   the record of [Unboxing_types] (an alias of module). A reading of a
   value of the declared type as the record, given, as the readings
   are. *)
Record unbox_readings : Type := {
  decisions_of :
    UCPd.Decisions.t -> SimplifyPort.decl.Unboxing_types.Decisions.t
}.

(* The kind of the continuation, from the declared type to the type of
   the text. *)
Definition arg_types_text (c : UCPd.continuation_arg_types)
    : UCPt.continuation_arg_types :=
  match c with
  | UCPd.Recursive => UCPt.Recursive
  | UCPd.Non_recursive a => UCPt.Non_recursive a
  end.

(* NOTHING IS UNBOXED: every decision is [Do_not_unbox]. *)
Definition nothing_unboxed (d : SimplifyPort.decl.Unboxing_types.Decisions.t)
    : Prop :=
  Forall
    (fun pd =>
       exists r : SimplifyPort.decl.Unboxing_types.do_not_unbox_reason,
         snd pd = SimplifyPort.decl.Unboxing_types.Do_not_unbox r)
    (SimplifyPort.decl.Unboxing_types.Decisions.decisions d).

(* ======================================================================== *)
(* 2. The contracts                                                         *)
(* ======================================================================== *)

Record unbox_nothing_calls (UR : unbox_readings) : Prop := {
  (* [make_decisions] runs as its text. *)
  (* ASSUMED. Text: unboxing/Unbox_continuation_params.v 150 to 268
     (the original: simplify/unboxing/unbox_continuation_params.ml 84
     to 180).
     MAY FAIL IF the reading of the declared decisions as the record is
     not the compiler's value field for field, or if the text no longer
     follows the original (the Git blob in its head).
     TESTED outside this tree, by the extraction (eight sets). *)
  text_make_decisions :
    forall (c : UCPd.continuation_arg_types)
      (denv : SimplifyPort.decl.Downwards_env.t)
      (params : SimplifyPort.decl.Bound_parameters.t)
      (types : list SimplifyPort.decl.Flambda2_types.t),
      runs_as_text (UCPd.make_decisions c denv params types)
        (fun answer => (fst answer, decisions_of UR (snd answer)))
        (UCPt.make_decisions (arg_types_text c) denv params types);
  (* [compute_extra_params_and_args] runs as its text. *)
  (* ASSUMED. Text: unboxing/Unbox_continuation_params.v 274 to 301
     (the original: 182 to 203).
     MAY FAIL IF: as above.
     TESTED outside this tree, by the extraction (eight sets). *)
  text_compute_extra_params_and_args :
    forall (machine_width : SimplifyPort.decl.Target_system.Machine_width.t)
      (d : UCPd.Decisions.t)
      (arg_types : SimplifyPort.decl.Continuation_uses.arg_types_by_use_id)
      (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t),
      runs_as_text
        (UCPd.compute_extra_params_and_args machine_width d arg_types extra)
        (fun e => e)
        (UCPt.compute_extra_params_and_args machine_width (decisions_of UR d)
           arg_types extra);
  (* [Profile.record_call_with_counters] answers what its function
     answers. *)
  (* ASSUMED. Read: utils/profile.ml (record_call_with_counters).
     MAY FAIL IF the counting function does not return.
     TESTED outside this tree (eight sets): none against it. *)
  record_call_with_counters_returns :
    forall (A : Type) (accumulate : option bool)
      (counter_f : A -> M SimplifyPort.decl.Profile.Counters.t)
      (name : string) (f : unit -> M A) (Q : A -> Prop),
      if_returns (f tt) Q ->
      if_returns
        (SimplifyPort.decl.Profile.record_call_with_counters accumulate
           counter_f name f)
        Q;
  (* [Build_unboxing_denv.denv_of_decision] answers the environment
     given, for a decision not to unbox. *)
  (* ASSUMED. Read: simplify/unboxing/build_unboxing_denv.ml 34 to 36
     (the port's text: unboxing/Build_unboxing_denv.v 109).
     TESTED outside this tree (eight sets): none against it. *)
  denv_of_decision_not_unboxed :
    forall (denv : SimplifyPort.decl.Downwards_env.t)
      (v : SimplifyPort.decl.Variable_.t)
      (decision : SimplifyPort.decl.Unboxing_types.decision_),
      if_returns
        (SimplifyPort.decl.Build_unboxing_denv.denv_of_decision denv v
           decision)
        (fun denv' =>
           (exists r,
              decision = SimplifyPort.decl.Unboxing_types.Do_not_unbox r) ->
           denv' = denv);
  (* [Unboxing_epa.add_extra_params_and_args] answers the extra
     parameters and arguments given, for a decision not to unbox. *)
  (* ASSUMED. Read: simplify/unboxing/unboxing_epa.ml 454 to 457 (the
     port's text: unboxing/Unboxing_epa.v 699).
     TESTED outside this tree (eight sets): none against it. *)
  add_extra_params_and_args_not_unboxed :
    forall (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
      (invalids : SimplifyPort.decl.Apply_cont_rewrite_id.Set_.t)
      (r : SimplifyPort.decl.Unboxing_types.do_not_unbox_reason),
      if_returns
        (SimplifyPort.decl.Unboxing_epa.add_extra_params_and_args extra
           invalids (SimplifyPort.decl.Unboxing_types.Do_not_unbox r))
        (fun extra' => extra' = extra);
  (* [List.rev] answers the list reversed. *)
  (* REPEATED (SimplifySwitchMergeContractsSpec.v, [list_rev]). ASSUMED.
     Read: stdlib/list.ml (rev). Tested there. *)
  list_rev_answers :
    forall (A : Type) (l : list A),
      if_returns (SimplifyPort.decl.List.rev l) (fun l' => l' = rev l);
  (* [List.combine] returns only on two lists of one length, and
     answers their pairs. *)
  (* ASSUMED. Read: stdlib/list.ml (combine; it raises
     [Invalid_argument] where the lengths differ).
     TESTED outside this tree (eight sets): none against it. *)
  list_combine_answers :
    forall (A B : Type) (l1 : list A) (l2 : list B),
      if_returns (SimplifyPort.decl.List.combine l1 l2)
        (fun l => length l1 = length l2 /\ l = combine l1 l2);
  (* [invalid_arg] does not return. *)
  (* ASSUMED. Read: stdlib/stdlib.ml (invalid_arg raises).
     TESTED outside this tree (eight sets): none against it. *)
  invalid_arg_never_returns :
    forall (A : Type) (s : string) (Q : A -> Prop),
      if_returns (SimplifyPort.decl.Stdlib_.invalid_arg s) Q
}.

(* ======================================================================== *)
(* 3. The statements                                                        *)
(* ======================================================================== *)

(* (1) Wherever [make_decisions] returns, if the decisions that it
   answers are in the class, the environment that it answers is the
   one given. *)
Definition make_decisions_nothing_unboxed_correct_statement : Prop :=
  forall (UR : unbox_readings),
    unbox_nothing_calls UR ->
    forall (c : UCPd.continuation_arg_types)
      (denv : SimplifyPort.decl.Downwards_env.t)
      (params : SimplifyPort.decl.Bound_parameters.t)
      (types : list SimplifyPort.decl.Flambda2_types.t),
      if_returns (UCPd.make_decisions c denv params types)
        (fun answer =>
           nothing_unboxed (decisions_of UR (snd answer)) -> fst answer = denv).

(* (2) Wherever [compute_extra_params_and_args] returns on decisions in
   the class, it answers the extra parameters and arguments given. *)
Definition compute_extra_params_nothing_unboxed_correct_statement : Prop :=
  forall (UR : unbox_readings),
    unbox_nothing_calls UR ->
    two_lists ->
    forall (machine_width : SimplifyPort.decl.Target_system.Machine_width.t)
      (d : UCPd.Decisions.t)
      (arg_types : SimplifyPort.decl.Continuation_uses.arg_types_by_use_id)
      (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t),
      nothing_unboxed (decisions_of UR d) ->
      if_returns
        (UCPd.compute_extra_params_and_args machine_width d arg_types extra)
        (fun extra' => extra' = extra).
