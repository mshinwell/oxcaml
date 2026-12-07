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

(* Calls on the machine of regions: values held by continuations stay usable.

   This file is to be reviewed: all of it. FlambdaRegionsCallsProofs.v
   proves its statements.

   The machine of regions (FlambdaRegionsSpec.v) has no stack of calls: a
   call steps into the code (FlambdaSemanticsCallSpec.call_code), and the caller
   lives on in the continuations given to it. [held] is what the
   continuations of a state have held since a call: the extra arguments
   ([Extra_args]) that a call evaluated for an exception continuation.

   In every state of a run from [initial_region_state] under
   [region_names_fresh], every value in [held] may be evaluated
   ([value_usable]), and so may the values of an exit. So the statements
   of FlambdaRegionsErasureSpec.v hold with [value_erased] at the exit.

   These follow from [calls_kept], a test that the first state passes and
   that a step keeps under the invariant of FlambdaRegionsInvariantSpec.v.
   Under it, ending a region that a variable names frees no symbol in
   [held] and makes no cell dead whose location is in [held].

   A local allocation goes in the newest frame, if there is one (D44), and
   code may return or raise with a region of its own still open (D48). The
   machine has no region for those that the backend begins around generic
   and split applications ([apply_function_body] in backend/cmm_helpers.ml),
   so a value may stay usable here after the program frees it. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaRegionsSpec FlambdaRegionsInvariantSpec
  FlambdaRegionsErasureSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* What a continuation has held since a call                                *)
(* ======================================================================== *)

(* The extra arguments ([Extra_args]) of the continuation and of the
   continuations that it holds: in the environment of a closure, in an
   over-application, or under [Return_at]. *)
Fixpoint cont_held (c : cont_value) : list value :=
  match c with
  | Closure _ _ conts _ => flat_map (fun '(_, c) => cont_held c) conts
  | Outer _ => []
  | Extra_args c extra => extra ++ cont_held c
  (* CR-someday mshinwell: [cont_held] follows both continuations of an
     over-application without adding its remaining arguments.
     [held_stays_usable_statement] does not say that they may be evaluated
     when the result of the call is called with them. *)
  | Over_application _ _ _ return_to exn_to =>
    cont_held return_to ++ cont_held exn_to
  | Return_at _ return_to => cont_held return_to
  end.

Definition conts_held (conts : cont_env) : list value :=
  flat_map (fun '(_, c) => cont_held c) conts.

(* What the continuations of a state have held since a call. *)
Definition held (rs : region_state) : list value :=
  conts_held (state_conts (rs_state rs)).

(* ======================================================================== *)
(* A mark is held by variables only                                         *)
(* ======================================================================== *)

(* No symbol that the value holds, however deep, is the mark of a frame in
   [frames]: the symbol that the variable of its region is bound to. Unlike
   [value_holds], this looks inside a partial application. *)
Fixpoint value_no_mark (frames : list frame) (v : value) : bool :=
  match v with
  | Value_const _ | Value_boxed_number _ | Value_location _ => true
  | Value_closure _ value_slots | Value_closure_of_set _ _ value_slots =>
    forallb (fun '(_, v) => value_no_mark frames v) value_slots
  | Value_symbol s => negb (on_stack s frames)
  | Value_block _ fields => forallb (value_no_mark frames) fields
  | Value_immutable_array elements => forallb (value_no_mark frames) elements
  | Value_partial_application callee args _ =>
    value_no_mark frames callee && forallb (value_no_mark frames) args
  end.

(* What a variable may hold: any symbol, a mark included, or another value
   that holds no mark. *)
Definition variable_no_mark (frames : list frame) (v : value) : bool :=
  match v with
  | Value_symbol _ => true
  | _ => value_no_mark frames v
  end.

(* [value_no_mark] of what a symbol is bound to. *)
Definition allocated_no_mark (frames : list frame)
    (allocated : statically_allocated_value) : bool :=
  match allocated with
  | Static_closure _ value_slots =>
    forallb (fun '(_, v) => value_no_mark frames v) value_slots
  | Static_closure_of_set _ closure_symbols _ value_slots =>
    forallb (fun '(_, s) => negb (on_stack s frames)) closure_symbols
    && forallb (fun '(_, v) => value_no_mark frames v) value_slots
  | Static_block _ fields => forallb (value_no_mark frames) fields
  | Static_boxed_number contents => value_no_mark frames contents
  | Static_string _ | Static_imported _ => true
  | Static_immutable_array elements => forallb (value_no_mark frames) elements
  end.

(* A variable of a closure in the continuation may be a mark but holds no
   mark inside; the extra arguments and the arguments that remain of an
   over-application hold none. *)
Fixpoint cont_no_mark (frames : list frame) (c : cont_value) : bool :=
  match c with
  | Closure _ vars conts _ =>
    forallb (fun '(_, v) => variable_no_mark frames v) vars
    && forallb (fun '(_, c) => cont_no_mark frames c) conts
  | Outer _ => true
  | Extra_args c extra =>
    cont_no_mark frames c && forallb (value_no_mark frames) extra
  | Over_application remaining _ _ return_to exn_to =>
    forallb (value_no_mark frames) remaining
    && cont_no_mark frames return_to
    && cont_no_mark frames exn_to
  | Return_at _ return_to => cont_no_mark frames return_to
  end.

(* The first part of the test. The last conjunct covers every entry of the
   heap, including cells whose frame is gone, since a read binds a variable
   to what a cell holds. *)
Definition marks_in_variables (rs : region_state) : bool :=
  let s := rs_state rs in
  let frames := rs_frames rs in
  forallb (fun '(_, v) => variable_no_mark frames v) (state_vars s)
  && forallb (fun '(_, c) => cont_no_mark frames c) (state_conts s)
  && forallb
       (fun '(_, allocated) => allocated_no_mark frames allocated)
       (static_values (state_statics s))
  && forallb
       (fun '(_, allocated) => allocated_no_mark frames allocated)
       (live_locals frames)
  && forallb
       (fun '(_, c) => forallb (value_no_mark frames) (values_of_cell c))
       (state_heap s).

(* ======================================================================== *)
(* The frames are in the order of their marks                               *)
(* ======================================================================== *)

(* The frames, newest first, are in order below [above]: the mark of each
   frame is below the mark of the frame before it, or [above] for the first,
   and each symbol that the frame binds is between its mark and that bound. *)
Fixpoint frames_ordered_below (above : symbol) (frames : list frame) : bool :=
  match frames with
  | [] => true
  | f :: below =>
    Pos.ltb (frame_mark f) above
    && forallb
         (fun '(s, _) => Pos.ltb (frame_mark f) s && Pos.ltb s above)
         (frame_locals f)
    && frames_ordered_below (frame_mark f) below
  end.

(* The second part of the test: below the next symbol to be drawn. *)
Definition frames_ordered (rs : region_state) : bool :=
  frames_ordered_below (rs_next rs) (rs_frames rs).

(* ======================================================================== *)
(* What is held is older than the marks that the variables hold             *)
(* ======================================================================== *)

(* The value is older than the mark [m]: a symbol is below [m], and a
   location that [cells] lists is listed with a mark below [m]. Any other
   value passes, and nothing is asked of what the value holds. *)
Definition held_before (cells : list (location * mark)) (m : mark)
    (v : value) : bool :=
  match v with
  | Value_symbol s => Pos.ltb s m
  | Value_location l =>
    match lookup l cells with
    | Some m' => Pos.ltb m' m
    | None => true
    end
  | _ => true
  end.

(* Each value among [vs] passes [held_before] against the mark of each
   frame on the stack that the variables [vars] hold. *)
Definition held_older (frames : list frame) (cells : list (location * mark))
    (vars : env) (vs : list value) : bool :=
  forallb
    (fun '(_, w) =>
       match w with
       | Value_symbol m =>
         negb (on_stack m frames) || forallb (held_before cells m) vs
       | _ => true
       end)
    vars.

(* [held_older] of each closure that the continuation holds, at any depth:
   its variables against what the continuations of its environment have
   held. *)
Fixpoint cont_held_older (frames : list frame)
    (cells : list (location * mark)) (c : cont_value) : bool :=
  match c with
  | Closure _ vars conts _ =>
    held_older frames cells vars
      (flat_map (fun '(_, c) => cont_held c) conts)
    && forallb (fun '(_, c) => cont_held_older frames cells c) conts
  | Outer _ => true
  | Extra_args c _ => cont_held_older frames cells c
  | Over_application _ _ _ return_to exn_to =>
    cont_held_older frames cells return_to
    && cont_held_older frames cells exn_to
  | Return_at _ return_to => cont_held_older frames cells return_to
  end.

(* ======================================================================== *)
(* The test                                                                 *)
(* ======================================================================== *)

(* The state passes [marks_in_variables] and [frames_ordered]. Every value
   in [held] may be evaluated and passes [held_older] for the variables of
   the state, and each continuation passes [cont_held_older]. *)
Definition calls_kept (rs : region_state) : bool :=
  let s := rs_state rs in
  let frames := rs_frames rs in
  let cells := rs_cells rs in
  marks_in_variables rs
  && frames_ordered rs
  && forallb (value_usable rs) (held rs)
  && held_older frames cells (state_vars s) (held rs)
  && forallb (fun '(_, c) => cont_held_older frames cells c) (state_conts s).

(* ======================================================================== *)
(* Statements                                                               *)
(* ======================================================================== *)

(* The state that a run starts in passes the test: it has no frame and
   no continuation. *)
Definition calls_kept_initial_statement : Prop :=
  ∀ (e : expr) (statics : static_env) (base : symbol),
    calls_kept (initial_region_state e statics base) = true.

(* A step keeps the test, at a state that has the invariant. *)
Definition region_step_keeps_calls_statement : Prop :=
  ∀ rs rs' : region_state,
    region_invariant rs = true ->
    calls_kept rs = true ->
    region_step rs = Region_step rs' ->
    calls_kept rs' = true.

(* So every state of a run from a state that has the invariant and passes
   the test passes it. *)
Definition region_run_keeps_calls_statement : Prop :=
  ∀ (fuel : nat) (rs rs' : region_state),
    region_invariant rs = true ->
    calls_kept rs = true ->
    region_run fuel rs = Region_step rs' ->
    calls_kept rs' = true.

(* In every state of a run from [initial_region_state] under
   [region_names_fresh], every value in [held] may be evaluated. *)
Definition held_stays_usable_statement : Prop :=
  ∀ (e : expr) (statics : static_env) (base : symbol) (fuel : nat)
    (rs : region_state),
    region_names_fresh base e statics = true ->
    region_run fuel (initial_region_state e statics base) = Region_step rs ->
    forallb (value_usable rs) (held rs) = true.

(* The values that such a run exits with may all be evaluated in the state
   of the exit: the term evaluates its arguments there (D45), and the others
   are what a continuation has held. *)
Definition exit_values_usable_statement : Prop :=
  ∀ (e : expr) (statics : static_env) (base : symbol) (fuel : nat)
    (k : continuation) (vs : list value) (rs : region_state),
    region_names_fresh base e statics = true ->
    region_run fuel (initial_region_state e statics base)
    = Region_exit k vs rs ->
    forallb (value_usable rs) vs = true.

(* [erasure_exits_statement] of FlambdaRegionsErasureSpec.v, with
   [value_erased] in the place of [value_erased_if_usable]: every value of
   the exit here is erased to the value at its place in the erased run. *)
Definition erasure_exits_erased_statement : Prop :=
  ∀ (e : expr) (statics : static_env) (base : symbol) (fuel : nat)
    (k : continuation) (vs : list value) (rs : region_state),
    region_names_fresh base e statics = true ->
    erasable e statics = true ->
    region_run fuel (initial_region_state e statics base)
    = Region_exit k vs rs ->
    ∃ (vs' : list value) (hp : heap),
      behaves (erased_initial_state e statics) (Exits k vs' hp)
      ∧ Forall2 (value_erased rs) vs vs'.

(* [erasure_adds_no_exit_statement] of FlambdaRegionsErasureSpec.v, with
   the same change. *)
Definition erasure_adds_no_exit_erased_statement : Prop :=
  ∀ (e : expr) (statics : static_env) (base : symbol) (k : continuation)
    (vs' : list value) (hp : heap),
    region_names_fresh base e statics = true ->
    erasable e statics = true ->
    behaves (erased_initial_state e statics) (Exits k vs' hp) ->
    ∃ fuel : nat,
      (∃ fault : region_fault,
        region_run fuel (initial_region_state e statics base)
        = Region_undefined fault)
      ∨ (∃ (vs : list value) (rs : region_state),
          region_run fuel (initial_region_state e statics base)
          = Region_exit k vs rs
          ∧ Forall2 (value_erased rs) vs vs').
