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

(* The invariant of the machine of regions of FlambdaRegionsSpec.v.

   This file is to be reviewed: all of it. It adds nothing to the machine.
   FlambdaRegionsInvariantProofs.v proves the statements.

   The machine draws the marks of its frames, one for each region on its
   stack, and the symbols of local allocations, from [rs_base] up; [rs_next]
   is the next symbol that it will draw. A symbol is of the heap
   ([heap_symbol]) if it is below [rs_base] or the static environment of
   the state binds it. A value holds the symbols in it at any depth
   ([value_holds]), but a callee or an argument of a partial application
   that is a symbol is not looked at: the machine makes a partial
   application with no rule of regions (decision D46 is not asked of it).

   [region_invariant] has four parts. [symbols_fresh]: what is written in
   the state (its expression, code and handlers) names no symbol at or
   above [rs_base], and what it holds names none at or above [rs_next].
   [values_live]: what the static environment binds holds only symbols of
   the heap, what the frames bind passes [frames_hold], and a value of a
   variable or a continuation is any symbol, or holds only symbols of the
   heap. [cells_live]: the same of locations, and a cell that is not dead
   holds what lives as long as the cell. [locations_all_bound]: the heap
   binds every location that the state holds. The first state of a run has
   the invariant if [region_names_fresh] holds, and a step keeps it.

   A second test, [no_poison], says that the state has no poison constant
   of the kind [Region]. A run keeps it, and what follows from it is what
   the erasure of regions needs ([usable_not_region_statement]).

   The README.md of middle_end/flambda2/rocq/ explains the terms a step and
   the static environment. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaLocationsSpec FlambdaRegionsSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* What a value holds                                                       *)
(* ======================================================================== *)

(* Every symbol that the value holds, at any depth, satisfies [ok], the
   value itself if it is a symbol. Of a partial application, its callee and
   each of its arguments is any symbol, or holds only symbols of [ok]. *)
Fixpoint value_holds (ok : symbol -> bool) (v : value) : bool :=
  match v with
  | Value_const _ | Value_boxed_number _ | Value_location _ => true
  | Value_closure _ value_slots | Value_closure_of_set _ _ value_slots =>
    forallb (fun '(_, v) => value_holds ok v) value_slots
  | Value_symbol s => ok s
  | Value_block _ fields => forallb (value_holds ok) fields
  | Value_immutable_array elements => forallb (value_holds ok) elements
  (* CR-someday mshinwell: A symbol that is the callee or an argument of a
     partial application is not looked at: what the statements conclude
     does not cover it, and it may be gone (decision D46). *)
  | Value_partial_application callee args _ =>
    match callee with
    | Value_symbol _ => true
    | _ => value_holds ok callee
    end
    && forallb
         (fun arg =>
            match arg with
            | Value_symbol _ => true
            | _ => value_holds ok arg
            end)
         args
  end.

(* What a variable may hold: any symbol, even one that is gone or a mark
   (decision D45 is about evaluating a value, not holding it), or a value
   that is not a symbol and holds only symbols of [ok]. *)
Definition value_kept (ok : symbol -> bool) (v : value) : bool :=
  match v with
  (* CR-someday mshinwell: Symbols among the values that a run exits with
     are not looked at, so [exit_values_kept_statement] does not say that
     they may be evaluated. From the state that the test tool starts in,
     [exit_values_usable_statement] (FlambdaRegionsCallsSpec.v) says it. *)
  | Value_symbol _ => true
  | _ => value_holds ok v
  end.

(* [value_holds] of what a symbol is bound to, including the symbols that
   a static set of closures gives its function slots. *)
Definition allocated_holds (ok : symbol -> bool)
    (allocated : statically_allocated_value) : bool :=
  match allocated with
  | Static_closure _ value_slots =>
    forallb (fun '(_, v) => value_holds ok v) value_slots
  | Static_closure_of_set _ closure_symbols _ value_slots =>
    forallb (fun '(_, s) => ok s) closure_symbols
    && forallb (fun '(_, v) => value_holds ok v) value_slots
  | Static_block _ fields => forallb (value_holds ok) fields
  | Static_boxed_number contents => value_holds ok contents
  | Static_string _ | Static_imported _ => true
  | Static_immutable_array elements => forallb (value_holds ok) elements
  end.

(* What a local allocation holds directly: a symbol of [near], or a value
   that is not a symbol and holds only symbols of [ok]. With [near] and
   [ok] the same it is [value_holds]. *)
Definition value_placed (near ok : symbol -> bool) (v : value) : bool :=
  match v with
  | Value_symbol s => near s
  | _ => value_holds ok v
  end.

(* [value_placed] of each value held directly by what a symbol is bound
   to; the symbols that a static set of closures gives its function slots
   are of [near]. *)
Definition allocated_placed (near ok : symbol -> bool)
    (allocated : statically_allocated_value) : bool :=
  match allocated with
  | Static_closure _ value_slots =>
    forallb (fun '(_, v) => value_placed near ok v) value_slots
  | Static_closure_of_set _ closure_symbols _ value_slots =>
    forallb (fun '(_, s) => near s) closure_symbols
    && forallb (fun '(_, v) => value_placed near ok v) value_slots
  | Static_block _ fields => forallb (value_placed near ok) fields
  | Static_boxed_number contents => value_placed near ok contents
  | Static_string _ | Static_imported _ => true
  | Static_immutable_array elements =>
    forallb (value_placed near ok) elements
  end.

(* [value_kept] of what a continuation holds: the environment of a closure
   and the continuations that it was defined under, the extra arguments,
   and the arguments that remain of an over-application. *)
Fixpoint cont_kept (ok : symbol -> bool) (c : cont_value) : bool :=
  match c with
  | Closure _ vars conts _ =>
    forallb (fun '(_, v) => value_kept ok v) vars
    && forallb (fun '(_, c) => cont_kept ok c) conts
  | Outer _ => true
  | Extra_args c extra => cont_kept ok c && forallb (value_kept ok) extra
  | Over_application remaining _ _ return_to exn_to =>
    forallb (value_kept ok) remaining
    && cont_kept ok return_to
    && cont_kept ok exn_to
  | Return_at _ return_to => cont_kept ok return_to
  end.

(* ======================================================================== *)
(* The symbols that the machine draws                                       *)
(* ======================================================================== *)

(* What is written in a continuation (its handler and the handlers of its
   recursive group) names no symbol at or above [base], what it holds
   names none at or above [next], and the same holds of the continuations
   that it holds. *)
Fixpoint cont_below (base next : symbol) (c : cont_value) : bool :=
  match c with
  | Closure h vars conts recursive =>
    handler_below base h
    && forallb (fun '(_, v) => value_below next v) vars
    && forallb (fun '(_, c) => cont_below base next c) conts
    && forallb (fun '(_, h) => handler_below base h) recursive
  | Outer _ => true
  | Extra_args c extra =>
    cont_below base next c && forallb (value_below next) extra
  | Over_application remaining _ _ return_to exn_to =>
    forallb (value_below next) remaining
    && cont_below base next return_to
    && cont_below base next exn_to
  | Return_at _ return_to => cont_below base next return_to
  end.

(* A symbol that the machine drew: at or above [base], below [next]. *)
Definition symbol_between (base next s : symbol) : bool :=
  Pos.leb base s && Pos.ltb s next.

(* The mark and the local symbols of a frame were drawn, and what the frame
   binds its local symbols to names no symbol at or above [next]. *)
Definition frame_fresh (base next : symbol) (f : frame) : bool :=
  symbol_between base next (frame_mark f)
  && forallb
       (fun '(s, allocated) =>
          symbol_between base next s && allocated_below next allocated)
       (frame_locals f).

(* The first part of the invariant. The static environment of the state
   may bind symbols that the machine drew, those of the local allocations
   made with no frame (decision D44), but none at or above [rs_next]. *)
Definition symbols_fresh (rs : region_state) : bool :=
  let s := rs_state rs in
  let base := rs_base rs in
  let next := rs_next rs in
  let statics := state_statics s in
  Pos.leb base next
  (* What is written. *)
  && expr_below base (state_expr s)
  && forallb (fun '(_, c) => code_below base c) (static_code statics)
  (* What is held. *)
  && forallb (fun '(_, v) => value_below next v) (state_vars s)
  && forallb (fun '(_, c) => cont_below base next c) (state_conts s)
  && forallb
       (fun '(sym, allocated) =>
          symbol_below next sym && allocated_below next allocated)
       (static_values statics)
  && forallb (frame_fresh base next) (rs_frames rs)
  (* The mark of a frame is bound to nothing. *)
  && forallb
       (fun f =>
          negb
            (is_some (lookup (frame_mark f) (static_values (live_statics rs)))))
       (rs_frames rs)
  (* No symbol is bound in a frame and in the static environment. *)
  && forallb
       (fun '(sym, _) => negb (is_some (lookup sym (static_values statics))))
       (live_locals (rs_frames rs)).

(* ======================================================================== *)
(* What is live                                                             *)
(* ======================================================================== *)

(* A symbol of the heap: one below [rs_base], bound or not, or one that the
   static environment of the state binds. *)
Definition heap_symbol (rs : region_state) (s : symbol) : bool :=
  negb (drawn rs s)
  || is_some (lookup s (static_values (state_statics (rs_state rs)))).

(* A symbol that the frames given bind. *)
Definition local_in (frames : list frame) (s : symbol) : bool :=
  is_some (lookup s (live_locals frames)).

(* Of what each frame binds, newest first, each value held directly is a
   symbol of the heap, of that frame or of a frame below it, or a value
   that is not a symbol and holds only symbols of the heap. *)
Fixpoint frames_hold (rs : region_state) (frames : list frame) : bool :=
  match frames with
  | [] => true
  | f :: below =>
    forallb
      (fun '(_, allocated) =>
         allocated_placed
           (fun s => heap_symbol rs s || local_in (f :: below) s)
           (heap_symbol rs) allocated)
      (frame_locals f)
    && frames_hold rs below
  end.

(* The second part of the invariant. *)
Definition values_live (rs : region_state) : bool :=
  let s := rs_state rs in
  forallb
    (fun '(_, allocated) => allocated_holds (heap_symbol rs) allocated)
    (static_values (state_statics s))
  && frames_hold rs (rs_frames rs)
  && forallb (fun '(_, v) => value_kept (heap_symbol rs) v) (state_vars s)
  && forallb (fun '(_, c) => cont_kept (heap_symbol rs) c) (state_conts s).

(* ======================================================================== *)
(* Cells                                                                    *)
(* ======================================================================== *)

(* What a cell holds lives at least as long as the cell: the third
   part of the invariant. *)

(* [value_holds] of locations: every location that the value holds, at any
   depth, satisfies [ok]. Of a partial application, its callee and each of
   its arguments is any location, or holds only locations of [ok]. *)
Fixpoint value_holds_cells (ok : location -> bool) (v : value) : bool :=
  match v with
  | Value_const _ | Value_boxed_number _ | Value_symbol _ => true
  | Value_closure _ value_slots | Value_closure_of_set _ _ value_slots =>
    forallb (fun '(_, v) => value_holds_cells ok v) value_slots
  | Value_location l => ok l
  | Value_block _ fields => forallb (value_holds_cells ok) fields
  | Value_immutable_array elements => forallb (value_holds_cells ok) elements
  (* CR-someday mshinwell: A location that is the callee or an argument of a
     partial application is not looked at: what the statements conclude
     does not cover it. *)
  | Value_partial_application callee args _ =>
    match callee with
    | Value_location _ => true
    | _ => value_holds_cells ok callee
    end
    && forallb
         (fun arg =>
            match arg with
            | Value_location _ => true
            | _ => value_holds_cells ok arg
            end)
         args
  end.

(* What a variable may hold: any location, or a value that is not a
   location and holds locations of [ok] only. *)
Definition value_kept_cells (ok : location -> bool) (v : value) : bool :=
  match v with
  (* CR-someday mshinwell: A location that a variable or a continuation holds
     directly is not looked at: the invariant does not say that it is not
     the location of a dead cell. *)
  | Value_location _ => true
  | _ => value_holds_cells ok v
  end.

(* What a local allocation or a cell holds directly: a location of
   [near], or a value that is not a location and holds locations of
   [ok] only. *)
Definition value_placed_cells (near ok : location -> bool) (v : value)
    : bool :=
  match v with
  | Value_location l => near l
  | _ => value_holds_cells ok v
  end.

Fixpoint cont_kept_cells (ok : location -> bool) (c : cont_value) : bool :=
  match c with
  | Closure _ vars conts _ =>
    forallb (fun '(_, v) => value_kept_cells ok v) vars
    && forallb (fun '(_, c) => cont_kept_cells ok c) conts
  | Outer _ => true
  | Extra_args c extra =>
    cont_kept_cells ok c && forallb (value_kept_cells ok) extra
  | Over_application remaining _ _ return_to exn_to =>
    forallb (value_kept_cells ok) remaining
    && cont_kept_cells ok return_to
    && cont_kept_cells ok exn_to
  | Return_at _ return_to => cont_kept_cells ok return_to
  end.

(* A location of the heap: one that no local allocation made in a
   frame. *)
Definition heap_location (rs : region_state) (l : location) : bool :=
  negb (is_some (lookup l (rs_cells rs))).

(* A cell that a local allocation made, in one of the frames given. *)
Definition cell_in (rs : region_state) (frames : list frame) (l : location)
    : bool :=
  match lookup l (rs_cells rs) with
  | Some m => on_stack m frames
  | None => false
  end.

(* A value held directly by what is in the frames given, newest first,
   lives as long: [value_placed] and [value_placed_cells], where a symbol or
   a location held directly may be of the heap or of these frames. *)
Definition value_placed_in (rs : region_state) (frames : list frame)
    (v : value) : bool :=
  value_placed (fun s => heap_symbol rs s || local_in frames s)
    (heap_symbol rs) v
  && value_placed_cells (fun l => heap_location rs l || cell_in rs frames l)
       (heap_location rs) v.

(* What a cell of the heap, or the static environment, may hold: symbols
   and locations of the heap only, but for the callee and the arguments of
   a partial application, which may be any symbol or location. *)
Definition value_holds_heap (rs : region_state) (v : value) : bool :=
  value_holds (heap_symbol rs) v && value_holds_cells (heap_location rs) v.

(* What a cell holds lives at least as long as the cell. *)
Definition cell_holds (rs : region_state) (l : location) (c : cell) : bool :=
  match lookup l (rs_cells rs) with
  | None => forallb (value_holds_heap rs) (values_of_cell c)
  | Some m =>
    match frames_from m (rs_frames rs) with
    | Some frames => forallb (value_placed_in rs frames) (values_of_cell c)
    (* CR-someday mshinwell: Nothing is asked of a cell whose frame is gone:
       the invariant does not say how long what such a cell holds lives. *)
    | None => true
    end
  end.

(* The locations that each frame binds directly are of the heap, of
   that frame or of a frame below it. *)
Fixpoint frames_hold_cells (rs : region_state) (frames : list frame) : bool :=
  match frames with
  | [] => true
  | f :: below =>
    forallb
      (fun '(_, allocated) =>
         forallb
           (value_placed_cells
              (fun l => heap_location rs l || cell_in rs (f :: below) l)
              (heap_location rs))
           (values_of_static allocated))
      (frame_locals f)
    && frames_hold_cells rs below
  end.

(* The third part of the invariant: the marks of the frames are distinct,
   each cell listed is bound in the heap with a drawn mark, every entry of
   the heap passes [cell_holds] and names no symbol at or above [rs_next],
   and locations are held as [values_live] asks of symbols. *)
Definition cells_live (rs : region_state) : bool :=
  let s := rs_state rs in
  distinct (map frame_mark (rs_frames rs))
  && forallb
    (fun '(l, m) =>
       is_bound l (state_heap s)
       && symbol_between (rs_base rs) (rs_next rs) m)
    (rs_cells rs)
  && forallb (fun '(l, c) => cell_holds rs l c) (state_heap s)
  && forallb
       (fun '(_, c) => forallb (value_below (rs_next rs)) (values_of_cell c))
       (state_heap s)
  && forallb
       (fun '(_, allocated) =>
          forallb (value_holds_cells (heap_location rs))
            (values_of_static allocated))
       (static_values (state_statics s))
  && frames_hold_cells rs (rs_frames rs)
  && forallb (fun '(_, v) => value_kept_cells (heap_location rs) v)
       (state_vars s)
  && forallb (fun '(_, c) => cont_kept_cells (heap_location rs) c)
       (state_conts s).

(* The fourth part of the invariant: [state_locations_bound]
   (FlambdaLocationsMachineSpec.v), as a test, of the state that [step] is
   given. This includes locations in the allocations that the frames bind. *)
Definition locations_all_bound (rs : region_state) : bool :=
  let s := with_statics (rs_state rs) (live_statics rs) in
  forallb (fun l => is_bound l (state_heap s)) (locations_of_state s).

(* The invariant. *)
Definition region_invariant (rs : region_state) : bool :=
  symbols_fresh rs && values_live rs && cells_live rs
  && locations_all_bound rs.

(* ======================================================================== *)
(* No poison of the kind [Region]                                           *)
(* ======================================================================== *)

(* A continuation has no poison constant of the kind [Region]: in its
   handler and the handlers of its recursive group, in what it holds,
   and the same of the continuations that it holds. *)
Fixpoint cont_no_region_poison (c : cont_value) : bool :=
  match c with
  | Closure h vars conts recursive =>
    handler_no_region_poison h
    && forallb (fun '(_, v) => value_no_region_poison v) vars
    && forallb (fun '(_, c) => cont_no_region_poison c) conts
    && forallb (fun '(_, h) => handler_no_region_poison h) recursive
  | Outer _ => true
  | Extra_args c extra =>
    cont_no_region_poison c && forallb value_no_region_poison extra
  | Over_application remaining _ _ return_to exn_to =>
    forallb value_no_region_poison remaining
    && cont_no_region_poison return_to
    && cont_no_region_poison exn_to
  | Return_at _ return_to => cont_no_region_poison return_to
  end.

(* The test: nothing that the state has written or holds, including the
   cells of its heap, is the poison constant of the kind [Region]. *)
Definition no_poison (rs : region_state) : bool :=
  let s := rs_state rs in
  no_region_poison (state_expr s)
  && statics_no_region_poison (state_statics s)
  && forallb (fun '(_, v) => value_no_region_poison v) (state_vars s)
  && forallb (fun '(_, c) => cont_no_region_poison c) (state_conts s)
  && forallb
       (fun '(_, allocated) => allocated_no_region_poison allocated)
       (live_locals (rs_frames rs))
  && forallb
       (fun '(_, c) => forallb value_no_region_poison (values_of_cell c))
       (state_heap s).

(* ======================================================================== *)
(* Statements                                                               *)
(* ======================================================================== *)

(* The state that a run of [e] in [statics] starts in has the invariant if
   it passes [region_names_fresh], the test that the test tool makes: the
   symbols drawn from [base] on are fresh, and [statics] holds no location. *)
Definition region_invariant_initial_statement : Prop :=
  ∀ (e : expr) (statics : static_env) (base : symbol),
    region_names_fresh base e statics = true ->
    region_invariant (initial_region_state e statics base) = true.

(* A step keeps the invariant. *)
Definition region_step_keeps_invariant_statement : Prop :=
  ∀ rs rs' : region_state,
    region_invariant rs = true ->
    region_step rs = Region_step rs' ->
    region_invariant rs' = true.

(* So every state of a run has it. *)
Definition region_run_keeps_invariant_statement : Prop :=
  ∀ (fuel : nat) (rs rs' : region_state),
    region_invariant rs = true ->
    region_run fuel rs = Region_step rs' ->
    region_invariant rs' = true.

(* A symbol that may be evaluated ([value_usable]): one below [rs_base], or
   one that [live_statics] binds. *)
Definition live_symbol (rs : region_state) (s : symbol) : bool :=
  value_usable rs (Value_symbol s).

(* A symbol that may be evaluated and that is in no frame. *)
Definition not_local_symbol (rs : region_state) (s : symbol) : bool :=
  live_symbol rs s && negb (value_local rs (Value_symbol s)).

(* A live value holds only live values: what a symbol is bound to, in a
   frame or in the static environment of the state, holds only symbols that
   may be evaluated. *)
Definition live_holds_live_statement : Prop :=
  ∀ (rs : region_state) (s : symbol)
    (allocated : statically_allocated_value),
    region_invariant rs = true ->
    lookup s (static_values (live_statics rs)) = Some allocated ->
    allocated_holds (live_symbol rs) allocated = true.

(* A heap value holds nothing local: what the static environment of the
   state binds a symbol to holds no symbol of a frame, and none that is
   gone. *)
Definition heap_holds_no_local_statement : Prop :=
  ∀ (rs : region_state) (s : symbol)
    (allocated : statically_allocated_value),
    region_invariant rs = true ->
    lookup s (static_values (state_statics (rs_state rs))) = Some allocated ->
    allocated_holds (not_local_symbol rs) allocated = true.

(* The same of a value of a variable that is not a symbol. *)
Definition kept_holds_no_local_statement : Prop :=
  ∀ (rs : region_state) (x : variable) (v : value),
    region_invariant rs = true ->
    lookup x (state_vars (rs_state rs)) = Some v ->
    value_kept (not_local_symbol rs) v = true.

(* The state at which a run exits has the invariant, and each value that it
   exits with is a symbol, or a value that is not a symbol and holds only
   symbols that may be evaluated. *)
Definition exit_values_kept_statement : Prop :=
  ∀ (fuel : nat) (rs rs' : region_state) (k : continuation)
    (vs : list value),
    region_invariant rs = true ->
    region_run fuel rs = Region_exit k vs rs' ->
    region_invariant rs' = true
    ∧ forallb (value_kept (live_symbol rs')) vs = true.

(* What is gone stays gone over a run: from a state that has the
   invariant, a symbol that is [gone] is gone in every state that a run
   comes to. *)
Definition gone_stays_gone_run_statement : Prop :=
  ∀ (fuel : nat) (rs rs' : region_state) (s : symbol),
    region_invariant rs = true ->
    region_run fuel rs = Region_step rs' ->
    gone rs s ->
    gone rs' s.

(* The state that a run starts in has no poison constant of the kind
   [Region], if the term and the static environment that it is run in
   have none. *)
Definition no_poison_initial_statement : Prop :=
  ∀ (e : expr) (statics : static_env) (base : symbol),
    no_region_poison e = true ->
    statics_no_region_poison statics = true ->
    no_poison (initial_region_state e statics base) = true.

(* A step keeps it, and so does a run. *)
Definition region_step_keeps_no_poison_statement : Prop :=
  ∀ rs rs' : region_state,
    no_poison rs = true ->
    region_step rs = Region_step rs' ->
    no_poison rs' = true.

Definition region_run_keeps_no_poison_statement : Prop :=
  ∀ (fuel : nat) (rs rs' : region_state),
    no_poison rs = true ->
    region_run fuel rs = Region_step rs' ->
    no_poison rs' = true.

(* In a state that passes [no_poison], a simple that is not the poison
   constant of the kind [Region] and whose value may be evaluated has a
   value that is not of that kind. *)
Definition usable_not_region_statement : Prop :=
  ∀ (rs : region_state) (s : simple) (v : value),
    no_poison rs = true ->
    simple_no_region_poison s = true ->
    eval_simple (state_vars (rs_state rs)) s = Some v ->
    value_usable rs v = true ->
    kind_of_value v <> Region.

(* ======================================================================== *)
(* What the invariant says of cells                                         *)
(* ======================================================================== *)

(* A cell that is dead stays dead after a step: its mark does not come
   back. *)
Definition dead_cell_stays_dead_statement : Prop :=
  ∀ (rs rs' : region_state) (l : location),
    region_invariant rs = true ->
    region_step rs = Region_step rs' ->
    cell_dead rs l = true ->
    cell_dead rs' l = true.

(* Each field or array element of a cell that is not dead may be
   evaluated. *)
Definition live_cell_holds_usable_statement : Prop :=
  ∀ (rs : region_state) (l : location) (c : cell) (v : value),
    region_invariant rs = true ->
    lookup l (state_heap (rs_state rs)) = Some c ->
    cell_dead rs l = false ->
    v ∈ values_of_cell c ->
    value_usable rs v = true.

(* A cell of the heap, one that no local allocation made in a frame, holds
   nothing local at any depth, but in what a partial application holds
   directly. *)
Definition heap_cell_holds_no_local_statement : Prop :=
  ∀ (rs : region_state) (l : location) (c : cell) (v : value),
    region_invariant rs = true ->
    lookup l (state_heap (rs_state rs)) = Some c ->
    lookup l (rs_cells rs) = None ->
    v ∈ values_of_cell c ->
    value_holds_heap rs v = true.
