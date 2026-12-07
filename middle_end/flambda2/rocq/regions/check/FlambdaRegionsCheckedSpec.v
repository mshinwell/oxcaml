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

(* A property kept along the run of a term that passes the check of regions.
   With it, such a run from its first state, under [region_names_fresh]
   (FlambdaRegionsCheckSpec.v), is proved to stop without a step only
   where [step] has none.

   This file is to be reviewed: all of it. It adds nothing to the
   machine and nothing to the check. FlambdaRegionsCheckedProofs.v
   proves the five statements at the end.

   [state_checked] is a property of a state of the machine of regions
   ([region_step], FlambdaRegionsSpec.v), given a certificate and the
   code of the term; its definition lists what it asks. The first state
   of a run of a checked term has it, under [region_names_fresh]
   ([checked_initial_statement]); a step keeps it
   ([region_step_keeps_checked_statement]); and a state that has it
   stops without a step only where [step] has none
   ([checked_fault_statement]). The three give
   FlambdaRegionsCheckSpec.region_check_fault_statement. The other two,
   [checked_reads_live_statement] and [checked_regions_given_statement],
   are what FlambdaRegionsCheckSoundSpec.v needs of the states of a run.

   The machine draws its symbols upwards from a counter ([rs_next]). Each
   frame has a mark, the symbol drawn when its region opened, and the
   frames are in the order of their marks ([frames_ordered]). So a symbol
   bound in a frame below that of the mark [m] is one bound in a frame
   and drawn before [m], and the end of a region whose mark is [m] frees
   nothing drawn before [m]. A bound on what a value reaches is
   therefore a symbol ([value_within]). The README.md of
   middle_end/flambda2/rocq/ explains the terms a step and has no step. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaRegionsSpec
  FlambdaRegionsInvariantSpec FlambdaRegionsErasureSpec
  FlambdaRegionsCallsSpec FlambdaRegionsCheckSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec FlambdaSemanticsLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* What a value reaches                                                     *)
(* ======================================================================== *)

(* Every symbol that a value reaches without reading the static
   environment passes [ok]: the value itself and the symbols in its
   fields, elements and value slots, including the callee and the
   arguments of a partial application, however deep. *)
Fixpoint value_all (ok : symbol -> bool) (v : value) : bool :=
  match v with
  | Value_const _ | Value_boxed_number _ | Value_location _ => true
  | Value_closure _ value_slots | Value_closure_of_set _ _ value_slots =>
    forallb (fun '(_, v) => value_all ok v) value_slots
  | Value_symbol s => ok s
  | Value_block _ fields => forallb (value_all ok) fields
  | Value_immutable_array elements => forallb (value_all ok) elements
  | Value_partial_application callee args _ =>
    value_all ok callee && forallb (value_all ok) args
  end.

(* The same, of what a symbol is bound to. *)
Definition allocated_all (ok : symbol -> bool)
    (allocated : statically_allocated_value) : bool :=
  match allocated with
  | Static_closure _ value_slots =>
    forallb (fun '(_, v) => value_all ok v) value_slots
  | Static_closure_of_set _ closure_symbols _ value_slots =>
    forallb (fun '(_, s) => ok s) closure_symbols
    && forallb (fun '(_, v) => value_all ok v) value_slots
  | Static_block _ fields => forallb (value_all ok) fields
  | Static_boxed_number contents => value_all ok contents
  | Static_string _ | Static_imported _ => true
  | Static_immutable_array elements => forallb (value_all ok) elements
  end.

(* The same of locations: every location that a value reaches without
   reading the heap or the static environment is one of [ok]. *)
Fixpoint value_all_cells (ok : location -> bool) (v : value) : bool :=
  match v with
  | Value_const _ | Value_boxed_number _ | Value_symbol _ => true
  | Value_closure _ value_slots | Value_closure_of_set _ _ value_slots =>
    forallb (fun '(_, v) => value_all_cells ok v) value_slots
  | Value_location l => ok l
  | Value_block _ fields => forallb (value_all_cells ok) fields
  | Value_immutable_array elements => forallb (value_all_cells ok) elements
  | Value_partial_application callee args _ =>
    value_all_cells ok callee && forallb (value_all_cells ok) args
  end.

(* A symbol drawn before the bound; with no bound, any symbol. *)
Definition before (stop : option symbol) (s : symbol) : bool :=
  match stop with
  | Some m => Pos.ltb s m
  | None => true
  end.

(* A symbol within a bound: of the heap, or bound in a frame and drawn
   before the bound. With no bound it is a symbol that may be
   evaluated (FlambdaRegionsInvariantSpec.live_symbol), in a state
   that has the invariant. *)
Definition symbol_within (rs : region_state) (stop : option symbol)
    (s : symbol) : bool :=
  heap_symbol rs s || (local_in (rs_frames rs) s && before stop s).

(* A location within a bound: of the heap, or of a cell that a local
   allocation made in a frame that is on the stack and whose mark was
   drawn before the bound. A location is placed by the mark of its
   frame, not by its own number. *)
Definition cell_within (rs : region_state) (stop : option symbol)
    (l : location) : bool :=
  heap_location rs l
  || match lookup l (rs_cells rs) with
     | Some m => on_stack m (rs_frames rs) && before stop m
     | None => false
     end.

(* A value within a bound: every symbol and every location that it
   reaches is within the bound. *)
Definition value_within (rs : region_state) (stop : option symbol)
    (v : value) : bool :=
  value_all (symbol_within rs stop) v
  && value_all_cells (cell_within rs stop) v.

(* A value that lives for ever: it reaches symbols and locations of
   the heap only. *)
Definition value_for_ever (rs : region_state) (v : value) : bool :=
  value_all (heap_symbol rs) v && value_all_cells (heap_location rs) v.

(* ======================================================================== *)
(* The open regions and their marks                                         *)
(* ======================================================================== *)

(* The marks of the open regions, newest first: what their variables
   are bound to. [None] if one is not bound to a symbol. *)
Fixpoint open_marks (vars : env) (opens : list variable)
    : option (list mark) :=
  match opens with
  | [] => Some []
  | r :: opens =>
    match lookup r vars with
    | Some (Value_symbol m) =>
      let* ms := open_marks vars opens in
      Some (m :: ms)
    | _ => None
    end
  end.

(* The marks decrease: each was drawn after those that follow it. *)
Fixpoint marks_decrease (ms : list mark) : bool :=
  match ms with
  | [] => true
  | m :: ms' =>
    match ms' with
    | [] => true
    | m' :: _ => Pos.ltb m' m
    end
    && marks_decrease ms'
  end.

(* The marks are on the stack, and decrease. *)
Definition marks_placed (frames : list frame) (ms : list mark) : bool :=
  forallb (fun m => on_stack m frames) ms && marks_decrease ms.

(* The mark of the open region [r], and its bound: the mark of the open
   region above it, or [above] for the newest. [None] if [r] is not
   open. *)
Fixpoint region_place (opens : list variable) (ms : list mark)
    (above : option symbol) (r : variable) : option (mark * option symbol) :=
  match opens, ms with
  | x :: opens, m :: ms =>
    if Pos.eqb x r then Some (m, above) else region_place opens ms (Some m) r
  | _, _ => None
  end.

(* The mark of the oldest open region. *)
Fixpoint lowest (ms : list mark) : option mark :=
  match ms with
  | [] => None
  | [m] => Some m
  | _ :: ms => lowest ms
  end.

(* The bound of what lives as long as the code: the mark of its oldest
   open region, [above] if it has none. *)
Definition caller_bound (ms : list mark) (above : option symbol)
    : option symbol :=
  match lowest ms with
  | Some m => Some m
  | None => above
  end.

(* What a lifetime says of a value, with the open regions [opens] at the
   marks [ms], newest first, and [above] the bound of the newest region.
   [Forever]: the value lives for ever. [Of_region r]: the value is
   within the bound of [r] if the mark of [r] is on the stack, and
   otherwise there is no condition on the value. [Of_caller]: it is
   within the mark of the oldest open region, or [above] if none is
   open. [Gone], or a region that is not open: no condition on the
   value. *)
Definition lifetime_holds (rs : region_state) (opens : list variable)
    (ms : list mark) (above : option symbol) (l : lifetime) (v : value)
    : Prop :=
  match l with
  | Forever => value_for_ever rs v = true
  | Of_caller => value_within rs (caller_bound ms above) v = true
  | Of_region r =>
    match region_place opens ms above r with
    | Some (m, stop) =>
      on_stack m (rs_frames rs) = true -> value_within rs stop v = true
    | None => True
    end
  | Gone => True
  end.

(* What a lifetime says of what is read from a value: of a location,
   the lifetime holds of every value in the cell at it; of any other
   value, of the value itself, as what is read from it is a part of it
   or is bound in a frame that lives as long ([frames_deep]). *)
Definition contents_hold (rs : region_state) (opens : list variable)
    (ms : list mark) (above : option symbol) (l : lifetime) (v : value)
    : Prop :=
  match v with
  | Value_location loc =>
    ∀ (c : cell) (w : value),
      lookup loc (state_heap (rs_state rs)) = Some c ->
      In w (values_of_cell c) ->
      lifetime_holds rs opens ms above l w
  | _ => lifetime_holds rs opens ms above l v
  end.

(* Equality of lifetimes. *)
Definition lifetime_eqb (l l' : lifetime) : bool :=
  match l, l' with
  | Forever, Forever | Of_caller, Of_caller | Gone, Gone => true
  | Of_region r, Of_region r' => Pos.eqb r r'
  | _, _ => false
  end.

(* [l] lasts at least as long as [l']: [shorter] of the two is [l']. *)
Definition lasts (open : list variable) (l l' : lifetime) : bool :=
  lifetime_eqb (shorter open l l') l'.

(* ======================================================================== *)
(* The state that runs                                                      *)
(* ======================================================================== *)

(* A state of the check is in scope: its open regions, and every region
   that the lifetime of a variable names, are variables of regions.
   Without this, a variable whose lifetime names a variable that is not
   yet a region could become usable in a handler that takes a parameter
   of that name as a region. *)
Definition check_state_scoped (cs : check_state) : bool :=
  all_among (cs_open cs) (cs_regions cs)
  && forallb
       (fun '(_, l) =>
          match l with
          | Of_region r => among r (cs_regions cs)
          | Forever | Of_caller | Gone => true
          end)
       (cs_env cs ++ cs_contents cs).

(* The state of the check describes the state that runs: it is in
   scope, its open regions are bound to marks that are on the stack and
   decrease, and for each bound variable the value satisfies its
   lifetime if [cs_env] records one. Its contents satisfy
   [contents_hold] if [cs_contents] records a lifetime for them. *)
Definition running_checked (rs : region_state) (cs : check_state)
    (ms : list mark) : Prop :=
  open_marks (state_vars (rs_state rs)) (cs_open cs) = Some ms
  ∧ marks_placed (rs_frames rs) ms = true
  ∧ check_state_scoped cs = true
  ∧ (∀ (x : variable) (l : lifetime) (v : value),
       lookup x (cs_env cs) = Some l ->
       lookup x (state_vars (rs_state rs)) = Some v ->
       lifetime_holds rs (cs_open cs) ms None l v)
  ∧ ∀ (x : variable) (l : lifetime) (v : value),
      lookup x (cs_contents cs) = Some l ->
      lookup x (state_vars (rs_state rs)) = Some v ->
      contents_hold rs (cs_open cs) ms None l v.

(* ======================================================================== *)
(* Who may apply a continuation, and who called                             *)
(* ======================================================================== *)

(* The variables, the variables of regions, the marks of the open
   regions and the counter of the state that may apply a continuation.
   The machine has no stack of calls: the callers are what the
   continuations hold. *)
Record user : Type := User {
  u_vars : env;
  u_regions : list variable;
  u_marks : list mark;
  u_limit : symbol
}.

Definition running_user (rs : region_state) (cs : check_state)
    (ms : list mark) : user :=
  User (state_vars (rs_state rs)) (cs_regions cs) ms (rs_next rs).

(* A caller, as it was at the call: the state of the check, the
   variables, the marks of the open regions and the counter. *)
Record caller : Type := Caller {
  caller_check : check_state;
  caller_vars : env;
  caller_marks : list mark;
  caller_next : symbol
}.

Definition caller_user (a : caller) : user :=
  User (caller_vars a) (cs_regions (caller_check a)) (caller_marks a)
    (caller_next a).

(* The caller of the code that the user runs. Its open regions were
   bound to its marks, which are still on the stack and were drawn
   before the call, and every mark of the user was drawn after it: code
   is given no region, so it can end none of its caller's. *)
Definition called_from (rs : region_state) (u : user) (a : caller) : Prop :=
  open_marks (caller_vars a) (cs_open (caller_check a))
  = Some (caller_marks a)
  ∧ marks_placed (rs_frames rs) (caller_marks a) = true
  ∧ all_among (cs_open (caller_check a)) (cs_regions (caller_check a)) = true
  ∧ forallb (fun m => Pos.ltb m (caller_next a)) (caller_marks a) = true
  ∧ Pos.leb (caller_next a) (u_limit u) = true
  ∧ forallb (fun m => Pos.leb (caller_next a) m) (u_marks u) = true.

(* A value that the caller gave at the call, and that a continuation
   has held since: the caller may use a value of its lifetime
   ([lifetime_usable]), and the value is as the lifetime says there, with
   the counter at the call as the bound. *)
Definition caller_holds (rs : region_state) (a : caller) (l : lifetime)
    (v : value) : Prop :=
  lifetime_usable (caller_check a) l = true
  ∧ lifetime_holds rs (cs_open (caller_check a)) (caller_marks a)
      (Some (caller_next a)) l v.

(* ======================================================================== *)
(* The continuations                                                        *)
(* ======================================================================== *)

Section Checked.

Variable cert : certificate.

Variable codes : list (code_id * code).

(* A closure of handlers was made in the state [cs] of the check, whose
   open regions were at the marks [ms], when the counter was [next];
   [base] are the entries of the continuations that the closure holds,
   and [recursive] its recursive group, whose entries come first. Among
   other things, the handlers of the group pass the check in [cs], which
   is in scope; the variables of the closure are as their lifetimes say,
   with [next] as the bound of the newest region; every mark of the user
   drawn before [next] is one of [ms], so an end of a region by the user
   frees nothing that the closure counts on; and the variables of
   regions of [cs] are bound for the user as in the closure. *)
Definition made_at (rs : region_state) (u : user) (vars : env)
    (recursive : list (continuation * continuation_handler))
    (cs : check_state) (base : list (continuation * cont_entry))
    (ms : list mark) (next : symbol) : Prop :=
  cs_conts cs
  = map (fun '(k, h) => (k, cont_entry_of cert k h)) recursive ++ base
  ∧ forallb (fun '(k, h) => check_handler cert codes cs k h) recursive = true
  ∧ (∀ (k : continuation) (h : continuation_handler),
       In (k, h) recursive -> incl (code_of_handler h) codes)
  ∧ check_state_scoped cs = true
  ∧ open_marks vars (cs_open cs) = Some ms
  ∧ marks_decrease ms = true
  ∧ forallb (fun m => Pos.ltb m next) ms = true
  ∧ Pos.leb next (u_limit u) = true
  (* What the closure holds. *)
  ∧ (∀ (x : variable) (l : lifetime) (v : value),
       lookup x (cs_env cs) = Some l ->
       lookup x vars = Some v ->
       lifetime_holds rs (cs_open cs) ms (Some next) l v)
  (* What is read from what the closure holds. *)
  ∧ (∀ (x : variable) (l : lifetime) (v : value),
       lookup x (cs_contents cs) = Some l ->
       lookup x vars = Some v ->
       contents_hold rs (cs_open cs) ms (Some next) l v)
  (* The marks of the user that were drawn before the closure was
     made. *)
  ∧ (∀ m : mark, In m (u_marks u) -> Pos.ltb m next = true -> In m ms)
  (* The variables of regions. *)
  ∧ (∀ r : variable,
       among r (cs_regions cs) = true ->
       lookup r (u_vars u) = lookup r vars ∧ among r (u_regions u) = true).

(* A continuation is as its entry says, to a user ([cont_ok]); what a
   caller gave as the return continuation takes one value of a lifetime
   of the caller ([ret_ok]); what it gave as the exception continuation
   takes the exception ([raise_ok]). Nothing is asked of a continuation
   whose entry is [Unreachable]. *)
Inductive cont_ok (rs : region_state)
    : user -> cont_entry -> cont_value -> Prop :=
  | Ok_handler (u : user) (params : list variable)
      (metadata : handler_metadata) (handler : expr) (entry : handler_entry)
      (vars : env) (conts : cont_env)
      (recursive : list (continuation * continuation_handler))
      (cs : check_state) (base : list (continuation * cont_entry))
      (ms : list mark) (next : symbol) :
    made_at rs u vars recursive cs base ms next ->
    entry_fits cs params (hm_params_kinds metadata) entry = true ->
    check_expr cert codes
      (handler_state cs params (hm_params_kinds metadata) entry) handler
    = true ->
    incl (code_of_expr handler) codes ->
    (∀ (k : continuation) (ce : cont_entry),
       lookup k base = Some ce ->
       cont_ok rs (User vars (cs_regions cs) ms next) ce (resolve k conts)) ->
    (∀ k : continuation, lookup k base = None -> lookup k conts = None) ->
    cont_ok rs u (To_handler params (hm_params_kinds metadata) entry)
      (Closure (Handler params metadata handler) vars conts recursive)
  | Ok_unreachable (u : user) (c : cont_value) : cont_ok rs u Unreachable c
  | Ok_return (u : user) (may_be_local : bool) (a : caller) (c : cont_value) :
    called_from rs u a ->
    ret_ok rs a
      (if may_be_local then newest_lifetime (caller_check a) else Forever) c ->
    cont_ok rs u (To_return may_be_local) c
  | Ok_raise (u : user) (a : caller) (c : cont_value) :
    called_from rs u a ->
    raise_ok rs a c ->
    cont_ok rs u To_raise c
with ret_ok (rs : region_state) : caller -> lifetime -> cont_value -> Prop :=
  (* A continuation of the caller that the check let a result of the
     lifetime [l] go to. *)
  | Ret_to (a : caller) (l : lifetime) (k : continuation) (c : cont_value) :
    jump_result (caller_check a) k l = true ->
    (∀ ce : cont_entry,
       lookup k (cs_conts (caller_check a)) = Some ce ->
       cont_ok rs (caller_user a) ce c) ->
    (lookup k (cs_conts (caller_check a)) = None -> c = Outer k) ->
    ret_ok rs a l c
  (* What is left of an application with too many arguments: the value
     that it is given is called with the arguments that remain. *)
  | Ret_over (a : caller) (l l' : lifetime) (ls : list lifetime)
      (remaining : list value) (remaining_arity return_arity : arity)
      (return_to exn_to : cont_value) :
    Forall2 (caller_holds rs a) ls remaining ->
    unknown_call cert codes (caller_check a) l ls (length remaining_arity)
    = Some l' ->
    ret_ok rs a l' return_to ->
    raise_ok rs a exn_to ->
    ret_ok rs a l
      (Over_application remaining remaining_arity return_arity return_to
         exn_to)
  (* What the return continuation of the code called stands for: the
     continuation that the call returns to, with the kinds of the
     return arity of the call (FlambdaSemanticsCallSpec.call_code). *)
  | Ret_at (a : caller) (l : lifetime) (kinds : list flambda_kind)
      (return_to : cont_value) :
    ret_ok rs a l return_to ->
    ret_ok rs a l (Return_at kinds return_to)
  (* What takes a value of a lifetime takes one that lasts longer. *)
  | Ret_longer (a : caller) (l l' : lifetime) (c : cont_value) :
    lasts (cs_open (caller_check a)) l l' = true ->
    ret_ok rs a l' c ->
    ret_ok rs a l c
with raise_ok (rs : region_state) : caller -> cont_value -> Prop :=
  (* A continuation of the caller, with the values of the extra
     arguments of the call, that the check let the exception and the
     extra arguments go to. The values are those that the simples had
     in the caller: where the continuation takes one of them at a
     parameter that is a region, it is given the mark of the region. *)
  | Raise_to (a : caller) (k : continuation) (simples : list simple)
      (extra : list value) (c : cont_value) :
    eval_simples (caller_vars a) simples = Some extra ->
    Forall2
      (fun s v => caller_holds rs a (lifetime_of (caller_check a) s) v)
      simples extra ->
    jump (caller_check a) k
      ((None, Forever)
       :: map (fun s => (Some s, lifetime_of (caller_check a) s)) simples)
    = true ->
    (∀ ce : cont_entry,
       lookup k (cs_conts (caller_check a)) = Some ce ->
       cont_ok rs (caller_user a) ce c) ->
    (lookup k (cs_conts (caller_check a)) = None -> c = Outer k) ->
    raise_ok rs a (with_extra_args c extra).

(* The continuations of a state are as the entries say, and a
   continuation with no entry is bound to nothing. *)
Definition conts_checked (rs : region_state) (u : user)
    (entries : list (continuation * cont_entry)) (conts : cont_env) : Prop :=
  (∀ (k : continuation) (ce : cont_entry),
     lookup k entries = Some ce -> cont_ok rs u ce (resolve k conts))
  ∧ (∀ k : continuation, lookup k entries = None -> lookup k conts = None).

(* ======================================================================== *)
(* The code, the closures and the partial applications                      *)
(* ======================================================================== *)

(* No code id is bound twice in [codes], and every piece of code that
   the static environment of the state binds is in [codes] and passes
   the check. [state_checked] asks that the code that the expression of
   the state binds is in [codes] too. *)
Definition code_checked (rs : region_state) : Prop :=
  distinct (map fst codes) = true
  ∧ ∀ (id : code_id) (c : code),
      lookup id (static_code (state_statics (rs_state rs))) = Some c ->
      lookup id codes = Some c ∧ check_code cert codes id c = true.

(* A closure that a frame binds is of code whose closures may be
   local. *)
Definition local_closures_fit (rs : region_state) : bool :=
  forallb
    (fun '(_, allocated) =>
       match allocated with
       | Static_closure code _ => closure_may_be_local cert code
       | Static_closure_of_set _ _ function_decls _ =>
         forallb (fun '(_, code) => closure_may_be_local cert code)
           function_decls
       | _ => true
       end)
    (live_locals (rs_frames rs)).

(* What each frame binds reaches symbols of the heap, of that frame or
   of a frame below it. The newest frame is first. *)
Fixpoint frames_deep (rs : region_state) (frames : list frame) : bool :=
  match frames with
  | [] => true
  | f :: below =>
    forallb
      (fun '(_, allocated) =>
         allocated_all (fun s => heap_symbol rs s || local_in (f :: below) s)
           allocated)
      (frame_locals f)
    && frames_deep rs below
  end.

(* What the static environment of the state binds reaches symbols of
   the heap. *)
Definition statics_deep (rs : region_state) : bool :=
  forallb (fun '(_, allocated) => allocated_all (heap_symbol rs) allocated)
    (static_values (state_statics (rs_state rs))).

(* The same of locations and of the cells of the heap. What each frame
   binds reaches locations of the heap, of that frame or of a frame below
   it; what the static environment binds reaches locations of the heap;
   and each entry of the heap whose cell is not dead reaches symbols and
   locations that live as long as its cell: those of the heap and, of a
   cell that a local allocation made, those of its frame or below. *)
Fixpoint frames_deep_cells (rs : region_state) (frames : list frame) : bool :=
  match frames with
  | [] => true
  | f :: below =>
    forallb
      (fun '(_, allocated) =>
         forallb
           (value_all_cells
              (fun l => heap_location rs l || cell_in rs (f :: below) l))
           (values_of_static allocated))
      (frame_locals f)
    && frames_deep_cells rs below
  end.

Definition cell_deep (rs : region_state) (l : location) (c : cell) : bool :=
  match lookup l (rs_cells rs) with
  | None => forallb (value_for_ever rs) (values_of_cell c)
  | Some m =>
    match frames_from m (rs_frames rs) with
    | Some frames =>
      forallb
        (fun v =>
           value_all (fun s => heap_symbol rs s || local_in frames s) v
           && value_all_cells
                (fun l' => heap_location rs l' || cell_in rs frames l') v)
        (values_of_cell c)
    | None => true
    end
  end.

Definition cells_deep (rs : region_state) : bool :=
  frames_deep_cells rs (rs_frames rs)
  && forallb
       (fun '(_, allocated) =>
          forallb (value_all_cells (heap_location rs))
            (values_of_static allocated))
       (static_values (state_statics (rs_state rs)))
  && forallb (fun '(l, c) => cell_deep rs l c) (state_heap (rs_state rs)).

(* Only a symbol, a location and a partial application carry what is
   local: a value that is none of them reaches symbols of [heap] and
   locations of [heap_cell] only; the callee and the arguments of a
   partial application are such values again. *)
Fixpoint value_plain (heap : symbol -> bool) (heap_cell : location -> bool)
    (v : value) : bool :=
  match v with
  | Value_symbol _ | Value_location _ => true
  | Value_partial_application callee args _ =>
    value_plain heap heap_cell callee
    && forallb (value_plain heap heap_cell) args
  | _ => value_all heap v && value_all_cells heap_cell v
  end.

(* A property of each value that what a symbol is bound to holds
   directly. *)
Definition allocated_values (P : value -> Prop)
    (allocated : statically_allocated_value) : Prop :=
  match allocated with
  | Static_closure _ value_slots | Static_closure_of_set _ _ _ value_slots =>
    Forall (fun binding => P (snd binding)) value_slots
  | Static_block _ fields => Forall P fields
  | Static_boxed_number contents => P contents
  | Static_string _ | Static_imported _ => True
  | Static_immutable_array elements => Forall P elements
  end.

(* A property of every value that the state holds: in a variable; in a
   continuation, as FlambdaSemanticsLawsSpec.conts_values_all goes
   through it; directly in what the static environment and the frames
   bind; and in every entry of the heap, including those that a later
   store hides and those of a dead cell, as a read binds a variable to
   what a cell holds. *)
Definition state_values (P : value -> Prop) (rs : region_state) : Prop :=
  let s := rs_state rs in
  env_values_all P (state_vars s)
  ∧ conts_values_all P (state_conts s)
  ∧ Forall (fun binding => allocated_values P (snd binding))
      (static_values (live_statics rs))
  ∧ Forall (fun binding => Forall P (values_of_cell (snd binding)))
      (state_heap s).

(* Every value that the state holds is a symbol, a location, a partial
   application of such values, or reaches symbols and locations of the
   heap only. It holds because the check allows an allocation on the
   heap only with arguments that live for ever. *)
Definition values_plain (rs : region_state) : Prop :=
  state_values
    (fun v => value_plain (heap_symbol rs) (heap_location rs) v = true) rs.

(* The arguments that a partial application keeps against the
   parameters of its code: one that is not of the heap is at a
   parameter that may be given a local value. *)
Fixpoint values_fit (rs : region_state) (flags : list bool)
    (args : list value) : bool :=
  match args with
  | [] => true
  | v :: args =>
    match flags with
    | [] => false
    | flag :: flags =>
      (value_for_ever rs v || flag) && values_fit rs flags args
    end
  end.

(* The test of a partial application. If its callee is a closure whose
   code the check was given and the certificate has an entry for, the
   code is not tupled, the arity of what is kept is shorter than that of
   its parameters, and it lives for ever or the certificate lets a
   partial application keep a local value at the parameters that may be
   given one ([values_fit]). A callee that is a symbol bound to no
   closure must have been drawn by the machine: a symbol of the term
   could be bound later by a [Let_static]. Nothing else is asked. *)
Definition pap_fits (rs : region_state) (callee : value) (args : list value)
    (args_arity : arity) : bool :=
  match closure_of (live_statics rs) callee with
  | Some (id, _) =>
    match lookup id codes, lookup id (cert_code cert) with
    | Some c, Some entry =>
      negb (code_is_tupled c)
      && (length args_arity <? length (code_params_arity c))
      && ((value_for_ever rs callee && forallb (value_for_ever rs) args)
          || (cert_partial_local cert
              && values_fit rs (ce_params_local entry) args))
    | _, _ => true
    end
  | None =>
    match callee with
    | Value_symbol s => drawn rs s
    | _ => true
    end
  end.

(* Every partial application in a value passes [ok], however deep. *)
Fixpoint value_paps (ok : value -> list value -> arity -> bool) (v : value)
    : bool :=
  match v with
  | Value_const _ | Value_boxed_number _ | Value_location _
  | Value_symbol _ =>
    true
  | Value_closure _ value_slots | Value_closure_of_set _ _ value_slots =>
    forallb (fun '(_, v) => value_paps ok v) value_slots
  | Value_block _ fields => forallb (value_paps ok) fields
  | Value_immutable_array elements => forallb (value_paps ok) elements
  | Value_partial_application callee args args_arity =>
    ok callee args args_arity
    && value_paps ok callee
    && forallb (value_paps ok) args
  end.

(* Every partial application that the state holds passes [pap_fits].
   The first state holds none
   (FlambdaRegionsCheckSpec.statics_no_partial). *)
Definition paps_fit (rs : region_state) : Prop :=
  state_values (fun v => value_paps (pap_fits rs) v = true) rs.

(* ======================================================================== *)
(* The property                                                             *)
(* ======================================================================== *)

(* The property: the invariant of the machine, the order of its frames,
   the conditions above, and a state of the check under which the
   expression passes, whose code is in [codes], and which describes the
   variables ([running_checked]) and continuations ([conts_checked]). *)
Definition state_checked (rs : region_state) : Prop :=
  region_invariant rs = true
  ∧ frames_ordered rs = true
  ∧ code_checked rs
  ∧ local_closures_fit rs = true
  ∧ frames_deep rs (rs_frames rs) = true
  ∧ statics_deep rs = true
  ∧ values_plain rs
  ∧ paps_fit rs
  ∧ cells_deep rs = true
  ∧ ∃ (cs : check_state) (ms : list mark),
      check_expr cert codes cs (state_expr (rs_state rs)) = true
      ∧ incl (code_of_expr (state_expr (rs_state rs))) codes
      ∧ running_checked rs cs ms
      ∧ conts_checked rs (running_user rs cs ms) (cs_conts cs)
          (state_conts (rs_state rs)).

End Checked.

(* ======================================================================== *)
(* What a step reads                                                        *)
(* ======================================================================== *)

(* The simples that a step evaluates: one at the place of a region has
   for its value a mark that is on the stack; the value of any other
   reaches only symbols that may be evaluated. *)
Fixpoint simples_live (rs : region_state) (simples : list simple)
    (places : list bool) : bool :=
  match simples with
  | [] => true
  | s :: simples =>
    (if hd false places then simple_open_mark rs s
     else
       match eval_simple (state_vars (rs_state rs)) s with
       | Some v => value_all (live_symbol rs) v
       | None => true
       end)
    && simples_live rs simples (tl places)
  end.

(* The continuations that the step of a state may apply: the one that an
   [Apply_cont] names, and the return continuation of an [Apply], which
   the step of the call applies where the call makes a partial
   application. *)
Definition head_conts (rs : region_state) : list cont_value :=
  let s := rs_state rs in
  match state_expr s with
  | Apply ap => [resolve (ap_continuation ap) (state_conts s)]
  | Apply_cont ac => [resolve (ac_continuation ac) (state_conts s)]
  | _ => []
  end.

(* The values that applying a continuation passes on, or calls with:
   its extra arguments; the arguments that remain of an application with
   too many, and then the values that the continuation it returns to
   passes on; and, through [Return_at], those of the continuation that
   the call returns to. FlambdaSemanticsApplyContSpec.apply_cont_value goes down
   the same way. *)
Fixpoint cont_spine_values (c : cont_value) : list value :=
  match c with
  | Closure _ _ _ _ | Outer _ => []
  | Extra_args c extra => extra ++ cont_spine_values c
  | Over_application remaining _ _ return_to _ =>
    remaining ++ cont_spine_values return_to
  | Return_at _ return_to => cont_spine_values return_to
  end.

(* What is asked of the region arguments and of the symbols that a step
   reads. The simples of the head pass [simples_live]; what the static
   environment and the frames bind reaches only symbols that may be
   evaluated; and so do the values that the step passes on from a
   continuation that it applies ([cont_spine_values]). Nothing is asked
   of a location, which may be that of a dead cell:
   FlambdaRegionsErasureSpec.value_erased relates a location to itself
   only, whether or not its cell is dead. *)
Definition reads_live (rs : region_state) : Prop :=
  let s := rs_state rs in
  simples_live rs (evaluated_simples (state_expr s)) (region_places rs) = true
  ∧ forallb
      (fun '(_, allocated) => allocated_all (live_symbol rs) allocated)
      (static_values (live_statics rs))
    = true
  ∧ forallb (value_all (live_symbol rs))
      (flat_map cont_spine_values (head_conts rs))
    = true.

(* ======================================================================== *)
(* The regions that a jump gives                                            *)
(* ======================================================================== *)

(* Where the expression applies a continuation that the machine finds
   bound to a handler, every [Region] among the kinds of the handler is
   at a place where the handler has a parameter and the [Apply_cont] has
   an argument. Otherwise the handler has no step here, as its kinds,
   parameters and arguments are not as many, but may have one once the
   regions are dropped (FlambdaRegionsSpec.erase). Nothing is asked of a
   continuation that is not bound to a handler: none is given a region
   (FlambdaRegionsSpec.region_places). *)
Definition regions_given (rs : region_state) : bool :=
  let s := rs_state rs in
  match state_expr s with
  | Apply_cont ac =>
    match resolve (ac_continuation ac) (state_conts s) with
    | Closure (Handler params metadata handler) _ _ _ =>
      let places := region_params (Handler params metadata handler) in
      forallb negb (skipn (length (ac_args ac)) places)
      && forallb negb (skipn (length params) places)
    | Outer _ | Extra_args _ _ | Over_application _ _ _ _ _
    | Return_at _ _ =>
      true
    end
  | _ => true
  end.

(* ======================================================================== *)
(* Statements                                                               *)
(* ======================================================================== *)

(* The first state of a run of a term that passes the check has the
   property, with the code of the static environment and of the term,
   if the symbols that the machine draws from [base] are none of the
   term or of the static environment, and the static environment holds
   no location ([region_names_fresh]). *)
Definition checked_initial_statement : Prop :=
  ∀ (cert : certificate) (statics : static_env) (base : symbol) (e : expr),
    region_check cert statics e = true ->
    region_names_fresh base e statics = true ->
    state_checked cert (all_code statics e)
      (initial_region_state e statics base).

(* A step of the machine of regions keeps the property. *)
Definition region_step_keeps_checked_statement : Prop :=
  ∀ (cert : certificate) (codes : list (code_id * code))
    (rs rs' : region_state),
    state_checked cert codes rs ->
    region_step rs = Region_step rs' ->
    state_checked cert codes rs'.

(* A state that has the property stops without a step only where [step]
   has none: not for decisions D45, D46 or D47, not for a store of a
   value that does not live as long as the cell (decision D54), not for
   a region used as a value, and not at a primitive of regions that is
   not as the conversion makes it. The machine does not stop at a region
   left open (decision D48). *)
Definition checked_fault_statement : Prop :=
  ∀ (cert : certificate) (codes : list (code_id * code)) (rs : region_state)
    (fault : region_fault),
    state_checked cert codes rs ->
    region_step rs = Region_undefined fault ->
    fault = No_plain_step.

(* A state that has the property satisfies [reads_live]. *)
Definition checked_reads_live_statement : Prop :=
  ∀ (cert : certificate) (codes : list (code_id * code)) (rs : region_state),
    state_checked cert codes rs -> reads_live rs.

(* In a state that has the property, a jump to a handler gives every
   [Region] among the kinds of the handler a parameter and an argument
   ([regions_given]). *)
Definition checked_regions_given_statement : Prop :=
  ∀ (cert : certificate) (codes : list (code_id * code)) (rs : region_state),
    state_checked cert codes rs -> regions_given rs = true.
