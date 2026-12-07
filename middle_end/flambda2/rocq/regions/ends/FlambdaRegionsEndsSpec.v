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

(* A second check of the regions of a term, about their ends: [ends_check].

   FlambdaRegionsCheckSpec.region_check lets a jump forget an open region
   (decision D48). [ends_check], with the same certificate, refuses a plain
   region, one not of a [try], that is open where the return continuation
   of code or of the unit is applied, or that a jump to a handler forgets,
   unless the handler is entered stale ([enters_stale]) with the oldest of
   the open regions. A stale handler may find above its regions frames that
   a raise left or a jump out of several regions at once
   (from_lambda/lambda_to_flambda.ml, the case of [Lregion]); it may not
   begin a region or return until it ends one (decision D55).

   The statements, built on the property [state_ends] of states:
   - [ends_initial_statement]: the first state of a term that passes has it.
   - [ends_code_entry_statement]: so does code on entry, under premises.
   - [region_step_keeps_ends_statement]: a step keeps it.
   - [ends_exit_statement]: an exit through [ret] leaves no new plain frame.
   - [ends_own_end_statement]: with the option, a step from a state that is
     not stale pops no plain frame but that of the region that it ends.
   - [ends_unit_exit_statement]: where a term that passes exits through
     [ret], no plain frame is left.
   - [validated_and_ends_statement]: under the validation premises, if the
     term after passes both checks, a return of the term before through
     [ret] gives a return through [ret] with no plain frame in the term after.
   - [ends_code_return_statement]: under the code-entry premises, a return
     from the body run on its own preserves the list of plain frame marks.
   middle_end/flambda2/rocq/README.md explains exits and the term after. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaPrimitive
  FlambdaTermLanguage FlambdaCode FlambdaContainerTypesSpec FlambdaValueSpec
  FlambdaSemanticsSpec
  FlambdaImportsSpec FlambdaCompareSpec FlambdaUnusedStaticsSpec
  FlambdaLoopifySpec FlambdaLiftSpec FlambdaValidateSpec
  FlambdaValidateImportsSpec FlambdaRegionsSpec FlambdaRegionsErasureSpec
  FlambdaRegionsCallsSpec FlambdaRegionsCheckSpec FlambdaRegionsCheckedSpec.
Import ListNotations.

(* ======================================================================== *)
(* The state of the check                                                   *)
(* ======================================================================== *)

(* With [eo_own_end], the regions that the check has open above a region
   that is ended must be of a [try], and only an exception handler is
   entered stale. *)
Record ends_options : Type := Ends_options {
  eo_own_end : bool
}.

(* What the check knows of a continuation in scope: a handler, with its
   entry and whether it is entered stale; a handler that the certificate
   has no entry for; the return continuation of code or of the unit; or
   the exception continuation of code or of the unit. *)
Inductive ends_cont : Type :=
  | Ends_handler (params : list variable) (kinds : list flambda_kind)
      (entry : handler_entry) (stale : bool)
  | Ends_unreachable
  | Ends_return
  | Ends_raise.

(* The open regions by their variables, newest first; the variables of
   the regions of a [try] in scope; every variable of a region in scope;
   whether the state is stale, that is, whether frames that no open region
   accounts for may be above the newest open region; the continuations. *)
Record ends_state : Type := Ends_state {
  es_open : list variable;
  es_tries : list variable;
  es_regions : list variable;
  es_stale : bool;
  es_conts : list (continuation * ends_cont)
}.

(* The open regions above [r], [r] not included; all of them if [r] is
   not open. *)
Fixpoint regions_above (r : variable) (open : list variable)
    : list variable :=
  match open with
  | [] => []
  | x :: open => if Pos.eqb x r then [] else x :: regions_above r open
  end.

Fixpoint variables_eqb (xs ys : list variable) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs, y :: ys => Pos.eqb x y && variables_eqb xs ys
  | _, _ => false
  end.

(* Whether [xs] are the last elements of [ys]. *)
Definition oldest_of (xs ys : list variable) : bool :=
  variables_eqb xs (skipn (length ys - length xs) ys).

(* Each parameter of kind [Region] with the region given at it, which
   must be open, as in FlambdaRegionsCheckSpec.region_args. [args] is
   [None] for the values that a call returns, which are not regions. *)
Fixpoint ends_region_args (open : list variable) (params : list variable)
    (kinds : list flambda_kind) (args : option (list simple))
    : option (list (variable * variable)) :=
  match params, kinds with
  | [], [] =>
    match args with
    | Some (_ :: _) => None
    | Some [] | None => Some []
    end
  | p :: params, kind :: kinds =>
    let rest_args :=
      match args with
      | Some (_ :: args) => Some (Some args)
      | Some [] => None
      | None => Some None
      end
    in
    let* rest_args := rest_args in
    let* rest := ends_region_args open params kinds rest_args in
    if kind_eqb kind Region
    then
      match args with
      | Some (Var r :: _) =>
        if among r open then Some ((p, r) :: rest) else None
      | _ => None
      end
    else Some rest
  | _, _ => None
  end.

(* ======================================================================== *)
(* A jump                                                                   *)
(* ======================================================================== *)

(* The regions that a handler is entered with, under their names at the
   jump. *)
Definition entry_at_jump (open : list variable) (params : list variable)
    (kinds : list flambda_kind) (entry : handler_entry)
    (args : option (list simple)) : option (list variable) :=
  let* given := ends_region_args open params kinds args in
  Some (map (region_at_jump given) (he_open entry)).

(* A jump to [k] with the arguments [args], or with what a call returns.
   A jump to a handler passes if the handler is entered stale and is
   entered with the oldest of the open regions, or if the state is not
   stale and the handler is entered with open regions, in their order,
   including every plain one. *)
Definition ends_jump (es : ends_state) (k : continuation)
    (args : option (list simple)) : bool :=
  match lookup k (es_conts es) with
  | None | Some Ends_unreachable => false
  | Some Ends_return =>
    negb (es_stale es)
    && forallb (fun r => among r (es_tries es)) (es_open es)
  | Some Ends_raise => true
  | Some (Ends_handler params kinds entry stale) =>
    match entry_at_jump (es_open es) params kinds entry args with
    | None => false
    | Some named =>
      (stale && oldest_of named (es_open es))
      || (negb (es_stale es)
          && in_order named (es_open es)
          && forallb (fun r => among r (es_tries es) || among r named)
               (es_open es))
    end
  end.

(* The exception continuation of a call, with the extra arguments of the
   call. It passes if it is the exception continuation of the code or of
   the unit, or a handler that is entered stale with the oldest of the
   open regions. The handler is given the exception, which is not a
   region, and then the extra arguments, as in
   FlambdaRegionsCheckSpec.check_expr. *)
Definition ends_raise_to (es : ends_state) (k : continuation)
    (extra : list simple) : bool :=
  match lookup k (es_conts es) with
  | Some Ends_raise => true
  | None | Some Ends_unreachable | Some Ends_return => false
  | Some (Ends_handler params kinds entry stale) =>
    stale
    && match
         entry_at_jump (es_open es) params kinds entry
           (Some (unit_simple :: extra))
       with
       | None => false
       | Some named => oldest_of named (es_open es)
       end
  end.

(* ======================================================================== *)
(* The check of an expression                                               *)
(* ======================================================================== *)

(* Whether [e] ends a region named by a variable before any other
   primitive of regions, passing only through [Let], [Let_set_of_closures]
   and [Let_static]. *)
Fixpoint ends_first (e : expr) : bool :=
  match e with
  | Let _ _ (Prim (Region_primitive p) args) _ =>
    match p, args with
    | (End_region | End_try_region), [Var _] => true
    | _, _ => false
    end
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => ends_first body
  | Let_static _ body => ends_first body
  | _ => false
  end.

(* Whether a handler is entered stale. An exception handler is; without
   the option, so is a handler whose body ends a region first. The
   conversion makes the handler of a [try] end the region of the [try]
   first (from_lambda/lambda_to_flambda.ml), and Simplify removes an end
   of a region that is not used only where it is an [End_region]
   (simplify/simplify_let_expr.ml, Flambda_primitive.is_end_region). *)
Definition enters_stale (opts : ends_options) (h : continuation_handler)
    : bool :=
  match h with
  | Handler _ metadata handler =>
    hm_is_exn_handler metadata
    || (negb (eo_own_end opts) && ends_first handler)
  end.

Definition ends_cont_of (cert : certificate) (opts : ends_options)
    (k : continuation) (h : continuation_handler) : ends_cont :=
  match h, lookup k (cert_handlers cert) with
  | Handler params metadata _, Some entry =>
    Ends_handler params (hm_params_kinds metadata) entry
      (enters_stale opts h)
  | _, None => Ends_unreachable
  end.

Definition ends_with_conts (es : ends_state)
    (conts : list (continuation * ends_cont)) : ends_state :=
  Ends_state (es_open es) (es_tries es) (es_regions es) (es_stale es)
    (conts ++ es_conts es).

(* The state in which a handler is checked: the regions of its entry are
   open, its parameters of kind [Region] are variables of regions that
   count as plain whatever regions they are given, and it is stale if the
   handler is entered stale. *)
Definition ends_handler_state (es : ends_state) (params : list variable)
    (kinds : list flambda_kind) (entry : handler_entry) (stale : bool)
    : ends_state :=
  Ends_state (he_open entry) (es_tries es)
    (region_params_of params kinds ++ es_regions es) stale (es_conts es).

(* The state in which the body of code is checked: no region is open,
   and the only continuations are its return and exception
   continuations. *)
Definition ends_code_state (return_continuation exn_continuation
      : continuation) : ends_state :=
  Ends_state [] [] [] false
    [(return_continuation, Ends_return); (exn_continuation, Ends_raise)].

Section Ends.

Variable cert : certificate.

Variable opts : ends_options.

Fixpoint ends_expr (es : ends_state) (e : expr) {struct e} : bool :=
  match e with
  | Let x _ (Prim (Region_primitive p) args) body =>
    negb (among x (es_regions es))
    && match p, args with
       | Begin_region, [] =>
         negb (es_stale es)
         && ends_expr
              (Ends_state (x :: es_open es) (es_tries es)
                 (x :: es_regions es) false (es_conts es))
              body
       | Begin_try_region, [] =>
         negb (es_stale es)
         && ends_expr
              (Ends_state (x :: es_open es) (x :: es_tries es)
                 (x :: es_regions es) false (es_conts es))
              body
       | (End_region | End_try_region), [Var r] =>
         among r (es_open es)
         && (negb (eo_own_end opts)
             || forallb (fun r' => among r' (es_tries es))
                  (regions_above r (es_open es)))
         && ends_expr
              (Ends_state (regions_below r (es_open es)) (es_tries es)
                 (es_regions es) false (es_conts es))
              body
       | Local_allocation, _ => ends_expr es body
       | _, _ => false
       end
  | Let x _ _ body => negb (among x (es_regions es)) && ends_expr es body
  | Let_set_of_closures xs _ _ body =>
    negb (existsb (fun x => among x (es_regions es)) xs) && ends_expr es body
  | Let_static bindings body =>
    forallb ends_binding bindings && ends_expr es body
  | Let_cont_non_recursive k h body =>
    ends_handler es k h
    && ends_expr (ends_with_conts es [(k, ends_cont_of cert opts k h)]) body
  | Let_cont_recursive handlers body =>
    let es' :=
      ends_with_conts es
        (map (fun '(k, h) => (k, ends_cont_of cert opts k h)) handlers)
    in
    forallb (fun '(k, h) => ends_handler es' k h) handlers
    && ends_expr es' body
  | Apply ap =>
    ends_jump es (ap_continuation ap) None
    && ends_raise_to es (ap_exn_continuation ap) (exn_extra_simples ap)
  | Apply_cont ac => ends_jump es (ac_continuation ac) (Some (ac_args ac))
  | Switch _ arms =>
    forallb
      (fun '(_, ac) => ends_jump es (ac_continuation ac) (Some (ac_args ac)))
      arms
  | Invalid => true
  end
(* A handler with no entry is not checked, as nothing may jump to it.
   For one with an entry, as in FlambdaRegionsCheckSpec.entry_fits: its
   parameters are distinct and none is a variable of a region in scope,
   and the regions of its entry are distinct, each a parameter or a region
   open where the handler is bound. *)
with ends_handler (es : ends_state) (k : continuation)
    (h : continuation_handler) {struct h} : bool :=
  match h with
  | Handler params metadata handler =>
    match lookup k (cert_handlers cert) with
    | None => true
    | Some entry =>
      let kinds := hm_params_kinds metadata in
      distinct params
      && forallb (fun p => negb (among p (es_regions es))) params
      && distinct (he_open entry)
      && forallb
           (fun r =>
              among r (region_params_of params kinds) || among r (es_open es))
           (he_open entry)
      && ends_expr
           (ends_handler_state es params kinds entry (enters_stale opts h))
           handler
    end
  end
with ends_binding (binding : static_binding) {struct binding} : bool :=
  match binding with
  | Bind_code _ c => ends_code c
  | Bind_deleted_code _ | Bind_symbol _ _ => true
  end
with ends_code (c : code) {struct c} : bool :=
  match c with
  | Code _ _ return_continuation exn_continuation _ body =>
    negb (Pos.eqb return_continuation exn_continuation)
    && ends_expr (ends_code_state return_continuation exn_continuation) body
  end.

End Ends.

(* ======================================================================== *)
(* The check of a term                                                      *)
(* ======================================================================== *)

(* The check: all code of the static environment passes, and the term
   passes as the body of code does, with [ret] its return continuation and
   [exn] its exception continuation. *)

(* CR mshinwell: what this verdict refuses is a choice, in three
   parts. (1) A state that is stale, which is that of a handler that
   is entered stale until it ends a region, may not begin a region,
   jump to a handler that is not entered stale, or return: so an
   exception handler that begins and ends a region of its own before
   it ends the region of its [try] is refused, though its run leaves
   nothing, and one that is entered with no region stays stale. The
   exact rule would record where among the open regions the frames
   that were left are. (2) Regions of a [try] are left out: one may be
   forgotten at a jump and be open where code returns, because the
   conversion ends it in the handler only; so the verdict says
   nothing of the frames of a [try]. A parameter that is a region is
   taken to be plain, whatever it is given. (3) With the option
   [eo_own_end] the regions that the check has open above a region
   that is ended must be of a [try], and only an exception handler is
   entered stale; without it the end of a region may end plain
   regions above it, those that the check has open and those that a
   jump to a handler which ends a region first left. So the option
   refuses what the conversion makes where control leaves several
   regions at once, and what Simplify makes where it splits an
   over-application. It would be wrong if the compiler makes, on
   purpose, a handler of an exception that keeps working with what
   the raise left on the stack. Decision D55. *)
Definition ends_check (cert : certificate) (opts : ends_options)
    (ret exn : continuation) (statics : static_env) (e : expr) : bool :=
  forallb (fun '(_, c) => ends_code cert opts c) (static_code statics)
  && negb (Pos.eqb ret exn)
  && ends_expr cert opts (ends_code_state ret exn) e.

(* Both checks: [region_check] and [ends_check]. *)
Definition region_check_ends (cert : certificate) (opts : ends_options)
    (ret exn : continuation) (statics : static_env) (e : expr) : bool :=
  region_check cert statics e && ends_check cert opts ret exn statics e.

(* ======================================================================== *)
(* The plain frames                                                         *)
(* ======================================================================== *)

(* The marks of the plain frames, those not of a [try], newest first. *)
Definition plain_marks (frames : list frame) : list mark :=
  map frame_mark (filter is_plain frames).

(* The kind of the frame of a mark that is on the stack. *)
Definition kind_on_stack (m : mark) (frames : list frame)
    : option mark_kind :=
  option_map frame_kind (find (fun f => Pos.eqb (frame_mark f) m) frames).

(* Every plain frame whose mark was drawn from [floor] on, and before
   [stop] if there is one, is the frame of a mark in [ms]. The machine
   draws marks in increasing order, so a value of the counter is a time. *)
Definition frames_tight (frames : list frame) (floor : symbol)
    (stop : option symbol) (ms : list mark) : Prop :=
  ∀ m : mark,
    In m (plain_marks frames) ->
    Pos.leb floor m = true ->
    before stop m = true ->
    In m ms.

(* The bound for [frames_tight]: if the state is stale, nothing is asked
   of the frames above its newest open region, or of any frame if no
   region is open. *)
Definition stale_stop (stale : bool) (floor : symbol) (ms : list mark)
    : option symbol :=
  if stale then Some (hd floor ms) else None.

(* ======================================================================== *)
(* The state that runs                                                      *)
(* ======================================================================== *)

(* The state of the check describes the open regions of a state of the
   machine whose code was entered when the counter was [floor]: they are
   bound to the marks [ms], which are on the stack, decrease and were drawn
   from [floor] on; each open region that the check records as of a [try]
   has a frame of a [try]; and the open regions and those of a [try] are
   variables of regions in scope. *)
Definition ends_placed (vars : env) (frames : list frame) (es : ends_state)
    (ms : list mark) (floor : symbol) : Prop :=
  open_marks vars (es_open es) = Some ms
  ∧ marks_placed frames ms = true
  ∧ forallb (fun m => Pos.leb floor m) ms = true
  ∧ all_among (es_open es) (es_regions es) = true
  ∧ all_among (es_tries es) (es_regions es) = true
  ∧ (∀ (r : variable) (m : mark),
       In (r, m) (combine (es_open es) ms) ->
       among r (es_tries es) = true ->
       kind_on_stack m frames = Some Try_mark).

(* [ends_placed], and every plain frame drawn from [floor] on is the frame
   of an open region, within the bound [stale_stop]. *)
Definition ends_running (rs : region_state) (es : ends_state)
    (ms : list mark) (floor : symbol) : Prop :=
  ends_placed (state_vars (rs_state rs)) (rs_frames rs) es ms floor
  ∧ frames_tight (rs_frames rs) floor (stale_stop (es_stale es) floor ms) ms.

(* ======================================================================== *)
(* Who may apply a continuation, and who called                             *)
(* ======================================================================== *)

(* What [cont_ends] needs of a state that may apply a continuation: its
   variables, its variables of regions and those of the regions of a
   [try], and the counter when its code was entered. *)
Record ends_user : Type := Ends_user {
  eu_vars : env;
  eu_regions : list variable;
  eu_tries : list variable;
  eu_floor : symbol
}.

(* A caller as it was at the call: its state of the check, its
   variables, the marks of its open regions, and the counter when its own
   code was entered. *)
Record ends_caller : Type := Ends_caller {
  ec_state : ends_state;
  ec_vars : env;
  ec_marks : list mark;
  ec_floor : symbol
}.

Definition ends_caller_user (a : ends_caller) : ends_user :=
  Ends_user (ec_vars a) (es_regions (ec_state a)) (es_tries (ec_state a))
    (ec_floor a).

(* [a] called the code that [u] runs, and was entered no later. The open
   regions of [a] are placed as they were, all drawn before the code of
   [u] was entered, and every plain frame drawn between the two entries is
   the frame of an open region of [a], within the bound [stale_stop] of
   [a]. *)
Definition ends_called_from (rs : region_state) (u : ends_user)
    (a : ends_caller) : Prop :=
  ends_placed (ec_vars a) (rs_frames rs) (ec_state a) (ec_marks a)
    (ec_floor a)
  ∧ forallb (fun m => Pos.ltb m (eu_floor u)) (ec_marks a) = true
  ∧ Pos.leb (ec_floor a) (eu_floor u) = true
  ∧ frames_tight (rs_frames rs) (ec_floor a)
      (Some
         (match stale_stop (es_stale (ec_state a)) (ec_floor a) (ec_marks a)
          with
          | Some stop => Pos.min stop (eu_floor u)
          | None => eu_floor u
          end))
      (ec_marks a).

(* ======================================================================== *)
(* The continuations                                                        *)
(* ======================================================================== *)

Section Ends_checked.

Variable cert : certificate.

Variable opts : ends_options.

(* The return continuation of what is run: of the unit, or of the code
   whose body is run on its own. It is the one continuation that is both
   a way out and a return. *)
Variable ret : continuation.

(* The counter when what is run was entered. The frames whose marks
   were drawn before it are not this run's. *)
Variable bottom : symbol.

(* A closure of handlers made in the state [es] of the check, with
   [recursive] its recursive group and [base] the entries of the
   continuations that it holds. Each variable of a region in scope there
   is bound in [u] as in [vars], or in neither, and is a region of [u];
   each of a [try] is still of a [try] in [u]. *)
Definition ends_made_at (u : ends_user) (vars : env)
    (recursive : list (continuation * continuation_handler))
    (es : ends_state) (base : list (continuation * ends_cont)) : Prop :=
  es_conts es
  = map (fun '(k, h) => (k, ends_cont_of cert opts k h)) recursive ++ base
  ∧ forallb (fun '(k, h) => ends_handler cert opts es k h) recursive = true
  ∧ all_among (es_open es) (es_regions es) = true
  ∧ all_among (es_tries es) (es_regions es) = true
  ∧ (∀ r : variable,
       among r (es_regions es) = true ->
       lookup r (eu_vars u) = lookup r vars ∧ among r (eu_regions u) = true)
  ∧ (∀ r : variable,
       among r (es_tries es) = true -> among r (eu_tries u) = true).

(* A continuation value is as its entry says, for a user ([cont_ends]).
   What a caller gave as the return continuation ([ret_ends]) or as the
   exception continuation ([raise_ends]) is a continuation of the caller
   to which the check let the call return or raise. The shape is that of
   FlambdaRegionsCheckedSpec.cont_ok. *)
Inductive cont_ends (rs : region_state)
    : ends_user -> ends_cont -> cont_value -> Prop :=
  | Ends_ok_handler (u : ends_user) (params : list variable)
      (metadata : handler_metadata) (handler : expr) (entry : handler_entry)
      (vars : env) (conts : cont_env)
      (recursive : list (continuation * continuation_handler))
      (es : ends_state) (base : list (continuation * ends_cont)) :
    ends_made_at u vars recursive es base ->
    ends_expr cert opts
      (ends_handler_state es params (hm_params_kinds metadata) entry
         (enters_stale opts (Handler params metadata handler)))
      handler
    = true ->
    distinct params = true ->
    forallb (fun p => negb (among p (es_regions es))) params = true ->
    distinct (he_open entry) = true ->
    forallb
      (fun r =>
         among r (region_params_of params (hm_params_kinds metadata))
         || among r (es_open es))
      (he_open entry)
    = true ->
    (∀ (k : continuation) (ec : ends_cont),
       lookup k base = Some ec ->
       cont_ends rs
         (Ends_user vars (es_regions es) (es_tries es) (eu_floor u)) ec
         (resolve k conts)) ->
    (∀ k : continuation, lookup k base = None -> lookup k conts = None) ->
    cont_ends rs u
      (Ends_handler params (hm_params_kinds metadata) entry
         (enters_stale opts (Handler params metadata handler)))
      (Closure (Handler params metadata handler) vars conts recursive)
  | Ends_ok_unreachable (u : ends_user) (c : cont_value) :
    cont_ends rs u Ends_unreachable c
  (* The return continuation of the unit, or of code that is run on its
     own: the way out [ret], for a user entered at [bottom]. *)
  | Ends_ok_exit (u : ends_user) :
    eu_floor u = bottom ->
    cont_ends rs u Ends_return (Outer ret)
  | Ends_ok_return (u : ends_user) (a : ends_caller) (c : cont_value) :
    Pos.leb bottom (ec_floor a) = true ->
    ends_called_from rs u a ->
    ret_ends rs a c ->
    cont_ends rs u Ends_return c
  (* The exception continuation of the unit, or of code that is run on its
     own: a way out other than [ret]. *)
  | Ends_ok_raise_out (u : ends_user) (k : continuation)
      (extra : list value) :
    Pos.eqb k ret = false ->
    cont_ends rs u Ends_raise (with_extra_args (Outer k) extra)
  | Ends_ok_raise (u : ends_user) (a : ends_caller) (c : cont_value) :
    Pos.leb bottom (ec_floor a) = true ->
    ends_called_from rs u a ->
    raise_ends rs a c ->
    cont_ends rs u Ends_raise c
with ret_ends (rs : region_state) : ends_caller -> cont_value -> Prop :=
  | Ends_ret_to (a : ends_caller) (k : continuation) (c : cont_value) :
    ends_jump (ec_state a) k None = true ->
    (∀ ec : ends_cont,
       lookup k (es_conts (ec_state a)) = Some ec ->
       cont_ends rs (ends_caller_user a) ec c) ->
    ret_ends rs a c
  | Ends_ret_over (a : ends_caller) (remaining : list value)
      (remaining_arity return_arity : arity)
      (return_to exn_to : cont_value) :
    ret_ends rs a return_to ->
    raise_ends rs a exn_to ->
    ret_ends rs a
      (Over_application remaining remaining_arity return_arity return_to
         exn_to)
  (* What the return continuation of the called code stands for: the
     continuation that the call returns to, with the kinds of the return
     arity of the call (FlambdaSemanticsCallSpec.call_code). *)
  | Ends_ret_at (a : ends_caller) (kinds : list flambda_kind)
      (return_to : cont_value) :
    ret_ends rs a return_to ->
    ret_ends rs a (Return_at kinds return_to)
with raise_ends (rs : region_state) : ends_caller -> cont_value -> Prop :=
  (* A continuation of the caller, with the values that the extra
     arguments of the call had in the caller, as
     FlambdaRegionsCheckedSpec.raise_ok has them. *)
  | Ends_raise_to (a : ends_caller) (k : continuation)
      (simples : list simple) (extra : list value) (c : cont_value) :
    eval_simples (ec_vars a) simples = Some extra ->
    ends_raise_to (ec_state a) k simples = true ->
    (∀ ec : ends_cont,
       lookup k (es_conts (ec_state a)) = Some ec ->
       cont_ends rs (ends_caller_user a) ec c) ->
    raise_ends rs a (with_extra_args c extra).

(* The continuations of a state are as their entries say, and a
   continuation with no entry is bound to nothing. *)
Definition conts_ends (rs : region_state) (u : ends_user)
    (entries : list (continuation * ends_cont)) (conts : cont_env) : Prop :=
  (∀ (k : continuation) (ec : ends_cont),
     lookup k entries = Some ec -> cont_ends rs u ec (resolve k conts))
  ∧ (∀ k : continuation, lookup k entries = None -> lookup k conts = None).

(* ======================================================================== *)
(* The property                                                             *)
(* ======================================================================== *)

(* All code of the static environment of the state passes. *)
Definition code_ends (rs : region_state) : Prop :=
  ∀ (id : code_id) (c : code),
    lookup id (static_code (state_statics (rs_state rs))) = Some c ->
    ends_code cert opts c = true.

(* The property of a state whose frames with marks drawn before [bottom]
   are not this run's: for the body of code run on its own, those of the
   run that called it; for a term run from its first state, none. [es] is
   the state of the check under which the expression passes. The running
   code was entered when the counter was [floor], no earlier than [bottom]
   and no later than now, so that every mark still to be drawn is drawn
   from [floor] on. [Ends_ok_return] and [Ends_ok_raise] ask that each
   caller was entered no earlier than [bottom], so that a return does not
   resume a caller that could end a region drawn before [bottom]. *)
Definition state_ends_at (rs : region_state) (es : ends_state) : Prop :=
  frames_ordered rs = true
  ∧ code_ends rs
  ∧ ∃ (ms : list mark) (floor : symbol),
      ends_expr cert opts es (state_expr (rs_state rs)) = true
      ∧ Pos.leb bottom floor = true
      ∧ Pos.leb floor (rs_next rs) = true
      ∧ ends_running rs es ms floor
      ∧ conts_ends rs
          (Ends_user (state_vars (rs_state rs)) (es_regions es)
             (es_tries es) floor)
          (es_conts es) (state_conts (rs_state rs)).

Definition state_ends (rs : region_state) : Prop :=
  ∃ es : ends_state, state_ends_at rs es.

End Ends_checked.

(* ======================================================================== *)
(* Statements                                                               *)
(* ======================================================================== *)

(* The marks of the frames that were drawn before [bottom], with their
   kinds. *)
Definition frames_before (bottom : symbol) (frames : list frame)
    : list (mark * mark_kind) :=
  map (fun f => (frame_mark f, frame_kind f))
    (filter (fun f => Pos.ltb (frame_mark f) bottom) frames).

(* The first state of a run of a term that passes has the property, with
   nothing below [base]. *)
Definition ends_initial_statement : Prop :=
  ∀ (cert : certificate) (opts : ends_options) (ret exn : continuation)
    (statics : static_env) (base : symbol) (e : expr),
    ends_check cert opts ret exn statics e = true ->
    state_ends cert opts ret base (initial_region_state e statics base).

(* The body of code that passes has the property on entry, in a state
   that passes [frames_ordered], whose static environment has only code
   that passes, and that binds no continuation, so that the two
   continuations of the code stand for ways out. [bottom] is then the next
   symbol to draw. *)
Definition ends_code_entry_statement : Prop :=
  ∀ (cert : certificate) (opts : ends_options) (c : code)
    (rs : region_state),
    ends_code cert opts c = true ->
    frames_ordered rs = true ->
    code_ends cert opts rs ->
    state_expr (rs_state rs) = code_body c ->
    state_conts (rs_state rs) = [] ->
    state_ends cert opts (code_return_continuation c) (rs_next rs) rs.

(* A step keeps the property, and the marks and kinds of the frames below
   [bottom]. *)
Definition region_step_keeps_ends_statement : Prop :=
  ∀ (cert : certificate) (opts : ends_options) (ret : continuation)
    (bottom : symbol) (rs rs' : region_state),
    state_ends cert opts ret bottom rs ->
    region_step rs = Region_step rs' ->
    state_ends cert opts ret bottom rs'
    ∧ frames_before bottom (rs_frames rs')
      = frames_before bottom (rs_frames rs).

(* An exit through [ret] from a state that has the property leaves no
   plain frame drawn from [bottom] on, and keeps the marks and kinds of
   the frames below. *)
Definition ends_exit_statement : Prop :=
  ∀ (cert : certificate) (opts : ends_options) (ret : continuation)
    (bottom : symbol) (rs rs' : region_state) (vs : list value),
    state_ends cert opts ret bottom rs ->
    region_step rs = Region_exit ret vs rs' ->
    frames_before bottom (rs_frames rs') = frames_before bottom (rs_frames rs)
    ∧ ∀ m : mark,
        In m (plain_marks (rs_frames rs')) -> Pos.ltb m bottom = true.

(* With the option [eo_own_end], a step from a state that is not stale
   pops no plain frame but that of the region that it ends: the counts of
   plain frames popped by the end of another region do not change. *)
Definition ends_own_end_statement : Prop :=
  ∀ (cert : certificate) (opts : ends_options) (ret : continuation)
    (bottom : symbol) (rs rs' : region_state) (es : ends_state),
    eo_own_end opts = true ->
    state_ends_at cert opts ret bottom rs es ->
    (* CR-someday mshinwell: Steps from a stale state are left out by this
       premise: there an end may pop a plain frame left above the region
       that it ends, for example by a raise. *)
    es_stale es = false ->
    region_step rs = Region_step rs' ->
    count_cut_by_end_region (rs_counts rs')
    = count_cut_by_end_region (rs_counts rs)
    ∧ count_cut_by_end_try_region (rs_counts rs')
      = count_cut_by_end_try_region (rs_counts rs).

(* A run of a term that passes, from its first state, that exits through
   [ret] leaves no plain frame. No premise is needed on [base]: the frames
   of a run from the first state pass [frames_ordered] whatever it is. *)
Definition ends_unit_exit_statement : Prop :=
  ∀ (cert : certificate) (opts : ends_options) (ret exn : continuation)
    (statics : static_env) (base : symbol) (e : expr) (fuel : nat)
    (vs : list value) (rs : region_state),
    ends_check cert opts ret exn statics e = true ->
    (* CR-someday mshinwell: Exits through the exception continuation, and
       runs that do not exit, are left out here and in
       [ends_code_return_statement] and [validated_and_ends_statement]: a
       raise leaves its regions open, and a loop that passes the check may
       allocate in one region for ever. *)
    region_run fuel (initial_region_state e statics base)
    = Region_exit ret vs rs ->
    plain_marks (rs_frames rs) = [].

(* The body of code that passes, run on its own from a state as in
   [ends_code_entry_statement]: where it exits through its return
   continuation, the plain frames are those that the stack had, none more
   and none fewer. *)
Definition ends_code_return_statement : Prop :=
  ∀ (cert : certificate) (opts : ends_options) (c : code)
    (rs rs' : region_state) (fuel : nat) (vs : list value),
    ends_code cert opts c = true ->
    frames_ordered rs = true ->
    code_ends cert opts rs ->
    state_expr (rs_state rs) = code_body c ->
    (* CR-someday mshinwell: Runs of the body inside the run of a caller are
       left out by this premise, which asks that no continuation be bound.
       That such a run is this one until the code applies one of its two
       continuations is a property of the machine that is not stated
       here. *)
    state_conts (rs_state rs) = [] ->
    region_run fuel rs = Region_exit (code_return_continuation c) vs rs' ->
    plain_marks (rs_frames rs') = plain_marks (rs_frames rs).

(* Under the premises of
   FlambdaRegionsCheckSoundSpec.validated_and_checked_exits_agree_statement,
   and if the term after passes [region_check_ends] with [ret] and [exn] as
   its two continuations: an exit through [ret] of the term before, run
   with its regions, is an exit of the term after through [ret] that
   leaves no plain frame. [validated_and_checked_exits_agree_statement]
   relates the values of the two exits. *)
Definition validated_and_ends_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (cert : certificate)
    (opts : ends_options) (ret exn : continuation) (base : symbol)
    (before after validated_before validated_after : expr),
    let statics := imports_statics imports in
    verdict_holds_from statics rounds unused slots G Ls kept
      validated_before validated_after
      (validate_unit rounds unused slots G Ls kept validated_before
         validated_after)
    = true ->
    expr_eqb [] [] (erase [] before) validated_before = true ->
    expr_eqb [] [] (erase [] after) validated_after = true ->
    ~ behaves (erased_initial_state before statics) Goes_wrong ->
    region_check_ends cert opts ret exn statics after = true ->
    region_names_fresh base before statics = true ->
    region_names_fresh base after statics = true ->
    erasable before statics = true ->
    erasable after statics = true ->
    ∀ (fuel : nat) (vs : list value) (rs : region_state),
      region_run fuel (initial_region_state before statics base)
      = Region_exit ret vs rs ->
      ∃ (fuel' : nat) (ws : list value) (rs' : region_state),
        region_run fuel' (initial_region_state after statics base)
        = Region_exit ret ws rs'
        ∧ plain_marks (rs_frames rs') = [].
