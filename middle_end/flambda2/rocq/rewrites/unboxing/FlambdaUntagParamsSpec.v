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


(* Untagging continuation parameters that are only untagged or passed on.
   The pass is a normalisation that refines.

   This file is to be reviewed: [untag_at] and what it is made of,
   which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement. A round
   of the first phase of the validation applies the pass to the term
   before Simplify (FlambdaValidateSpec.normalise_expr_params_knowing).
   The positions that the pass is run with ([untag_positions]) are
   extracted and run too, and are not trusted: the statement is about
   any positions.

   For each continuation, the positions ([positions]) say which of its
   parameters are untagged. [untag_expr] puts those parameters of a
   handler after the others, in reverse order, as naked immediates. That
   is where Simplify puts them ([Continuation_extra_params_and_args.add]).
   It gives each application its arguments in that order, and makes the
   [Let] of the untagging of such a parameter an alias of it. Its test
   [untag_ok] asks that such a parameter is only untagged or passed on,
   and that no call returns or raises to a continuation that has one.
   [untag_at] rewrites the whole term if the test accepts it, and the
   result refines the term under all environments
   ([untag_at_refines_statement]).

   Simplify decides from types which parameters to untag
   ([Unbox_continuation_params.make_decisions]). It can compute the number
   at an application and keeps the tagged parameter beside the naked
   one where something else uses it ([Apply_cont_rewrite.make_rewrite]).
   This pass makes no variable, and leaves such a parameter tagged. It
   decides for a set of positions at once, for example for a flag set in
   a loop, which continuations pass to one another.

   The README.md of middle_end/flambda2/rocq/ explains the term refines. *)

From Stdlib Require Import ZArith List Bool Arith.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaPrimitive FlambdaSemanticsSpec
  FlambdaNormaliseSpec.
Import ListNotations.

(* ======================================================================== *)
(* The positions                                                            *)
(* ======================================================================== *)

(* For the name of a continuation, the positions of its parameters
   that are untagged, counted from 0. *)
Definition positions : Type := list (continuation * list nat).

Definition positions_of (sites : positions) (k : continuation) : list nat :=
  match lookup k sites with
  | Some us => us
  | None => []
  end.

Definition at_position (us : list nat) (i : nat) : bool :=
  existsb (Nat.eqb i) us.

(* [kept_from] keeps the elements of a list that are not at the
   positions [us], and [moved_from] those that are, in order; [i] is the
   position of the first element. *)
Fixpoint kept_from {A : Type} (us : list nat) (i : nat) (l : list A)
    : list A :=
  match l with
  | [] => []
  | a :: l =>
    if at_position us i then kept_from us (S i) l
    else a :: kept_from us (S i) l
  end.

Fixpoint moved_from {A : Type} (us : list nat) (i : nat) (l : list A)
    : list A :=
  match l with
  | [] => []
  | a :: l =>
    if at_position us i then a :: moved_from us (S i) l
    else moved_from us (S i) l
  end.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* The kind of an untagged parameter. *)
Definition untagged_kind : flambda_kind := Naked_number Kind_naked_immediate.

(* The variables in scope that a [Let] binds to the tagging of another
   variable, each with that other variable, which is in scope too. *)
Definition tags : Type := list (variable * variable).

(* The variable that a defining expression tags, if it is the tagging
   of a variable. *)
Definition tag_of (d : named) : option variable :=
  match d with
  | Prim (Unary Tag_immediate) [Var n] => Some n
  | _ => None
  end.

(* The tags that mention none of the variables [xs], which a binder binds
   again. *)
Definition tags_without (xs : list variable) (tagged : tags) : tags :=
  filter (fun '(v, n) => negb (among v xs) && negb (among n xs)) tagged.

(* The tags under a [Let] of [x] to [d]. *)
Definition tags_under_let (x : variable) (d : named) (tagged : tags) : tags :=
  match tag_of d with
  | Some n =>
    if Pos.eqb n x then tags_without [x] tagged
    else (x, n) :: tags_without [x] tagged
  | None => tags_without [x] tagged
  end.

(* An argument at an untagged position: a tagged constant becomes the
   naked constant, and a variable of the tags becomes the variable that it
   tags. *)
Definition untag_simple (tagged : tags) (s : simple) : simple :=
  match s with
  | Const (Tagged_immediate i) => Const (Naked_immediate i)
  | Var v =>
    match lookup v tagged with
    | Some n => Var n
    | None => s
    end
  | _ => s
  end.

(* The arguments of an application of a continuation whose positions
   [us] are untagged: the others first, then those, in reverse order. *)
Definition untag_args (us : list nat) (tagged : tags) (args : list simple)
    : list simple :=
  kept_from us 0 args
  ++ rev (map (untag_simple tagged) (moved_from us 0 args)).

Definition untag_apply_cont (active : positions) (tagged : tags)
    (ac : apply_cont) : apply_cont :=
  {| ac_continuation := ac_continuation ac;
     ac_args :=
       untag_args (positions_of active (ac_continuation ac)) tagged
         (ac_args ac);
     ac_trap_action := ac_trap_action ac |}.

(* The variable that a defining expression untags, if it is the
   untagging of a variable. *)
Definition untag_of (d : named) : option variable :=
  match d with
  | Prim (Unary Untag_immediate) [Var p] => Some p
  | _ => None
  end.

(* The untagging of an untagged parameter becomes that parameter. *)
Definition untag_named (untagged : list variable) (d : named) : named :=
  match untag_of d with
  | Some p => if among p untagged then Simple (Var p) else d
  | None => d
  end.

(* The parameters of a handler whose positions [us] are untagged, in the
   order of [untag_args]. *)
Definition untag_params_list (us : list nat) (params : list variable)
    : list variable :=
  kept_from us 0 params ++ rev (moved_from us 0 params).

(* The subkinds that a handler states, cut to the number of its kinds: an
   entry beyond them belongs to no parameter, and would come to belong to
   one once parameters are moved after the others. *)
Definition stated_of_params (metadata : handler_metadata)
    : list param_subkind :=
  firstn (length (hm_params_kinds metadata)) (hm_params_subkinds metadata).

(* The kinds and subkinds of a handler whose positions [us] are untagged:
   an untagged parameter is a naked immediate with no subkind restriction. *)
Definition untag_metadata (us : list nat) (metadata : handler_metadata)
    : handler_metadata :=
  {| hm_params_kinds :=
       kept_from us 0 (hm_params_kinds metadata)
       ++ map (fun _ => untagged_kind)
            (rev (moved_from us 0 (hm_params_kinds metadata)));
     hm_params_subkinds :=
       kept_from us 0 (stated_of_params metadata)
       ++ map (fun _ => any_value)
            (rev (moved_from us 0 (stated_of_params metadata)));
     hm_is_exn_handler := hm_is_exn_handler metadata |}.

(* The untagged variables in a handler: its untagged parameters, and
   those of outside that its parameters do not hide. *)
Definition untagged_under (us : list nat) (params untagged : list variable)
    : list variable :=
  moved_from us 0 params ++ without params untagged.

(* The positions in scope in the handlers and the body of a recursive
   [Let_cont]. *)
Definition active_under (sites : positions)
    (handlers : list (continuation * continuation_handler))
    (active : positions) : positions :=
  map (fun '(k, _) => (k, positions_of sites k)) handlers ++ active.

(* The rewrite. [active] holds the positions of the continuations in
   scope, where the first binding of a name hides the others. A variable
   binder drops the entries for the variables that it binds before it
   records new ones. *)
Fixpoint untag_expr (sites active : positions) (untagged : list variable)
    (tagged : tags) (e : expr) {struct e} : expr :=
  match e with
  | Let x kind d body =>
    Let x kind (untag_named untagged d)
      (untag_expr sites active (without [x] untagged)
         (tags_under_let x d tagged) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (untag_expr sites active (without xs untagged) (tags_without xs tagged)
         body)
  | Let_static bindings body =>
    Let_static bindings (untag_expr sites active untagged tagged body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k
      (untag_handler sites active untagged tagged (positions_of sites k) h)
      (untag_expr sites ((k, positions_of sites k) :: active) untagged tagged
         body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map
         (fun '(k, h) =>
            (k,
             untag_handler sites (active_under sites handlers active) untagged
               tagged (positions_of sites k) h))
         handlers)
      (untag_expr sites (active_under sites handlers active) untagged tagged
         body)
  | Apply _ => e
  | Apply_cont ac => Apply_cont (untag_apply_cont active tagged ac)
  | Switch scrutinee arms =>
    Switch scrutinee
      (map (fun '(i, ac) => (i, untag_apply_cont active tagged ac)) arms)
  | Invalid => e
  end
with untag_handler (sites active : positions) (untagged : list variable)
    (tagged : tags) (us : list nat) (h : continuation_handler) {struct h}
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler (untag_params_list us params) (untag_metadata us metadata)
      (untag_expr sites active (untagged_under us params untagged)
         (tags_without params tagged) handler)
  end.

(* ======================================================================== *)
(* The test                                                                 *)
(* ======================================================================== *)

(* No untagged parameter is one for which [mentions] holds. *)
Definition none_in (untagged : list variable) (mentions : variable -> bool)
    : bool :=
  forallb (fun p => negb (mentions p)) untagged.

(* What an untagged position may be given. *)
Definition untagged_arg (untagged : list variable) (tagged : tags)
    (s : simple) : bool :=
  match s with
  | Const (Tagged_immediate _) => true
  | Var x =>
    among x untagged
    || match lookup x tagged with
       | Some _ => true
       | None => false
       end
  | _ => false
  end.

Definition args_ok (untagged : list variable) (tagged : tags)
    (us : list nat) (args : list simple) : bool :=
  none_in untagged (fun p => var_in_simples p (kept_from us 0 args))
  && forallb (untagged_arg untagged tagged) (moved_from us 0 args).

Definition apply_cont_ok (active : positions) (untagged : list variable)
    (tagged : tags) (ac : apply_cont) : bool :=
  args_ok untagged tagged (positions_of active (ac_continuation ac))
    (ac_args ac).

(* [reads_untagged] says that a defining expression is the untagging of an
   untagged parameter, and [named_ok] that it is, or that it mentions no
   untagged parameter. *)
Definition reads_untagged (untagged : list variable) (d : named) : bool :=
  match untag_of d with
  | Some p => among p untagged
  | None => false
  end.

Definition named_ok (untagged : list variable) (d : named) : bool :=
  reads_untagged untagged d
  || none_in untagged (fun p => var_in_named p d).

Definition no_positions (active : positions) (k : continuation) : bool :=
  match positions_of active k with
  | [] => true
  | _ :: _ => false
  end.

(* The parameters of the handler are distinct, and a handler with an
   untagged position is not an exception handler. *)
Definition handler_fits (us : list nat) (params : list variable)
    (metadata : handler_metadata) : bool :=
  distinct params
  && match us with
     | [] => true
     | _ :: _ => negb (hm_is_exn_handler metadata)
     end.

(* The test: each argument at an untagged position passes [untagged_arg],
   an untagged parameter occurs only there and in the [Let] of its
   untagging, no call returns or raises to a continuation with an untagged
   position, and every handler passes [handler_fits]. *)
Fixpoint untag_ok (sites active : positions) (untagged : list variable)
    (tagged : tags) (e : expr) {struct e} : bool :=
  match e with
  | Let x _ d body =>
    named_ok untagged d
    && untag_ok sites active (without [x] untagged)
         (tags_under_let x d tagged) body
  | Let_set_of_closures xs _ slots body =>
    none_in untagged (fun p => var_in_value_slots p slots)
    && untag_ok sites active (without xs untagged) (tags_without xs tagged)
         body
  | Let_static bindings body =>
    none_in untagged (fun p => existsb (var_in_static_binding p) bindings)
    && untag_ok sites active untagged tagged body
  | Let_cont_non_recursive k h body =>
    handler_ok sites active untagged tagged (positions_of sites k) h
    && untag_ok sites ((k, positions_of sites k) :: active) untagged tagged
         body
  | Let_cont_recursive handlers body =>
    forallb
      (fun '(k, h) =>
         handler_ok sites (active_under sites handlers active) untagged
           tagged (positions_of sites k) h)
      handlers
    && untag_ok sites (active_under sites handlers active) untagged tagged
         body
  | Apply ap =>
    none_in untagged
      (fun p =>
         match ap_callee ap with
         | Some callee => var_in_simple p callee
         | None => false
         end
         || var_in_simples p (ap_args ap)
         || var_in_simples p (exn_extra_simples ap))
    && no_positions active (ap_continuation ap)
    && no_positions active (ap_exn_continuation ap)
  | Apply_cont ac => apply_cont_ok active untagged tagged ac
  | Switch scrutinee arms =>
    none_in untagged (fun p => var_in_simple p scrutinee)
    && forallb (fun '(_, ac) => apply_cont_ok active untagged tagged ac) arms
  | Invalid => true
  end
with handler_ok (sites active : positions) (untagged : list variable)
    (tagged : tags) (us : list nat) (h : continuation_handler) {struct h}
    : bool :=
  match h with
  | Handler params metadata handler =>
    handler_fits us params metadata
    && untag_ok sites active (untagged_under us params untagged)
         (tags_without params tagged) handler
  end.

(* The pass at the positions [sites]: the term rewritten if the test
   accepts it, with nothing untagged in scope, and the term otherwise. *)
Definition untag_at (sites : positions) (e : expr) : expr :=
  if untag_ok sites [] [] [] e then untag_expr sites [] [] [] e else e.

(* The pass refines the term under all environments, at any positions.
   Where the term untags a tagged immediate that is out of range, the term
   is undefined and the result may run. *)
Definition untag_at_refines_statement : Prop :=
  ∀ (sites : positions) (e : expr), expr_refines e (untag_at sites e).

(* ======================================================================== *)
(* The positions that the pass is run with                                  *)
(* ======================================================================== *)

(* The positions of the parameters of kind [Value]. *)
Fixpoint value_positions (i : nat) (kinds : list flambda_kind) : list nat :=
  match kinds with
  | [] => []
  | kind :: kinds =>
    if kind_eqb kind Value then i :: value_positions (S i) kinds
    else value_positions (S i) kinds
  end.

(* Every parameter of kind [Value] of every continuation that a term
   binds outside code. *)
Fixpoint candidates (e : expr) {struct e} : positions :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    candidates body
  | Let_cont_non_recursive k h body =>
    handler_candidates k h ++ candidates body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(k, h) => handler_candidates k h) handlers
    ++ candidates body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with handler_candidates (k : continuation) (h : continuation_handler)
    {struct h} : positions :=
  match h with
  | Handler _ metadata handler =>
    (k, value_positions 0 (hm_params_kinds metadata)) :: candidates handler
  end.

(* For each untagged parameter in scope, its position: a continuation
   and the number of the parameter. *)
Definition origin_map : Type := list (variable * (continuation * nat)).

(* The positions of the untagged parameters for which [mentions] holds. *)
Definition origins (origin : origin_map) (mentions : variable -> bool)
    : list (continuation * nat) :=
  flat_map (fun '(x, o) => if mentions x then [o] else []) origin.

(* All the positions of a continuation. *)
Definition all_of (active : positions) (k : continuation)
    : list (continuation * nat) :=
  map (fun u => (k, u)) (positions_of active k).

(* The origins of the untagged parameters of a handler. *)
Fixpoint params_origins (k : continuation) (us : list nat) (i : nat)
    (params : list variable) : origin_map :=
  match params with
  | [] => []
  | p :: params =>
    if at_position us i then (p, (k, i)) :: params_origins k us (S i) params
    else params_origins k us (S i) params
  end.

Definition origins_under (k : continuation) (us : list nat)
    (params : list variable) (origin : origin_map) : origin_map :=
  params_origins k us 0 params
  ++ filter (fun '(x, _) => negb (among x params)) origin.

(* The positions that an application makes the test refuse: an untagged
   position given what [untagged_arg] refuses, and the position of an
   untagged parameter given at a position that is not untagged. *)
Fixpoint args_blame (origin : origin_map) (tagged : tags) (k : continuation)
    (us : list nat) (i : nat) (args : list simple)
    : list (continuation * nat) :=
  match args with
  | [] => []
  | a :: args =>
    (if at_position us i
     then if untagged_arg (map fst origin) tagged a then [] else [(k, i)]
     else origins origin (fun x => var_in_simple x a))
    ++ args_blame origin tagged k us (S i) args
  end.

Definition apply_cont_blame (active : positions) (origin : origin_map)
    (tagged : tags) (ac : apply_cont) : list (continuation * nat) :=
  args_blame origin tagged (ac_continuation ac)
    (positions_of active (ac_continuation ac)) 0 (ac_args ac).

(* The positions that the test refuses in a term: all those of a
   continuation that a call returns or raises to or whose handler fails
   [handler_fits], those that an application refuses ([args_blame]), and
   that of an untagged parameter that occurs where it may not. *)
Fixpoint blame (sites active : positions) (origin : origin_map)
    (tagged : tags) (e : expr) {struct e} : list (continuation * nat) :=
  match e with
  | Let x _ d body =>
    (if reads_untagged (map fst origin) d then []
     else origins origin (fun y => var_in_named y d))
    ++ blame sites active (unbind x origin) (tags_under_let x d tagged) body
  | Let_set_of_closures xs _ slots body =>
    origins origin (fun y => var_in_value_slots y slots)
    ++ blame sites active (filter (fun '(x, _) => negb (among x xs)) origin)
         (tags_without xs tagged) body
  | Let_static bindings body =>
    origins origin
      (fun y => existsb (var_in_static_binding y) bindings)
    ++ blame sites active origin tagged body
  | Let_cont_non_recursive k h body =>
    handler_blame sites active origin tagged k h
    ++ blame sites ((k, positions_of sites k) :: active) origin tagged body
  | Let_cont_recursive handlers body =>
    flat_map
      (fun '(k, h) =>
         handler_blame sites (active_under sites handlers active) origin
           tagged k h)
      handlers
    ++ blame sites (active_under sites handlers active) origin tagged body
  | Apply ap =>
    origins origin
      (fun y =>
         match ap_callee ap with
         | Some callee => var_in_simple y callee
         | None => false
         end
         || var_in_simples y (ap_args ap)
         || var_in_simples y (exn_extra_simples ap))
    ++ all_of active (ap_continuation ap)
    ++ all_of active (ap_exn_continuation ap)
  | Apply_cont ac => apply_cont_blame active origin tagged ac
  | Switch scrutinee arms =>
    origins origin (fun y => var_in_simple y scrutinee)
    ++ flat_map (fun '(_, ac) => apply_cont_blame active origin tagged ac)
         arms
  | Invalid => []
  end
with handler_blame (sites active : positions) (origin : origin_map)
    (tagged : tags) (k : continuation) (h : continuation_handler) {struct h}
    : list (continuation * nat) :=
  match h with
  | Handler params metadata handler =>
    (if handler_fits (positions_of sites k) params metadata then []
     else map (fun u => (k, u)) (positions_of sites k))
    ++ blame sites active
         (origins_under k (positions_of sites k) params origin)
         (tags_without params tagged) handler
  end.

(* [blamed] says whether a position is among those refused, and [prune]
   takes those out of [sites]. *)
Definition blamed (refused : list (continuation * nat)) (k : continuation)
    (u : nat) : bool :=
  existsb (fun '(k', u') => Pos.eqb k' k && Nat.eqb u' u) refused.

Definition prune (refused : list (continuation * nat)) (sites : positions)
    : positions :=
  map
    (fun '(k, us) => (k, filter (fun u => negb (blamed refused k u)) us))
    sites.

(* Takes refused positions away until the test refuses none, or the fuel
   runs out. *)
Fixpoint settle_positions (fuel : nat) (sites : positions) (e : expr)
    : positions :=
  match fuel with
  | O => sites
  | S fuel =>
    match blame sites [] [] [] e with
    | [] => sites
    | refused => settle_positions fuel (prune refused sites) e
    end
  end.

Definition count_positions (sites : positions) : nat :=
  list_sum (map (fun '(_, us) => length us) sites).

(* The parameters of kind [Value] of the continuations that the term binds
   outside code ([candidates]), less those that the test refuses
   ([settle_positions]). *)
(* CR-someday mshinwell: [untag_positions]: no statement of rewrites/ or
   validation/ says that [untag_ok] accepts the positions that it finds, or
   that they are the largest set that it accepts. *)
Definition untag_positions (e : expr) : positions :=
  settle_positions (S (count_positions (candidates e))) (candidates e) e.

(* The pass at the positions that [untag_positions] finds. *)
Definition untag_params (e : expr) : expr := untag_at (untag_positions e) e.
