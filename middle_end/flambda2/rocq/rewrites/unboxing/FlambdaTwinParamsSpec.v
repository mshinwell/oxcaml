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


(* A normalisation that gives a tagged parameter of a continuation a twin.

   This file is to be reviewed: [twin_expr], [twin_ok], [twin_at] and
   [twin_untag_at] and what they are made of, which are extracted and
   run by the validation of middle_end/flambda2/tests/semantics/, and
   the two statements. The positions that the pass is run with
   ([twin_positions]) are extracted and run too, and nothing is
   believed of them: the statements are about any positions.

   Simplify gives a continuation a parameter for the number that a tagged
   parameter holds, and drops the tagged one only if nothing else uses it
   ([Unbox_continuation_params.make_decisions],
   [Apply_cont_rewrite.make_rewrite]). FlambdaUntagParamsSpec.untag_params
   makes a parameter the number where it is only untagged or passed on;
   this pass keeps the parameter and gives it a twin.

   The positions given say, for the name of a continuation, which of its
   parameters get a twin. [twin_expr] makes
     k (p) = let p' = p in body     into     k (p', p) = body
   and each application of [k] gives its argument at the position a second
   time. Until [p'] or [p] is bound again, an argument [p'] is given the
   second time as [p], and the untagging of [p'] becomes that of [p].
   [twin_at] is this rewrite where [twin_ok] passes, and [twin_untag_at]
   also makes each twin the number where both tests pass; each gives the
   term back otherwise. Both results refine the term under all
   environments. The validation applies the pass to the term before, after
   FlambdaShadowParamsSpec.shadow_params has made such [Let]s ([with_twins]
   says when and why). The pass compares names by equality only and makes
   none: a twin has the name of its parameter, and the parameter takes the
   name of the variable of the [Let]. The README.md of
   middle_end/flambda2/rocq/ explains refinement and the term before. *)

From Stdlib Require Import ZArith List Bool Arith.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaPrimitive FlambdaSemanticsSpec
  FlambdaNormaliseSpec FlambdaUntagParamsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* The variable, if the defining expression is a variable. *)
Definition alias_of (d : named) : option variable :=
  match d with
  | Simple (Var p) => Some p
  | _ => None
  end.

(* Each variable in scope that the rewrite has made a parameter, in place
   of its [Let] at the head of a handler, with its twin, which holds the
   same value. *)
Definition twinned : Type := list (variable * variable).

(* The twin of a variable that has one; any other simple as it is. *)
Definition twin_simple (pairs : twinned) (s : simple) : simple :=
  match s with
  | Var x =>
    match lookup x pairs with
    | Some p => Var p
    | None => s
    end
  | _ => s
  end.

(* The arguments of an application of a continuation whose positions
   [ts] have twins: the arguments, then those at the positions again,
   in their order, each as its twin if it has one. *)
Definition twin_args (ts : list nat) (pairs : twinned) (args : list simple)
    : list simple :=
  args ++ map (twin_simple pairs) (moved_from ts 0 args).

Definition twin_apply_cont (active : positions) (pairs : twinned)
    (ac : apply_cont) : apply_cont :=
  {| ac_continuation := ac_continuation ac;
     ac_args :=
       twin_args (positions_of active (ac_continuation ac)) pairs
         (ac_args ac);
     ac_trap_action := ac_trap_action ac |}.

(* The untagging of a variable that has a twin is the untagging of the
   twin. *)
Definition twin_named (pairs : twinned) (d : named) : named :=
  match untag_of d with
  | Some v =>
    match lookup v pairs with
    | Some p => Prim (Unary Untag_immediate) [Var p]
    | None => d
    end
  | None => d
  end.

(* The variables of the [Let]s at the head of an expression that bind the
   parameters given again, in their order. Other [Let]s of a variable to a
   variable may stand before each. *)
Fixpoint twin_names (pending : list variable) (e : expr) {struct e}
    : list variable :=
  match pending, e with
  | p :: rest, Let x _ d body =>
    match alias_of d with
    | Some q =>
      if Pos.eqb q p then x :: twin_names rest body
      else twin_names pending body
    | None => []
    end
  | _, _ => []
  end.

(* The parameters, with those at the positions [ts] replaced by the names
   given, in order, while names are left; [i] is the position of the first
   parameter. *)
Fixpoint renamed_from (ts : list nat) (i : nat) (params names : list variable)
    : list variable :=
  match params with
  | [] => []
  | p :: params =>
    if at_position ts i
    then
      match names with
      | x :: names => x :: renamed_from ts (S i) params names
      | [] => p :: renamed_from ts (S i) params []
      end
    else p :: renamed_from ts (S i) params names
  end.

(* The parameters of a handler whose positions [ts] have twins: at those
   positions the variables of the [Let]s at its head, then, after all the
   parameters, those that stood at the positions, which are the twins. *)
Definition twin_params_list (ts : list nat) (params : list variable)
    (handler : expr) : list variable :=
  renamed_from ts 0 params (twin_names (moved_from ts 0 params) handler)
  ++ moved_from ts 0 params.

(* The twins have the kinds of the parameters at the positions, and
   nothing is stated of them beyond their kinds. *)
Definition twin_metadata (ts : list nat) (metadata : handler_metadata)
    : handler_metadata :=
  {| hm_params_kinds :=
       hm_params_kinds metadata
       ++ moved_from ts 0 (hm_params_kinds metadata);
     hm_params_subkinds :=
       stated_of_params metadata
       ++ map (fun _ => any_value)
            (moved_from ts 0 (stated_of_params metadata));
     hm_is_exn_handler := hm_is_exn_handler metadata |}.

(* [active] has the positions of the continuations in scope, and [pending]
   the parameters whose [Let]s at the head of the handler are still to
   come. Each such [Let] goes: its variable becomes the parameter, and the
   parameter its twin. Other [Let]s of a variable to a variable stay. *)
Fixpoint twin_expr (sites active : positions) (pairs : twinned)
    (pending : list variable) (e : expr) {struct e} : expr :=
  match e with
  | Let x kind d body =>
    match pending, alias_of d with
    | p :: rest, Some q =>
      if Pos.eqb q p
      then twin_expr sites active ((x, p) :: tags_without [x] pairs) rest body
      else
        Let x kind d
          (twin_expr sites active (tags_without [x] pairs) pending body)
    | _, _ =>
      Let x kind (twin_named pairs d)
        (twin_expr sites active (tags_without [x] pairs) [] body)
    end
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (twin_expr sites active (tags_without xs pairs) [] body)
  | Let_static bindings body =>
    Let_static bindings (twin_expr sites active pairs [] body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k
      (twin_handler sites active pairs (positions_of sites k) h)
      (twin_expr sites ((k, positions_of sites k) :: active) pairs [] body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map
         (fun '(k, h) =>
            (k,
             twin_handler sites (active_under sites handlers active) pairs
               (positions_of sites k) h))
         handlers)
      (twin_expr sites (active_under sites handlers active) pairs [] body)
  | Apply _ => e
  | Apply_cont ac => Apply_cont (twin_apply_cont active pairs ac)
  | Switch scrutinee arms =>
    Switch scrutinee
      (map (fun '(i, ac) => (i, twin_apply_cont active pairs ac)) arms)
  | Invalid => e
  end
with twin_handler (sites active : positions) (pairs : twinned)
    (ts : list nat) (h : continuation_handler) {struct h}
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler (twin_params_list ts params handler) (twin_metadata ts metadata)
      (twin_expr sites active (tags_without params pairs)
         (moved_from ts 0 params) handler)
  end.

(* ======================================================================== *)
(* The test                                                                 *)
(* ======================================================================== *)

(* The expression begins with a [Let] of a variable to each of the
   parameters given, in their order. Before each there may be [Let]s of a
   variable to a variable that bind and read none of the variables to
   avoid: they are there where the head binds two parameters again and
   only the second gets a twin. *)
Fixpoint head_ok (avoid pending : list variable) (e : expr) {struct e}
    : bool :=
  match pending with
  | [] => true
  | p :: rest =>
    match e with
    | Let x _ d body =>
      match alias_of d with
      | Some q =>
        if Pos.eqb q p then head_ok avoid rest body
        else
          negb (among x avoid) && negb (among q avoid)
          && head_ok avoid pending body
      | None => false
      end
    | _ => false
    end
  end.

(* The handler begins with the [Let]s of its parameters at the positions
   [ts], and its new parameters are distinct. The [Let]s between them bind
   and read none of those parameters and none of the variables that take
   their places. *)
Definition handler_twins_fit (ts : list nat) (params : list variable)
    (handler : expr) : bool :=
  distinct (twin_params_list ts params handler)
  && head_ok
       (twin_names (moved_from ts 0 params) handler
        ++ moved_from ts 0 params)
       (moved_from ts 0 params) handler.

(* What the rewrite asks: every handler outside the bodies of code passes
   [handler_twins_fit], and no call returns or raises to a continuation
   with twins, since a call gives it values that the term does not show. *)
Fixpoint twin_ok (sites active : positions) (e : expr) {struct e} : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    twin_ok sites active body
  | Let_cont_non_recursive k h body =>
    twin_handler_ok sites active (positions_of sites k) h
    && twin_ok sites ((k, positions_of sites k) :: active) body
  | Let_cont_recursive handlers body =>
    forallb
      (fun '(k, h) =>
         twin_handler_ok sites (active_under sites handlers active)
           (positions_of sites k) h)
      handlers
    && twin_ok sites (active_under sites handlers active) body
  | Apply ap =>
    no_positions active (ap_continuation ap)
    && no_positions active (ap_exn_continuation ap)
  | Apply_cont _ | Switch _ _ | Invalid => true
  end
with twin_handler_ok (sites active : positions) (ts : list nat)
    (h : continuation_handler) {struct h} : bool :=
  match h with
  | Handler params _ handler =>
    handler_twins_fit ts params handler && twin_ok sites active handler
  end.

(* The rewrite, for the positions given: the term rewritten where the
   test passes, and the term as it is otherwise. *)
Definition twin_at (sites : positions) (e : expr) : expr :=
  if twin_ok sites [] e then twin_expr sites [] [] [] e else e.

(* The result refines the term under all environments, whatever the
   positions. *)
Definition twin_at_refines_statement : Prop :=
  ∀ (sites : positions) (e : expr), expr_refines e (twin_at sites e).

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* The positions of the twins in the result: for each continuation, one
   for each twin, after its parameters in the term. *)
Fixpoint twin_sites (sites : positions) (e : expr) {struct e} : positions :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    twin_sites sites body
  | Let_cont_non_recursive k h body =>
    handler_twin_sites sites k h ++ twin_sites sites body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(k, h) => handler_twin_sites sites k h) handlers
    ++ twin_sites sites body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with handler_twin_sites (sites : positions) (k : continuation)
    (h : continuation_handler) {struct h} : positions :=
  match h with
  | Handler params _ handler =>
    (k,
     seq (length params)
       (length (moved_from (positions_of sites k) 0 params)))
    :: twin_sites sites handler
  end.

(* [twin_expr], then FlambdaUntagParamsSpec.untag_expr at the positions of
   the twins, where the tests of both pass; the term as it is otherwise. *)
Definition twin_untag_at (sites : positions) (e : expr) : expr :=
  if twin_ok sites [] e
     && untag_ok (twin_sites sites e) [] [] [] (twin_expr sites [] [] [] e)
  then untag_expr (twin_sites sites e) [] [] [] (twin_expr sites [] [] [] e)
  else e.

(* The result refines the term under all environments, whatever the
   positions. *)
Definition twin_untag_at_refines_statement : Prop :=
  ∀ (sites : positions) (e : expr), expr_refines e (twin_untag_at sites e).

(* ======================================================================== *)
(* The positions that the pass is run with                                  *)
(* ======================================================================== *)

(* What follows the [Let] that binds the parameter again, if the
   expression comes to it through [Let]s of a variable to a variable. *)
Fixpoint after_alias (p : variable) (e : expr) {struct e} : option expr :=
  match e with
  | Let _ _ d body =>
    match alias_of d with
    | Some q => if Pos.eqb q p then Some body else after_alias p body
    | None => None
    end
  | _ => None
  end.

(* The positions of the parameters of kind [Value] that the [Let]s at the
   head of the handler bind again, in the order of the parameters; [i] is
   the position of the first parameter. *)
Fixpoint head_positions (i : nat) (params : list variable)
    (kinds : list flambda_kind) (e : expr) : list nat :=
  match params, kinds with
  | p :: params, kind :: kinds =>
    match (if kind_eqb kind Value then after_alias p e else None) with
    | Some rest => i :: head_positions (S i) params kinds rest
    | None => head_positions (S i) params kinds e
    end
  | _, _ => []
  end.

(* The positions of [head_positions] in every handler that is not an
   exception handler, outside the bodies of code. *)
Fixpoint twin_candidates (e : expr) {struct e} : positions :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    twin_candidates body
  | Let_cont_non_recursive k h body =>
    handler_twin_candidates k h ++ twin_candidates body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(k, h) => handler_twin_candidates k h) handlers
    ++ twin_candidates body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with handler_twin_candidates (k : continuation) (h : continuation_handler)
    {struct h} : positions :=
  match h with
  | Handler params metadata handler =>
    (k,
     if hm_is_exn_handler metadata then []
     else head_positions 0 params (hm_params_kinds metadata) handler)
    :: twin_candidates handler
  end.

(* The positions that the test of the rewrite refuses: all those of a
   continuation that a call returns or raises to, or whose handler fails
   [handler_twins_fit]. *)
Fixpoint twin_blame (sites active : positions) (e : expr) {struct e}
    : list (continuation * nat) :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    twin_blame sites active body
  | Let_cont_non_recursive k h body =>
    twin_handler_blame sites active k h
    ++ twin_blame sites ((k, positions_of sites k) :: active) body
  | Let_cont_recursive handlers body =>
    flat_map
      (fun '(k, h) =>
         twin_handler_blame sites (active_under sites handlers active) k h)
      handlers
    ++ twin_blame sites (active_under sites handlers active) body
  | Apply ap =>
    all_of active (ap_continuation ap)
    ++ all_of active (ap_exn_continuation ap)
  | Apply_cont _ | Switch _ _ | Invalid => []
  end
with twin_handler_blame (sites active : positions) (k : continuation)
    (h : continuation_handler) {struct h} : list (continuation * nat) :=
  match h with
  | Handler params _ handler =>
    (if handler_twins_fit (positions_of sites k) params handler then []
     else map (fun u => (k, u)) (positions_of sites k))
    ++ twin_blame sites active handler
  end.

(* The position in the term of the parameter whose twin is at the
   position [o] of the result. [new] has the positions of the twins of each
   continuation, the first being the number of its parameters in the term. *)
Definition twin_origin (sites new : positions) (o : continuation * nat)
    : list (continuation * nat) :=
  let '(k, u) := o in
  match positions_of new k with
  | n :: _ =>
    match nth_error (positions_of sites k) (u - n) with
    | Some i => [(k, i)]
    | None => []
    end
  | [] => []
  end.

(* Positions are taken away until the test of the rewrite refuses
   none, and FlambdaUntagParamsSpec.blame refuses none of the twins
   in the result, or no fuel is left. *)
Fixpoint twin_settle (fuel : nat) (sites : positions) (e : expr)
    : positions :=
  match fuel with
  | O => sites
  | S fuel =>
    match twin_blame sites [] e with
    | [] =>
      match
        blame (twin_sites sites e) [] [] [] (twin_expr sites [] [] [] e)
      with
      | [] => sites
      | refused =>
        twin_settle fuel
          (prune (flat_map (twin_origin sites (twin_sites sites e)) refused)
             sites)
          e
      end
    | refused => twin_settle fuel (prune refused sites) e
    end
  end.

(* The candidates, less those refused. They are not chosen as Simplify
   chooses: the head of FlambdaUntagParamsSpec.v says how the two differ. *)
Definition twin_positions (e : expr) : positions :=
  twin_settle (S (count_positions (twin_candidates e))) (twin_candidates e) e.

(* The pass, at [twin_positions]; the term as it is where there is no
   candidate. *)
Definition twin_params (e : expr) : expr :=
  match count_positions (twin_candidates e) with
  | O => e
  | S _ => twin_untag_at (twin_positions e) e
  end.
