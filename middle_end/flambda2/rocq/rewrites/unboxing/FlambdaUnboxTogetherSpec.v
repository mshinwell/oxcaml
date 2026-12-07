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


(* Unboxing together the boxed numbers that continuations pass to each other.
   It is a normalisation that refines.

   This file is to be reviewed: [unbox_together_knowing] and what it is
   made of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement. A round of the
   first phase of the validation applies the pass to the term before
   Simplify, after FlambdaUntagParamsSpec.untag_params
   (FlambdaValidateSpec.normalise_expr_params_knowing). The positions that
   the pass is run with ([together_positions]) are extracted and run too,
   and are not trusted: [together_at] tests the positions that it is given.

   An int64 accumulator that the source keeps in a reference and sets on
   some turns of a loop can become a parameter of the loop and of the join
   in its body, each given the parameter of the other. When the types of the
   parameters show the box, Simplify makes it a naked number in both
   ([Optimistic_unboxing_decision.make_optimistic_number_decision]). This
   pass decides for a set of positions at once, as FlambdaUntagParamsSpec.v
   does for tagged immediates, and uses the definitions of that file.

   For one sort of box, [together_ok] checks the positions given before
   [together_expr] makes their parameters naked numbers. Each argument at
   such a position must be an unboxed parameter or a box whose number
   [shown_number] finds; the rewrite passes the number, and replaces an
   unboxing of an unboxed parameter at this sort by the parameter itself.
   Unlike Simplify, it leaves a parameter boxed if something else uses the
   box. [unbox_together_knowing] tries each sort at which the term unboxes
   a variable outside code.

   The statement is that, given facts about symbols alone that hold in the
   static environment, the result refines the term. The statements on
   renaming and on keeping scope are in FlambdaUnboxVariantsRenameSpec.v
   and FlambdaUnboxInScopeRenameSpec.v. The README.md of
   middle_end/flambda2/rocq/ explains the terms refinement, normalisation
   and the term before. *)

From Stdlib Require Import ZArith List Bool Arith.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaPrimitive FlambdaSemanticsSpec
  FlambdaNormaliseSpec FlambdaUnboxParamsSpec FlambdaUnboxVariantsSpec
  FlambdaUnboxInScopeSpec FlambdaUntagParamsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* The number that the term shows to be in the box [s]
   ([certain_projection]): a constant of the kind, or what a [Let] in
   scope boxed. It is refused if it mentions an unboxed variable. *)
Definition shown_number (boxed : boxable_number) (unboxed : list variable)
    (known : facts) (s : simple) : option simple :=
  match
    certain_projection known (Unbox_number boxed) (unboxed_kind boxed) s
  with
  | Some number =>
    if none_in unboxed (fun p => var_in_simple p number) then Some number
    else None
  | None => None
  end.

(* The argument itself if it is an unboxed parameter, and [shown_number]
   otherwise. *)
Definition unboxed_simple (boxed : boxable_number) (unboxed : list variable)
    (known : facts) (s : simple) : option simple :=
  match s with
  | Var x =>
    if among x unboxed then Some s else shown_number boxed unboxed known s
  | Symbol _ | Const _ => shown_number boxed unboxed known s
  end.

Definition unbox_arg (boxed : boxable_number) (unboxed : list variable)
    (known : facts) (s : simple) : simple :=
  match unboxed_simple boxed unboxed known s with
  | Some s' => s'
  | None => s
  end.

(* The arguments of an application of a continuation whose positions [us]
   are unboxed: the other arguments first, then those at [us] in reverse
   order, rewritten by [unbox_arg]. *)
Definition together_args (boxed : boxable_number) (us : list nat)
    (unboxed : list variable) (known : facts) (args : list simple)
    : list simple :=
  kept_from us 0 args
  ++ rev (map (unbox_arg boxed unboxed known) (moved_from us 0 args)).

Definition together_apply_cont (boxed : boxable_number) (active : positions)
    (unboxed : list variable) (known : facts) (ac : apply_cont)
    : apply_cont :=
  {| ac_continuation := ac_continuation ac;
     ac_args :=
       together_args boxed (positions_of active (ac_continuation ac))
         unboxed known (ac_args ac);
     ac_trap_action := ac_trap_action ac |}.

(* The variable that [d] unboxes, if [d] is the unboxing of a variable at
   the sort of box given. Sorts are compared by the kind of their number. *)
Definition unbox_of (boxed : boxable_number) (d : named) : option variable :=
  match d with
  | Prim (Unary (Unbox_number boxed')) [Var p] =>
    if kind_eqb (unboxed_kind boxed') (unboxed_kind boxed) then Some p
    else None
  | _ => None
  end.

(* Unboxing an unboxed parameter at the given sort becomes the parameter
   itself. *)
Definition together_named (boxed : boxable_number) (unboxed : list variable)
    (d : named) : named :=
  match unbox_of boxed d with
  | Some p => if among p unboxed then Simple (Var p) else d
  | None => d
  end.

Definition together_metadata (boxed : boxable_number) (us : list nat)
    (metadata : handler_metadata) : handler_metadata :=
  {| hm_params_kinds :=
       kept_from us 0 (hm_params_kinds metadata)
       ++ map (fun _ => unboxed_kind boxed)
            (rev (moved_from us 0 (hm_params_kinds metadata)));
     hm_params_subkinds :=
       kept_from us 0 (stated_of_params metadata)
       ++ map (fun _ => any_value)
            (rev (moved_from us 0 (stated_of_params metadata)));
     hm_is_exn_handler := hm_is_exn_handler metadata |}.

Fixpoint together_expr (boxed : boxable_number) (sites active : positions)
    (unboxed : list variable) (known : facts) (e : expr) {struct e} : expr :=
  match e with
  | Let x kind d body =>
    Let x kind (together_named boxed unboxed d)
      (together_expr boxed sites active (without [x] unboxed)
         (facts_under_let known x d) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (together_expr boxed sites active (without xs unboxed)
         (facts_under_params known xs) body)
  | Let_static bindings body =>
    Let_static bindings
      (together_expr boxed sites active unboxed
         (facts_under_statics known bindings) body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k
      (together_handler boxed sites active unboxed known
         (positions_of sites k) h)
      (together_expr boxed sites ((k, positions_of sites k) :: active)
         unboxed known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map
         (fun '(k, h) =>
            (k,
             together_handler boxed sites
               (active_under sites handlers active) unboxed known
               (positions_of sites k) h))
         handlers)
      (together_expr boxed sites (active_under sites handlers active)
         unboxed known body)
  | Apply _ => e
  | Apply_cont ac =>
    Apply_cont (together_apply_cont boxed active unboxed known ac)
  | Switch scrutinee arms =>
    Switch scrutinee
      (map
         (fun '(i, ac) =>
            (i, together_apply_cont boxed active unboxed known ac))
         arms)
  | Invalid => e
  end
with together_handler (boxed : boxable_number) (sites active : positions)
    (unboxed : list variable) (known : facts) (us : list nat)
    (h : continuation_handler) {struct h} : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler (untag_params_list us params) (together_metadata boxed us metadata)
      (together_expr boxed sites active (untagged_under us params unboxed)
         (facts_under_params known params) handler)
  end.

(* ======================================================================== *)
(* The test                                                                 *)
(* ======================================================================== *)

Definition unboxed_arg (boxed : boxable_number) (unboxed : list variable)
    (known : facts) (s : simple) : bool :=
  match unboxed_simple boxed unboxed known s with
  | Some _ => true
  | None => false
  end.

Definition together_args_ok (boxed : boxable_number)
    (unboxed : list variable) (known : facts) (us : list nat)
    (args : list simple) : bool :=
  none_in unboxed (fun p => var_in_simples p (kept_from us 0 args))
  && forallb (unboxed_arg boxed unboxed known) (moved_from us 0 args).

Definition together_apply_cont_ok (boxed : boxable_number)
    (active : positions) (unboxed : list variable) (known : facts)
    (ac : apply_cont) : bool :=
  together_args_ok boxed unboxed known
    (positions_of active (ac_continuation ac)) (ac_args ac).

Definition reads_unboxed (boxed : boxable_number) (unboxed : list variable)
    (d : named) : bool :=
  match unbox_of boxed d with
  | Some p => among p unboxed
  | None => false
  end.

Definition together_named_ok (boxed : boxable_number)
    (unboxed : list variable) (d : named) : bool :=
  reads_unboxed boxed unboxed d
  || none_in unboxed (fun p => var_in_named p d).

Fixpoint together_ok (boxed : boxable_number) (sites active : positions)
    (unboxed : list variable) (known : facts) (e : expr) {struct e} : bool :=
  match e with
  | Let x _ d body =>
    together_named_ok boxed unboxed d
    && together_ok boxed sites active (without [x] unboxed)
         (facts_under_let known x d) body
  | Let_set_of_closures xs _ slots body =>
    none_in unboxed (fun p => var_in_value_slots p slots)
    && together_ok boxed sites active (without xs unboxed)
         (facts_under_params known xs) body
  | Let_static bindings body =>
    none_in unboxed (fun p => existsb (var_in_static_binding p) bindings)
    && together_ok boxed sites active unboxed
         (facts_under_statics known bindings) body
  | Let_cont_non_recursive k h body =>
    together_handler_ok boxed sites active unboxed known
      (positions_of sites k) h
    && together_ok boxed sites ((k, positions_of sites k) :: active) unboxed
         known body
  | Let_cont_recursive handlers body =>
    forallb
      (fun '(k, h) =>
         together_handler_ok boxed sites (active_under sites handlers active)
           unboxed known (positions_of sites k) h)
      handlers
    && together_ok boxed sites (active_under sites handlers active) unboxed
         known body
  | Apply ap =>
    none_in unboxed
      (fun p =>
         match ap_callee ap with
         | Some callee => var_in_simple p callee
         | None => false
         end
         || var_in_simples p (ap_args ap)
         || var_in_simples p (exn_extra_simples ap))
    && no_positions active (ap_continuation ap)
    && no_positions active (ap_exn_continuation ap)
  | Apply_cont ac => together_apply_cont_ok boxed active unboxed known ac
  | Switch scrutinee arms =>
    none_in unboxed (fun p => var_in_simple p scrutinee)
    && forallb
         (fun '(_, ac) => together_apply_cont_ok boxed active unboxed known ac)
         arms
  | Invalid => true
  end
with together_handler_ok (boxed : boxable_number) (sites active : positions)
    (unboxed : list variable) (known : facts) (us : list nat)
    (h : continuation_handler) {struct h} : bool :=
  match h with
  | Handler params metadata handler =>
    handler_fits us params metadata
    && together_ok boxed sites active (untagged_under us params unboxed)
         (facts_under_params known params) handler
  end.

(* The pass for the positions [sites]: the rewritten term if
   [together_ok] accepts the whole term with nothing in scope unboxed, and
   the term unchanged otherwise. *)
Definition together_at (boxed : boxable_number) (sites : positions)
    (known : facts) (e : expr) : expr :=
  if together_ok boxed sites [] [] known e
  then together_expr boxed sites [] [] known e
  else e.

(* ======================================================================== *)
(* The positions that the pass is run with                                  *)
(* ======================================================================== *)

Fixpoint together_args_blame (boxed : boxable_number) (origin : origin_map)
    (known : facts) (k : continuation) (us : list nat) (i : nat)
    (args : list simple) : list (continuation * nat) :=
  match args with
  | [] => []
  | a :: args =>
    (if at_position us i
     then if unboxed_arg boxed (map fst origin) known a then [] else [(k, i)]
     else origins origin (fun x => var_in_simple x a))
    ++ together_args_blame boxed origin known k us (S i) args
  end.

Definition together_apply_cont_blame (boxed : boxable_number)
    (active : positions) (origin : origin_map) (known : facts)
    (ac : apply_cont) : list (continuation * nat) :=
  together_args_blame boxed origin known (ac_continuation ac)
    (positions_of active (ac_continuation ac)) 0 (ac_args ac).

Fixpoint together_blame (boxed : boxable_number) (sites active : positions)
    (origin : origin_map) (known : facts) (e : expr) {struct e}
    : list (continuation * nat) :=
  match e with
  | Let x _ d body =>
    (if reads_unboxed boxed (map fst origin) d then []
     else origins origin (fun y => var_in_named y d))
    ++ together_blame boxed sites active (unbind x origin)
         (facts_under_let known x d) body
  | Let_set_of_closures xs _ slots body =>
    origins origin (fun y => var_in_value_slots y slots)
    ++ together_blame boxed sites active
         (filter (fun '(x, _) => negb (among x xs)) origin)
         (facts_under_params known xs) body
  | Let_static bindings body =>
    origins origin (fun y => existsb (var_in_static_binding y) bindings)
    ++ together_blame boxed sites active origin
         (facts_under_statics known bindings) body
  | Let_cont_non_recursive k h body =>
    together_handler_blame boxed sites active origin known k h
    ++ together_blame boxed sites ((k, positions_of sites k) :: active) origin
         known body
  | Let_cont_recursive handlers body =>
    flat_map
      (fun '(k, h) =>
         together_handler_blame boxed sites
           (active_under sites handlers active) origin known k h)
      handlers
    ++ together_blame boxed sites (active_under sites handlers active) origin
         known body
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
  | Apply_cont ac => together_apply_cont_blame boxed active origin known ac
  | Switch scrutinee arms =>
    origins origin (fun y => var_in_simple y scrutinee)
    ++ flat_map
         (fun '(_, ac) =>
            together_apply_cont_blame boxed active origin known ac)
         arms
  | Invalid => []
  end
with together_handler_blame (boxed : boxable_number)
    (sites active : positions) (origin : origin_map) (known : facts)
    (k : continuation) (h : continuation_handler) {struct h}
    : list (continuation * nat) :=
  match h with
  | Handler params metadata handler =>
    (if handler_fits (positions_of sites k) params metadata then []
     else map (fun u => (k, u)) (positions_of sites k))
    ++ together_blame boxed sites active
         (origins_under k (positions_of sites k) params origin)
         (facts_under_params known params) handler
  end.

Fixpoint together_settle (boxed : boxable_number) (fuel : nat)
    (sites : positions) (known : facts) (e : expr) : positions :=
  match fuel with
  | O => sites
  | S fuel =>
    match together_blame boxed sites [] [] known e with
    | [] => sites
    | refused => together_settle boxed fuel (prune refused sites) known e
    end
  end.

(* CR-someday mshinwell: [together_positions]: no statement of rewrites/
   says that [together_ok] accepts the positions that it finds. *)
Definition together_positions (boxed : boxable_number) (known : facts)
    (e : expr) : positions :=
  together_settle boxed (S (count_positions (candidates e))) (candidates e)
    known e.

(* The pass for one sort of box, with the positions that it finds. *)
Definition unbox_together_of (boxed : boxable_number) (known : facts)
    (e : expr) : expr :=
  together_at boxed (together_positions boxed known e) known e.

(* The sorts of box at which the term unboxes a variable outside code, in
   the order of the unboxings. *)
Fixpoint unboxed_sorts (e : expr) {struct e} : list boxable_number :=
  match e with
  | Let _ _ d body =>
    match d with
    | Prim (Unary (Unbox_number boxed)) [Var _] => boxed :: unboxed_sorts body
    | _ => unboxed_sorts body
    end
  | Let_set_of_closures _ _ _ body | Let_static _ body => unboxed_sorts body
  | Let_cont_non_recursive _ h body =>
    handler_unboxed_sorts h ++ unboxed_sorts body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(_, h) => handler_unboxed_sorts h) handlers
    ++ unboxed_sorts body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with handler_unboxed_sorts (h : continuation_handler) {struct h}
    : list boxable_number :=
  match h with
  | Handler _ _ handler => unboxed_sorts handler
  end.

(* The sorts of [sorts] that [seen] does not have, each kept at its first
   occurrence only. *)
Fixpoint sorts_once (seen sorts : list boxable_number)
    : list boxable_number :=
  match sorts with
  | [] => []
  | boxed :: sorts =>
    if existsb
         (fun boxed' => kind_eqb (unboxed_kind boxed') (unboxed_kind boxed))
         seen
    then sorts_once seen sorts
    else boxed :: sorts_once (boxed :: seen) sorts
  end.

Fixpoint unbox_together_all (boxes : list boxable_number) (known : facts)
    (e : expr) : expr :=
  match boxes with
  | [] => e
  | boxed :: boxes =>
    unbox_together_all boxes known (unbox_together_of boxed known e)
  end.

(* The pass, for each sort at which the term unboxes a variable outside
   code, in turn. *)
Definition unbox_together_knowing (known : facts) (e : expr) : expr :=
  unbox_together_all (sorts_once [] (unboxed_sorts e)) known e.

(* If the facts given are about symbols alone and hold in the static
   environment, the result refines the term ([refines_where_known]). *)
Definition unbox_together_knowing_symbols_refines_statement : Prop :=
  refines_where_known unbox_together_knowing.
