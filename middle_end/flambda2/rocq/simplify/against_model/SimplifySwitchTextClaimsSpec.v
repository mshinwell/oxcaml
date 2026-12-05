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

(* CR mshinwell: one definition of this file writes out lines of
   Simplify_switch_expr.v, Simplify's Rocq text: [switch_arm_meet] is
   the function of lines 1679 to 1686, the function that
   [simplify_switch] gives [TI.Map.filter_map], with the environment at
   the use and the type of the scrutinee named. That file follows
   middle_end/flambda2/simplify/simplify_switch_expr.ml and carries its
   header. [filter_map_bindings_text] and [ti_filter_map_text_claim] are
   a walk of a list and a contract in this file's own words: they cite
   lines 442 to 452 of the standard library's map.ml for the order of
   the calls, and write out none of them. This file has the MIT header of
   the files written for these proofs; the transcription rule
   gives that donor's LGPL 2.1/linking-exception notice. Are additional
   donor credits needed for the lines written out? *)

(* This file states contracts for the way down of a [Switch] in the form
   of the states, which the walk of SimplifySwitchDownCallsSpec.v takes as
   premises. They are unproved claims. README.md explains the terms
   contract, form of the states, keeps the states and list of record.

   The text of [simplify_switch] (Simplify_switch_expr.v 1667 to 1754;
   simplify/simplify_switch_expr.ml 1040 to 1096) and of [simplify_arm]
   (Simplify_switch_expr.v 1369 to 1427; simplify_switch_expr.ml 848 to
   887) makes calls that take a function. The list of record
   (SimplifyTextCallsSpec.v, SimplifyCallSites.v) has no site of this
   text, so the walk assumes that these calls keep the states:
   [used_flow_keeps], [arm_flow_keeps], [arm_arity_keeps],
   [specialize_keeps] and [filter_map_keeps], grouped as [switch_keeps].
   It also assumes [switch_bindings_held], that the bindings of a held map
   of arms are held, and [ti_filter_map_text_claim], that
   [TI.Map.filter_map] runs as [filter_map_bindings_text].

   [Target_ocaml_int.Map] is [Container_types.Make_map]
   (numbers/target_ocaml_int.ml 613; algorithms/container_types.ml 316 to
   320), which includes [Map.Make] (container_types.ml 33 to 34), so its
   [filter_map] is that of stdlib/map.ml 442 to 452 at 047489e270. That
   function visits the left subtree, applies the function to the binding
   ("call [f] in the expected left-to-right order"), then the right
   subtree: it visits the keys in increasing order, which is the order of
   [ti_bindings] by the field [ti_sorted] of [switches]. *)

From Stdlib Require Import List.
From Simplify Require Import Port_monad.
Require Simplify.Simplify_switch_expr.
From Simplify.decl Require Simplify_import Downwards_acc Flow Flambda
  Flambda2_types Flambda_arity Flambda_kind List Name_occurrences Simple
  Target_ocaml_int Apply_cont_rewrite_id Continuation Are_lifting_conts
  Switch_arm Or_bottom.
From SimplifyAgainstModel Require Import SimplifySwitchReadingsSpec.
From SimplifyAgainstModel Require SimplifySwitchTextClaimsText.
From SimplifyAgainstModel Require Export SimplifyStatesSpec
  SimplifyCodesDecl.
Import ListNotations.

(* ======================================================================== *)
(* 1. The walk of [TI.Map.filter_map]                                       *)
(* ======================================================================== *)

(* [filter_map_bindings_text f l] applies [f] to each binding of [l] in
   turn, from the first, and answers [(i, b)] for each binding [(i, a)] at
   which [f] answers [Some b]. *)
Fixpoint filter_map_bindings_text {K A B : Type}
    (f : K -> A -> M (option B)) (l : list (K * A)) {struct l}
    : M (list (K * B)) :=
  match l with
  | [] => ret []
  | (i, a) :: l =>
    let* o := f i a in
    let* r := filter_map_bindings_text f l in
    match o with
    | Some b => ret ((i, b) :: r)
    | None => ret r
    end
  end.

(* From the same fuel and state, [TI.Map.filter_map f m] and the walk of
   [ti_bindings] of [m] both run out of fuel, raise the same exception in
   the same state, or return in the same state, with [ti_bindings] of the
   map answered equal to the list answered. *)
Definition ti_filter_map_text_claim (S : switch_readings) : Prop :=
  forall (A B : Type)
    (f : Simplify.decl.Target_ocaml_int.t -> A -> M (option B))
    (m : Simplify.decl.Target_ocaml_int.Map.t A) (n : nat)
    (st : ocaml_state),
    match run (Simplify.decl.Target_ocaml_int.Map.filter_map f m) n st,
          run (filter_map_bindings_text f (ti_bindings S A m)) n st with
    | Returned m' st1, Returned l st2 =>
      st1 = st2 /\ ti_bindings S B m' = l
    | Raised e1 st1, Raised e2 st2 => e1 = e2 /\ st1 = st2
    | Out_of_fuel, Out_of_fuel => True
    | _, _ => False
    end.

(* [switch_arm_meet] is the function that [simplify_switch] gives
   [TI.Map.filter_map], written out from Simplify_switch_expr.v 1679 to
   1686, with the environment at the use and the type of the scrutinee as
   inputs. *)
Definition switch_arm_meet
    (typing_env_at_use : Simplify.decl.Flambda2_types.Typing_env.t)
    (scrutinee_ty : Simplify.decl.Flambda2_types.t)
    (arm : Simplify.decl.Target_ocaml_int.t)
    (action : Simplify.decl.Switch_arm.t)
    : M (option (Simplify.decl.Switch_arm.t
                 * Simplify.decl.Flambda2_types.Typing_env.t)) :=
  let* shape := Simplify.decl.Flambda2_types.this_naked_immediate arm in
  let! tmp2 :=
    Simplify.decl.Flambda2_types.meet typing_env_at_use scrutinee_ty shape
  in
  match tmp2 with
  | Simplify.decl.Or_bottom.Bottom => ret None
  | Simplify.decl.Or_bottom.Ok (_meet_ty, env_at_use) =>
    ret (Some (action, env_at_use))
  end.

(* ======================================================================== *)
(* 2. Calls that take a function keep the states                            *)
(* ======================================================================== *)

(* The module [Text] of SimplifySwitchTextClaimsText.v. *)
Module Text := SimplifySwitchTextClaimsText.Text.

(* Given the names from Simplify_switch_expr.v 1715, the call of
   [DA.map_flow_acc] at [Flow.Acc.add_used_in_current_handler] on lines
   1716 to 1717 keeps the states (simplify_switch_expr.ml 1072 to 1074). *)
Definition used_flow_keeps (St : states) : Prop :=
  forall (dacc : Simplify.decl.Downwards_acc.t)
    (names : Simplify.decl.Name_occurrences.t),
    call_keeps St (dacc, names) (Text.used_flow_text dacc names).

(* Given the continuation from Simplify_switch_expr.v 1418, the call of
   [DA.map_flow_acc] at [Flow.Acc.add_apply_cont_args] on lines 1419 to
   1420 keeps the states (simplify_switch_expr.ml 878 to 882). *)
Definition arm_flow_keeps (St : states) : Prop :=
  forall (dacc : Simplify.decl.Downwards_acc.t)
    (rewrite_id : Simplify.decl.Apply_cont_rewrite_id.t)
    (k : Simplify.decl.Continuation.t)
    (args : list Simplify.decl.Simple.t),
    call_keeps St (dacc, rewrite_id, k, args)
      (Text.arm_flow_text dacc rewrite_id k args).

(* The computation of the arity of an arm's arguments, by [List.map] then
   [Flambda_arity.create_singletons], keeps the states: the expression
   bound to [arity] at Simplify_switch_expr.v 1400 to 1407
   (simplify_switch_expr.ml 869 to 871). *)
Definition arm_arity_keeps (St : states) : Prop :=
  forall arg_types : list Simplify.decl.Flambda2_types.t,
    call_keeps St arg_types (Text.arm_arity_text arg_types).

(* The choice of a specialization and its effect on the accumulator keep
   the states: the expression bound to [dacc] at Simplify_switch_expr.v
   1726 to 1741 (simplify_switch_expr.ml 1080 to 1089), where
   [decide_continuation_specialization] calls [Profile.record_with_counters]
   at two functions. *)
Definition specialize_keeps (St : states) : Prop :=
  forall (dacc : Simplify.decl.Downwards_acc.t)
    (switch : Simplify.decl.Flambda.Switch.t)
    (scrutinee : Simplify.decl.Simple.t),
    call_keeps St (dacc, switch, scrutinee)
      (Text.specialize_text dacc switch scrutinee).

(* The call of [TI.Map.filter_map] at [switch_arm_meet] keeps the states
   (Simplify_switch_expr.v 1678 to 1687; simplify_switch_expr.ml 1048 to
   1054), so the map answered is held and the state after has [ok]. *)
Definition filter_map_keeps (St : states) : Prop :=
  forall (te : Simplify.decl.Flambda2_types.Typing_env.t)
    (sty : Simplify.decl.Flambda2_types.t)
    (arms :
       Simplify.decl.Target_ocaml_int.Map.t
         Simplify.decl.Switch_arm.t),
    call_keeps St (te, sty, arms)
      (Simplify.decl.Target_ocaml_int.Map.filter_map
         (switch_arm_meet te sty) arms).

(* The five premises on calls, under one name. *)
Definition switch_keeps (St : states) : Prop :=
  used_flow_keeps St /\ arm_flow_keeps St /\ arm_arity_keeps St
  /\ specialize_keeps St /\ filter_map_keeps St.

(* ======================================================================== *)
(* 3. The bindings of a held map                                            *)
(* ======================================================================== *)

(* At a state with [ok], the bindings that [ti_bindings] gives of a held
   map of arms are held, and so are those of a held map of the arms kept,
   each with the typing environment at its use. It is a law of the kind
   of [held_parts_by_call] (SimplifyHeldLawsSpec.v). *)
(* CR-someday mshinwell: [switch_bindings_held] uses [ti_bindings]; no
   contract of this folder says that the bindings call of the map returns
   that list without changing the state. *)
Definition switch_bindings_held (St : states) (S : switch_readings)
    : Prop :=
  (forall (s : ocaml_state)
     (m : Simplify.decl.Target_ocaml_int.Map.t
            Simplify.decl.Switch_arm.t)
     (b : Simplify.decl.Target_ocaml_int.t
          * Simplify.decl.Switch_arm.t),
     ok St s -> held St s m -> In b (ti_bindings S _ m) -> held St s b)
  /\ (forall (s : ocaml_state)
        (m : Simplify.decl.Target_ocaml_int.Map.t
               (Simplify.decl.Switch_arm.t
                * Simplify.decl.Flambda2_types.Typing_env.t))
        (b : Simplify.decl.Target_ocaml_int.t
             * (Simplify.decl.Switch_arm.t
                * Simplify.decl.Flambda2_types.Typing_env.t)),
        ok St s -> held St s m -> In b (ti_bindings S _ m) -> held St s b).
