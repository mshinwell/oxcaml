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

(* THE TEXT CLAIMS AND THE KEEPS OF THE WAY DOWN OF A [Switch] IN THE FORM
   OF THE STATES. Premises only: each is ASSUMED where a statement takes
   it, and none is proved here.

   WHAT IT IS OF. The text of [simplify_switch] (Simplify_switch_expr.v
   1667 to 1754; simplify/simplify_switch_expr.ml 1040 to 1096) and of
   [simplify_arm] (Simplify_switch_expr.v 1369 to 1427;
   simplify_switch_expr.ml 848 to 887) has calls that take a function.
   The list of record (SimplifyTextCallsSpec.v, by the sites of
   SimplifyCallSites.v) has no site of this text, so the keeping of the
   states at those calls is not had from it. A walk of the text in the
   form of the states (SimplifySwitchDownCallsSpec.v) takes the five
   premises here in its place.

   WHAT IS HERE.
   - [filter_map_bindings_text] and [ti_filter_map_text_claim]: the
     declared [TI.Map.filter_map] runs as the walk of the bindings of the
     map, in the order of [ti_bindings], the function on each binding in
     turn, and the map answered has the bindings that the walk keeps. A
     CONTRACT OF TEXT, in the manner of [fold_left_map2_text_claim]
     (SimplifyFoldLeftMap2TextSpec.v). THE FUNCTION IT STANDS FOR:
     [Target_ocaml_int.Map] is [Container_types.Make_map] of
     [Container_types.Make] (middle_end/flambda2/numbers/
     target_ocaml_int.ml 613; middle_end/flambda2/algorithms/
     container_types.ml 316 to 320), which includes the standard
     library's [Map.Make] (container_types.ml 33 to 34) and does not
     define [filter_map] again; so it is [filter_map] of [Map.Make] in
     stdlib/map.ml, lines 442 to 452 at 047489e270. Read there: the
     left subtree, then the function on the binding ("call [f] in the
     expected left-to-right order"), then the right subtree; so the
     bindings in the increasing order of the keys, which is the order of
     [ti_bindings] by the field [ti_sorted] of [switches]. Not tested.
     The landed field [ti_filter_map] of [switches]
     (SimplifySwitchContractsSpec.v) says of the same function what holds
     of the bindings answered, in the form of all states; it does not
     say at which state each call of the function is made, which a walk
     in the form of the states needs.
   - [used_flow_keeps]: the call of [DA.map_flow_acc] at
     [Flow.Acc.add_used_in_current_handler] of the free names of the
     scrutinee (the expression of the branch [else]:
     Simplify_switch_expr.v 1715 to 1717; simplify_switch_expr.ml 1072
     to 1074) keeps the states.
   - [arm_flow_keeps]: the call of [DA.map_flow_acc] at
     [Flow.Acc.add_apply_cont_args] in [simplify_arm]
     (the expression bound to [dacc]: Simplify_switch_expr.v 1418 to
     1420; simplify_switch_expr.ml 878 to 882) keeps the states.
   - [arm_arity_keeps]: the arity of the arguments, [List.map] at a
     function then [Flambda_arity.create_singletons]
     (the expression bound to [arity]: Simplify_switch_expr.v 1400 to
     1407; simplify_switch_expr.ml 869 to 871), keeps the states.
   - [switch_arm_meet], [filter_map_keeps]: the call of
     [TI.Map.filter_map] at the function that the text gives it (the
     meet of each arm; the call alone: Simplify_switch_expr.v 1678 to
     1687; simplify_switch_expr.ml 1048 to 1054) keeps the states, so that the
     map answered is held.
   - [switch_bindings_held]: a law of [held], owed: the bindings that
     [ti_bindings] gives of a map of arms held are held.
   - [specialize_keeps]: the choice of a specialization and what it does
     to the accumulator (the expression bound to [dacc]:
     Simplify_switch_expr.v 1726 to 1741; simplify_switch_expr.ml 1080
     to 1089), whose
     [decide_continuation_specialization] calls
     [Profile.record_with_counters] at two functions, keeps the states.
     [specialize_text] is the text of those lines, under a name.
   Each keeps premise is [call_keeps] (SimplifyStatesSpec.v) of the
   lines named, from a state with [ok] that holds what the lines take.
   NOT TESTED; the landed case had the end of the whole text only
   ([switch_text_keeps], SimplifySwitchCorrectSpec.v, a walk owed).

   [switch_arm_meet] writes out lines of Simplify_switch_expr.v,
   Simplify's Rocq text, which follows a file of the compiler (the CR
   above), with the names of that file; [specialize_text] and the three
   other texts of [Text] are in SimplifySwitchTextClaimsText.v. *)

From Stdlib Require Import List.
From SimplifyPort Require Import Port_monad.
Require SimplifyPort.Simplify_switch_expr.
From SimplifyPort.decl Require Simplify_import Downwards_acc Flow Flambda
  Flambda2_types Flambda_arity Flambda_kind List Name_occurrences Simple
  Target_ocaml_int Apply_cont_rewrite_id Continuation Are_lifting_conts
  Switch_arm Or_bottom.
From SimplifyPortAgainstModel Require Import SimplifySwitchReadingsSpec.
From SimplifyPortAgainstModel Require SimplifySwitchTextClaimsText.
From SimplifyPortAgainstModel Require Export SimplifyStatesSpec
  SimplifyCodesDecl.
Import ListNotations.

(* ======================================================================== *)
(* 1. The walk of [TI.Map.filter_map]                                       *)
(* ======================================================================== *)

(* The walk of a list of bindings: the function on each binding in
   turn, from the first; the bindings kept are those at which it answers
   [Some], with what it answers. *)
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

(* [TI.Map.filter_map] runs as the walk of the bindings: with each
   function, map, fuel and state, the same end and state, and where both
   return, the bindings of the map answered are the list answered. *)
(* ASSUMED where a statement takes it. A CONTRACT OF TEXT, of every two
   types, every function and map, every fuel and every state: the two
   runs end alike at the same fuel. Read: stdlib/map.ml 442 to 452
   ([filter_map] of [Map.Make]), through container_types.ml 33 to 34 and
   target_ocaml_int.ml 613 (the head of this file). Not tested. *)
Definition ti_filter_map_text_claim (S : switch_readings) : Prop :=
  forall (A B : Type)
    (f : SimplifyPort.decl.Target_ocaml_int.t -> A -> M (option B))
    (m : SimplifyPort.decl.Target_ocaml_int.Map.t A) (n : nat)
    (st : ocaml_state),
    match run (SimplifyPort.decl.Target_ocaml_int.Map.filter_map f m) n st,
          run (filter_map_bindings_text f (ti_bindings S A m)) n st with
    | Returned m' st1, Returned l st2 =>
      st1 = st2 /\ ti_bindings S B m' = l
    | Raised e1 st1, Raised e2 st2 => e1 = e2 /\ st1 = st2
    | Out_of_fuel, Out_of_fuel => True
    | _, _ => False
    end.

(* The function that the text gives [TI.Map.filter_map], written out
   (Simplify_switch_expr.v 1679 to 1686), with the environment at the
   use and the type of the scrutinee named. *)
Definition switch_arm_meet
    (typing_env_at_use : SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (scrutinee_ty : SimplifyPort.decl.Flambda2_types.t)
    (arm : SimplifyPort.decl.Target_ocaml_int.t)
    (action : SimplifyPort.decl.Switch_arm.t)
    : M (option (SimplifyPort.decl.Switch_arm.t
                 * SimplifyPort.decl.Flambda2_types.Typing_env.t)) :=
  let* shape := SimplifyPort.decl.Flambda2_types.this_naked_immediate arm in
  let! tmp2 :=
    SimplifyPort.decl.Flambda2_types.meet typing_env_at_use scrutinee_ty shape
  in
  match tmp2 with
  | SimplifyPort.decl.Or_bottom.Bottom => ret None
  | SimplifyPort.decl.Or_bottom.Ok (_meet_ty, env_at_use) =>
    ret (Some (action, env_at_use))
  end.

(* ======================================================================== *)
(* 2. The keeps of the calls that take a function                           *)
(* ======================================================================== *)

(* [Text] is in SimplifySwitchTextClaimsText.v, under the same name. *)
Module Text := SimplifySwitchTextClaimsText.Text.

(* ASSUMED where a statement takes it. Not tested. *)
Definition used_flow_keeps (St : states) : Prop :=
  forall (dacc : SimplifyPort.decl.Downwards_acc.t)
    (names : SimplifyPort.decl.Name_occurrences.t),
    call_keeps St (dacc, names) (Text.used_flow_text dacc names).

(* ASSUMED where a statement takes it. Not tested. *)
Definition arm_flow_keeps (St : states) : Prop :=
  forall (dacc : SimplifyPort.decl.Downwards_acc.t)
    (rewrite_id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (k : SimplifyPort.decl.Continuation.t)
    (args : list SimplifyPort.decl.Simple.t),
    call_keeps St (dacc, rewrite_id, k, args)
      (Text.arm_flow_text dacc rewrite_id k args).

(* ASSUMED where a statement takes it. Not tested. *)
Definition arm_arity_keeps (St : states) : Prop :=
  forall arg_types : list SimplifyPort.decl.Flambda2_types.t,
    call_keeps St arg_types (Text.arm_arity_text arg_types).

(* ASSUMED where a statement takes it. Not tested. *)
Definition specialize_keeps (St : states) : Prop :=
  forall (dacc : SimplifyPort.decl.Downwards_acc.t)
    (switch : SimplifyPort.decl.Flambda.Switch.t)
    (scrutinee : SimplifyPort.decl.Simple.t),
    call_keeps St (dacc, switch, scrutinee)
      (Text.specialize_text dacc switch scrutinee).

(* The call of [TI.Map.filter_map] at [switch_arm_meet] keeps the
   states: so the map answered is held, and the state after has [ok]. *)
(* ASSUMED where a statement takes it. Not tested. *)
Definition filter_map_keeps (St : states) : Prop :=
  forall (te : SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (sty : SimplifyPort.decl.Flambda2_types.t)
    (arms :
       SimplifyPort.decl.Target_ocaml_int.Map.t
         SimplifyPort.decl.Switch_arm.t),
    call_keeps St (te, sty, arms)
      (SimplifyPort.decl.Target_ocaml_int.Map.filter_map
         (switch_arm_meet te sty) arms).

(* THE FIVE KEEPS, under one name. *)
Definition switch_keeps (St : states) : Prop :=
  used_flow_keeps St /\ arm_flow_keeps St /\ arm_arity_keeps St
  /\ specialize_keeps St /\ filter_map_keeps St.

(* ======================================================================== *)
(* 3. What is held of a map held                                            *)
(* ======================================================================== *)

(* THE BINDINGS THAT THE READING GIVES OF A MAP HELD ARE HELD: of the map
   of the arms of a [Switch], and of the map of the arms kept with the
   environments at their uses. A LAW OF [held], OWED: of the kind of
   [held_parts_by_call] (SimplifyHeldLawsSpec.v), which gives it of a
   list that a call of the list of record answers at the state; here the
   list is the reading [ti_bindings] of [switch_readings], which no call
   of the list is said to answer ([TI.Map.bindings] is in the list, and
   no claim says that it answers [ti_bindings]). *)
(* ASSUMED where a statement takes it. *)
Definition switch_bindings_held (St : states) (S : switch_readings)
    : Prop :=
  (forall (s : ocaml_state)
     (m : SimplifyPort.decl.Target_ocaml_int.Map.t
            SimplifyPort.decl.Switch_arm.t)
     (b : SimplifyPort.decl.Target_ocaml_int.t
          * SimplifyPort.decl.Switch_arm.t),
     ok St s -> held St s m -> In b (ti_bindings S _ m) -> held St s b)
  /\ (forall (s : ocaml_state)
        (m : SimplifyPort.decl.Target_ocaml_int.Map.t
               (SimplifyPort.decl.Switch_arm.t
                * SimplifyPort.decl.Flambda2_types.Typing_env.t))
        (b : SimplifyPort.decl.Target_ocaml_int.t
             * (SimplifyPort.decl.Switch_arm.t
                * SimplifyPort.decl.Flambda2_types.Typing_env.t)),
        ok St s -> held St s m -> In b (ti_bindings S _ m) -> held St s b).
