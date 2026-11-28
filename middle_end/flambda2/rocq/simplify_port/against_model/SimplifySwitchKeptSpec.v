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

(* THE WAY UP OF A [Switch] WHOSE ARMS' CONTINUATIONS HAVE A REWRITE
   THAT READS AS A MASK: the statement of [rebuild_switch] of Simplify
   (Simplify_switch_expr.v) where the continuation of each arm stays or
   is unreachable, with no rewrite or with a rewrite that reads as a
   mask (SimplifyExprRewriteReadingsSpec.v; the mask of all [true] is
   the rewrite that drops nothing). Simplify records a rewrite for
   every continuation whose [Let_cont] handler it rebuilds (the
   compiler's simplify/simplify_let_cont_expr.ml 709 to 712 and 376),
   so this is the case of the arms that go to such continuations.

   REACH: reach not shown. On runs of Simplify on the tree's test units
   (a count outside this tree: the tester's table of reach, version 10,
   row rebuild_switch_kept, at the default flags, 975 units
   simplified), the premises that a run decides hold together on 324 of
   the 925 calls of [rebuild_switch] (5 of them with a mask that drops
   an argument); [uacc_relates] and the model's premises in
   [switch_data_described] ([arm_starts], [arm_not_taken]) are decided
   by no run there, and [merge_fails_kept], the readings of the
   environments of all but three arms and [uacc_names] only in part.
   (The count reads the extra arguments of a rewrite at every use that
   the rewrite records, as [rewrite_mask] asks.)

   COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: A
   claim that it assumes has a witness in which the compiler returns, at
   a store that is well typed and whose table entry for a handle of an
   auxiliary simple holds a bare constant. The fixed reading reads that
   handle as a variable, and gives the readings of structure, of names
   and of substitution that the witness needs. No history of the
   compiler's public calls is shown to make that particular store; a
   reading that refuses flagged simples excludes it. This does not say
   that no history of public calls can give a witness against the claim.
   The formal statement has no explicit guard requiring an admitted
   public-call history.

   (K) IT IS NOT A THEOREM THAT [after_rebuild] IS CALLED. UNDER ALL
   THE PREMISES: the readings, the groups of the way up of an
   [Apply_cont], of a [Switch] ([switches], [switches_up], [merges_up])
   and of the rewrites ([rewrites], [kepts]); the data of the way down
   describing the model's [Switch] ([switch_data_described]); the
   accumulator read through the relation [uacc_relates]
   (SimplifyExprUpRelationSpec.v) as [after], and its free names as
   [names]; and the premises below: each arm's continuation stays or
   is unreachable, with or without a mask ([arm_up_kept_ok]), and the
   merge of the arguments that the rewrites keep fails
   ([merge_fails_kept], in the nested form of [merge_fails]). Let
   [after_rebuild] give [Q] on return for every rebuilt term that reads
   as a term [e'] that is a right rebuilding of the [Switch] under
   [tenv] and [after], and for every accumulator whose upwards
   environment and creation accumulator are those of [uacc] and whose
   free names are [names] and those of [e']. Then [rebuild_switch]
   gives [Q] on return.

   NO PREMISE [arms_not_single] OR [all_stay] (of SimplifySwitchUpSpec.v
   and SimplifySwitchMergeSpec.v): an arm whose continuation is
   unreachable is rebuilt to any term (the model's
   [apply_cont_any_rebuilt]: the relation permits every ending there),
   so the arms may collapse to one [Apply_cont] with an unreachable arm
   kept. [merge_fails_kept] is still a premise on the arms together.

   NOT COVERED: an arm whose use is specialised, whose continuation has
   a shortcut, a rewrite that does not read as a mask (one with extra
   parameters or extra arguments: [EB.rewrite_switch_arm] makes a
   wrapper), or a handler to inline in place; a goto to a continuation
   whose handler is one [Apply_cont]; an arm with a trap action; a
   merge that succeeds; an accumulator that does not rebuild terms.

   A PREMISE MENDED. As first landed (from the commit "Flambda 2 Rocq:
   Simplify: the way up of a Switch with a mask rewrite"), (K) TOOK the
   group [merges_up X], whose field
   [ac_import_free_names] took every reading [U] of names and held of
   nothing (SimplifySwitchMergeContractsSpec.v): the statement was true
   for want of an instance. It now takes [merges_up R X U], at the
   readings of the statement, and so assumes less; its printed premise
   changes. The group [switches_up] is the same with [ac_set_add]
   mended (SimplifySwitchUpContractsSpec.v); the other fields of both
   groups remain assumed.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaBindersSpec FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_switch_expr.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Continuation_in_env Flambda2_types Or_unknown
  Rebuilt_expr Simple Simplified_expr Simplify_common Target_ocaml_int
  Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Export SimplifySwitchMergeSpec
  SimplifyExprUpRelationSpec SimplifySwitchKeptContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is asked                                                         *)
(* ======================================================================== *)

(* [k] STAYS, with no rewrite or with a rewrite that reads as a mask. *)
Definition stays_kept (X : expr_readings) (W : rewrite_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t) : Prop :=
  stays X uacc k \/ exists mask, stays_dropping X W uacc k mask.

(* [k] IS UNREACHABLE, with no rewrite or with a rewrite that reads as a
   mask. *)
Definition unreachable_kept (X : expr_readings) (W : rewrite_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t) : Prop :=
  unreachable X uacc k \/ exists mask, unreachable_dropping X W uacc k mask.

(* WHAT IS ASKED OF AN ARM OF THE DATA: no use of it is specialised; its
   continuation stays or is unreachable, with no rewrite or one that
   reads as a mask of the length of its arguments; and where its
   continuation's handler is known and of no parameter,
   [RE.to_apply_cont] of that handler answers [None] WHEREVER IT
   RETURNS (an obligation on every answer), whatever the arguments of
   the arm (the mask may drop them all and make the arm a goto). *)
Definition arm_up_kept_ok (X : expr_readings) (U : up_readings)
    (W : rewrite_readings) (uacc : SimplifyPort.decl.Upwards_acc.t)
    (arm : SimplifyPort.decl.Simplified_expr.arms_tuple) : Prop :=
  match arm with
  | SimplifyPort.decl.Simplified_expr.Arms_tuple action _ id _ _ =>
    let k := fst (fst (ac_parts X action)) in
    specialised_to X U uacc k id = None
    /\ (stays_kept X W uacc k \/ unreachable_kept X W uacc k)
    /\ (forall mask, rewrite_mask X W uacc k mask ->
          length mask = length (snd (fst (ac_parts X action))))
    /\ forall handler : SimplifyPort.decl.Rebuilt_expr.t,
         cont_in_env X uacc k
         = Some (SimplifyPort.decl.Continuation_in_env.Non_inlinable_zero_arity
                   (SimplifyPort.decl.Or_unknown.Known handler)) ->
         if_returns (SimplifyPort.decl.Rebuilt_expr.to_apply_cont handler)
           (fun o => o = None)
  end.

(* THE ARGUMENTS THAT THE REWRITE OF AN ARM'S CONTINUATION KEEPS: all of
   them where there is no rewrite, those of the mask where it reads as
   one. *)
Definition arm_args_kept (X : expr_readings) (W : rewrite_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (a : SimplifyPort.decl.Simplified_expr.arms_tuple)
    (args : list SimplifyPort.decl.Simple.t) : Prop :=
  (rewrite_of X uacc (data_arm_continuation X a) = None
   /\ args = data_arm_args X a)
  \/ exists mask,
       rewrite_mask X W uacc (data_arm_continuation X a) mask
       /\ args = FlambdaUnusedParamsSpec.keep mask (data_arm_args X a).

(* The arms of the data that stay, in their order. *)
Definition stays_kept_filtered (X : expr_readings) (W : rewrite_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (l sl : list (SimplifyPort.decl.Target_ocaml_int.t
                  * SimplifyPort.decl.Simplified_expr.arms_tuple)) : Prop :=
  filtered_as
    (fun _ a o =>
       (stays_kept X W uacc (data_arm_continuation X a) /\ o = Some a)
       \/ (~ stays_kept X W uacc (data_arm_continuation X a) /\ o = None))
    l sl.

(* THE ARGUMENTS OF A MERGE, as the fold of the arms makes them from the
   arguments that the rewrites keep. *)
Definition merge_args_kept (X : expr_readings) (W : rewrite_readings)
    (S : switch_readings) (uacc : SimplifyPort.decl.Upwards_acc.t)
    (sl : list (SimplifyPort.decl.Target_ocaml_int.t
                * SimplifyPort.decl.Simplified_expr.arms_tuple))
    (args : list (SimplifyPort.decl.Target_ocaml_int.Map.t
                    SimplifyPort.Simplify_switch_expr.alias_set)) : Prop :=
  (forall b args', In b sl -> arm_args_kept X W uacc (snd b) args' ->
     length args' = length args)
  /\ forall (j : nat) m,
    nth_error args j = Some m ->
    Forall2
      (fun b b' =>
         fst b = fst b'
         /\ exists args' arg,
              arm_args_kept X W uacc (snd b') args'
              /\ nth_error args' j = Some arg
              /\ answer_of
                   (SimplifyPort.Simplify_switch_expr.find_all_aliases
                      (data_arm_env (snd b')) arg)
                   (snd b))
      (ti_bindings S _ m) sl.

(* THE MERGE OF THE ARGUMENTS KEPT FAILS: [merge_fails] of
   SimplifySwitchUpSpec.v, of the arms that stay with or without a mask
   and of the arguments that their rewrites keep. A premise about the
   data of this run, in the nested form of what the calls return. *)
Definition merge_fails_kept (X : expr_readings) (W : rewrite_readings)
    (S : switch_readings) (uacc : SimplifyPort.decl.Upwards_acc.t)
    (data : SimplifyPort.decl.Simplified_expr.simplified_switch_) : Prop :=
  forall sl args mw r,
    stays_kept_filtered X W uacc
      (ti_bindings S _ (SimplifyPort.decl.Simplified_expr.arms data)) sl ->
    sl <> [] ->
    (forall b1 b2, In b1 sl -> In b2 sl ->
       data_arm_continuation X (snd b1) = data_arm_continuation X (snd b2)) ->
    merge_args_kept X W S uacc sl args ->
    answer_of
      (SimplifyPort.decl.Flambda2_types.Typing_env.machine_width
         (SimplifyPort.decl.Simplified_expr.typing_env_before_switch data))
      mw ->
    answer_of (SimplifyPort.decl.Upwards_acc.required_names uacc) r ->
    let recognize :=
      SimplifyPort.Simplify_switch_expr.recognize_mergeable_argument mw
        (SimplifyPort.decl.Simplified_expr.scrutinee data) r
        (SimplifyPort.decl.Simplified_expr.condition_dbg data) in
    (exists arg, In arg args /\ if_returns (recognize arg) (fun o => o = None))
    \/ ((length sl < 3)%nat /\ args <> []
        /\ forall arg, In arg args ->
             if_returns (recognize arg)
               (fun o =>
                  match o with
                  | None
                  | Some (SimplifyPort.Simplify_switch_expr
                            .Affine_argument _ _ _)
                  | Some (SimplifyPort.Simplify_switch_expr
                            .Lookup_table_argument _ _ _ _) => True
                  | Some _ => False
                  end)).

(* ======================================================================== *)
(* 2. (K)                                                                   *)
(* ======================================================================== *)

Definition rebuild_switch_kept_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings)
    (U : up_readings) (SU : switch_up_readings) (W : rewrite_readings)
    (I : inline_readings),
    cmaps X -> apply_conts X -> lists -> up_texts X -> up_terms R X U ->
    switches R X S -> switches_up R X S U SU -> merges_up R X U ->
    rewrites R X W -> kepts W ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (handler_of :
         SimplifyPort.decl.Continuation.t -> FlambdaModel.continuation_handler)
      (names : list FlambdaModel.variable) (s_m : FlambdaModel.simple)
      (arms_m : list (Z * FlambdaModel.apply_cont))
      (data : SimplifyPort.decl.Simplified_expr.simplified_switch_)
      (uacc : SimplifyPort.decl.Upwards_acc.t)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
      (Q : SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t
           -> Prop),
      switch_data_described R X S good tenv s_m arms_m data ->
      (forall (d : Z) (ac_m : FlambdaModel.apply_cont),
         In (d, ac_m) arms_m -> FlambdaModel.ac_trap_action ac_m = None) ->
      (forall arm,
         In arm (ti_bindings S _ (SimplifyPort.decl.Simplified_expr.arms data))
         -> arm_up_kept_ok X U W uacc (snd arm)) ->
      merge_fails_kept X W S uacc data ->
      rebuilds_terms X uacc ->
      uacc_relates R X U W I handler_of uacc after ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv after
           (FlambdaModel.Switch s_m arms_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (SimplifyPort.Simplify_switch_expr.rebuild_switch data uacc
           after_rebuild)
        Q.
