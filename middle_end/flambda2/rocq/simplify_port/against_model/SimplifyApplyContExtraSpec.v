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


(* (U) THE WAY UP OF AN [Apply_cont] WHOSE REWRITE ADDS ARGUMENTS: THE
   STATEMENT. The statement of [rebuild_apply_cont] of
   Simplify (Simplify_apply_cont_expr.v) where the continuation [k]
   stays (no shortcut, not inlinable, or a return or exception
   continuation) and has a rewrite that keeps the original parameters
   that a first mask keeps and ADDS the extra parameters that a second
   mask keeps, with, at this use, an extra argument for each extra
   parameter that is ALREADY IN SCOPE (a [Simple]: a variable that the
   term has, or a constant). Simplify puts the kept arguments, then
   the kept extra arguments (Apply_cont_rewrite.v, [make_rewrite],
   with no parameter used as an invariant), and binds nothing. The
   conclusion is the model's leaf [apply_cont_masked_at_statement]
   (FlambdaModelLetContExtraMaskedSpec.v, of the model's way up of
   a [Let_cont]): the rebuilt term is a rebuilding of the application under
   [answers_masked_at k metadata (Some mask) places (Some extra_mask)
   passes after], at the places [places_of mask extra_mask], IF from
   every start where the arguments have values that the handler
   accepts, some values of ALL the extra parameters may be passed
   ([passes], at the variables of the start) of which those that the
   second mask keeps are the values of the kept extra arguments. That
   premise is what the relation of the accumulator to the answers owes
   at this use (SimplifyLetContAnswersAtUseSpec.v states the relation).

   A SECOND STATEMENT, of the same rewrite where [k] is unreachable:
   the rebuilt term is [Invalid], under answers that permit every
   ending at the exits by [k].

   KINDS OF EXTRA ARGUMENT. Covered: [Already_in_scope] (a variable or
   a constant). [New_let_binding_with_named_args]: the text stops with
   a fatal error at an [Apply_cont] (make_rewrite), covered VACUOUSLY
   by [extra_in_scope] which asks the first kind. NOT COVERED:
   [New_let_binding] (a [Let] of a new variable to a primitive before
   the application, [RE.bind_no_simplification]); it is for a second
   statement, by the model's [let_new_rebuilt_statement]
   (FlambdaModelLetContExtraSpec.v), which needs a reading of the
   primitive as the model's [named] and of the rebuilt [Let]s, and the
   model's [named_gives_value] of each primitive; and an extra
   argument dropped whose [Let] another extra argument needs.

   NOT COVERED, each by a premise: a parameter or an extra parameter
   used as an invariant (Simplify puts those first: not the places
   here); a shortcut; a specialised use; extra arguments recorded as
   invalid for the use; a trap action.

   THE LENGTHS MATCH (premises): the first mask and the arguments; the
   second mask and the extra arguments. Where they differ the text
   stops (partition_used, List.fold_left2); nothing here proves them.

   THE LIBRARY: the two statements take the premise [lists_extra],
   three claims on the standard library that the fold over the extra
   arguments needs (tested: see there). The proofs are in
   SimplifyApplyContExtraProofs.v.

   This file follows no file of the compiler; it names functions of
   Simplify's Rocq text and writes out none. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaBindersSpec FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaExitWorldSpec FlambdaRunUnderSpec
  FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr SimplifyPort.Apply_cont_rewrite.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Apply_cont_expr Apply_cont_rewrite
  Apply_cont_rewrite_id Continuation Continuation_extra_params_and_args
  Continuation_in_env Or_invalid Rebuilt_expr Simple Simplify_common
  Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraMaskedSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprRewriteContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The readings                                                             *)
(* ======================================================================== *)

(* A usage reads as kept ([true]) or dropped ([false]); an invariant
   does not read. *)
Definition used_reads (u : SimplifyPort.Apply_cont_rewrite.used) (b : bool)
    : Prop :=
  (u = SimplifyPort.Apply_cont_rewrite.Used /\ b = true)
  \/ (u = SimplifyPort.Apply_cont_rewrite.Unused /\ b = false).

(* A rewrite reads as the mask [mask] of the original parameters and
   the mask [extra_mask] of its extra parameters. *)
Definition rewrite_reads_extra (W : rewrite_readings)
    (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
    (mask extra_mask : list bool) : Prop :=
  let t := acr_text W rw in
  Forall2 used_reads (SimplifyPort.Apply_cont_rewrite.original_params_usage t)
    mask
  /\ Forall2 used_reads (SimplifyPort.Apply_cont_rewrite.extra_params_usage t)
       extra_mask.

(* An extra argument is in scope and reads as [s_m]. *)
Definition extra_in_scope (R : readings)
    (ea : SimplifyPort.decl.Continuation_extra_params_and_args.Extra_arg.t)
    (s_m : FlambdaModel.simple) : Prop :=
  exists s : SimplifyPort.decl.Simple.t,
    ea = SimplifyPort.decl.Continuation_extra_params_and_args.Extra_arg
           .Already_in_scope s
    /\ simple_reads R s s_m.

(* The rewrite records, for the use [id], extra arguments that are in
   scope and read as [extra_m]. *)
Definition use_extras (R : readings) (W : rewrite_readings)
    (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (extra_m : list FlambdaModel.simple) : Prop :=
  exists eas : list
                 SimplifyPort.decl.Continuation_extra_params_and_args
                 .Extra_arg.t,
    rid_find W _ (SimplifyPort.Apply_cont_rewrite.extra_args (acr_text W rw))
      id
    = Some (SimplifyPort.decl.Or_invalid.Ok eas)
    /\ Forall2 (extra_in_scope R) eas extra_m.

(* The places: the kept arguments, then the kept extra arguments. *)
Definition places_of (mask extra_mask : list bool) : list bool :=
  repeat true (length (filter (fun b : bool => b) mask))
  ++ repeat false (length (filter (fun b : bool => b) extra_mask)).

(* [k] stays: it is not inlinable, or a return or exception
   continuation. *)
Definition stays_kept (X : expr_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t) : Prop :=
  match cont_in_env X uacc k with
  | Some (SimplifyPort.decl.Continuation_in_env.Non_inlinable_zero_arity _)
  | Some (SimplifyPort.decl.Continuation_in_env
            .Non_inlinable_non_zero_arity _)
  | Some (SimplifyPort.decl.Continuation_in_env
            .Toplevel_or_function_return_or_exn_continuation _) =>
    True
  | _ => False
  end.

(* [k] is unreachable. *)
Definition unreachable_kept (X : expr_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t) : Prop :=
  match cont_in_env X uacc k with
  | Some (SimplifyPort.decl.Continuation_in_env.Invalid _) => True
  | _ => False
  end.

(* ======================================================================== *)
(* Claims on the standard library                                           *)
(* ======================================================================== *)

(* THREE CLAIMS ON THE LIBRARY (stdlib/list.ml), ASSUMED. Tested: by a
   test on stdlib/list.ml and by a count at every call of make_rewrite
   in the standard library and the tests; none against it. *)
Record lists_extra : Prop := {
  (* [List.fold_left2] of two lists that are not empty: the step, then
     the rest (fold_left2). There is NO GUARD OF EQUAL LENGTHS: where
     both lists are not empty, of the same length or not, the step and
     the rest are owed. Of the end where, after the steps, one list is
     used up and the other is not, nothing is claimed: a fold that
     answers the accumulator there would pass, and a raise there is
     outside the claim. *)
  list_fold_left2_cons :
    forall (Acc A B : Type) (f : Acc -> A -> B -> M Acc) (a : Acc) (x : A)
      (l1 : list A) (y : B) (l2 : list B) (Q : Acc -> Prop),
      if_returns
        (bind (f a x y)
           (fun a' => SimplifyPort.decl.List.fold_left2 f a' l1 l2))
        Q ->
      if_returns (SimplifyPort.decl.List.fold_left2 f a (x :: l1) (y :: l2))
        Q;
  (* [List.rev] answers the reverse (rev). The three are for the fold
     of [make_rewrite] over extra arguments that are not none. *)
  list_rev_any :
    forall (A : Type) (l : list A),
      if_returns (SimplifyPort.decl.List.rev l)
        (fun l' => l' = Stdlib.Lists.List.rev l);
  (* [List.rev_append] answers the reverse of the first, then the
     second (rev_append). The group [rewrites] has the empty lists
     only. *)
  list_rev_append_any :
    forall (A : Type) (l l' : list A),
      if_returns (SimplifyPort.decl.List.rev_append l l')
        (fun r => r = Stdlib.Lists.List.rev_append l l')
}.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* WHAT THE RELATION OWES AT THIS USE: from every start where the
   arguments of the application have values that the handler accepts,
   some values of all the extra parameters may be passed, of which
   those that [extra_mask] keeps are the values of the kept extra
   arguments (the premise of the model's leaf). *)
Definition passes_at_use
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata : FlambdaModel.handler_metadata) (extra_mask : list bool)
    (passes :
       FlambdaSemanticsSpec.env -> FlambdaExitWorldSpec.exit_world ->
       list FlambdaValueSpec.value -> Prop)
    (ac_m : FlambdaModel.apply_cont) (extra_m : list FlambdaModel.simple)
    : Prop :=
  forall (statics : FlambdaValueSpec.static_env)
    (hp : FlambdaValueSpec.heap) (rd : FlambdaValueSpec.read_record)
    (vars valuation : FlambdaSemanticsSpec.env)
    (vs : list FlambdaValueSpec.value),
    FlambdaModelExitsSpec.starts good tenv statics vars valuation ->
    FlambdaRunUnderSpec.static_code_closed statics ->
    FlambdaModelExitsSpec.start_in_range (FlambdaModel.Apply_cont ac_m) vars
      statics hp ->
    FlambdaSemanticsSpec.eval_simples vars (FlambdaModel.ac_args ac_m)
    = Some vs ->
    FlambdaModelExitsSpec.accepts metadata
      (FlambdaExitWorldSpec.Exit_world (FlambdaModel.ac_continuation ac_m) vs
         statics hp rd) ->
    exists extras : list FlambdaValueSpec.value,
      passes vars
        (FlambdaExitWorldSpec.Exit_world (FlambdaModel.ac_continuation ac_m)
           vs statics hp rd)
        extras
      /\ FlambdaSemanticsSpec.eval_simples vars
           (FlambdaUnusedParamsSpec.keep extra_mask extra_m)
         = Some (FlambdaUnusedParamsSpec.keep extra_mask extras).

(* [k] STAYS, with a rewrite that adds extra arguments in scope. *)
Definition rebuild_apply_cont_extra_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    rewrites R X W -> lists_extra ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (metadata : FlambdaModel.handler_metadata)
      (mask extra_mask : list bool)
      (passes :
         FlambdaSemanticsSpec.env -> FlambdaExitWorldSpec.exit_world ->
         list FlambdaValueSpec.value -> Prop)
      (names : list FlambdaModel.variable) (ac_m : FlambdaModel.apply_cont)
      (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (args : list SimplifyPort.decl.Simple.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t)
      (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
      (extra_m : list FlambdaModel.simple)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
      (Q : SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      FlambdaModel.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      shortcut_of X uacc (fst (fst (ac_parts X ac))) = None ->
      rewrite_of X uacc (fst (fst (ac_parts X ac))) = Some rw ->
      rewrite_reads_extra W rw mask extra_mask ->
      use_extras R W rw id extra_m ->
      stays_kept X uacc (fst (fst (ac_parts X ac))) ->
      length (FlambdaModel.ac_args ac_m) = length mask ->
      length extra_m = length extra_mask ->
      passes_at_use good tenv metadata extra_mask passes ac_m extra_m ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelLetContExtraMaskedSpec.answers_masked_at
              (FlambdaModel.ac_continuation ac_m) metadata (Some mask)
              (places_of mask extra_mask) (Some extra_mask) passes after)
           (FlambdaModel.Apply_cont ac_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.

(* [k] IS UNREACHABLE, with such a rewrite: under answers that permit
   every ending at the exits by [k]. *)
Definition rebuild_apply_cont_extra_unreachable_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    rewrites R X W -> lists_extra ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers) (mask extra_mask : list bool)
      (names : list FlambdaModel.variable) (ac_m : FlambdaModel.apply_cont)
      (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (args : list SimplifyPort.decl.Simple.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t)
      (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
      (extra_m : list FlambdaModel.simple)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
      (Q : SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      FlambdaModel.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      shortcut_of X uacc (fst (fst (ac_parts X ac))) = None ->
      rewrite_of X uacc (fst (fst (ac_parts X ac))) = Some rw ->
      rewrite_reads_extra W rw mask extra_mask ->
      use_extras R W rw id extra_m ->
      unreachable_kept X uacc (fst (fst (ac_parts X ac))) ->
      length (FlambdaModel.ac_args ac_m) = length mask ->
      length extra_m = length extra_mask ->
      (forall (vars : FlambdaSemanticsSpec.env)
         (w : FlambdaExitWorldSpec.exit_world)
         (o : FlambdaModelExitsSpec.ending),
         FlambdaExitWorldSpec.exit_cont w = FlambdaModel.ac_continuation ac_m
         -> after vars w o) ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv after
           (FlambdaModel.Apply_cont ac_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.
