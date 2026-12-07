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


(* The two theorems here, proved in SimplifyApplyContExtraProofs.v, are about
   [rebuild_apply_cont] (Simplify_apply_cont_expr.v) at an [Apply_cont] whose
   continuation [k] has a rewrite that adds extra arguments. The rewrite keeps
   the parameters that a first mask keeps and adds the extra parameters that
   a second mask keeps; at this use each extra argument is a simple already
   in scope. Simplify passes the kept arguments, then the kept extra
   arguments, and binds nothing ([make_rewrite], Apply_cont_rewrite.v).
   See README.md for the terms used here.

   Each theorem concludes that [Q] holds of what [rebuild_apply_cont] returns.
   It assumes that [Q] holds of what [after_rebuild] returns when it is given
   a rebuilt expression with a reading [e'] that is a rebuilding of the
   application ([rebuilt_under]) under some answers, which say how the
   rebuilt term may end at each exit, and an accumulator that keeps the
   upwards environment and the creation accumulator and whose free names are
   the union of the original free names and the free variables of [e']. When
   [stays_kept] holds of [k], the answers are [answers_masked_at], as in the
   model's [apply_cont_masked_at_statement]
   (FlambdaModelLetContExtraMaskedSpec.v). When [k] is unreachable, Simplify
   builds [Invalid] before it calls [after_rebuild], and the answers are
   [after], which is assumed to permit every ending at the exits by [k].

   Both theorems assume five groups of contracts, [lists_extra] (three
   unproved claims on the standard library), and that each mask is as long as
   its list of arguments. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaBindersSpec FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaExitWorldSpec FlambdaRunUnderSpec
  FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_cont_expr Simplify.Apply_cont_rewrite.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Apply_cont_expr Apply_cont_rewrite
  Apply_cont_rewrite_id Continuation Continuation_extra_params_and_args
  Continuation_in_env Or_invalid Rebuilt_expr Simple Simplify_common
  Upwards_acc.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraMaskedSpec.
From SimplifyAgainstModel Require Export SimplifyExprRewriteContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The readings                                                             *)
(* ======================================================================== *)

(* A usage has the reading [true] if it is [Used] and [false] if it is
   [Unused]; [Used_as_invariant] has no reading. *)
Definition used_reads (u : Simplify.Apply_cont_rewrite.used) (b : bool)
    : Prop :=
  (u = Simplify.Apply_cont_rewrite.Used /\ b = true)
  \/ (u = Simplify.Apply_cont_rewrite.Unused /\ b = false).

(* The rewrite has the reading of two masks: [mask] of the original
   parameters and [extra_mask] of its extra parameters. *)
Definition rewrite_reads_extra (W : rewrite_readings)
    (rw : Simplify.decl.Apply_cont_rewrite.t)
    (mask extra_mask : list bool) : Prop :=
  let t := acr_text W rw in
  Forall2 used_reads (Simplify.Apply_cont_rewrite.original_params_usage t)
    mask
  /\ Forall2 used_reads (Simplify.Apply_cont_rewrite.extra_params_usage t)
       extra_mask.

(* The extra argument is a simple already in scope, with the reading
   [s_m]. *)
Definition extra_in_scope (R : readings)
    (ea : Simplify.decl.Continuation_extra_params_and_args.Extra_arg.t)
    (s_m : FlambdaIdentifiers.simple) : Prop :=
  exists s : Simplify.decl.Simple.t,
    ea = Simplify.decl.Continuation_extra_params_and_args.Extra_arg
           .Already_in_scope s
    /\ simple_reads R s s_m.

(* For the use [id], the rewrite records extra arguments that are in scope,
   with the readings [extra_m]. *)
Definition use_extras (R : readings) (W : rewrite_readings)
    (rw : Simplify.decl.Apply_cont_rewrite.t)
    (id : Simplify.decl.Apply_cont_rewrite_id.t)
    (extra_m : list FlambdaIdentifiers.simple) : Prop :=
  exists eas : list
                 Simplify.decl.Continuation_extra_params_and_args
                 .Extra_arg.t,
    rid_find W _ (Simplify.Apply_cont_rewrite.extra_args (acr_text W rw))
      id
    = Some (Simplify.decl.Or_invalid.Ok eas)
    /\ Forall2 (extra_in_scope R) eas extra_m.

(* The places of the arguments of the rebuilt application: [true] for each
   kept argument, then [false] for each kept extra argument. *)
Definition places_of (mask extra_mask : list bool) : list bool :=
  repeat true (length (filter (fun b : bool => b) mask))
  ++ repeat false (length (filter (fun b : bool => b) extra_mask)).

(* The upwards environment records [k] as not inlinable, or as a return or
   exception continuation. *)
Definition stays_kept (X : expr_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) : Prop :=
  match cont_in_env X uacc k with
  | Some (Simplify.decl.Continuation_in_env.Non_inlinable_zero_arity _)
  | Some (Simplify.decl.Continuation_in_env
            .Non_inlinable_non_zero_arity _)
  | Some (Simplify.decl.Continuation_in_env
            .Toplevel_or_function_return_or_exn_continuation _) =>
    True
  | _ => False
  end.

(* The upwards environment records [k] as unreachable. *)
Definition unreachable_kept (X : expr_readings)
    (uacc : Simplify.decl.Upwards_acc.t)
    (k : Simplify.decl.Continuation.t) : Prop :=
  match cont_in_env X uacc k with
  | Some (Simplify.decl.Continuation_in_env.Invalid _) => True
  | _ => False
  end.

(* ======================================================================== *)
(* Claims on the standard library                                           *)
(* ======================================================================== *)

(* Claims on stdlib/list.ml for the fold of [make_rewrite] over a list of
   extra arguments that is not empty. The group [rewrites] has the claims for
   empty lists. *)
Record lists_extra : Prop := {
  (* On two lists that are not empty, a property of every result of [f] on
     the heads followed by the fold of the tails holds of every result of
     [List.fold_left2] (fold_left2), whether or not the lengths are equal. *)
  list_fold_left2_cons :
    forall (Acc A B : Type) (f : Acc -> A -> B -> M Acc) (a : Acc) (x : A)
      (l1 : list A) (y : B) (l2 : list B) (Q : Acc -> Prop),
      if_returns
        (bind (f a x y)
           (fun a' => Simplify.decl.List.fold_left2 f a' l1 l2))
        Q ->
      if_returns (Simplify.decl.List.fold_left2 f a (x :: l1) (y :: l2))
        Q;
  (* [List.rev] returns the reverse of its argument (rev). *)
  list_rev_any :
    forall (A : Type) (l : list A),
      if_returns (Simplify.decl.List.rev l)
        (fun l' => l' = Stdlib.Lists.List.rev l);
  (* [List.rev_append l l'] returns the reverse of [l] followed by [l']
     (rev_append). *)
  list_rev_append_any :
    forall (A : Type) (l l' : list A),
      if_returns (Simplify.decl.List.rev_append l l')
        (fun r => r = Stdlib.Lists.List.rev_append l l')
}.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* At a start under [good] and [tenv], in range, with closed static code and
   argument values that the handler accepts, [passes] allows extra values
   whose kept ones are the values of the kept extra arguments. *)
Definition passes_at_use
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata : FlambdaTermLanguage.handler_metadata) (extra_mask : list bool)
    (passes :
       FlambdaSemanticsStateSpec.env -> FlambdaExitWorldSpec.exit_world ->
       list FlambdaValueSpec.value -> Prop)
    (ac_m : FlambdaApplyContExpr.apply_cont) (extra_m : list FlambdaIdentifiers.simple)
    : Prop :=
  forall (statics : FlambdaValueSpec.static_env)
    (hp : FlambdaHeapSpec.heap) (rd : FlambdaHeapSpec.read_record)
    (vars valuation : FlambdaSemanticsStateSpec.env)
    (vs : list FlambdaValueSpec.value),
    FlambdaModelExitsSpec.starts good tenv statics vars valuation ->
    FlambdaRunUnderSpec.static_code_closed statics ->
    FlambdaModelExitsSpec.start_in_range (FlambdaTermLanguage.Apply_cont ac_m) vars
      statics hp ->
    FlambdaSemanticsStateSpec.eval_simples vars (FlambdaApplyContExpr.ac_args ac_m)
    = Some vs ->
    FlambdaModelExitsSpec.accepts metadata
      (FlambdaExitWorldSpec.Exit_world (FlambdaApplyContExpr.ac_continuation ac_m) vs
         statics hp rd) ->
    exists extras : list FlambdaValueSpec.value,
      passes vars
        (FlambdaExitWorldSpec.Exit_world (FlambdaApplyContExpr.ac_continuation ac_m)
           vs statics hp rd)
        extras
      /\ FlambdaSemanticsStateSpec.eval_simples vars
           (FlambdaUnusedParamsSpec.keep extra_mask extra_m)
         = Some (FlambdaUnusedParamsSpec.keep extra_mask extras).

(* [stays_kept] holds of [k], and its rewrite adds extra arguments in scope.
   The relation of the accumulator to the answers owes [passes_at_use] at
   this use (SimplifyLetContAnswersExtraSpec.v). *)
Definition rebuild_apply_cont_extra_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    rewrites R X W -> lists_extra ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (metadata : FlambdaTermLanguage.handler_metadata)
      (mask extra_mask : list bool)
      (passes :
         FlambdaSemanticsStateSpec.env -> FlambdaExitWorldSpec.exit_world ->
         list FlambdaValueSpec.value -> Prop)
      (names : list FlambdaIdentifiers.variable) (ac_m : FlambdaApplyContExpr.apply_cont)
      (ac : Simplify.decl.Apply_cont_expr.t)
      (args : list Simplify.decl.Simple.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (uacc : Simplify.decl.Upwards_acc.t)
      (rw : Simplify.decl.Apply_cont_rewrite.t)
      (extra_m : list FlambdaIdentifiers.simple)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (Q : Simplify.decl.Rebuilt_expr.t * Simplify.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      (* CR-someday mshinwell: The premises from here to [use_extras] leave out
         an [Apply_cont] with a trap action, a use specialised to another
         continuation, a continuation with a shortcut, a parameter or an extra
         parameter used as an invariant, extra arguments recorded as invalid
         for the use, and extra arguments that are new [Let]s
         ([New_let_binding]). *)
      FlambdaApplyContExpr.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      shortcut_of X uacc (fst (fst (ac_parts X ac))) = None ->
      rewrite_of X uacc (fst (fst (ac_parts X ac))) = Some rw ->
      rewrite_reads_extra W rw mask extra_mask ->
      use_extras R W rw id extra_m ->
      stays_kept X uacc (fst (fst (ac_parts X ac))) ->
      length (FlambdaApplyContExpr.ac_args ac_m) = length mask ->
      length extra_m = length extra_mask ->
      passes_at_use good tenv metadata extra_mask passes ac_m extra_m ->
      uacc_names X U uacc names ->
      (forall (re : Simplify.decl.Rebuilt_expr.t)
         (uacc' : Simplify.decl.Upwards_acc.t) (e' : FlambdaTermLanguage.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelLetContExtraMaskedSpec.answers_masked_at
              (FlambdaApplyContExpr.ac_continuation ac_m) metadata (Some mask)
              (places_of mask extra_mask) (Some extra_mask) passes after)
           (FlambdaTermLanguage.Apply_cont ac_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (Simplify.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.

(* [k] is unreachable, and its rewrite adds extra arguments in scope. *)
Definition rebuild_apply_cont_extra_unreachable_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    rewrites R X W -> lists_extra ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers) (mask extra_mask : list bool)
      (names : list FlambdaIdentifiers.variable) (ac_m : FlambdaApplyContExpr.apply_cont)
      (ac : Simplify.decl.Apply_cont_expr.t)
      (args : list Simplify.decl.Simple.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (uacc : Simplify.decl.Upwards_acc.t)
      (rw : Simplify.decl.Apply_cont_rewrite.t)
      (extra_m : list FlambdaIdentifiers.simple)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (Q : Simplify.decl.Rebuilt_expr.t * Simplify.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      FlambdaApplyContExpr.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      shortcut_of X uacc (fst (fst (ac_parts X ac))) = None ->
      rewrite_of X uacc (fst (fst (ac_parts X ac))) = Some rw ->
      rewrite_reads_extra W rw mask extra_mask ->
      use_extras R W rw id extra_m ->
      unreachable_kept X uacc (fst (fst (ac_parts X ac))) ->
      length (FlambdaApplyContExpr.ac_args ac_m) = length mask ->
      length extra_m = length extra_mask ->
      (forall (vars : FlambdaSemanticsStateSpec.env)
         (w : FlambdaExitWorldSpec.exit_world)
         (o : FlambdaModelExitsSpec.ending),
         FlambdaExitWorldSpec.exit_cont w = FlambdaApplyContExpr.ac_continuation ac_m
         -> after vars w o) ->
      uacc_names X U uacc names ->
      (forall (re : Simplify.decl.Rebuilt_expr.t)
         (uacc' : Simplify.decl.Upwards_acc.t) (e' : FlambdaTermLanguage.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv after
           (FlambdaTermLanguage.Apply_cont ac_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (Simplify.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.
