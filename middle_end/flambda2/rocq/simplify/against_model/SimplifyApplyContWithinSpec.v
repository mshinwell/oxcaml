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


(* The theorem here, proved in SimplifyApplyContWithinProofs.v, is about the
   way down of an [Apply_cont], [simplify_apply_cont]
   (Simplify_apply_cont_expr.v). README.md explains the terms reading,
   contract, accumulator, the way down, [if_returns], [good] and
   [exits_shown]. This file follows no file of the compiler.

   The theorem has the premises and conclusion of
   [simplify_apply_cont_down_statement] (SimplifyApplyContSpec.v), and three
   premises more on a relation [kept] between accumulators: it is
   transitive, and [DA.record_continuation_use] and [DA.map_flow_acc], the
   two calls on the accumulator at lines 259 and 268 of
   Simplify_apply_cont_expr.v, keep it. Its premise on [down_to_up] tells it
   more of the accumulator [dacc'] it is given:
   - for each continuation [k], the new uses show the exits of [ac_m] by [k]
     at [within_all good outers] ([exits_shown_all],
     FlambdaModelExitsSpec.v), for every list [outers] of outer places, each
     a typing environment with a valuation, that [outers_known] admits;
   - the environment of each new use keeps [tenv] ([uses_know]);
   - [kept dacc dacc'] holds.

   The model's rules for a non-recursive [Let_cont] ask the exits of its
   body at [within good tenv vars] for every [vars], which
   [exits_shown_all_within] gives. [kept] lets a statement say what the way
   down keeps of the accumulator that the body hands on. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaBindingTime FlambdaMeetSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_cont_expr.
From Simplify.decl Require Apply_cont_expr Continuation Simplified_expr
  Simplify_common Continuation_use_kind Downwards_env Downwards_acc
  Flambda2_types Flow.
From SimplifyAgainstModel Require FlambdaModelExitsSpec.
From SimplifyAgainstModel Require SimplifyExprFormsSpec.
From SimplifyAgainstModel Require Export SimplifyApplyContSpec.
Import ListNotations.

(* [kept] is any relation between accumulators that satisfies the first
   three premises after it. *)
Definition simplify_apply_cont_within_statement : Prop :=
  forall (R : readings) (X : expr_readings),
    forall name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name,
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    simples R -> library -> environments R name_of (subkind_of X) ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop),
      good_meet_valued good -> good_kept_by_meets good ->
      forall (Q : Simplify.decl.Simplified_expr.t * DA.t -> Prop)
        (dacc : DA.t) (ac : Simplify.decl.Apply_cont_expr.t)
        (ac_m : FlambdaApplyContExpr.apply_cont)
        (tenv : FlambdaTypingEnv.Typing_env.t)
        (old : Simplify.decl.Continuation.t ->
               list (FlambdaTypingEnv.Typing_env.t
                     * list FlambdaIdentifiers.simple))
        (metadata_of :
           Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
        (down_to_up :
           Simplify.decl.Simplify_common.down_to_up
             Simplify.decl.Simplified_expr.t)
        (kept : DA.t -> DA.t -> Prop),
        (forall d1 d2 d3 : DA.t, kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
        (forall (d : DA.t) (cont : Simplify.decl.Continuation.t)
           (kind : Simplify.decl.Continuation_use_kind.t)
           (denv : Simplify.decl.Downwards_env.t)
           (tys : list Simplify.decl.Flambda2_types.t),
           if_returns
             (Simplify.decl.Downwards_acc.record_continuation_use d cont
                kind denv tys)
             (fun r => kept d (fst r))) ->
        (forall (d : DA.t)
           (f : Simplify.decl.Flow.Acc.t ->
                M Simplify.decl.Flow.Acc.t),
           if_returns (Simplify.decl.Downwards_acc.map_flow_acc d f)
             (fun d' => kept d d')) ->
        accumulator_reads R dacc tenv ->
        (* CR-someday mshinwell: This premise leaves out 32-bit builds. *)
        use_width_is_64 X dacc ->
        FlambdaMeetSpec.typing_env_fits tenv ->
        apply_cont_reads R X ac ac_m ->
        Forall
          (fun arg_m =>
             FlambdaTypingEnv.Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
             = true)
          (FlambdaApplyContExpr.ac_args ac_m) ->
        (forall k, uses_read R X dacc k (old k)) ->
        (* CR-someday mshinwell: Under the intended [subkind_of]
           (SimplifyExprReadingsSpec.v), this premise leaves out a
           continuation with a parameter of a subkind that the model does not
           have (an array, a block of floats, a variant with a constructor
           whose fields are not all values): its arity has no reading. *)
        arity_recorded_as X dacc (fst (fst (ac_parts X ac)))
          (metadata_of (fst (fst (ac_parts X ac)))) ->
        args_of_kinds tenv (FlambdaApplyContExpr.ac_args ac_m)
          (FlambdaTermLanguage.hm_params_kinds
             (metadata_of (fst (fst (ac_parts X ac))))) ->
        (* CR-someday mshinwell: This premise leaves out runs in which a meet
           of the fold does not keep the environment. No contract gives it:
           [meet_kept] is of a meet with the type of one constant in an
           environment without extensions. *)
        fold_meets_keep R X dacc ac ->
        (forall (dacc' : DA.t) (se : Simplify.decl.Simplified_expr.t),
           (forall k : Simplify.decl.Continuation.t,
              exists new,
                uses_read R X dacc' k (new ++ old k)
                /\ FlambdaModelExitsSpec.exits_shown_all good tenv
                     (FlambdaTermLanguage.Apply_cont ac_m) (cont_of X k)
                     (metadata_of k) new
                /\ SimplifyExprFormsSpec.uses_know tenv new) ->
           kept dacc dacc' ->
           apply_cont_data R X tenv ac_m se ->
           if_returns (down_to_up dacc' se) Q) ->
        if_returns
          (Simplify.Simplify_apply_cont_expr.simplify_apply_cont dacc ac
             down_to_up)
          Q.
