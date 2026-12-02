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


(* (U) THE WAY UP OF AN [Apply_cont] WHOSE REWRITE ADDS EXTRA ARGUMENTS,
   WITH THE TWO FIELDS OF THE ACCUMULATOR THAT [the_acc_ok]
   (SimplifyExprCorrectBaseSpec.v) READS. Statements only; the proofs
   are in SimplifyApplyContExtraAccProofs.v. They are the statements of
   [rebuild_apply_cont_extra_lets] (SimplifyApplyContExtraLetSpec.v) and
   of [rebuild_apply_cont_extra_unreachable]
   (SimplifyApplyContExtraSpec.v), where [after_rebuild] is given also
   that the lifted constants and the result of the flow analysis of the
   accumulator are those of the accumulator given (the two
   accumulators that the text makes from it, [UA.add_free_names] and
   [UA.add_cost_metrics], keep them). They take the claims that those
   take. This file follows no file of the compiler; it names functions
   of Simplify's Rocq text and writes out none. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaBindersSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaRunUnderSpec FlambdaNominalSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr SimplifyPort.Apply_cont_rewrite.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Apply_cont_expr Apply_cont_rewrite
  Apply_cont_rewrite_id Continuation Flambda Flambda_primitive Rebuilt_expr
  Simple Simplify_common Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelLetContExtraMaskedSpec SimplifyExprInlineReadingsSpec
  SimplifyExprInlineContractsSpec.
From SimplifyPortAgainstModel Require Import SimplifyApplyContExtraSpec
  SimplifyApplyContExtraLetSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprRewriteContractsSpec.
Import ListNotations.

Local Abbreviation Lt :=
  (FlambdaModel.variable * FlambdaKindModel.flambda_kind
   * FlambdaModel.named)%type.

(* [rebuild_apply_cont_extra_lets], with the two fields.
   THE GROUPS OF ASSUMED CLAIMS, each by its fields (what each field
   claims is the field; the whole is the record): [cmaps]
   (SimplifyExprContractsSpec.v: no two continuations read as one;
   [find_opt] answers what the map holds; [update] at [k] holds what the
   function returns on what the map held there, and elsewhere what the
   map held), [apply_conts] (the same file: the getters of the
   continuation and the arguments answer the parts; [with_debuginfo]
   keeps the parts), [up_texts] (SimplifyExprUpContractsSpec.v: nine
   declared functions of the way up run as their texts: [UA.uenv], the
   specialisation maps of [UA] and [DA], [UE.find_apply_cont_rewrite],
   [UE.find_continuation], [UE.find_continuation_shortcut],
   [EB.no_rewrite_apply_cont], [UA.add_free_names],
   [UA.add_cost_metrics]), [up_terms] (the same file, eleven claims:
   [find] of a map of continuations where it holds a value, and
   [find_or_null]; [Continuation_callsite_map.find] does not return
   where the map holds nothing; the getter of the continuation of
   [Flambda.Import.Apply_cont]; [update_args]; the clearing of a demoted
   trap action leaves an [Apply_cont] without one as it is; the free
   names of an [Apply_cont] that reads; [RE.create_apply_cont] and
   [RE.create_invalid]; the union and the empty name occurrences),
   [rewrites] (SimplifyExprRewriteContractsSpec.v, eleven claims:
   [EB.rewrite_apply_cont] and [make_rewrite] run as their texts;
   [find] of the map of the uses where it holds nothing and where it
   holds a value; [List.fold_left2], [List.rev] and [List.rev_append] of
   empty lists; the getter of the arguments, [update_args] and
   [with_continuation_and_args] of [Flambda.Import.Apply_cont];
   [Continuation_shortcut.apply] of a shortcut that reads) and
   [lists_extra] (SimplifyApplyContExtraSpec.v, three claims on the
   library: [List.fold_left2] of two lists that are not empty is the
   step then the rest, with no guard of equal lengths; [List.rev]
   answers the reverse; [List.rev_append] answers the reverse of the
   first, then the second); and [inline_texts]
   (SimplifyExprInlineContractsSpec.v: seven declared functions of
   Simplify run as their texts: [EB.make_new_let_bindings], the name
   occurrences and the cost metrics of [UA], their setters, both
   together, [UA.are_rebuilding_terms]) and [inline_terms] (the same
   file, 21 claims on terms, names and lists, each its field), and
   [extra_let_texts] at [PRp] and [PRt] (SimplifyApplyContExtraLetSpec.v:
   [Flambda.Named.create_prim] of a primitive that [PRp] reads gives a
   term that [PRt] reads; [Bound_var.create] gives a bound variable of
   the variable given; where terms are rebuilt,
   [RE.bind_no_simplification] of bindings that read, around a term
   that reads with its free names, reads as the [Let]s in their order,
   the first outermost, with the free names of that term).
   AMONG THE CONDITIONS ON THE RUN (the others, the reading of the
   [Apply_cont], no trap action, no use specialised, no shortcut, the
   rewrite of the continuation, the lengths and the model's premises,
   are as the statement writes them out): [rewrite_reads_extra] (the
   rewrite reads as [mask], one for each original parameter, and
   [extra_mask], one for each extra one, each usage used or unused,
   none an invariant); [use_extra_lets] (for the use [id] the rewrite
   records extra arguments, not Invalid, one for each of [extra_m]:
   each a simple in scope that reads as it, with no [Let], or a new
   variable bound to a primitive that [PRp] reads, the variable passed
   and its [Let] given; [lets] are those [Let]s in their order; each
   that has a [Let] is kept by [extra_mask]; none with named
   arguments); [stays_kept] (the
   continuation is not inlinable, or a return or exception
   continuation); [uacc_rebuilds] (where [are_rebuilding_terms] of the
   accumulator returns, it rebuilds terms); [passes_at_use] (from every
   start under [good] at [tenv_in], with closed static code and in
   range, where the arguments of [ac_m] have values that the handler's
   metadata accepts, some values of all the extra parameters may be
   passed, and those that [extra_mask] keeps are the values of the
   kept extra arguments); and [uacc_names] (the free names of what the
   accumulator has rebuilt so far read as [names]). *)
Definition rebuild_apply_cont_extra_lets_acc_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings)
    (I : SimplifyExprInlineReadingsSpec.inline_readings)
    (PRp : SimplifyPort.decl.Flambda_primitive.t -> FlambdaModel.named ->
           Prop)
    (PRt : SimplifyPort.decl.Flambda.Named.t -> FlambdaModel.named -> Prop),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    SimplifyExprInlineContractsSpec.inline_texts X ->
    SimplifyExprInlineContractsSpec.inline_terms R X U I ->
    rewrites R X W -> SimplifyApplyContExtraSpec.lists_extra ->
    extra_let_texts X U I PRp PRt ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop)
      (tenv tenv_in : FlambdaTypingEnv.Typing_env.t)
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
      (extra_m : list FlambdaModel.simple) (lets : list Lt)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
      (Q : SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      FlambdaModel.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      shortcut_of X uacc (fst (fst (ac_parts X ac))) = None ->
      rewrite_of X uacc (fst (fst (ac_parts X ac))) = Some rw ->
      SimplifyApplyContExtraSpec.rewrite_reads_extra W rw mask extra_mask ->
      use_extra_lets R I PRp W rw id extra_mask extra_m lets ->
      SimplifyApplyContExtraSpec.stays_kept X uacc
        (fst (fst (ac_parts X ac))) ->
      SimplifyExprInlineReadingsSpec.uacc_rebuilds X I uacc ->
      length (FlambdaModel.ac_args ac_m) = length mask ->
      length extra_m = length extra_mask ->
      (* The model's premises. *)
      lets_start good tenv (rev lets) tenv_in ->
      (forall s s' : FlambdaModel.simple,
         FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv s s' ->
         FlambdaModelExitsSpec.simple_as good tenv_in s s') ->
      (forall (x : FlambdaModel.variable)
         (kind : FlambdaKindModel.flambda_kind) (d : FlambdaModel.named),
         In (x, kind, d) lets ->
         ~ FlambdaNominalSpec.var_free_in_expr x
             (FlambdaModel.Apply_cont ac_m)
         /\ FlambdaModelLetContExtraMaskedSpec.passes_stable [x] passes
         /\ FlambdaModelExitsSpec.answers_stable [x] after) ->
      SimplifyApplyContExtraSpec.passes_at_use good tenv_in metadata
        extra_mask passes ac_m extra_m ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelLetContExtraMaskedSpec.answers_masked_at
              (FlambdaModel.ac_continuation ac_m) metadata (Some mask)
              (SimplifyApplyContExtraSpec.places_of mask extra_mask)
              (Some extra_mask) passes after)
           (FlambdaModel.Apply_cont ac_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc)
         /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc')
            = SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc) ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.

(* [rebuild_apply_cont_extra_unreachable], with the two fields.
   THE GROUPS OF ASSUMED CLAIMS, each by its fields (what each field
   claims is the field; the whole is the record): [cmaps]
   (SimplifyExprContractsSpec.v: no two continuations read as one;
   [find_opt] answers what the map holds; [update] at [k] holds what the
   function returns on what the map held there, and elsewhere what the
   map held), [apply_conts] (the same file: the getters of the
   continuation and the arguments answer the parts; [with_debuginfo]
   keeps the parts), [up_texts] (SimplifyExprUpContractsSpec.v: nine
   declared functions of the way up run as their texts: [UA.uenv], the
   specialisation maps of [UA] and [DA], [UE.find_apply_cont_rewrite],
   [UE.find_continuation], [UE.find_continuation_shortcut],
   [EB.no_rewrite_apply_cont], [UA.add_free_names],
   [UA.add_cost_metrics]), [up_terms] (the same file, eleven claims:
   [find] of a map of continuations where it holds a value, and
   [find_or_null]; [Continuation_callsite_map.find] does not return
   where the map holds nothing; the getter of the continuation of
   [Flambda.Import.Apply_cont]; [update_args]; the clearing of a demoted
   trap action leaves an [Apply_cont] without one as it is; the free
   names of an [Apply_cont] that reads; [RE.create_apply_cont] and
   [RE.create_invalid]; the union and the empty name occurrences),
   [rewrites] (SimplifyExprRewriteContractsSpec.v, eleven claims:
   [EB.rewrite_apply_cont] and [make_rewrite] run as their texts;
   [find] of the map of the uses where it holds nothing and where it
   holds a value; [List.fold_left2], [List.rev] and [List.rev_append] of
   empty lists; the getter of the arguments, [update_args] and
   [with_continuation_and_args] of [Flambda.Import.Apply_cont];
   [Continuation_shortcut.apply] of a shortcut that reads) and
   [lists_extra] (SimplifyApplyContExtraSpec.v, three claims on the
   library: [List.fold_left2] of two lists that are not empty is the
   step then the rest, with no guard of equal lengths; [List.rev]
   answers the reverse; [List.rev_append] answers the reverse of the
   first, then the second).
   AMONG THE CONDITIONS ON THE RUN (the others, as above, and that the
   answers permit every ending at the exits by the continuation, are as
   the statement writes them out): [rewrite_reads_extra] (as above);
   [use_extras] (for the use [id] the rewrite records extra arguments,
   not Invalid, one for each of [extra_m], each in scope and reading as
   it);
   [unreachable_kept] (the continuation is [Invalid] in the
   environment); [uacc_names] (as above). *)
Definition rebuild_apply_cont_extra_unreachable_acc_statement : Prop :=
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
         SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc)
         /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc')
            = SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc) ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.
