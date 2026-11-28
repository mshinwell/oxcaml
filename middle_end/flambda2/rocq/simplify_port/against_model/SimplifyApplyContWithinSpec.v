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


(* THE WAY DOWN OF AN [Apply_cont], WITH EVERY LIST OF OUTER PLACES
   KEPT: the landed (D) of SimplifyApplyContSpec.v
   ([simplify_apply_cont_down_statement]), word for word, but the
   continuation is told two things of the new uses of each
   continuation [k], in the place of their exits at [good], and one
   thing more of the accumulator that it gets:
   - they show the exits of [ac_m] by [k] at the property with ANY
     LIST of outer places kept (the model's [exits_shown_all]: at
     [within_all good outers] for every list [outers] whose
     environments are well formed and whose known variables [tenv]
     knows, [outers_known]); with no place that is (D)'s
     [exits_shown] at [good] (the model's [exits_shown_all_here]);
   - the environment of each keeps [tenv] (the form's [uses_know],
     SimplifyExprFormsSpec.v: the model's [typing_env_kept], and every
     simple bound at the normal mode under [tenv] is bound so under
     it);
   - [kept dacc dacc'], for ANY relation [kept] between accumulators
     that is transitive and that each of the two calls that
     [simplify_apply_cont] makes on the accumulator keeps
     ([DA.record_continuation_use] and [DA.map_flow_acc], at lines 259
     and 268 of Simplify_apply_cont_expr.v): from the accumulator given
     to the one given to the continuation.

   WHY. The model's rules that give the handler of a non-recursive
   [Let_cont] its start ask the exits of the body at
   [within good tenv vars] for every [vars]
   ([let_cont_through_exits_shown_statement] and the others): the
   handler runs over the variables of the [Let_cont], and the start
   of a use must agree with them. (D) at one [good] cannot give it;
   with the list, the unit of the [Let_cont] has it
   ([exits_shown_all_within]), and each unit can keep the list
   where it goes down ([outers_known_more]). [kept]: after the body of
   a [Let_cont], Simplify's text reads the accumulator that the body
   hands on (whether it is lifting continuations, the constants lifted,
   the arities of the continuations), and the form of the way down told
   nothing of it but the uses; [kept] says what the units between keep
   of it. The relation is an argument: [fun _ _ => True] has the
   premises.

   IT SAYS MORE THAN (D), which is not stated again and is not
   changed.

   THE PREMISES ARE THOSE OF (D), and those on [kept]. The one use
   that the call adds is under the environment that the meets with the
   subkinds reach from [tenv], which keeps [tenv] as [uses_know] says
   (the chain of the meets keeps the environment and the simples bound
   at the normal mode); the valuation that the meets give extends
   that of the start, so it keeps what each outer place knew (the
   model's [within_all_extended]). [good_kept_by_meets] is used, as in
   (D), at [good] only. [kept] holds from the premises on the two
   calls, joined by its transitivity.

   REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
   STATED COVERAGE AND CONDITIONS: it assumes [type_simple_in_term] of
   [simples] (coverage and conditions: the simple that reads as the
   tagged 0 and the empty environment, with the outer kind of a type
   preserved); [equation_terms] of [environments] (coverage and
   conditions: the input environment, which fits, with its one variable
   in its own cache, the name and the type of the equation, and a
   faithful reading of the modes of the environment answered), which
   fail separately or cannot hold together, as specified in their
   respective entries (README.md, the section CLAIMS THAT DO NOT HOLD OF
   THE COMPILER). A reading outside an entry's coverage and conditions
   is not classified by that entry; another entry may still apply.

   ON RUNS: reach not shown (no run of Simplify on a term in which all
   its premises hold together is recorded; the premises on [good] are
   met by [with_tags] of the property that the static environment is
   valid, as for (D)).

   The proofs are in SimplifyApplyContWithinProofs.v. This file follows
   no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaBindingTime FlambdaMeetSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr.
From SimplifyPort.decl Require Apply_cont_expr Continuation Simplified_expr
  Simplify_common Continuation_use_kind Downwards_env Downwards_acc
  Flambda2_types Flow.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require SimplifyExprFormsSpec.
From SimplifyPortAgainstModel Require Export SimplifyApplyContSpec.
Import ListNotations.

(* (D), with every list of outer places kept. *)
Definition simplify_apply_cont_within_statement : Prop :=
  forall (R : readings) (X : expr_readings),
    forall name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name,
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    simples R -> library -> environments R name_of (subkind_of X) ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop),
      good_meet_valued good -> good_kept_by_meets good ->
      forall (Q : SimplifyPort.decl.Simplified_expr.t * DA.t -> Prop)
        (dacc : DA.t) (ac : SimplifyPort.decl.Apply_cont_expr.t)
        (ac_m : FlambdaModel.apply_cont)
        (tenv : FlambdaTypingEnv.Typing_env.t)
        (old : SimplifyPort.decl.Continuation.t ->
               list (FlambdaTypingEnv.Typing_env.t
                     * list FlambdaModel.simple))
        (metadata_of :
           SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
        (down_to_up :
           SimplifyPort.decl.Simplify_common.down_to_up
             SimplifyPort.decl.Simplified_expr.t)
        (kept : DA.t -> DA.t -> Prop),
        (forall d1 d2 d3 : DA.t, kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
        (forall (d : DA.t) (cont : SimplifyPort.decl.Continuation.t)
           (kind : SimplifyPort.decl.Continuation_use_kind.t)
           (denv : SimplifyPort.decl.Downwards_env.t)
           (tys : list SimplifyPort.decl.Flambda2_types.t),
           if_returns
             (SimplifyPort.decl.Downwards_acc.record_continuation_use d cont
                kind denv tys)
             (fun r => kept d (fst r))) ->
        (forall (d : DA.t)
           (f : SimplifyPort.decl.Flow.Acc.t ->
                M SimplifyPort.decl.Flow.Acc.t),
           if_returns (SimplifyPort.decl.Downwards_acc.map_flow_acc d f)
             (fun d' => kept d d')) ->
        accumulator_reads R dacc tenv ->
        use_width_is_64 X dacc ->
        FlambdaMeetSpec.typing_env_fits tenv ->
        apply_cont_reads R X ac ac_m ->
        Forall
          (fun arg_m =>
             FlambdaTypingEnv.Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
             = true)
          (FlambdaModel.ac_args ac_m) ->
        (forall k, uses_read R X dacc k (old k)) ->
        arity_recorded_as X dacc (fst (fst (ac_parts X ac)))
          (metadata_of (fst (fst (ac_parts X ac)))) ->
        args_of_kinds tenv (FlambdaModel.ac_args ac_m)
          (FlambdaModel.hm_params_kinds
             (metadata_of (fst (fst (ac_parts X ac))))) ->
        fold_meets_keep R X dacc ac ->
        (forall (dacc' : DA.t) (se : SimplifyPort.decl.Simplified_expr.t),
           (forall k : SimplifyPort.decl.Continuation.t,
              exists new,
                uses_read R X dacc' k (new ++ old k)
                /\ FlambdaModelExitsSpec.exits_shown_all good tenv
                     (FlambdaModel.Apply_cont ac_m) (cont_of X k)
                     (metadata_of k) new
                /\ SimplifyExprFormsSpec.uses_know tenv new) ->
           kept dacc dacc' ->
           apply_cont_data R X tenv ac_m se ->
           if_returns (down_to_up dacc' se) Q) ->
        if_returns
          (SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont dacc ac
             down_to_up)
          Q.
