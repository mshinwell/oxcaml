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

(* THE WAY DOWN OF A [Switch], THE EXITS WITH EVERY LIST OF OUTER PLACES
   KEPT, AND WHAT IS KEPT OF THE ACCUMULATOR: the statement (D) of
   SimplifySwitchSpec.v, [simplify_switch] of Simplify
   (Simplify_switch_expr.v), made stronger in what it tells
   [down_to_up]; that statement is not changed.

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

   ON RUNS: reach not shown. On runs of Simplify on the tree's test
   units (a count outside this tree: the tester's table of reach,
   version 7, at the default flags, 975 units simplified), the premises
   of (D) that a run decides hold together on 1036 of the 1116 calls of
   [simplify_switch]; [arms_run_ok] is decided by no run there, nor are
   [good_meet_valued] and [good_kept_by_meets] of the model's [good],
   nor the premises on [kept] (which [fun _ _ => True] has); on the 36
   calls whose environment does not read, the reading of the
   accumulator fails and [typing_env_fits], [no_extensions], the
   scrutinee and the arguments of the arms are not decided; and
   [arity_recorded_as] and [uses_read] are decided only in part.

   (DW) UNDER ALL THE PREMISES OF (D), word for word: let [down_to_up]
   give [Q] on return for every accumulator and data of this kind: for
   each continuation [k], the accumulator's uses of [k] read as
   [new ++ old k] for some list [new] that SHOWS THE EXITS of the
   [Switch] by [k] AT EVERY LIST OF OUTER PLACES that [tenv] knows
   (FlambdaModelExitsSpec.exits_shown_all: [exits_shown] at
   [within_all good outers] for every [outers] with [outers_known tenv
   outers]; with no place it is the [exits_shown] of (D)), and the
   environment of EACH USE OF [new] KEEPS [tenv] ([uses_know] of
   SimplifyExprFormsSpec.v: the model's [typing_env_kept], and every
   simple that may occur in terms under [tenv] may occur in terms
   under it); [kept dacc dacc'] holds; and the data describe the [Switch] under
   [tenv] ([switch_described]). Then [simplify_switch] gives [Q] on
   return.

   [kept] IS ANY RELATION between accumulators that is reflexive (the
   branch of several arms may hand on [dacc] itself), transitive, kept
   by every DA.record_continuation_use and DA.map_flow_acc (the one-arm
   branch makes them in [simplify_apply_cont],
   SimplifyApplyContWithinSpec.v), kept by DA.with_denv where the
   branch of one arm gives [dacc] the environment that the meet of an
   arm answers ([arm_env_kept], in the nest of [arms_run_ok]: asked
   only of the accumulators that that branch may hand on), and
   BY CASES by the three calls of the branch that specializes
   (DA.decrease_continuation_lifting_budget, DA.with_are_lifting_conts
   and DA.add_continuation_to_specialize, Simplify_switch_expr.v 1729
   to 1738): those are asked only where
   [decide_continuation_specialization] answers [Specialized]
   ([specialized_kept]). The relation is an argument: [fun _ _ => True]
   has every premise.
   THE THEOREM COVERS THE BRANCH THAT SPECIALIZES, for every [kept]
   that those three calls keep. WITH THE RELATION THAT THE STEP OF A
   [Let_cont] TAKES (among its parts, the same answer about lifting and
   the same continuations to specialize), IT DOES NOT: that branch is
   taken only where DA.are_lifting_conts answers [Analyzing] (1476 to
   1482); DA.with_are_lifting_conts then sets the answer to what
   [Are_lifting_conts.lift_continuations_out_of] gives (1733 to 1736;
   [Lifting_out_of], in the compiler's
   simplify/are_lifting_conts.ml 37), and
   DA.add_continuation_to_specialize adds a continuation to
   specialize, so that relation is not kept there. A
   unit that takes it carries, by cases, that this [Switch] does not
   specialize.
   On the tester's runs (a count outside this tree: the tester's table
   of reach, version 10, at the default flags), the accumulator given to
   [simplify_switch] answers [Analyzing] on 253 of the 1116 calls
   (Not_lifting on the other 863). On each of those 253 the tester ran
   the compiler's [simplify_switch] again, in a forked process, on the
   same arguments and with a [down_to_up] of its own: in every such
   probe the accumulator handed on still answers [Analyzing], so no
   probe takes the branch that specializes and none sees
   [Lifting_out_of]. The probes are not the calls of the run itself.

   WHY: the rules of the model that give the handler of a [Let_cont]
   its start ask the exits of the body at [within good tenv vars] for
   every [vars], and a way down that keeps any list of outer places
   gives that ([exits_shown_all_within] of FlambdaModelExitsSpec.v).
   [kept]: after the body of a [Let_cont], Simplify's text reads the
   accumulator that the body hands on (whether it is lifting
   continuations, the constants lifted, the arities of the
   continuations); [kept] says what a [Switch] keeps of it. NO NEW
   PREMISE BUT THOSE ON [kept]: the property [good] is asked what (D)
   asks of it; at each arm the meet and the meets of the use keep the
   list, as the valuation that they give extends that of the start
   ([within_all_extended]).

   Everything that (D) says it does not cover or say, this does not
   cover or say: the head of SimplifySwitchSpec.v.

   The proof is in SimplifySwitchWithinProofs.v.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaMapSpec
  FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaBindingTime FlambdaTypingEnvRefinementSpec
  FlambdaTypingEnvKindedSpec FlambdaTypeMeaningSpec FlambdaMeetSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_switch_expr.
From SimplifyPort.decl Require Continuation Continuation_uses_env Flambda
  Flambda2_types Flow Name Or_bottom Simplified_expr Simplify_common
  Target_system Simplify_simple Continuation_use_kind Downwards_env
  Downwards_acc Are_lifting_conts.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  SimplifyExprFormsSpec.
From SimplifyPortAgainstModel Require Export SimplifySwitchSpec.
Import ListNotations.

(* [DA.with_denv] KEEPS [kept] AT THE ENVIRONMENT OF AN ARM: the
   accumulator [dacc] given the environment of [dacc] with the typing
   environment [te'] is related to [dacc] by [kept], wherever the calls
   return, at every fuel and state. *)
Definition env_given_kept (dacc : DA.t) (te' : T.Typing_env.t)
    (kept : DA.t -> DA.t -> Prop) : Prop :=
  if_returns (SimplifyPort.decl.Downwards_acc.denv dacc)
    (fun denv =>
       if_returns (SimplifyPort.decl.Downwards_env.with_typing_env denv te')
         (fun denv' =>
            if_returns (SimplifyPort.decl.Downwards_acc.with_denv dacc denv')
              (fun dacc' => kept dacc dacc'))).

(* WHERE THE BRANCH OF ONE ARM HANDS ON AN ACCUMULATOR WITH AN ARM'S
   ENVIRONMENT, [DA.with_denv] KEEPS [kept]: in the nest of
   [arms_run_ok] (SimplifySwitchSpec.v), at every environment [te']
   that the meet of an arm answers, [env_given_kept]. *)
Definition arm_env_kept (R : readings) (X : expr_readings)
    (S : switch_readings) (dacc : DA.t)
    (sw : SimplifyPort.decl.Flambda.Switch.t)
    (kept : DA.t -> DA.t -> Prop) : Prop :=
  if_returns
    (SimplifyPort.decl.Simplify_simple.simplify_simple dacc
       (fst (switch_parts S sw)) SimplifyPort.decl.Name_mode.normal)
    (fun p =>
       if_returns (DA.typing_env dacc)
         (fun te =>
            forall arm,
              In arm (ti_bindings S _ (snd (switch_parts S sw))) ->
              if_returns (T.this_naked_immediate (fst arm))
                (fun shape =>
                   if_returns (T.meet te (fst p) shape)
                     (fun r =>
                        match r with
                        | SimplifyPort.decl.Or_bottom.Bottom => True
                        | SimplifyPort.decl.Or_bottom.Ok (_, te') =>
                          env_given_kept dacc te' kept
                        end)))).

(* THE ACCUMULATORS FROM WHICH THE BRANCH IS CHOSEN: the one given,
   with any uses of the same arities and any flow; no other field
   differs. They hold the accumulator from which the run chooses
   whether to specialize, after the arms (the steps between,
   DA.record_continuation_use and DA.map_flow_acc, change those fields
   only), and more; it is not shown that each is reached. *)
Definition choosing_accumulator (X : expr_readings) (dacc dacc' : DA.t)
    : Prop :=
  exists (cue : SimplifyPort.decl.Continuation_uses_env.t)
    (fa : SimplifyPort.decl.Flow.Acc.t),
    SimplifyPort.env.Continuation_uses_env.continuation_arities
      (cue_text X cue)
    = SimplifyPort.env.Continuation_uses_env.continuation_arities
        (cue_of X dacc)
    /\ da_text X dacc'
       = SimplifyPort.env.Downwards_acc.update_flow_acc
           (SimplifyPort.env.Downwards_acc.update_continuation_uses_env
              (da_text X dacc) cue)
           fa.

(* THE THREE CALLS OF THE BRANCH THAT SPECIALIZES KEEP [kept], WHERE
   THE TEXT TAKES THAT BRANCH, BY CASES: for the scrutinee that
   [simplify_simple] gives and every accumulator from which the branch
   is chosen ([choosing_accumulator]), wherever the calls return, at
   every fuel and state, where [decide_continuation_specialization]
   (Simplify_switch_expr.v) answers [Specialized], each of
   DA.decrease_continuation_lifting_budget, DA.with_are_lifting_conts
   and DA.add_continuation_to_specialize keeps [kept]. Where it answers
   anything else, nothing is asked. (It answers [Specialized] only
   where DA.are_lifting_conts answers [Analyzing]; the second call
   then sets the answer to what
   [Are_lifting_conts.lift_continuations_out_of] gives.) *)
Definition specialized_kept (R : readings) (X : expr_readings)
    (S : switch_readings) (dacc : DA.t)
    (sw : SimplifyPort.decl.Flambda.Switch.t)
    (kept : DA.t -> DA.t -> Prop) : Prop :=
  if_returns
    (SimplifyPort.decl.Simplify_simple.simplify_simple dacc
       (fst (switch_parts S sw)) SimplifyPort.decl.Name_mode.normal)
    (fun p =>
       forall dacc' : DA.t,
         choosing_accumulator X dacc dacc' ->
         if_returns
           (SimplifyPort.Simplify_switch_expr
              .decide_continuation_specialization dacc' sw (snd p))
           (fun r =>
              match r with
              | SimplifyPort.Simplify_switch_expr.Specialized _ _ =>
                (forall (d : DA.t) (cost : int),
                   if_returns
                     (SimplifyPort.decl.Downwards_acc
                        .decrease_continuation_lifting_budget d cost)
                     (fun d' => kept d d'))
                /\ (forall (d : DA.t)
                      (a : SimplifyPort.decl.Are_lifting_conts.t),
                      if_returns
                        (SimplifyPort.decl.Downwards_acc
                           .with_are_lifting_conts d a)
                        (fun d' => kept d d'))
                /\ (forall (d : DA.t)
                      (cont : SimplifyPort.decl.Continuation.t),
                      if_returns
                        (SimplifyPort.decl.Downwards_acc
                           .add_continuation_to_specialize d cont)
                        (fun d' => kept d d'))
              | _ => True
              end)).

Definition simplify_switch_down_within_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings),
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    simples R -> library -> switches R X S ->
    forall name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name,
      environments R name_of (subkind_of X) ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop),
      good_meet_valued good -> good_kept_by_meets good ->
      forall (Q : SimplifyPort.decl.Simplified_expr.t * DA.t -> Prop)
        (dacc : DA.t) (sw : SimplifyPort.decl.Flambda.Switch.t)
        (s_m : FlambdaModel.simple)
        (arms_m : list (Z * FlambdaModel.apply_cont))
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
        (forall d : DA.t, kept d d) ->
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
        arm_env_kept R X S dacc sw kept ->
        specialized_kept R X S dacc sw kept ->
        accumulator_reads R dacc tenv ->
        FlambdaMeetSpec.typing_env_fits tenv ->
        no_extensions tenv ->
        switch_reads R X S sw s_m arms_m ->
        FlambdaTypingEnv.Typing_env.mem_simple
          (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
        = true ->
        FlambdaTypingEnvKindedSpec.simple_of_kind tenv s_m
          (FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate)
        ->
        (forall (d : Z) (ac_m : FlambdaModel.apply_cont),
           In (d, ac_m) arms_m ->
           Forall
             (fun arg_m =>
                FlambdaTypingEnv.Typing_env.mem_simple
                  (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                = true)
             (FlambdaModel.ac_args ac_m)) ->
        (forall k, uses_read R X dacc k (old k)) ->
        (forall arm,
           In arm (ti_bindings S _ (snd (switch_parts S sw))) ->
           arity_recorded_as X dacc (arm_continuation X S (snd arm))
             (metadata_of (arm_continuation X S (snd arm)))) ->
        arms_run_ok R X S dacc sw metadata_of ->
        (forall (dacc' : DA.t) (se : SimplifyPort.decl.Simplified_expr.t),
           (forall k : SimplifyPort.decl.Continuation.t,
              exists new,
                uses_read R X dacc' k (new ++ old k)
                /\ FlambdaModelExitsSpec.exits_shown_all good tenv
                     (FlambdaModel.Switch s_m arms_m) (cont_of X k)
                     (metadata_of k) new
                /\ SimplifyExprFormsSpec.uses_know tenv new) ->
           kept dacc dacc' ->
           switch_described R X S good tenv s_m arms_m se ->
           if_returns (down_to_up dacc' se) Q) ->
        if_returns
          (SimplifyPort.Simplify_switch_expr.simplify_switch dacc sw
             down_to_up)
          Q.
