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


(* THE WAY DOWN OF A [Switch]: the statement of [simplify_switch] of
   Simplify (Simplify_switch_expr.v), in the form of a theorem about a
   function of Simplify on expressions (FORM, section 3).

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
   that a run decides hold together on 1036 of the 1116 calls of
   [simplify_switch]; [arms_run_ok] is decided by no run there, nor are
   [good_meet_valued] and [good_kept_by_meets] of the model's [good];
   on the 36 calls whose environment does not read, the reading of the
   accumulator fails and [typing_env_fits], [no_extensions], the
   scrutinee and the arguments of the arms are not decided; and
   [arity_recorded_as] and [uses_read] are decided only in part.

   (D) UNDER ALL THE PREMISES: the readings (SimplifyReadingsSpec.v,
   SimplifyExprReadingsSpec.v, SimplifySwitchReadingsSpec.v), the
   groups of contracts that it shows, and a property [good] of the
   valuation at a start that has what the fields of the meet ask and
   that a meet keeps (as the statement of an [Apply_cont] has it). Let
   the accumulator read as [tenv], an environment in which a meet may
   be made and no type has an extension; the [Switch] as the model's
   [Switch s_m arms_m], where [s_m] may occur in terms and is a naked
   immediate there, and so may the arguments of every arm; the uses
   recorded as [old]; the arity recorded for the continuation of each
   arm as the metadata that [metadata_of] gives for it; and let the
   run of the arms have what is asked below ([arms_run_ok]). Let
   [down_to_up] give [Q] on return for every accumulator and data of
   this kind: for each continuation [k], the accumulator's uses of [k]
   read as [new ++ old k] for some list [new] that SHOWS THE EXITS of
   the [Switch] by [k] (FlambdaModelExitsSpec.exits_shown), and the
   data describe the [Switch] under [tenv] ([switch_described]). Then
   [simplify_switch] gives [Q] on return. It is not a theorem that
   [down_to_up] is called, how often, or in which order; nothing is
   said of a run that fails or does not end.
   [exits_shown] IS OF SOME EXITS ONLY: those of a run that starts
   under [tenv] with [good], with closed static code, IN RANGE
   (FlambdaModelExitsSpec.start_in_range), and with values of the
   kinds and the subkinds that the metadata of [k] gives its
   parameters. A READER WHO GOES ON TO THE WAY UP gets [rebuilt_under]
   of such starts only, as the model's judgements of the way up are of
   them.
   [switch_described]: either a [Switch] on a canonical element of
   [s_m] whose arms are arms of the [Switch], each with an environment
   that follows the [Switch] into the arm ([arm_starts]), every arm
   left out not taken ([arm_not_taken]); AN ARM KEPT MAY STILL BE
   UNREACHABLE.
   Or the data of one arm's [Apply_cont] under such an environment,
   every other arm not taken: AT MOST ONE ARM may be taken; it is not
   said that one is.

   COVERED, UNDER ALL THE PREMISES: the premises allow a [Switch] on
   the tag of a block that has no identity, after [let tag = Get_tag
   x] (what a match becomes): there [x] holds such a block, of which
   the compiler's meet is right. No instance of a whole run of the
   compiler is given.

   NOT COVERED (premises that the statement shows):
   - a block that has an identity (a constructor with a mutable field,
     a unique block): the machine's [Get_tag] has a value on the
     location of such a block, but the model's relation [Get_tag]
     holds of no location, so no start satisfies an environment that
     has the relation on it, and the statement says nothing there;
   - a start in which a name under a [Get_tag] relation of the
     environment holds an immediate (the premise [good_meet_valued]:
     the property of a start gives [tags_of_blocks], as the model's
     [with_tags] of FlambdaModelExitsSpec.v does). The compiler's meet
     is known to lose a value there (the head of
     SimplifyTypingEnvContractsSpec.v, 1: the model's
     [compiler_meet_not_sound_outright_statement]). The unboxing of a
     variant parameter makes such environments;
   - an environment that is not one in which a meet may be made
     ([typing_env_fits], which the fields of the meet take);
   - an environment in which a type has an extension with an equation
     ([no_extensions]): there no field says what the meet of an arm
     keeps ([meet_kept]);
   - a scrutinee that is not a naked immediate in the environment.
   A PREMISE ABOUT THE RUN ([arms_run_ok]), what the statement of the
   arm's [Apply_cont] asks of its accumulator, asked of the environment
   that the meet of each arm answers: that it answers the 64-bit width;
   that, under its reading, the arguments of the arm are of the kinds
   of the parameters; and that EACH MEET OF THE FOLD THAT RECORDS THE
   USE OF THE ARM KEEPS ITS ENVIRONMENT ([fold_meets_keep]), for every
   accumulator of A FAMILY ([run_accumulator]: the one given with the
   arm's environment, with any uses of the same arities and any flow).
   The family holds the accumulators that the run reaches there and
   more; it is not shown that each is reached. [arms_run_ok] asks its
   property of every one of them, wherever the calls return, at every
   fuel and state: more than what one run shows. No field claims what
   a meet with the unknown type of a subkind keeps.
   THE MEET of each arm is read by the group [environments] of the
   shared file of the typing environment, [meet_kept] among them.

   NOT SAID: that [simplify_switch] returns; the way up. THE LIMITS of
   every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   The proof is in SimplifySwitchProofs.v.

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
  Target_system Simplify_simple.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Export SimplifyApplyContSpec
  SimplifySwitchContractsSpec SimplifyTypingEnvContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What the data of the way down says                                    *)
(* ======================================================================== *)

(* WHAT SIMPLIFY'S DATA SAYS OF THE [Switch] [Switch s_m arms_m] UNDER
   [tenv]. Either a [Switch]: its scrutinee reads as a canonical element
   of [s_m], and each of its arms is an arm of the [Switch] with an
   environment that follows the [Switch] into it, while every arm of
   the [Switch] that is not among them is not taken; an arm kept may
   still be unreachable. Or the data of an [Apply_cont]
   ([apply_cont_data]) of one arm, under an environment that follows
   the [Switch] into it, every other arm not taken: at most one arm may
   be taken; it is not said that one is. *)
Definition switch_described (R : readings) (X : expr_readings)
    (S : switch_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop)
    (tenv : FlambdaTypingEnv.Typing_env.t) (s_m : FlambdaModel.simple)
    (arms_m : list (Z * FlambdaModel.apply_cont))
    (se : SimplifyPort.decl.Simplified_expr.t) : Prop :=
  (exists (data : SimplifyPort.decl.Simplified_expr.simplified_switch_)
     (c_m : FlambdaModel.simple)
     (kept : list (Z * FlambdaModel.apply_cont
                   * FlambdaTypingEnv.Typing_env.t)),
     is_simplified_switch X se data
     /\ switch_data_reads R X S tenv data c_m kept
     /\ FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv s_m c_m
     /\ (forall (d : Z) (ac_m : FlambdaModel.apply_cont)
           (tenv_d : FlambdaTypingEnv.Typing_env.t),
           In (d, ac_m, tenv_d) kept ->
           FlambdaSemanticsSpec.find_arm d arms_m = Some ac_m
           /\ FlambdaModelExitsSpec.arm_starts good good tenv s_m d tenv_d)
     /\ (forall (d : Z) (ac_m : FlambdaModel.apply_cont),
           FlambdaSemanticsSpec.find_arm d arms_m = Some ac_m ->
           (forall a e, ~ In (d, a, e) kept) ->
           FlambdaModelExitsSpec.arm_not_taken good tenv s_m d))
  \/ (exists (d : Z) (ac_m : FlambdaModel.apply_cont)
        (tenv_d : FlambdaTypingEnv.Typing_env.t),
        FlambdaSemanticsSpec.find_arm d arms_m = Some ac_m
        /\ FlambdaModelExitsSpec.arm_starts good good tenv s_m d tenv_d
        /\ (forall (d' : Z) (ac' : FlambdaModel.apply_cont),
              FlambdaSemanticsSpec.find_arm d' arms_m = Some ac' ->
              d' <> d -> FlambdaModelExitsSpec.arm_not_taken good tenv s_m d')
        /\ apply_cont_data R X tenv_d ac_m se).

(* ======================================================================== *)
(* 2. The arms of the run, and (D)                                          *)
(* ======================================================================== *)

(* The continuation of an arm of the compiler's [Switch]. *)
Definition arm_continuation (X : expr_readings) (S : switch_readings)
    (arm : SimplifyPort.decl.Switch_arm.t)
    : SimplifyPort.decl.Continuation.t :=
  fst (fst (ac_parts X (arm_action S arm))).

(* A FAMILY OF ACCUMULATORS FOR AN ARM: the accumulator given, with
   the environment of the arm (its own with the typing environment
   [te']), with any uses of the same arities and any flow; no other
   field differs. The family holds the accumulators that the run
   reaches where it records the use of the arm (the steps between,
   DA.with_denv, DA.record_continuation_use and DA.map_flow_acc, change
   those fields only) and more; it is not shown that each is
   reached. *)
Definition run_accumulator (X : expr_readings) (dacc dacc' : DA.t)
    (te' : T.Typing_env.t) : Prop :=
  exists (denv' : SimplifyPort.decl.Downwards_env.t)
    (cue : SimplifyPort.decl.Continuation_uses_env.t)
    (fa : SimplifyPort.decl.Flow.Acc.t),
    de_text X denv'
    = SimplifyPort.env.Downwards_env.update_typing_env
        (de_text X (SimplifyPort.env.Downwards_acc.denv (da_text X dacc))) te'
    /\ SimplifyPort.env.Continuation_uses_env.continuation_arities
         (cue_text X cue)
       = SimplifyPort.env.Continuation_uses_env.continuation_arities
           (cue_of X dacc)
    /\ da_text X dacc'
       = SimplifyPort.env.Downwards_acc.update_denv
           (SimplifyPort.env.Downwards_acc.update_flow_acc
              (SimplifyPort.env.Downwards_acc.update_continuation_uses_env
                 (da_text X dacc) cue)
              fa)
           denv'.

(* WHAT THE ARM'S [Apply_cont] ASKS OF THE ENVIRONMENT [te'] THAT THE
   MEET OF ITS ARM ANSWERS, as the statement of an [Apply_cont] asks
   it of the environment of its accumulator: it answers the 64-bit
   width; under its reading, each argument of the arm's [Apply_cont]
   is of the kind of its parameter ([args_of_kinds]); and the meets of
   the fold that records the use keep ([fold_meets_keep]), from every
   accumulator of the family of the arm ([run_accumulator]), not only
   from those that the run reaches. *)
Definition arm_answer_ok (R : readings) (X : expr_readings)
    (S : switch_readings) (dacc : DA.t)
    (metadata_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (arm : SimplifyPort.decl.Switch_arm.t) (te' : T.Typing_env.t) : Prop :=
  if_returns (T.Typing_env.machine_width te')
    (fun w =>
       w = SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four)
  /\ (forall (tenv' : FlambdaTypingEnv.Typing_env.t)
        (ac_m : FlambdaModel.apply_cont),
        env_reads R te' tenv' ->
        apply_cont_reads R X (arm_action S arm) ac_m ->
        args_of_kinds tenv' (FlambdaModel.ac_args ac_m)
          (FlambdaModel.hm_params_kinds
             (metadata_of (arm_continuation X S arm))))
  /\ forall dacc' : DA.t,
       run_accumulator X dacc dacc' te' ->
       fold_meets_keep R X dacc' (arm_action S arm).

(* THE ARMS OF THIS RUN, A PREMISE ABOUT THE RUN: for the type that
   [simplify_simple] gives the scrutinee and the typing environment of
   the accumulator, wherever the calls return, at every fuel and state,
   every environment that the meet of an arm answers has
   [arm_answer_ok]: more than what one run shows. *)
Definition arms_run_ok (R : readings) (X : expr_readings)
    (S : switch_readings) (dacc : DA.t)
    (sw : SimplifyPort.decl.Flambda.Switch.t)
    (metadata_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    : Prop :=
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
                          arm_answer_ok R X S dacc metadata_of (snd arm) te'
                        end)))).

Definition simplify_switch_down_statement : Prop :=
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
             SimplifyPort.decl.Simplified_expr.t),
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
                /\ FlambdaModelExitsSpec.exits_shown good tenv
                     (FlambdaModel.Switch s_m arms_m) (cont_of X k)
                     (metadata_of k) new) ->
           switch_described R X S good tenv s_m arms_m se ->
           if_returns (down_to_up dacc' se) Q) ->
        if_returns
          (SimplifyPort.Simplify_switch_expr.simplify_switch dacc sw
             down_to_up)
          Q.
