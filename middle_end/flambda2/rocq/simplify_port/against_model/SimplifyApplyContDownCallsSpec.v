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


(* CR mshinwell: [apply_cont_down_calls] asks four selected calls of
   the text of [simplify_apply_cont] (Simplify_apply_cont_expr.v 248,
   249, 257 and 258; simplify/simplify_apply_cont_expr.ml 178, 186
   and 185), in their order in that Rocq text: [AC.args], then
   [S.simplify_simples] on the arguments answered, then [DA.denv]
   and [AC.continuation]; and, from the state after, what
   [record_use_calls] (SimplifyRecordUseStatesSpec.v) asks of the
   record of the use (259; 184). The intervening call of
   [apply_cont_use_kind] (252; 181) is not asked by this nest.
   It is a predicate of these proofs (a nest of [later_ok]), and not
   a transcription of that text as a function (PROVENANCE.md has
   the row). This file has the MIT header of an original file: are
   more credits owed? *)

(* THE WAY DOWN OF AN [Apply_cont] IN THE FORM OF THE STATES: the walk
   of [simplify_apply_cont] (Simplify_apply_cont_expr.v 243 to 277;
   simplify/simplify_apply_cont_expr.ml 176 to 199), with what is
   asked of the simples, of the meets and of the unknown type asked at
   the calls of the walk alone. Statement and definitions only; the
   proof is in SimplifyApplyContDownCallsProofs.v.

   THE TWO LAYERS. THIS FILE IS THE LAYER OF THE WALK. It names no
   case of the induction over a term. A layer of the case, over it,
   is not written.

   WHAT IT ANSWERS. The landed walk of this text,
   [simplify_apply_cont_core_kept_wide]
   (SimplifyApplyContCorrectProofs.v), is in the form of all states
   and of one reading, and takes the groups [simples]
   (SimplifySimpleContractsSpec.v) and [environments]
   (SimplifyTypingEnvContractsSpec.v) whole: each is of EACH call of
   its functions, and README.md (the section CLAIMS THAT DO NOT HOLD
   OF THE COMPILER) records fields of both as not holding of the
   compiler. HERE THE TWO GROUPS ARE NOT TAKEN. The walk is from one
   state with [ok] of the states of record that holds the accumulator
   and the [Apply_cont], and what it asks of [simplify_simple0], of
   the meets of the fold and of the unknown type of a subkind is
   asked AT THE CALLS OF THIS WALK, by the nest
   [apply_cont_down_calls]. TWO FIELDS OF [simples] STAY AS PREMISES,
   each under a name: [normal_mode_claim] and
   [fold_right_text_claim].

   WHAT IS HERE.
   - [apply_cont_down_calls]: THE CALLS OF THE WALK, from the state
     [s0], in the order of the text. Where the arguments of the
     [Apply_cont] return: the calls of [simplify_simple0] on them are
     as [simples_calls] asks (SimplifySimplesCallsPortSpec.v) for the
     model's environment [tenv]. And where [S.simplify_simples],
     [DA.denv] and the continuation of the [Apply_cont] return: the
     record of the use is as [record_use_calls] asks
     (SimplifyRecordUseStatesSpec.v), of the types that
     [S.simplify_simples] answered.
   - [apply_cont_down_states_statement]: THE WALK. The premises of
     the landed walk that are not of the two groups; the claims named
     below; and, at the state [s0] of the call, with [ok], holding
     the accumulator and the [Apply_cont], the calls as
     [apply_cont_down_calls] asks at the one reading. Where the rest
     [down_to_up], from each state with [ok] that stays from [s0] and
     holds what it is given, ends in [Q s0] where it is given what
     the landed walk gives it, the text ends in [Q s0]. ENDS IN
     [Q s0]: [wp] with [any_exn], at each fuel. Where the run
     returns, [Q s0] holds of what is returned and of the state
     after. Nothing is said where it raises or the fuel runs out.

   THE PREMISES OF THE STATEMENT. EACH IS ASSUMED WHERE THE STATEMENT
   TAKES IT; NONE IS PROVED HERE.
   - The landed groups [texts], [cmaps], [apply_conts], [simplified],
     [accumulator] and [library], in the form of all states, at the
     one reading.
   - [normal_mode_claim] and [fold_right_text_claim]
     (SimplifySimplesCallsPortSpec.v), [fold_left_map2_text_claim]
     (SimplifyFoldLeftMap2TextSpec.v) and [list_rev_claim]
     (SimplifyFoldMeetsStatesSpec.v): a constant and three contracts
     of text. The two of SimplifySimplesCallsPortSpec.v are the
     fields [normal_is_normal] and [list_fold_right] of [simples],
     as the comments at their definitions say.
   - [readings_follow] (SimplifyStatesSpec.v) of the states of record
     at the one reading.
   - [good_meet_valued] and [good_kept_by_meets] of [good].
   - [cue_update_keeps] and [cue_parts_held]
     (SimplifyRecordUseStatesSpec.v). The one: a call of the text
     that adds the use keeps the states; the list of record has no
     site of that call. The other: a law of [held] that no proved
     law gives. Each is a premise; the head of that file says why.
   - The relation [kept] and what the landed walk takes of it (it is
     transitive; the record of a use and [DA.map_flow_acc] keep it,
     in the form of all states).
   - Of the accumulator, the [Apply_cont], the old uses and the
     arity: what the landed walk takes, BUT TWO. [use_width_is_64]:
     the width is asked at its call, in [record_use_calls].
     [fold_meets_keep]: the nest is in its place.
   - The nest [apply_cont_down_calls], at [s0].

   WHAT THE STATEMENT ASKS LESS AND WHAT IT ASKS MORE than the landed
   walk. NEITHER IS SAID TO FOLLOW FROM THE OTHER.
   LESS: the groups [simples] and [environments] are not taken. In
   their place are the nest, which asks at the calls of this walk, at
   the states with [ok] of the record that stay from the anchor of
   each call and hold its inputs, and the two fields of [simples]
   named above. The heads of SimplifySimplesCallsPortSpec.v and
   SimplifyRecordUseStatesSpec.v say what [simples_calls] and
   [record_use_calls] ask.
   MORE: the two contracts of text of the fold; [readings_follow];
   [cue_update_keeps] and [cue_parts_held]; and that the state of
   the call has [ok] and holds the accumulator and the [Apply_cont].

   ONE READING [R], THE SAME AT EACH STATE: the landed groups are
   taken at it, and the nest is asked at [fun _ => R].

   WHAT MAY NOT HOLD OF THE COMPILER, as far as it is known.
   - Of [simples_calls]: the head of SimplifySimplesCallsPortSpec.v,
     at the words WHAT MAY NOT HOLD OF A CALL OF THE COMPILER.
   - Of the two nests of the fold of the meets that
     [record_use_calls] takes ([fold_meets_calls] and
     [fold_meets_claims_calls]): the head of
     SimplifyFoldMeetsAtCallsSpec.v, at the words WHAT MAY NOT HOLD
     OF THE COMPILER.
   - Of the width of 64 bits, which [record_use_calls] asks where
     [T.Typing_env.machine_width] returns: it is false of a 32-bit
     build. The comment at [use_width_is_64] (SimplifyApplyContSpec.v)
     says so of the landed premise.
   - Of [cue_update_keeps] and of [cue_parts_held]: the head of
     SimplifyRecordUseStatesSpec.v, at the words WHAT MAY NOT HOLD OF
     THE COMPILER: NOTHING IS KNOWN OF WHETHER THEY HOLD.
   - Of the other premises this file says nothing.
   No sentence of this file says what the model shows.

   TESTED: NOT YET, of the nest as it is stated here. Counts on runs
   at calls of two kinds are told, with what they do not show, in the
   heads of SimplifySimplesCallsPortSpec.v (WHAT A COUNT ON RUNS
   FOUND AT THE CALL) and of SimplifyFoldMeetsStatesSpec.v (WHAT A
   COUNT ON RUNS FOUND AT THE MEET OF THE FOLD). A COUNT IS NOT THE
   PREMISE. This file adds no count.

   THE LIMITS.
   1. A PREMISE IS NOT A FACT. Nothing here shows the nest of a call
      of the compiler.
   2. THE STATES ARE THE STATES OF RECORD ([record_states starts]).
   3. ONE READING, as said above.
   4. THE REST [down_to_up] is asked from EACH state with [ok] that
      stays from [s0] and holds what it is given, and not from the
      state of a run only.
   5. PROVED IN SimplifyApplyContDownCallsProofs.v. NOT USED by a file
      that was in the folder before this one.

   WHERE THE TEXT IS FROM. The statement is the text of the statement
   of the lemma [simplify_apply_cont_core_kept_wide], with the
   changes said above; [met_chain] of that lemma is written
   [meets_chain]. The head of SimplifyFoldMeetsStatesSpec.v says of
   the two: [meets_chain] holds where [met_chain] holds, and only
   there ([meets_chain_is_met_chain], SimplifyFoldMeetsStatesProofs.v).
   No function of the compiler is transcribed here. The selected
   calls asked by [apply_cont_down_calls] have the order of
   Simplify's Rocq text, with the omission named in the CR above. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaBindingTime FlambdaTypingEnvRefinementSpec
  FlambdaTypingEnvKindedSpec FlambdaTypeMeaningSpec FlambdaMeetSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr.
From SimplifyPort.decl Require Apply_cont_expr Continuation
  Continuation_use_kind Downwards_acc Downwards_env Flambda Flambda2_types
  Flow Simplified_expr Simplify_common Simplify_simple.
From SimplifyPortAgainstModel Require SimplifyApplyClausesSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec.
From SimplifyPortAgainstModel Require Export SimplifyReadingsSpec
  SimplifyExprReadingsSpec SimplifyExprContractsSpec
  SimplifyAccumulatorContractsSpec SimplifyApplyContSpec SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec
  SimplifySimplesCallsPortSpec SimplifyFoldLeftMap2TextSpec
  SimplifyFoldMeetsStatesSpec SimplifyRecordUseStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The calls of the walk                                                 *)
(* ======================================================================== *)

(* THE CALLS OF THE WALK, from the state [s0], in the order of the
   text (Simplify_apply_cont_expr.v 246 to 260), for the model's
   environment [tenv]: where the arguments of the [Apply_cont]
   return, the calls of [simplify_simple0] on them as [simples_calls]
   asks; and where [S.simplify_simples], [DA.denv] and the
   continuation of the [Apply_cont] return, the record of the use as
   [record_use_calls] asks. A PREMISE ON THE CALLS OF A STATEMENT. *)
(* ASSUMED where a statement takes it. Not shown. *)
Definition apply_cont_down_calls (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (dacc : SimplifyPort.decl.Downwards_acc.t)
    (ac : SimplifyPort.decl.Flambda.Apply_cont.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 ac (SimplifyPort.decl.Flambda.Apply_cont.args ac)
    (fun _ args s1 =>
       simples_calls St Rs dacc args tenv s1
       /\ later_ok St s1 (dacc, args)
            (SimplifyPort.decl.Simplify_simple.simplify_simples dacc args)
            (fun _ res s2 =>
               later_ok St s2 dacc (SimplifyPort.decl.Downwards_acc.denv dacc)
                 (fun _ denv s3 =>
                    later_ok St s3 ac
                      (SimplifyPort.decl.Flambda.Apply_cont.continuation ac)
                      (fun _ k s4 =>
                         record_use_calls St Rs X dacc k denv
                           (SimplifyPort.decl.Simplify_simple.simple_tys res)
                           s4)))).

(* ======================================================================== *)
(* 2. The walk in the form of the states                                    *)
(* ======================================================================== *)

(* THE WAY DOWN OF AN [Apply_cont], IN THE FORM OF THE STATES. The
   premises of [simplify_apply_cont_core_kept_wide]
   (SimplifyApplyContCorrectProofs.v) that are not of the groups
   [simples] and [environments]; the claims named in the head; and,
   at the state [s0] of the call, with [ok] of the record, holding
   the accumulator and the [Apply_cont], the calls as
   [apply_cont_down_calls] asks. Where the rest [down_to_up], from
   each state with [ok] that stays from [s0] and holds what it is
   given, ends in [Q s0] where it is given what the landed walk
   gives it, the text ends in [Q s0]. *)
Definition apply_cont_down_states_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop),
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    library ->
    normal_mode_claim -> fold_right_text_claim ->
    fold_left_map2_text_claim -> list_rev_claim ->
    readings_follow (record_states starts) (fun _ => R) ->
    good_meet_valued good -> good_kept_by_meets good ->
    cue_update_keeps (record_states starts) ->
    cue_parts_held (record_states starts) X ->
    forall (Q : ocaml_state ->
                SimplifyPort.decl.Simplified_expr.t
                * SimplifyPort.decl.Downwards_acc.t ->
                ocaml_state -> Prop)
      (dacc : SimplifyPort.decl.Downwards_acc.t)
      (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (ac_m : FlambdaModel.apply_cont) (tenv : FlambdaTypingEnv.Typing_env.t)
      (old : SimplifyPort.decl.Continuation.t ->
             list (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple))
      (kinds : list (FlambdaKindModel.flambda_kind
                     * FlambdaKindModel.param_subkind))
      (down_to_up :
         SimplifyPort.decl.Simplify_common.down_to_up
           SimplifyPort.decl.Simplified_expr.t)
      (kept : SimplifyPort.decl.Downwards_acc.t ->
              SimplifyPort.decl.Downwards_acc.t -> Prop),
      (forall d1 d2 d3 : SimplifyPort.decl.Downwards_acc.t,
         kept d1 d2 -> kept d2 d3 -> kept d1 d3) ->
      (forall (d : SimplifyPort.decl.Downwards_acc.t)
         (cont : SimplifyPort.decl.Continuation.t)
         (kind : SimplifyPort.decl.Continuation_use_kind.t)
         (denv : SimplifyPort.decl.Downwards_env.t)
         (tys : list SimplifyPort.decl.Flambda2_types.t),
         if_returns
           (SimplifyPort.decl.Downwards_acc.record_continuation_use d cont
              kind denv tys)
           (fun r => kept d (fst r))) ->
      (forall (d : SimplifyPort.decl.Downwards_acc.t)
         (f : SimplifyPort.decl.Flow.Acc.t -> M SimplifyPort.decl.Flow.Acc.t),
         if_returns (SimplifyPort.decl.Downwards_acc.map_flow_acc d f)
           (fun d' => kept d d')) ->
      accumulator_reads R dacc tenv ->
      FlambdaMeetSpec.typing_env_fits tenv ->
      apply_cont_reads R X ac ac_m ->
      Forall
        (fun arg_m =>
           FlambdaTypingEnv.Typing_env.mem_simple
             (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
           = true)
        (FlambdaModel.ac_args ac_m) ->
      (forall k, SimplifyApplyClausesSpec.uses_read_wide R X dacc k (old k)) ->
      arity_recorded X dacc (fst (fst (ac_parts X ac))) kinds ->
      args_of_kinds tenv (FlambdaModel.ac_args ac_m) (map fst kinds) ->
      forall s0 : ocaml_state,
        ok (record_states starts) s0 ->
        held (record_states starts) s0 (dacc, ac) ->
        apply_cont_down_calls (record_states starts) (fun _ => R) X dacc ac
          tenv s0 ->
        (forall (s1 : ocaml_state)
           (dacc' : SimplifyPort.decl.Downwards_acc.t)
           (se : SimplifyPort.decl.Simplified_expr.t) (n : nat),
           ok (record_states starts) s1 ->
           stays (record_states starts) s0 s1 ->
           held (record_states starts) s1 (dacc', se) ->
           (forall k,
              exists new,
                SimplifyApplyClausesSpec.uses_read_wide R X dacc' k
                  (new ++ old k)
                /\ (k <> fst (fst (ac_parts X ac)) -> new = [])
                /\ (k = fst (fst (ac_parts X ac)) ->
                    exists tenv_u args_m',
                      new = [(tenv_u, args_m')]
                      /\ Forall2
                           (FlambdaTypingEnvRefinementSpec.canonical_in_terms
                              tenv)
                           (FlambdaModel.ac_args ac_m) args_m'
                      /\ meets_chain good tenv tenv_u args_m' kinds)) ->
           kept dacc dacc' ->
           (exists ac' args id,
              is_simplified_apply_cont X se ac' args id
              /\ apply_cont_described R X tenv ac_m ac' args) ->
           wp (down_to_up dacc' se) (Q s0) any_exn n s1) ->
        forall n : nat,
          wp
            (SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont dacc ac
               down_to_up)
            (Q s0) any_exn n s0.
