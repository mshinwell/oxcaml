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


(* THE RECORD OF THE USE OF A CONTINUATION, IN THE FORM OF THE STATES.
   Statements and definitions only; the proofs are in
   SimplifyRecordUseStatesProofs.v.

   WHAT IT IS OF. [DA.record_continuation_use] (env/Downwards_acc.v 282
   to 291; simplify/env/downwards_acc.ml 135 to 140), through
   [CUE.record_continuation_use] and [add_continuation_use]
   (env/Continuation_uses_env.v 134 to 191;
   simplify/env/continuation_uses_env.ml 65 to 109): the arity recorded
   for the continuation, the fold of the meets over the types of the
   arguments and the kinds of the parameters, and the use added to the
   uses of the continuation. The landed lemma of the same call
   ([da_record_continuation_use], SimplifyApplyContProofs.v) is in the
   form of all states and of one reading, and takes the group
   [environments] whole. HERE THE READING IS OF EACH STATE ([Rs]), and
   the meets of the fold and the unknown types of the subkinds are asked
   at their calls ([fold_meets_calls], SimplifyFoldMeetsStatesSpec.v,
   and [fold_meets_claims_calls], SimplifyFoldMeetsAtCallsSpec.v). It
   is the piece that the way down of a [Switch] (each arm, and the
   branch of one arm) and a way down of an [Apply_cont] have in common,
   after [simplify_simples] (SimplifySimplesCallsPortSpec.v) and before
   [DA.map_flow_acc].

   WHAT IS HERE.
   - [cue_update_text], [cue_update_keeps]: the call of
     [Continuation.Map.update] at the function that adds the use
     (the expression bound to [continuation_uses]:
     env/Continuation_uses_env.v 169 to 180; continuation_uses_env.ml
     96 to 102) keeps the states. A PREMISE:
     the list of record has no site of this call.
   - [cue_parts_held]: a law of [held], owed: the map of the arities
     and the map of the uses of the record of the uses of a held
     accumulator are held. Without it the arity recorded and the map
     that the use is added to are not known to be held, and a premise
     at a call on them ([later_ok] asks the input held) gives nothing.
   - [record_use_calls]: THE PREMISES AT THE CALLS of the record of one
     use, from the state [s0]: where [DE.typing_env] of the environment
     at the use returns, the call of [T.Typing_env.machine_width] on the
     environment answered answers the width of 64 bits, and where the
     arity recorded for the continuation is [arity], the calls of the
     fold of the meets, on the components of [arity], are as
     [fold_meets_calls] and [fold_meets_claims_calls] ask. A PREMISE ON
     THE CALLS OF A STATEMENT.
   - [record_use_states_statement]: the record in the form of the
     states. Its conclusion is that of [da_record_continuation_use],
     with the readings of the state of the call for what is given and
     of the state after for what is answered.
   - [environments_give_record_use_calls_statement]: at a reading that
     is the same at each state, the group [environments], the width of
     64 bits and [subkind_meets_keep] of the arities (the premises of
     the landed lemma), WITH ONE PREMISE MORE, [meet_alias_left_calls]
     at every call (SimplifyAliasSubkindCallsPortSpec.v), give
     [record_use_calls]. It takes that premise explicitly; the comment at
     [environments_give_subkind_claims_statement] distinguishes its
     raw-value conclusion from the reading condition.
   - [environments_give_subkind_claims_statement]: at such a reading,
     the group [environments] gives [subkind_claims]. A NEW STATEMENT:
     what is landed of the kind is over a machine and from the records
     of the form before (SimplifyEnvironmentsMachineSpec.v), not from
     [environments]. The displayed bridge statements do not conclude
     [meet_kept_claims]: the comment at the statement compares the fields.

   THE PREMISES OF [record_use_states_statement], EACH AS ITS DEFINITION
   SAYS IT; EACH IS ASSUMED WHERE THE STATEMENT TAKES IT, NONE IS PROVED
   HERE. The groups [texts], [cmaps] and [library] of the expression
   readings [X], of one reading (the claims that the declared calls run
   as their texts, and of the maps); [type_env_follow] of the readings;
   [fold_left_map2_text_claim] and [list_rev_claim]; [good_meet_valued]
   and [good_kept_by_meets] of [good]; [cue_update_keeps];
   [cue_parts_held]; and, at the call, [record_use_calls]. NO GROUP OF
   EVERY CALL OF [T.meet] OR OF [T.unknown_with_subkind]: the fold is
   taken in the form of [fold_meets_at_calls_statement]
   (SimplifyFoldMeetsAtCallsSpec.v), whose premises on the calls of the
   fold are in [record_use_calls].

   WHAT MAY NOT HOLD OF THE COMPILER, as far as it is known.
   - OF [cue_update_keeps] AND OF [cue_parts_held]: NOTHING IS KNOWN OF
     WHETHER THEY HOLD, and they are not of a kind that a run of the
     compiler shows. Each is a law of the states of record of the port
     ([held], [stays], the list of record), not a fact of what the
     compiler computes: [cue_update_keeps] that the call of
     [Continuation.Map.update] at the function that adds the use keeps
     the states (the list of record has no site of that call);
     [cue_parts_held] that the two maps of the record of the uses of a
     held accumulator are held (no getter of that record is a call of
     the list, so no proved law gives it). Neither is checked of the
     list of record either: both are ASSUMED where a statement takes
     them.
   - Of the width of 64 bits that [record_use_calls] asks where
     [T.Typing_env.machine_width] returns: it is false of a 32-bit
     build (the comment at [use_width_is_64], SimplifyApplyContSpec.v,
     says so of the landed premise).
   - Of the two nests of the fold of the meets that [record_use_calls]
     takes ([fold_meets_calls], [fold_meets_claims_calls]): the head of
     SimplifyFoldMeetsAtCallsSpec.v, at the words WHAT MAY NOT HOLD OF
     THE COMPILER.
   - Of [fold_left_map2_text_claim] and [list_rev_claim]: the heads of
     SimplifyFoldLeftMap2TextSpec.v and SimplifyFoldMeetsStatesSpec.v,
     at those words. Of the groups of [X], [type_env_follow],
     [good_meet_valued] and [good_kept_by_meets]: this file says
     nothing.
   No sentence of this file says what the model shows.

   TESTED: NOT TESTED, of any premise as it is stated here: no run
   checked [cue_update_keeps], [cue_parts_held] or [record_use_calls].
   Counts on runs at the calls of the fold of the meets are told, with
   what they do not show, in the head of SimplifyFoldMeetsStatesSpec.v
   (WHAT A COUNT ON RUNS FOUND AT THE MEET OF THE FOLD), and a test of
   the text claim of the fold in the head of
   SimplifyFoldLeftMap2TextSpec.v. A COUNT IS NOT THE PREMISE. This file
   adds no count.

   This file follows no file of the compiler. [cue_update_text] is the
   text of env/Continuation_uses_env.v, Simplify's Rocq text, at the
   lines named, with the names of that file. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Continuation_uses_env.
From SimplifyPort.decl Require Continuation Continuation_uses
  Continuation_use_kind Downwards_acc Downwards_env Flambda2_types
  Flambda_arity One_continuation_use Target_system.
From SimplifyPortAgainstModel Require SimplifyRecordUseStatesText.
From SimplifyPortAgainstModel Require Import SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyTypingEnvContractsSpec
  SimplifyApplyContSpec SimplifyApplyContProofs.
From SimplifyPortAgainstModel Require Export SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec
  SimplifyEnvironmentsPortSpec SimplifyJoinEquationsStatesSpec
  SimplifyTermsCallsPortSpec SimplifyFoldLeftMap2TextSpec
  SimplifyFoldMeetsStatesSpec SimplifyMeetClaimsCallsPortSpec
  SimplifyAliasSubkindCallsPortSpec SimplifyFoldMeetsAtCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The keeps of the update of the uses                                   *)
(* ======================================================================== *)

(* [Text] is in SimplifyRecordUseStatesText.v, under the same name. *)
Module Text := SimplifyRecordUseStatesText.Text.

(* ASSUMED where a statement takes it. Not tested. *)
Definition cue_update_keeps (St : states) : Prop :=
  forall (cont : SimplifyPort.decl.Continuation.t)
    (arity : SimplifyPort.decl.Flambda_arity.t_Unarized)
    (use : SimplifyPort.decl.One_continuation_use.t)
    (uses_map :
       SimplifyPort.decl.Continuation.Map.t
         SimplifyPort.decl.Continuation_uses.t),
    call_keeps St (cont, arity, use, uses_map)
      (Text.cue_update_text cont arity use uses_map).

(* THE TWO MAPS OF THE RECORD OF THE USES OF A HELD ACCUMULATOR ARE HELD:
   the arities recorded and the uses, as the reading [X] gives the text's
   record of the declared accumulator. A LAW OF [held], OWED: no call of
   the list of record answers either map from the accumulator (the
   declared [Continuation_uses_env] has no getter of them in the list),
   so no proved law of [held] gives it. *)
(* ASSUMED where a statement takes it. *)
Definition cue_parts_held (St : states) (X : expr_readings) : Prop :=
  forall (s : ocaml_state) (dacc : SimplifyPort.decl.Downwards_acc.t),
    ok St s -> held St s dacc ->
    held St s
      (SimplifyPort.env.Continuation_uses_env.continuation_arities
         (cue_of X dacc))
    /\ held St s
         (SimplifyPort.env.Continuation_uses_env.continuation_uses
            (cue_of X dacc)).

(* ======================================================================== *)
(* 2. The premises at the calls                                             *)
(* ======================================================================== *)

(* THE CALLS OF THE RECORD OF ONE USE, from the state [s0], in the order
   of the text: [DE.typing_env] of the environment at the use; on the
   environment answered, [T.Typing_env.machine_width], which answers the
   width of 64 bits; for the arity recorded for the continuation, read
   by [cmap_find] of [X], [Flambda_arity.unarized_components]; and the
   calls of the fold on the components answered, as [fold_meets_calls]
   and [fold_meets_claims_calls] ask. *)
Definition record_use_calls (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (dacc : SimplifyPort.decl.Downwards_acc.t)
    (cont : SimplifyPort.decl.Continuation.t)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (tys : list SimplifyPort.decl.Flambda2_types.t) (s0 : ocaml_state)
    : Prop :=
  later_ok St s0 denv (SimplifyPort.decl.Downwards_env.typing_env denv)
    (fun _ te s1 =>
       later_ok St s1 te (T.Typing_env.machine_width te)
         (fun _ width s2 =>
            width
            = SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four
            /\ forall arity : SimplifyPort.decl.Flambda_arity.t_Unarized,
                 cmap_find X _
                   (SimplifyPort.env.Continuation_uses_env
                    .continuation_arities (cue_of X dacc)) cont
                 = Some arity ->
                 later_ok St s2 arity
                   (SimplifyPort.decl.Flambda_arity.unarized_components arity)
                   (fun _ kss s3 =>
                      fold_meets_calls St Rs te tys kss s3
                      /\ fold_meets_claims_calls St Rs (subkind_of X) te tys
                           kss s3))).

(* ======================================================================== *)
(* 3. The record in the form of the states                                  *)
(* ======================================================================== *)

(* THE RECORD OF ONE USE, IN THE FORM OF THE STATES. At each state with
   [ok] of the record that holds the inputs and from which the calls are
   as [record_use_calls] asks, where the call returns: if, AT THE STATE
   OF THE CALL, the environment at the use reads as [tenv], which fits,
   the types of the arguments read as aliases of [args_m], each with a
   type that fits and has the kind of its parameter, each argument may
   occur in terms of [tenv], and the arity recorded reads as [kinds],
   then, AT THE STATE AFTER, the uses of the other continuations are
   those before, and the continuation has one use more, in front, which
   reads (at the state after) as an environment that [meets_chain]
   relates to [tenv] and the arguments [args_m]. *)
Definition record_use_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (good : Typing_env.t -> static_env -> env -> Prop),
    texts X -> cmaps X -> library ->
    type_env_follow (record_states starts) Rs ->
    fold_left_map2_text_claim -> list_rev_claim ->
    good_meet_valued good -> good_kept_by_meets good ->
    cue_update_keeps (record_states starts) ->
    cue_parts_held (record_states starts) X ->
    forall (dacc : SimplifyPort.decl.Downwards_acc.t)
      (cont : SimplifyPort.decl.Continuation.t)
      (use_kind : SimplifyPort.decl.Continuation_use_kind.t)
      (denv : SimplifyPort.decl.Downwards_env.t)
      (tys : list SimplifyPort.decl.Flambda2_types.t)
      (tenv : Typing_env.t) (args_m : list simple)
      (kinds : list (flambda_kind * param_subkind)),
      if_returns_okp (record_states starts)
        (record_use_calls (record_states starts) Rs X dacc cont denv tys)
        (dacc, cont, use_kind, denv, tys)
        (SimplifyPort.decl.Downwards_acc.record_continuation_use dacc cont
           use_kind denv tys)
        (fun s p s' =>
           env_reads (Rs s) (denv_typing_env X denv) tenv ->
           typing_env_fits tenv ->
           Forall2 (alias_read (Rs s)) tys args_m ->
           Forall2
             (fun ty k =>
                exists t : flambda_type,
                  type_reads (Rs s) ty t /\ type_fits tenv t /\ kind t = k)
             tys (map fst kinds) ->
           Forall
             (fun c =>
                Typing_env.mem_simple
                  (Some FlambdaBindingTime.Name_mode.normal) tenv c
                = true)
             args_m ->
           arity_recorded X dacc cont kinds ->
           (forall k, k <> cont ->
              cmap_find X _ (cuses X (fst p)) k
              = cmap_find X _ (cuses X dacc) k)
           /\ exists cu' u tenv_u,
                cmap_find X _ (cuses X (fst p)) cont = Some cu'
                /\ SimplifyPort.env.Continuation_uses.uses (cu_text X cu')
                   = u :: old_uses X (cuses X dacc) cont
                /\ use_reads (Rs s') X u (tenv_u, args_m)
                /\ meets_chain good tenv tenv_u args_m kinds).

(* ======================================================================== *)
(* 4. From the group [environments], at a reading that is the same at each  *)
(*    state                                                                 *)
(* ======================================================================== *)

(* FROM THE LANDED PREMISES WITH ONE ADDITIONAL PREMISE: at the reading
   [R] of the group, the same at each state, where the width is 64 bits
   and [subkind_meets_keep] holds as the landed lemma takes it, AND
   [meet_alias_left_calls] holds for every meet input tuple and every
   anchor, the calls are as [record_use_calls] asks at every anchor. *)
Definition environments_give_record_use_calls_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name),
    texts X -> environments R name_of (subkind_of X) ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (dacc : SimplifyPort.decl.Downwards_acc.t)
        (cont : SimplifyPort.decl.Continuation.t)
        (denv : SimplifyPort.decl.Downwards_env.t)
        (tys : list SimplifyPort.decl.Flambda2_types.t) (s0 : ocaml_state),
        if_returns (T.Typing_env.machine_width (denv_typing_env X denv))
          (fun w =>
             w = SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four)
        ->
        (forall arity : SimplifyPort.decl.Flambda_arity.t_Unarized,
           cmap_find X _
             (SimplifyPort.env.Continuation_uses_env.continuation_arities
                (cue_of X dacc)) cont
           = Some arity ->
           if_returns (SimplifyPort.decl.Flambda_arity.unarized_components
                         arity)
             (fun kss =>
                subkind_meets_keep R (denv_typing_env X denv) tys kss)) ->
        (forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (s : ocaml_state),
           meet_alias_left_calls St Rs te ty1 ty2 s) ->
        record_use_calls St Rs X dacc cont denv tys s0.

(* THE GROUP [environments] GIVES [subkind_claims], at a reading that is
   the same at each state (as [environments_give_meet_claims_statement]
   of SimplifyArmMeetCallsPortSpec.v does for [meet_claims]): its field
   [subkind_type_witness_ok] from [subkind_type_reads] and
   [subkind_type_ok]. A NEW STATEMENT. NOTHING OF THE KIND IS STATED OF
   [meet_kept_claims], FIELD BY FIELD: [meet_kept_witness_ok] follows
   from the fields [meet_answer_reads] and [meet_kept] of
   [environments]; [meet_alias_left_ok] asks for raw equality of
   machine values (the type answered IS the first type given), whereas
   the cited field [meet_alias_left] of [environments] supplies a
   reading (it READS AS the alias type); the first bridge retains the
   explicit [meet_alias_left_calls] premise. *)
Definition environments_give_subkind_claims_statement : Prop :=
  forall (R : readings) (name_of : SimplifyPort.decl.Name.t -> option name)
    (subkind_of :
       SimplifyPort.decl.Flambda_kind.With_subkind.t ->
       option (flambda_kind * param_subkind)),
    environments R name_of subkind_of ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) -> subkind_claims St Rs subkind_of.
