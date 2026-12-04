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

(* CR mshinwell: the field [all_bools_ok] of [phys_equal_state_claims]
   asks the two calls of the branch Unknown of [simplify_phys_equal] in
   the order of the compiler's text. It is a predicate of these proofs,
   and not a transcription of that text as a function (PROVENANCE.md has
   the row). This file has the MIT header of an original file: are more
   credits owed? *)

(* PHYSICAL EQUALITY AT THE STATES OF RECORD, ON THE CODES OF THE
   DECLARED TYPES ([phys_equal_correct_states]): the landed
   [simplify_phys_equal_correct] (SimplifyPhysEqualSpec.v) stated again
   under a new name; the landed theorem stays as it is.

   THE STATEMENT. From every state of record ([record_states starts]:
   reached from the starts of Simplify by the list of record) with
   [ok], that holds the accumulator, the term, the two types and the
   bound variable and where the start condition holds
   ([phys_equal_start]: the inputs read as the model's there, the
   variable has no type there), if [simplify_phys_equal] returns, its
   result reads, at the state after, as a decision right of the
   model's term. PREMISES: the laws of the states ([state_laws]), and
   the group [phys_equal_state_claims] of SEVEN CLAIMS of the declared
   calls of the walk, each asked from the states with [ok] that hold
   the arguments of its call, the inputs read at the state of the call
   and the answer at the state after. The second call of
   [all_bools_ok] ([T.these_naked_immediates] on the set of booleans
   answered) is asked only from the states after the end of the first
   ([later_ok]). No field says that a call keeps the states: each of
   the twelve calls is in the list of record, which keeps them
   (SimplifyPhysEqualStatesProofs.v). The group over a machine, its
   instance at the text and that the two are one:
   SimplifyPhysEqualMachineSpec.v; its Example, one toy with a maker,
   where the whole premise holds: SimplifyPhysEqualJointExample.v.

   REACH IS NOT SHOWN. That Simplify calls the function from such a
   state is not proved: the theorems of its callers, up to
   Simplify.run, have to give it. The starts are named and not
   defined; a statement from starts that are empty says nothing.
   ASSUMED, NOT PROVED: the laws of the states ([state_laws]); the
   seven claims (the calls have no text in this tree). No claim of
   text is taken. WHAT IS ASKED AT EVERY STATE: the start condition and
   two claims ([typing_env_ok], [make_variable_ok]) use the landed
   [accumulator_reads], and the laws include [accumulator_follows]:
   that reading is of runs of two declared calls from every state and
   at every fuel.
   NOT DECIDED, for the intended instance: the claims [prover_ok],
   [make_bool_constant_ok], [all_bools_ok] and [make_variable_ok]; and
   each clause of [state_laws] that the proof uses ([follows],
   [accumulator_follows]).

   This file follows no file of the compiler. *)

From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec FlambdaSimplifyPassSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_primitive Int_ids Simple
  Simplify_primitive_result Target_ocaml_int Target_system.
From SimplifyPortAgainstModel Require Export
  SimplifyAccumulatorContractsSpec SimplifyPhysEqualContractsSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec
  SimplifyDeclCallsSpec SimplifyTextValuesSpec SimplifyTextCallsSpec
  SimplifyStateLawsSpec.

(* THE GROUP: the seven claims, of the calls given. *)
Record phys_equal_state_claims (St : states) (Rs : ocaml_state -> readings)
    (typing_env : DA.t -> M T.Typing_env.t)
    (prove : T.Typing_env.t -> T.t -> T.t -> M (T.proof_of_property bool))
    (untagged_const_bool :
       SimplifyPort.decl.Target_system.Machine_width.t -> bool -> M Simple.t)
    (all_bools :
       SimplifyPort.decl.Target_system.Machine_width.t ->
       M SimplifyPort.decl.Target_ocaml_int.Set_.t)
    (these_naked_immediates :
       SimplifyPort.decl.Target_ocaml_int.Set_.t -> M T.t)
    (create_simple : Simple.t -> M Named.t)
    (spr_create : Named.t -> bool -> DA.t -> M SPR.t)
    (add_variable : DA.t -> Bound_var.t -> T.t -> M DA.t) : Prop := {
  typing_env_ok :
    forall (dacc : DA.t) (tenv : FlambdaTypingEnv.Typing_env.t),
      if_returns_ok St dacc (typing_env dacc)
        (fun s te s' =>
           accumulator_reads (Rs s) dacc tenv -> env_reads (Rs s') te tenv);
  prover_ok :
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
      if_returns_ok St (te, ty1, ty2) (prove te ty1 ty2)
        (fun s answer _ =>
           env_reads (Rs s) te tenv ->
           type_reads (Rs s) ty1 ty1_m ->
           type_reads (Rs s) ty2 ty2_m ->
           FlambdaProversSpec.well_formed_input tenv ty1_m ->
           FlambdaProversSpec.well_formed_input tenv ty2_m ->
           ~ two_poisons_of_one_kind ty1_m ty2_m ->
           forall b : bool,
             answer = T.Proved b ->
             FlambdaProvers.Provers.prove_physical_equality tenv ty1_m ty2_m
             = Some (FlambdaProvers.Proof_of_property.Proved b));
  make_bool_constant_ok :
    forall (mw : SimplifyPort.decl.Target_system.Machine_width.t) (b : bool),
      if_returns_ok St (mw, b) (untagged_const_bool mw b)
        (fun _ s s' =>
           simple_reads (Rs s') s (FlambdaSimplifyPassSpec.naked_bool_const b));
  all_bools_ok :
    forall mw : SimplifyPort.decl.Target_system.Machine_width.t,
      if_returns_ok St mw (all_bools mw)
        (fun _ bools s' =>
           later_ok St s' bools (these_naked_immediates bools)
             (fun _ ty s'' =>
                type_reads (Rs s'') ty FlambdaTypeGrammar.any_naked_bool));
  make_simple_ok :
    forall s : Simple.t,
      if_returns_ok St s (create_simple s)
        (fun _ named _ => named = SimplifyPort.decl.Flambda.Simple s);
  make_result_ok :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc) (spr_create term try_reify dacc)
        (fun _ r _ =>
           match r with
           | SimplifyPort.decl.Simplified_named.Simplified simplified =>
             SPR.dacc simplified = dacc
             /\ match SPR.simplified_named simplified with
                | SimplifyPort.decl.Or_invalid.Ok sn =>
                  is_the_term term
                    (SimplifyPort.decl.Simplified_named.named sn)
                | SimplifyPort.decl.Or_invalid.Invalid => False
                end
           | SimplifyPort.decl.Simplified_named.Rewritten _ => False
           end);
  make_variable_ok :
    forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      if_returns_ok St (dacc, x, ty) (add_variable dacc x ty)
        (fun s dacc' s' =>
           accumulator_reads (Rs s) dacc tenv ->
           FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
           type_of_variable (Rs s) dacc x = None ->
           type_reads (Rs s) ty ty_m ->
           FlambdaTypeGrammar.get_alias_opt ty_m = None ->
           FlambdaTypeGrammar.must_be_singleton ty_m = Some None ->
           exists ty' : T.t,
             type_of_variable (Rs s') dacc' x = Some ty'
             /\ type_reads (Rs s') ty' ty_m)
}.

(* THE START CONDITION: the inputs read as the model's at the state of
   the call, and the variable of the result has no type there. *)
Definition phys_equal_start (Rs : ocaml_state -> readings) (dacc : DA.t)
    (term : Named.t) (op : P.equality_comparison) (arg1 : Simple.t)
    (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (arg1_m : FlambdaModel.simple)
    (ty1_m : FlambdaTypeGrammar.flambda_type) (arg2_m : FlambdaModel.simple)
    (ty2_m : FlambdaTypeGrammar.flambda_type) (s : ocaml_state) : Prop :=
  phys_equal_inputs_read (Rs s) dacc term op arg1 arg1_ty arg2 arg2_ty tenv
    arg1_m ty1_m arg2_m ty2_m
  /\ type_of_variable (Rs s) dacc x = None.

(* [simplify_phys_equal_correct] OVER THE STATES REACHED FROM THE STARTS
   OF SIMPLIFY: from every reached state at which the inputs read as
   the model's (the readings of that state) and that holds them, if
   [simplify_phys_equal] returns, its result reads, at the state after,
   as a decision that is right of the model's term. *)
Definition phys_equal_correct_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (tc : table_view Simple.t SimplifyPort.decl.Int_ids.Const.Descr.t)
    (cr : SimplifyPort.decl.Int_ids.Const.Descr.t -> FlambdaModel.const ->
          Prop)
    (N : Type) (tn : table_view Simple.t N)
    (nr : N -> FlambdaModel.variable -> Prop),
    state_laws (record_states starts) Rs tc cr
      tn nr T.alias_type_of ->
    phys_equal_state_claims (record_states starts)
      Rs DA.typing_env T.prove_physical_equality Simple.untagged_const_bool
      SimplifyPort.decl.Target_ocaml_int.all_bools T.these_naked_immediates
      Named.create_simple SPR.create DA.add_variable ->
    forall (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg1_m : FlambdaModel.simple)
      (ty1_m : FlambdaTypeGrammar.flambda_type)
      (arg2_m : FlambdaModel.simple)
      (ty2_m : FlambdaTypeGrammar.flambda_type),
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      if_returns_okp (record_states starts)
        (phys_equal_start Rs dacc term op arg1 arg1_ty arg2 arg2_ty x tenv
           arg1_m ty1_m arg2_m ty2_m)
        (dacc, term, arg1_ty, arg2_ty, x)
        (SimplifyPort.Simplify_binary_primitive.simplify_phys_equal op dacc
           term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun _ r s' =>
           exists a : decision,
             result_reads (Rs s') term x r a
             /\ decision_correct tenv (phys_equal op arg1_m arg2_m) a).
