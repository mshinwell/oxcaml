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

(* This file states [phys_equal_correct_states], the counterpart of
   [simplify_phys_equal_correct] (SimplifyPhysEqualSpec.v) in the form of
   the states, at the states of record. README.md explains the terms
   reading, contract, model, Rocq text of Simplify, the form of the states
   and the states of record.

   From every state of record with [ok] that holds the accumulator, the
   term, the two argument types and the result variable, and at which
   [phys_equal_start] holds, if [simplify_phys_equal] returns a result,
   then at the state after the result has a reading as a decision that is
   right for the model's term ([decision_correct]).

   The theorem assumes [state_laws] and the contracts
   [phys_equal_state_claims] on the declared calls of the function. It
   assumes [argument_type] and [well_formed_input] of each argument, that
   the argument types are not both the alias type of the poison constant of
   one kind, and that the reading [tenv] of the accumulator is not bottom. *)

From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec FlambdaSimplifyPassSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_primitive Int_ids Simple
  Simplify_primitive_result Target_ocaml_int Target_system.
From SimplifyAgainstModel Require Export
  SimplifyAccumulatorContractsSpec SimplifyPhysEqualContractsSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec
  SimplifyDeclCallsSpec SimplifyTextValuesSpec SimplifyTextCallsSpec
  SimplifyStateLawsSpec.

(* The contracts on the declared calls of [simplify_phys_equal], each
   asked from the states with [ok] that hold the arguments of its call. *)
Record phys_equal_state_claims (St : states) (Rs : ocaml_state -> readings)
    (typing_env : DA.t -> M T.Typing_env.t)
    (prove : T.Typing_env.t -> T.t -> T.t -> M (T.proof_of_property bool))
    (untagged_const_bool :
       Simplify.decl.Target_system.Machine_width.t -> bool -> M Simple.t)
    (all_bools :
       Simplify.decl.Target_system.Machine_width.t ->
       M Simplify.decl.Target_ocaml_int.Set_.t)
    (these_naked_immediates :
       Simplify.decl.Target_ocaml_int.Set_.t -> M T.t)
    (create_simple : Simple.t -> M Named.t)
    (spr_create : Named.t -> bool -> DA.t -> M SPR.t)
    (add_variable : DA.t -> Bound_var.t -> T.t -> M DA.t) : Prop := {
  (* If [tenv] is a reading of [dacc] at the state of the call, it is a
     reading of the typing environment that the call returns, at the state
     after. *)
  typing_env_ok :
    forall (dacc : DA.t) (tenv : FlambdaTypingEnv.Typing_env.t),
      if_returns_ok St dacc (typing_env dacc)
        (fun s te s' =>
           accumulator_reads (Rs s) dacc tenv -> env_reads (Rs s') te tenv);
  (* Where the call answers [Proved b] on inputs whose readings at the state
     of the call are well formed and not [two_poisons_of_one_kind], the
     model's prover of physical equality answers [Proved b] on the readings. *)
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
  (* The simple that the call returns has the reading [naked_bool_const b]
     at the state after. *)
  make_bool_constant_ok :
    forall (mw : Simplify.decl.Target_system.Machine_width.t) (b : bool),
      if_returns_ok St (mw, b) (untagged_const_bool mw b)
        (fun _ s s' =>
           simple_reads (Rs s') s (FlambdaSimplifyPassSpec.naked_bool_const b));
  (* If [all_bools] returns a set, then from every later state with [ok]
     that holds the set, the type that [these_naked_immediates] returns for it
     has the reading [any_naked_bool] at the state after. *)
  all_bools_ok :
    forall mw : Simplify.decl.Target_system.Machine_width.t,
      if_returns_ok St mw (all_bools mw)
        (fun _ bools s' =>
           later_ok St s' bools (these_naked_immediates bools)
             (fun _ ty s'' =>
                type_reads (Rs s'') ty FlambdaTypeGrammar.any_naked_bool));
  (* If [create_simple s] returns, its answer is [Simple s]. *)
  make_simple_ok :
    forall s : Simple.t,
      if_returns_ok St s (create_simple s)
        (fun _ named _ => named = Simplify.decl.Flambda.Simple s);
  (* If the call returns, its result is neither rewritten nor Invalid. It
     has accumulator [dacc] and a term that [is_the_term] relates to [term]. *)
  make_result_ok :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc) (spr_create term try_reify dacc)
        (fun _ r _ =>
           match r with
           | Simplify.decl.Simplified_named.Simplified simplified =>
             SPR.dacc simplified = dacc
             /\ match SPR.simplified_named simplified with
                | Simplify.decl.Or_invalid.Ok sn =>
                  is_the_term term
                    (Simplify.decl.Simplified_named.named sn)
                | Simplify.decl.Or_invalid.Invalid => False
                end
           | Simplify.decl.Simplified_named.Rewritten _ => False
           end);
  (* If, at the state of the call, [tenv] is a reading of [dacc] and is not
     bottom, [dacc] gives [x] no type, and [ty] has a reading [ty_m] with no
     alias and with [must_be_singleton ty_m = Some None], then the result
     gives [x] a type with the reading [ty_m] at the state after. *)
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

(* At the state [s], [phys_equal_inputs_read] holds with the reading
   [Rs s], which gives the result variable [x] no type in [dacc]. *)
Definition phys_equal_start (Rs : ocaml_state -> readings) (dacc : DA.t)
    (term : Named.t) (op : P.equality_comparison) (arg1 : Simple.t)
    (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (arg1_m : FlambdaIdentifiers.simple)
    (ty1_m : FlambdaTypeGrammar.flambda_type) (arg2_m : FlambdaIdentifiers.simple)
    (ty2_m : FlambdaTypeGrammar.flambda_type) (s : ocaml_state) : Prop :=
  phys_equal_inputs_read (Rs s) dacc term op arg1 arg1_ty arg2 arg2_ty tenv
    arg1_m ty1_m arg2_m ty2_m
  /\ type_of_variable (Rs s) dacc x = None.

Definition phys_equal_correct_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (tc : table_view Simple.t Simplify.decl.Int_ids.Const.Descr.t)
    (cr : Simplify.decl.Int_ids.Const.Descr.t -> FlambdaIdentifiers.const ->
          Prop)
    (N : Type) (tn : table_view Simple.t N)
    (nr : N -> FlambdaIdentifiers.variable -> Prop),
    state_laws (record_states starts) Rs tc cr
      tn nr T.alias_type_of ->
    phys_equal_state_claims (record_states starts)
      Rs DA.typing_env T.prove_physical_equality Simple.untagged_const_bool
      Simplify.decl.Target_ocaml_int.all_bools T.these_naked_immediates
      Named.create_simple SPR.create DA.add_variable ->
    forall (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg1_m : FlambdaIdentifiers.simple)
      (ty1_m : FlambdaTypeGrammar.flambda_type)
      (arg2_m : FlambdaIdentifiers.simple)
      (ty2_m : FlambdaTypeGrammar.flambda_type),
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      (* CR-someday mshinwell: The next two premises leave out two arguments
         whose types are both the alias type of the poison constant of one
         kind, and cases where the model environment [tenv] is bottom. The
         comment on [two_poisons_of_one_kind]
         (SimplifyPhysEqualContractsSpec.v) says how the compiler and the
         model differ in the first case. *)
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      if_returns_okp (record_states starts)
        (phys_equal_start Rs dacc term op arg1 arg1_ty arg2 arg2_ty x tenv
           arg1_m ty1_m arg2_m ty2_m)
        (dacc, term, arg1_ty, arg2_ty, x)
        (Simplify.Simplify_binary_primitive.simplify_phys_equal op dacc
           term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun _ r s' =>
           exists a : decision,
             result_reads (Rs s') term x r a
             /\ decision_correct tenv (phys_equal op arg1_m arg2_m) a).
