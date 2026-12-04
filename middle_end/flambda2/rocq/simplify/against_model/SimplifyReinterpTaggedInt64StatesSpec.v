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

(* CR mshinwell: [reinterp_need_meet_calls] asks the first calls of the
   function, up to the prover, in the order of the compiler's text. It
   is a predicate of these proofs, and not a transcription of that text
   as a function (PROVENANCE.md has the row). This file has the MIT
   header of an original file: are more credits owed? *)

(* The four theorems here are about
   [Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify]
   (Simplify_unary_primitive.v lines 1038 to 1049, an instance of the
   functor's function at line 964), which reinterprets a tagged integer as a
   naked [int64]. They are the forms of the states of
   [reinterp_tagged_int64_binds], [reinterp_tagged_int64_cases]
   (SimplifyUnaryBindsProofs.v), [reinterp_tagged_int64_correct] and
   [reinterp_tagged_int64_unknown] (SimplifyUnaryKindsProofs.v). They and the
   bridges of section 4 are proved in SimplifyReinterpTaggedInt64StatesProofs.v.
   README.md explains the terms reading, contract, held, nest of premises on
   calls, the form of the states and the states of record.

   The function calls [DA.denv], [DE.typing_env], [DE.machine_width] and the
   prover [T.meet_equals_tagged_immediates] on the typing environment and the
   type of the argument. On [Known_result] of a set, it folds the set into a
   new set, calls [T.these_naked_int64s] on it, [DA.add_variable] of the
   variable with that type and [SPR.create] of the term with the flag true. On
   [Need_meet], it calls [DA.add_variable] with [T.any_naked_int64] and
   [SPR.create] with the flag false. On [Invalid], it calls
   [SPR.create_invalid].

   Each theorem is about a return of the function from a state of record with
   [ok] that holds the accumulator, the term, the type of the argument and the
   variable; [d] is the model's term of the primitive on [arg_m]. The records
   of section 1 are unproved claims. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Debuginfo.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Export
  SimplifyUnaryArithSplitStatesSpec.
From SimplifyAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryPrimitivesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The primitive, the nest, the claims, the laws                         *)
(* ======================================================================== *)

(* The model's primitive, and the function of the Rocq text of Simplify. *)
Definition reinterp_u : FlambdaPrimitiveModel.unary_primitive :=
  FlambdaPrimitiveModel.Reinterpret_64_bit_word
    FlambdaPrimitiveModel.Tagged_int63_as_unboxed_int64.

Definition reinterp_simplify (dacc : DA.t) (term : Named.t) (arg : Simple.t)
    (arg_ty : T.t) (x : Bound_var.t) : M SPR.t :=
  Simplify.Simplify_unary_primitive
    .Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify dacc term
    arg arg_ty x.

(* The model's unknown type of the naked [int64]s. *)
Definition naked_int64_unknown : flambda_type :=
  FlambdaTypeGrammar.unknown
    (FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_int64).

(* A nest of premises on the calls [DA.denv], [DE.typing_env] and
   [T.meet_equals_tagged_immediates], anchored at [s0]: if the prover returns,
   it answers [Need_meet]. The nest has no level for [DE.machine_width]. *)
Definition reinterp_need_meet_calls (St : states) (dacc : DA.t)
    (arg_ty : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 dacc (DA.denv dacc)
    (fun _ denv s1 =>
       later_ok St s1 denv (DE.typing_env denv)
         (fun _ te s2 =>
            later_ok St s2 (te, arg_ty)
              (T.meet_equals_tagged_immediates te arg_ty)
              (fun _ answer _ => answer = T.Need_meet))).

(* The claims of the first two theorems of section 3: a law of the reading
   of a constant and two claims on the call [SPR.create]. Here and below, a
   claim on a call speaks only of the calls from a state with [ok] that holds
   their inputs. *)
Record reinterp_binds_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* At every state with [ok], [T.any_naked_int64] has the reading
     [naked_int64_unknown]. This is the field [type_any_naked_int64_ok] of
     [kind_contracts_ok] (SimplifyUnaryGroupsStatesSpec.v). *)
  rb_any_naked_int64 :
    forall s : ocaml_state,
      ok St s -> type_reads (Rs s) T.any_naked_int64 naked_int64_unknown;
  (* If [SPR.create] returns, its result is made of the term and the
     accumulator given ([result_made_of]), as in [make_result_ok]. *)
  rb_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc);
  (* If [SPR.create] returns a Simplified result, its flag is the flag
     given, as in [flag_of_create_ok]. *)
  rb_flag :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_flag_is r try_reify)
}.

(* Three laws of the readings, each a field of [readings_follow]. Where a
   state holds [dacc] and [x], the type that [dacc] gives [x] is the same at
   a later state, and is held if the state has [ok]. A held type has the same
   reading at a later state. *)
Record reinterp_correct_laws (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  rl_variable_follows :
    forall (s s' : ocaml_state) (dacc : DA.t) (x : Bound_var.t),
      stays St s s' -> held St s (dacc, x) ->
      type_of_variable (Rs s') dacc x = type_of_variable (Rs s) dacc x;
  rl_variable_type_held :
    forall (s : ocaml_state) (dacc : DA.t) (x : Bound_var.t) (ty : T.t),
      ok St s -> held St s (dacc, x) ->
      type_of_variable (Rs s) dacc x = Some ty -> held St s ty;
  rl_type_follows :
    forall (s s' : ocaml_state) (t : T.t),
      stays St s s' -> held St s t -> type_of (Rs s') t = type_of (Rs s) t
}.

(* If the typing environment of [dacc] has a reading [tenv] that is not
   bottom and [dacc] gives [x] no type, then if [DA.add_variable] of [x] with
   [T.any_naked_int64] returns, the accumulator returned gives [x] a type with
   the reading [naked_int64_unknown]. Section 4 derives it from
   [make_variable_ok] (SimplifyMakersStatesSpec.v) and the reading of
   [T.any_naked_int64]. *)
Definition add_any_naked_int64_reads (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    : Prop :=
  forall (dacc : DA.t) (x : Bound_var.t)
    (tenv : FlambdaTypingEnv.Typing_env.t),
    if_returns_ok St (dacc, x, T.any_naked_int64)
      (DA.add_variable dacc x T.any_naked_int64)
      (fun s dacc' s' =>
         env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
         FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
         type_of_variable (Rs s) dacc x = None ->
         exists ty' : T.t,
           type_of_variable (Rs s') dacc' x = Some ty'
           /\ type_reads (Rs s') ty' naked_int64_unknown).

(* The two claims on calls of the last two theorems of section 3. *)
Record reinterp_correct_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  (* The claim [add_any_naked_int64_reads] on [DA.add_variable]. *)
  rr_add_any_naked_int64 : add_any_naked_int64_reads St Rs Xs;
  (* As [rb_make_result]. *)
  rr_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* ======================================================================== *)
(* 2. The starts                                                            *)
(* ======================================================================== *)

(* The start of the second theorem of section 3, at the state [s] of the
   call: at [s], the typing environment of [dacc] has [tenv] as a reading; at
   every later state with [ok] that holds [term], [term] has the reading [d];
   and from the later states with [ok] that hold [x], the calls
   [Bound_var.var] and [Bound_var.name_mode] of [x], if they return, give a
   variable with the reading [x_m] and the normal name mode
   ([bound_variable_reads_after]). *)
Definition reinterp_cases_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (dacc : DA.t) (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (x_m : variable) (d : named) (s : ocaml_state) : Prop :=
  env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv
  /\ (forall s' : ocaml_state,
        ok St s' -> stays St s s' -> held St s' term ->
        term_reads_as (Rs s') term d)
  /\ bound_variable_reads_after St Vs s x x_m.

(* The start of the first theorem: [reinterp_cases_start] and the nest. *)
Definition reinterp_binds_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (dacc : DA.t) (term : Named.t) (arg_ty : T.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (x_m : variable) (d : named) (s : ocaml_state)
    : Prop :=
  reinterp_cases_start St Rs Xs Vs dacc term x tenv x_m d s
  (* CR-someday mshinwell: This premise, which [reinterp_unknown_start] also
     takes, leaves out the runs in which the prover answers [Known_result] or
     [Invalid]: the first and the fourth theorems cover only [Need_meet]. *)
  /\ reinterp_need_meet_calls St dacc arg_ty s.

(* The start of the fourth theorem: [split_start] and the nest. *)
Definition reinterp_unknown_start (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (dacc : DA.t) (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (s : ocaml_state) : Prop :=
  split_start St Rs Xs dacc x tenv s
  /\ reinterp_need_meet_calls St dacc arg_ty s.

(* ======================================================================== *)
(* 3. The four statements                                                   *)
(* ======================================================================== *)

(* The form of the states of [reinterp_tagged_int64_binds]. Its first eight
   premises are those of the theorem of the binding
   (SimplifyBindingStatesSpec.v). *)
Definition reinterp_tagged_int64_binds_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    type_env_follow (record_states starts) Rs ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, binding_text_claims (Xs s)) ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    definition_joined (record_states starts) Rs Vs kind_of definition_holds ->
    equation_claims (record_states starts) Rs tnm nmr ->
    reinterp_binds_claims (record_states starts) Rs ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (arg_m : simple),
      let d := SimplifyUnaryKindsSpec.unary_term reinterp_u arg_m in
      binds_premises_states good good' tenv x_m d
        (SimplifyUnaryBindsSpec.unary_kind reinterp_u) ->
      if_returns_okp (record_states starts)
        (reinterp_binds_start (record_states starts) Rs Xs Vs dacc term
           arg_ty x tenv x_m d)
        (dacc, term, arg_ty, x)
        (reinterp_simplify dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           result_binds_states good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind reinterp_u) tenv d r
           /\ SimplifyResultBindsSpec.does_not_reify r).

(* The form of the states of [reinterp_tagged_int64_cases]. Of the three arms
   of [cases_answer] (SimplifyUnaryArithSplitStatesSpec.v), the first is the
   conclusion of the theorem above. *)
Definition reinterp_tagged_int64_cases_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    type_env_follow (record_states starts) Rs ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, binding_text_claims (Xs s)) ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    definition_joined (record_states starts) Rs Vs kind_of definition_holds ->
    equation_claims (record_states starts) Rs tnm nmr ->
    reinterp_binds_claims (record_states starts) Rs ->
    invalid_maker (record_states starts) ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (arg_m : simple),
      let d := SimplifyUnaryKindsSpec.unary_term reinterp_u arg_m in
      (* CR-someday mshinwell: This premise, which the last two theorems also
         take, leaves out the calls whose term is not a primitive. *)
      term_is_prim term ->
      binds_premises_states good good' tenv x_m d
        (SimplifyUnaryBindsSpec.unary_kind reinterp_u) ->
      if_returns_okp (record_states starts)
        (reinterp_cases_start (record_states starts) Rs Xs Vs dacc term x
           tenv x_m d)
        (dacc, term, arg_ty, x)
        (reinterp_simplify dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           cases_answer good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind reinterp_u) tenv term d r).

(* The form of the states of [reinterp_tagged_int64_correct]. [split_start]
   and [correct_answer] are in SimplifyUnaryArithSplitStatesSpec.v. *)
Definition reinterp_tagged_int64_correct_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    reinterp_correct_laws (record_states starts) Rs ->
    reinterp_correct_claims (record_states starts) Rs Xs ->
    invalid_maker (record_states starts) ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (arg_m : simple),
      let d := SimplifyUnaryKindsSpec.unary_term reinterp_u arg_m in
      term_is_prim term ->
      if_returns_okp (record_states starts)
        (split_start (record_states starts) Rs Xs dacc x tenv)
        (dacc, term, arg_ty, x)
        (reinterp_simplify dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' => correct_answer (Rs s') term x tenv d r).

(* The form of the states of [reinterp_tagged_int64_unknown]: as the theorem
   above, without [invalid_maker], from a start with the nest, and with the
   conclusion [result_correct] (SimplifyUnaryPrimitivesSpec.v). *)
Definition reinterp_tagged_int64_unknown_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    reinterp_correct_laws (record_states starts) Rs ->
    reinterp_correct_claims (record_states starts) Rs Xs ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (arg_m : simple),
      let d := SimplifyUnaryKindsSpec.unary_term reinterp_u arg_m in
      term_is_prim term ->
      if_returns_okp (record_states starts)
        (reinterp_unknown_start (record_states starts) Rs Xs dacc arg_ty x
           tenv)
        (dacc, term, arg_ty, x)
        (reinterp_simplify dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r).

(* ======================================================================== *)
(* 4. Bridges (statements)                                                  *)
(* ======================================================================== *)

(* The kind of the model's primitive is the kind of the naked [int64]s. *)
Definition reinterp_kind_statement : Prop :=
  SimplifyUnaryBindsSpec.unary_kind reinterp_u
  = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_int64.

(* [kind_contracts_ok] (SimplifyUnaryGroupsStatesSpec.v), [makers_claims]
   (SimplifyMakersStatesSpec.v) and [result_flags_claims]
   (SimplifyDefinitionsStatesSpec.v) give [reinterp_binds_claims]. *)
Definition groups_give_reinterp_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    kind_contracts_ok St Rs -> makers_claims St Rs Xs ->
    result_flags_claims St -> reinterp_binds_claims St Rs.

(* [make_variable_ok] (SimplifyMakersStatesSpec.v), whose text is the second
   premise, and the reading of [T.any_naked_int64] together give
   [add_any_naked_int64_reads]. *)
Definition make_variable_gives_add_any_naked_int64_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    (forall s : ocaml_state,
       ok St s -> type_reads (Rs s) T.any_naked_int64 naked_int64_unknown) ->
    (forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t)
       (tenv : FlambdaTypingEnv.Typing_env.t)
       (ty_m : FlambdaTypeGrammar.flambda_type),
       if_returns_ok St (dacc, x, ty) (DA.add_variable dacc x ty)
         (fun s dacc' s' =>
            env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
            FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
            type_of_variable (Rs s) dacc x = None ->
            type_reads (Rs s) ty ty_m ->
            FlambdaTypeGrammar.get_alias_opt ty_m = None ->
            FlambdaTypeGrammar.must_be_singleton ty_m = Some None ->
            exists ty' : T.t,
              type_of_variable (Rs s') dacc' x = Some ty'
              /\ type_reads (Rs s') ty' ty_m)) ->
    add_any_naked_int64_reads St Rs Xs.

(* [kind_contracts_ok] and [makers_claims] give [reinterp_correct_claims]. *)
Definition groups_give_reinterp_correct_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    kind_contracts_ok St Rs -> makers_claims St Rs Xs ->
    reinterp_correct_claims St Rs Xs.

(* [readings_follow] gives [reinterp_correct_laws]. *)
Definition readings_follow_give_reinterp_correct_laws_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    readings_follow St Rs -> reinterp_correct_laws St Rs.
