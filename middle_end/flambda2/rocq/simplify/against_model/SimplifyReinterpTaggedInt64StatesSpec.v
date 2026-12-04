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

(* A DRAFT, ON THE KIT OF CODES, WITH THE THEOREM OF THE BINDING
   (SimplifyBindingStatesSpec.v). THE REINTERPRETATION OF A TAGGED
   INTEGER AS A NAKED [int64]
   ([Simplify_reinterpret_tagged_int63_as_unboxed_int64
   .simplify] of Simplify's Rocq text, Simplify_unary_primitive.v 1038
   to 1049; the function of the functor, 964): THE FOUR STATEMENTS AT
   THE STATES OF RECORD THAT STATE AGAIN THE LANDED
   [reinterp_tagged_int64_binds], [reinterp_tagged_int64_cases]
   (SimplifyUnaryBindsProofs.v 709 and 1173),
   [reinterp_tagged_int64_correct] and [reinterp_tagged_int64_unknown]
   (SimplifyUnaryKindsProofs.v 474 and 706): rows 108, 128, 148 and
   165 (THE NUMBERS ARE THOSE OF A LIST OF STATEMENTS ABOUT SIMPLIFY
   WHICH THIS TREE HAS NOT; a number with no name beside it names
   nothing in this tree). THE FOUR ARE PROVED IN
   SimplifyReinterpTaggedInt64StatesProofs.v, and the five bridges
   of section 4 in the first part of that file.

   THE LANDED STATEMENTS of the numbers of this file that this file does
   not name: 112 [unary_int_arith_cases] (SimplifyUnaryBindsProofs.v);
   131 [opaque_identity_correct_statement] (SimplifyUnaryKindsSpec.v);
   132 [unary_int_arith_correct], 133 to 139 the seven
   [int_arith_*_correct], 149 [unary_int_arith_unknown], 150 to 156 the
   seven [int_arith_*_unknown] (SimplifyUnaryKindsProofs.v). The seven
   are in the order tagged, naked_imm, int8, int16, int32, int64,
   nativeint. For 92 to 99 no landed statement is given here;
   SimplifyOpaqueIdentityStatesProofs.v names beside them the theorem
   [unary_arith_binds_states]
   (SimplifyUnaryArithBindsFullStatesProofs.v).

   THE FUNCTION ([reinterp_simplify]). Its calls, in the order of the
   text: [DA.denv] of the accumulator; [DE.typing_env] and
   [DE.machine_width] of the environment; the prover
   [T.meet_equals_tagged_immediates] on the typing environment and
   the type of the argument. By the answer of the prover:
   - [Known_result] of a set: a fold of the set, [T.these_naked_int64s]
     of the set made, [DA.add_variable] of the variable with that
     type, [SPR.create] of the term with the flag true;
   - [Need_meet]: [DA.add_variable] of the variable with
     [T.any_naked_int64], then [SPR.create] of the term with the flag
     false;
   - [Invalid]: [SPR.create_invalid].
   The branch of [Need_meet] is two declared calls. It is not the one
   call [SPR.create_unknown] of the branch of rows 92 to 99.

   THE FORMS are those of other files: [result_binds_states] and
   [term_reads_as] (SimplifyUnaryArithBindsFullStatesSpec.v);
   [cases_answer], [correct_answer], [split_start] and [term_is_prim]
   (SimplifyUnaryArithSplitStatesSpec.v); [invalid_maker]
   (SimplifyUnaryArithPremisesStatesSpec.v); [result_made_of]
   (SimplifyMakersStatesSpec.v); [result_flag_is]
   (SimplifyDefinitionsStatesSpec.v); [binds_premises_states]
   (SimplifyBindingStatesSpec.v).

   THE FOUR STATEMENTS. Each is of a return of the function from a
   state of record with [ok] that holds the accumulator, the term,
   the type of the argument and the variable. [d] is the model's
   term of the primitive on [arg_m]; the kind is the kind of the
   naked [int64]s ([reinterp_kind_statement]).
   - ROW 108 ([reinterp_tagged_int64_binds_states_statement]): under
     the eight premises of the theorem of the binding, the three
     claims [reinterp_binds_claims] and five conditions of no state
     on the model's values ([binds_premises_states]), from a state
     with the start [reinterp_binds_start], WHICH HAS THE NEST: IF THE
     FUNCTION RETURNS a result at a state, then [result_binds_states]
     at the readings of that state AND the landed [does_not_reify].
   - ROW 128 ([reinterp_tagged_int64_cases_states_statement]): the
     same premises and [invalid_maker], where the term is a
     primitive, from a state with the start WITHOUT THE NEST
     ([reinterp_cases_start]): [cases_answer] at the readings of the
     state after: the three landed arms, the first with
     [result_binds_states].
   - ROW 148 ([reinterp_tagged_int64_correct_states_statement]): under
     the three laws [reinterp_correct_laws], the two claims
     [reinterp_correct_claims] and [invalid_maker], where the term is
     a primitive, from a state with [split_start]: [correct_answer] at
     the readings of the state after: the three landed arms.
   - ROW 165 ([reinterp_tagged_int64_unknown_states_statement]): as
     148 without [invalid_maker], from a state with [split_start]
     AND THE NEST ([reinterp_unknown_start]): the landed
     [result_correct] at the readings of the state after.

   WHAT IS ASSUMED OF THE COMPILER'S VALUES AND CALLS. EACH IS ASSUMED.
   NOTHING OF THEM IS PROVED OF THE COMPILER. What was read and tested
   of each is said at the field whose text it is (named below at each
   claim).
   [reinterp_binds_claims], three: ONE LAW OF THE READING OF A
   CONSTANT and two claims on the call [SPR.create].
   - [rb_any_naked_int64], A LAW OF THE READING OF A CONSTANT, NOT A
     CLAIM ON A CALL: [T.any_naked_int64] reads, at every state with
     [ok], as the model's unknown type of the naked [int64]s. The
     text of the field [type_any_naked_int64_ok] of [kind_contracts_ok]
     (SimplifyUnaryGroupsStatesSpec.v). THAT THE CONSTANT IS HELD at a
     state with [ok] is another fact; the proofs derive it from the list
     of record, and it does not show this law.
   - [rb_make_result]: [SPR.create], IF IT RETURNS, returns a result
     made of the term and of the accumulator given
     ([result_made_of]). The text of [make_result_ok]. THE STATEMENTS
     OF ROWS 108 AND 128 TAKE IT FOR THE ARM THAT BINDS: A WIDER USE
     THAN IN ROWS 112 TO 139, where it serves the arm
     [computed_type_not_read] only.
   - [rb_flag]: where what [SPR.create] returns is Simplified, its
     flag is the flag given. The text of [flag_of_create_ok].
   [reinterp_correct_claims], two:
   - [rr_add_any_naked_int64] ([add_any_naked_int64_reads]):
     [DA.add_variable] of the variable WITH [T.any_naked_int64], AT
     THAT ONE TYPE: on an accumulator whose typing environment of the
     text reads, at the state of the call, as an environment that is
     not bottom, and that has there no type for the variable, IF IT
     RETURNS, the accumulator returned has for the variable, at the
     state after, a type that reads as the unknown type of the naked
     [int64]s. IT IS NARROWER THAN [make_variable_ok]
     (SimplifyMakersStatesSpec.v), which is of every type that is no
     alias and shows no one constant: the test behind that field did not
     generate this kind, so the premise says what is assumed and what a
     test has to cover. THE TEXT OF THAT FIELD AND [rb_any_naked_int64]
     TOGETHER give it
     ([make_variable_gives_add_any_naked_int64_statement], proved):
     not that text alone.
   - [rr_make_result]: as [rb_make_result].
   [invalid_maker] (SimplifyUnaryArithPremisesStatesSpec.v):
   [SPR.create_invalid], IF IT
   RETURNS, returns an Invalid result. For the arm
   [invalid_not_shown] only.

   THE THREE LAWS OF THE READINGS ([reinterp_correct_laws]), EACH
   ASSUMED, each the text of a field of the kit's [readings_follow]:
   the type that an accumulator has for a variable follows the
   states; such a type is held; the reading of a type follows the
   states. Rows 132 to 139 take the first alone: they read the type
   of the variable at the state after their one call. Here it is
   read after a second call ([SPR.create]).

   THE NEST ([reinterp_need_meet_calls]) is the landed premise on the
   answer of the prover, in the form of a call after another:
   [DA.denv], then [DE.typing_env], then the prover, each asked from
   the states with [ok] that come after the state where the call
   before ended and hold its arguments; of the prover, IF IT RETURNS,
   that it answers [Need_meet]. As the landed nest, it has no level
   for [DE.machine_width]. IT IS A PREMISE ON THE CALLER, OF EVERY
   FUTURE OF ITS ANCHORS, AND NO RECORD OF ONE RUN. Rows 128 and 148
   have no nest: their proofs take the answer of the prover apart.

   THE STARTS. Of the binds and the cases ([reinterp_cases_start]):
   the typing environment of the text of the accumulator reads, AT
   THE STATE OF THE CALL, as [tenv] (rows 92 to 99 ask it at every
   later state; the theorem of the binding carries the
   reading); at every later state with [ok] that holds the term, the
   term reads as [d]; the variable of the result reads, from the
   states after, as [x_m]. Of the right decision: [split_start] of
   SimplifyUnaryArithSplitStatesSpec.v (the reading of the accumulator
   at every later state that holds it; [tenv] is not bottom; the
   accumulator has no type for the variable at the state of the call).

   LIMITS THAT GO WITH THE STATEMENTS.
   - Rows 148 and 165 ask of the term only that it is a primitive:
     NO READING TIES THE ACTUAL TERM OR ARGUMENT TO [d], as in rows
     131 to 139 and 149 to 156.
   - In rows 128 and 148 the arms [computed_type_not_read] and
     [invalid_not_shown] say what the landed ones say, and no more.
   - Nothing says that the function returns, nor anything of an
     exception or of a run out of fuel.

   NOT IN THIS FOLDER: the forms over a machine and their
   equivalences; an Example.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Debuginfo.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Export
  SimplifyUnaryArithSplitStatesSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryPrimitivesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The primitive, the nest, the claims, the laws                         *)
(* ======================================================================== *)

(* The model's primitive, and the function of the text. *)
Definition reinterp_u : FlambdaPrimitiveModel.unary_primitive :=
  FlambdaPrimitiveModel.Reinterpret_64_bit_word
    FlambdaPrimitiveModel.Tagged_int63_as_unboxed_int64.

Definition reinterp_simplify (dacc : DA.t) (term : Named.t) (arg : Simple.t)
    (arg_ty : T.t) (x : Bound_var.t) : M SPR.t :=
  SimplifyPort.Simplify_unary_primitive
    .Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify dacc term
    arg arg_ty x.

(* The model's unknown type of the naked [int64]s. *)
Definition naked_int64_unknown : flambda_type :=
  FlambdaTypeGrammar.unknown
    (FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_int64).

(* THE NEST OF THE ROWS OF THE BINDS AND OF "UNKNOWN": the landed premise
   on the answer of the prover, in the form of a call after another. *)
Definition reinterp_need_meet_calls (St : states) (dacc : DA.t)
    (arg_ty : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 dacc (DA.denv dacc)
    (fun _ denv s1 =>
       later_ok St s1 denv (DE.typing_env denv)
         (fun _ te s2 =>
            later_ok St s2 (te, arg_ty)
              (T.meet_equals_tagged_immediates te arg_ty)
              (fun _ answer _ => answer = T.Need_meet))).

(* WHAT THE BINDING ARM TAKES: one law of the reading of a constant
   ([rb_any_naked_int64]: not a claim on a call) and two claims on
   the call [SPR.create]. *)
Record reinterp_binds_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  rb_any_naked_int64 :
    forall s : ocaml_state,
      ok St s -> type_reads (Rs s) T.any_naked_int64 naked_int64_unknown;
  rb_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc);
  rb_flag :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_flag_is r try_reify)
}.

(* THE THREE LAWS OF THE READINGS OF THE ROWS OF THE RIGHT DECISION. *)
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

(* [DA.add_variable] OF THE VARIABLE WITH [T.any_naked_int64], AT THAT
   ONE TYPE: on an accumulator whose typing environment of the text
   reads, at the state of the call, as an environment that is not
   bottom, and that has there no type for the variable, the
   accumulator returned has for the variable, at the state after, a
   type that reads as the unknown type of the naked [int64]s. *)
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

(* THE TWO CLAIMS ON THE CALLS OF THE ROWS OF THE RIGHT DECISION. *)
Record reinterp_correct_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  rr_add_any_naked_int64 : add_any_naked_int64_reads St Rs Xs;
  rr_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* ======================================================================== *)
(* 2. The starts                                                            *)
(* ======================================================================== *)

(* THE START OF THE CASES, of the state [s] of the call: the typing
   environment of the text of the accumulator reads AT [s] as [tenv];
   at every later state with [ok] that holds the term, the term reads
   as [d]; the variable of the result reads, from the states after
   [s], as [x_m]. *)
Definition reinterp_cases_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (dacc : DA.t) (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (x_m : variable) (d : named) (s : ocaml_state) : Prop :=
  env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv
  /\ (forall s' : ocaml_state,
        ok St s' -> stays St s s' -> held St s' term ->
        term_reads_as (Rs s') term d)
  /\ bound_variable_reads_after St Vs s x x_m.

(* THE START OF THE BINDS: that of the cases, and the nest. *)
Definition reinterp_binds_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (dacc : DA.t) (term : Named.t) (arg_ty : T.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (x_m : variable) (d : named) (s : ocaml_state)
    : Prop :=
  reinterp_cases_start St Rs Xs Vs dacc term x tenv x_m d s
  /\ reinterp_need_meet_calls St dacc arg_ty s.

(* THE START OF "UNKNOWN": that of the right decision ([split_start]),
   and the nest. *)
Definition reinterp_unknown_start (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (dacc : DA.t) (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (s : ocaml_state) : Prop :=
  split_start St Rs Xs dacc x tenv s
  /\ reinterp_need_meet_calls St dacc arg_ty s.

(* ======================================================================== *)
(* 3. The four statements                                                   *)
(* ======================================================================== *)

(* Row 108: [reinterp_tagged_int64_binds]. *)
Definition reinterp_tagged_int64_binds_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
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

(* Row 128: [reinterp_tagged_int64_cases]. *)
Definition reinterp_tagged_int64_cases_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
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

(* Row 148: [reinterp_tagged_int64_correct]. *)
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

(* Row 165: [reinterp_tagged_int64_unknown]. *)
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

(* The kind of the model's primitive is the kind of the naked int64. *)
Definition reinterp_kind_statement : Prop :=
  SimplifyUnaryBindsSpec.unary_kind reinterp_u
  = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_int64.

(* THE GROUPS GIVE THE CLAIMS OF THE BINDING ARM: the field of
   [kind_contracts_ok] (SimplifyUnaryGroupsStatesSpec.v), the field of
   [makers_claims] and the field of [result_flags_claims]
   (SimplifyDefinitionsStatesSpec.v). One way. *)
Definition groups_give_reinterp_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    kind_contracts_ok St Rs -> makers_claims St Rs Xs ->
    result_flags_claims St -> reinterp_binds_claims St Rs.

(* THE CLAIM AT THE ONE TYPE IS GIVEN BY THE TEXT OF THE GENERAL
   CLAIM ([make_variable_ok], SimplifyMakersStatesSpec.v) AND THE
   READING OF [T.any_naked_int64], THE TWO TOGETHER: a caller that
   holds the general claim AND that reading loses nothing. One
   way. *)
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

(* The groups give the claims of the right decision. *)
Definition groups_give_reinterp_correct_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    kind_contracts_ok St Rs -> makers_claims St Rs Xs ->
    reinterp_correct_claims St Rs Xs.

(* The kit's laws of the readings give the three. *)
Definition readings_follow_give_reinterp_correct_laws_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    readings_follow St Rs -> reinterp_correct_laws St Rs.
