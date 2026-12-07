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

(* CR mshinwell: [known_answered_calls] asks two calls, the typing
   environment of the accumulator and then the prover, in the order of
   the compiler's text. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)

(* This file gives theorems in the form of the states for the [Known_result]
   branch of [Unary_int_arith.simplify] at tagged immediates. In
   Simplify_unary_primitive.v, lines 465 to 506 give the shared function and
   lines 512 to 522 give [Unary_int_arith_tagged_immediate.simplify]. The
   proofs are in SimplifyUnaryArithKnownStatesProofs.v. README.md explains
   the terms used here.

   In this branch the text asserts that the set that the prover answers is
   not empty, maps it by [Num.swap_byte_endianness] or [Num.not_], makes the
   type of the image ([these_unboxed]), adds the bound variable at that type
   to the accumulator and creates a result with the flag true.

   [unary_arith_known_tagged_states_statement] assumes [known_laws],
   [map_keeps], [known_start] and the contracts [known_claims], which are
   unproved claims. If the function returns, [result_made_of] holds of its
   result, the term and an accumulator [dacc'], the flag is true, and a state
   between the call and the return holds a set whose model's type is [ty_m].
   If [ty_m] is not an alias, [dacc'] gives the bound variable a type with the
   reading [ty_m] where [must_be_singleton] gives [Some None], and
   [this_const c] where it gives [Some (Some c)].

   [unary_arith_known_keeps_statement]: under [map_keeps] and the nest
   [known_answered_calls], the function keeps the states where it returns.
   Sections 4 and 5 give the premises over a machine and derive [known_laws]
   and [known_claims] from larger groups. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Bound_var Downwards_acc Flambda
  Flambda2_types Flambda_primitive Number_adjuncts Simple
  Simplify_primitive_result.
From SimplifyAgainstModel Require Export SimplifyMakersStatesSpec
  SimplifyDefinitionsStatesSpec SimplifyStateLawsSpec
  SimplifyUnaryArithBindsStatesSpec SimplifyUnaryArithKnownMachineSpec.
Import ListNotations.

Module U := Simplify.Simplify_unary_primitive.
Module NA := Simplify.decl.Number_adjuncts.
Module NT := Simplify.decl.Number_adjuncts.For_tagged_immediates.

(* ======================================================================== *)
(* 1. The nest of calls, the start and the map                              *)
(* ======================================================================== *)

(* This holds when the answer has the constructor [Known_result]. *)
Definition is_known_result {A : Type} (answer : T.meet_shortcut A) : Prop :=
  match answer with
  | T.Known_result _ => True
  | _ => False
  end.

(* The nest of premises on the first two calls of the text, from the states
   after [s0]: [DA.typing_env] of [dacc], then the prover on the environment
   that it returns and [arg_ty]. *)
Definition known_answered_calls (St : states) {A : Type}
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 dacc (DA.typing_env dacc)
    (fun _ te s1 =>
       later_ok St s1 (te, arg_ty) (prover te arg_ty)
         (* CR-someday mshinwell: [is_known_result] leaves out the runs in which
            the prover answers [Need_meet] or [Invalid]. *)
         (fun _ answer _ => is_known_result answer)).

(* The premise on the state [s] of the call. The reading [tenv] is asked at
   every later state with [ok] that holds [dacc], since the contracts of
   [DA.add_variable] ask it at the state of their call. *)
Definition known_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (dacc : DA.t) (arg_ty : T.t)
    (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (s : ocaml_state) : Prop :=
  (* CR-someday mshinwell: The premise on [is_bottom] leaves out the runs in
     which the typing environment of the accumulator has no reading that is not
     bottom. *)
  FlambdaTypingEnv.Typing_env.is_bottom tenv = false
  (* CR-someday mshinwell: The premise on [type_of_variable] leaves out the
     starts where the accumulator already gives [x] a type. *)
  /\ type_of_variable (Rs s) dacc x = None
  (* CR-someday mshinwell: The premise on [accumulator_typing_env] leaves out
     the starts where the typing environment of the accumulator does not have
     the reading [tenv] at some later state with [ok] that holds [dacc]. *)
  /\ (forall s' : ocaml_state,
        ok St s' -> stays St s s' -> held St s' dacc ->
        env_reads (Rs s') (accumulator_typing_env (Xs s') dacc) tenv)
  /\ known_answered_calls St NT.unboxed_prover dacc arg_ty s.

(* The map of a set of tagged immediates keeps the states when its function
   keeps them on every number. It is a premise because no declared call that
   takes a function is in the list of record. *)
Definition map_keeps (St : states) : Prop :=
  forall (g : Num.t -> M Num.t) (set : Num.Set_.t),
    (forall a : Num.t, call_keeps St a (g a)) ->
    call_keeps St set (NT.Num.Set_.map g set).

(* ======================================================================== *)
(* 2. The laws and the contracts that the proof uses                        *)
(* ======================================================================== *)

(* Three laws, which [state_laws] gives. If a state holds an accumulator and
   a variable, the type that the reading gives the variable is the same at a
   later state, and is held if the state has [ok]. The model's type of a held
   type is the same at a later state. *)
Record known_laws (St : states) (Rs : ocaml_state -> readings) : Prop := {
  kl_variable_follows :
    forall (s s' : ocaml_state) (dacc : DA.t) (x : Bound_var.t),
      stays St s s' -> held St s (dacc, x) ->
      type_of_variable (Rs s') dacc x = type_of_variable (Rs s) dacc x;
  kl_type_follows :
    forall (s s' : ocaml_state) (t : T.t),
      stays St s s' -> held St s t -> type_of (Rs s') t = type_of (Rs s) t;
  kl_variable_type_held :
    forall (s : ocaml_state) (dacc : DA.t) (x : Bound_var.t) (ty : T.t),
      ok St s -> held St s (dacc, x) ->
      type_of_variable (Rs s) dacc x = Some ty -> held St s ty
}.

(* Five contracts, each a copy of a field of [makers_claims]
   (SimplifyMakersStatesSpec.v) or of [result_flags_claims]
   (SimplifyDefinitionsStatesSpec.v), which give them. Each field speaks of
   a return from a state with [ok] that holds the inputs given. *)
Record known_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  (* [result_made_of] holds of the result of [SPR.create] and of the term and
     accumulator given, as in [make_result_ok]. *)
  kc_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc);
  (* If [SPR.create] returns a [Simplified] result, its flag is the flag
     given, as in [flag_of_create_ok]. *)
  kc_flag :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_flag_is r try_reify);
  (* The type that [NT.these_unboxed] of a set returns has, at the state
     after, the reading [these_tagged_immediates] of the integers of the set's
     contents, as in [type_these_ok]. *)
  kc_these :
    forall set : Num.Set_.t,
      if_returns_ok St set (NT.these_unboxed set)
        (fun _ ty s' =>
           type_reads (Rs s') ty
             (FlambdaTypeGrammar.these_tagged_immediates
                (map (value_of (Rs s')) (contents_of (Rs s') set))));
  (* Assume that, at the state of the call, the typing environment of the
     accumulator has the reading [tenv], which is not bottom, the accumulator
     has no type for [x], and [ty] has a reading [ty_m] that is not an alias.
     If [must_be_singleton] of [ty_m] is [Some None], the accumulator returned
     gives [x] a type with the reading [ty_m], as in [make_variable_ok]. *)
  kc_variable :
    forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t)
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
             /\ type_reads (Rs s') ty' ty_m);
  (* The same where [must_be_singleton] of [ty_m] is [Some (Some c)]: the
     type has the reading [this_const c], as in
     [make_variable_of_one_constant_ok]. *)
  kc_variable_one :
    forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type) (c : FlambdaIdentifiers.const),
      if_returns_ok St (dacc, x, ty) (DA.add_variable dacc x ty)
        (fun s dacc' s' =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
           FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
           type_of_variable (Rs s) dacc x = None ->
           type_reads (Rs s) ty ty_m ->
           FlambdaTypeGrammar.get_alias_opt ty_m = None ->
           FlambdaTypeGrammar.must_be_singleton ty_m = Some (Some c) ->
           exists ty' : T.t,
             type_of_variable (Rs s') dacc' x = Some ty'
             /\ type_reads (Rs s') ty' (FlambdaTypeGrammar.this_const c))
}.

(* ======================================================================== *)
(* 3. The two theorems                                                      *)
(* ======================================================================== *)

(* What the result and the accumulator returned are made of, at the state
   [s'] after the return; [s_t] is a state between the call at [s0] and [s']. *)
Definition known_result_made (St : states) (Rs : ocaml_state -> readings)
    (term : Named.t) (x : Bound_var.t) (s0 : ocaml_state) (r : SPR.t)
    (s' : ocaml_state) : Prop :=
  exists (dacc' : DA.t) (possible : Num.Set_.t) (s_t : ocaml_state),
    result_made_of r term dacc'
    /\ result_flag_is r true
    /\ stays St s0 s_t /\ stays St s_t s'
    (* CR-someday mshinwell: [possible] is not stated to be the image, by the
       operation, of the integers possible for the argument. *)
    /\ held St s_t possible
    /\ let ty_m :=
         FlambdaTypeGrammar.these_tagged_immediates
           (map (value_of (Rs s_t)) (contents_of (Rs s_t) possible)) in
       (* CR-someday mshinwell: This premise leaves out the set of one
          integer, of which the model's [these_tagged_immediates] is the alias
          of a constant ([these_tagged_immediates], [this_tagged_immediate]
          and [this_const], FlambdaTypeGrammar.v). No contract covers adding
          a variable at that type, so the
          conclusion does not give the type of the bound variable there. *)
       FlambdaTypeGrammar.get_alias_opt ty_m = None ->
       (FlambdaTypeGrammar.must_be_singleton ty_m = Some None ->
        exists ty' : T.t,
          type_of_variable (Rs s') dacc' x = Some ty'
          /\ type_reads (Rs s') ty' ty_m)
       /\ (forall c : FlambdaIdentifiers.const,
             FlambdaTypeGrammar.must_be_singleton ty_m = Some (Some c) ->
             exists ty' : T.t,
               type_of_variable (Rs s') dacc' x = Some ty'
               /\ type_reads (Rs s') ty' (FlambdaTypeGrammar.this_const c)).

(* From a state of record that satisfies [known_start] and holds [dacc],
   [term], [arg_ty] and [x], if the function returns, [known_result_made]
   holds. *)
Definition unary_arith_known_tagged_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    known_laws (record_states starts) Rs ->
    known_claims (record_states starts) Rs Xs ->
    map_keeps (record_states starts) ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t),
      if_returns_okp (record_states starts)
        (known_start (record_states starts) Rs Xs dacc arg_ty x tenv)
        (dacc, term, arg_ty, x)
        (U.Unary_int_arith_tagged_immediate.simplify op dacc term arg arg_ty x)
        (known_result_made (record_states starts) Rs term x).

(* From a state of record that holds [dacc], [term], [arg_ty] and [x] and
   after which the nest holds, if the function returns, the state after has
   [ok], holds what the state of the call held, comes after it and holds the
   result. *)
Definition unary_arith_known_keeps_statement : Prop :=
  forall starts : run_start -> Prop,
    map_keeps (record_states starts) ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t),
      if_returns_okp (record_states starts)
        (known_answered_calls (record_states starts) NT.unboxed_prover dacc
           arg_ty)
        (dacc, term, arg_ty, x)
        (U.Unary_int_arith_tagged_immediate.simplify op dacc term arg arg_ty x)
        (fun s (r : SPR.t) s' =>
           ok (record_states starts) s'
           /\ grows (record_states starts) s s'
           /\ stays (record_states starts) s s'
           /\ held (record_states starts) s' r).

(* ======================================================================== *)
(* 4. The premises over a machine, at the machine of the text               *)
(* ======================================================================== *)

(* The first five definitions of this section are the premises above in
   their forms over a machine (SimplifyUnaryArithKnownMachineSpec.v), taken at
   the machine of the text. *)
Definition port_known_answered_calls (St : states) {A : Type}
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (s0 : ocaml_state) : Prop :=
  ganswered_with opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t) DA.typing_env
    prover is_known_result dacc arg_ty s0.

Definition port_known_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (dacc : DA.t) (arg_ty : T.t)
    (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (s : ocaml_state) : Prop :=
  gknown_start opaque0 El_o0 opaque1 El_o1 port_machine St (dcode_of DA.t)
    (dcode_of T.Typing_env.t) (dcode_of T.t) (dcode_of Bound_var.t)
    (fun s => port_readings (Rs s))
    (fun s d => accumulator_typing_env (Xs s) d) DA.typing_env
    NT.unboxed_prover is_known_result dacc arg_ty x tenv s.

Definition port_map_keeps (St : states) : Prop :=
  gmap_keeps opaque0 El_o0 opaque1 El_o1 port_machine St (dcode_of Num.t)
    (dcode_of Num.Set_.t) NT.Num.Set_.map.

Definition port_known_laws (St : states) (Rs : ocaml_state -> readings)
    : Prop :=
  gknown_laws opaque0 El_o0 opaque1 El_o1 port_machine St (dcode_of DA.t)
    (dcode_of T.Typing_env.t) (dcode_of T.t) (dcode_of Simple.t)
    (dcode_of Bound_var.t) (fun s => port_readings (Rs s)).

Definition port_known_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  gknown_claims opaque0 El_o0 opaque1 El_o1 port_machine St (dcode_of DA.t)
    (dcode_of T.Typing_env.t) (dcode_of T.t) (dcode_of Bound_var.t)
    (dcode_of Named.t) (dcode_of Num.t) (dcode_of Num.Set_.t)
    (fun s => port_readings (Rs s)) (fun s => port_number_readings (Rs s))
    (fun s d => accumulator_typing_env (Xs s) d) result_made_of
    result_flag_is SPR.create NT.these_unboxed DA.add_variable.

(* At the machine of the text, each form over a machine is equivalent to the
   premise of sections 1 and 2. *)
Definition port_known_answered_iff_statement : Prop :=
  forall (St : states) (A : Type)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (s0 : ocaml_state),
    port_known_answered_calls St prover dacc arg_ty s0
    <-> known_answered_calls St prover dacc arg_ty s0.

Definition port_known_start_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (dacc : DA.t) (arg_ty : T.t)
    (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (s : ocaml_state),
    port_known_start St Rs Xs dacc arg_ty x tenv s
    <-> known_start St Rs Xs dacc arg_ty x tenv s.

Definition port_map_keeps_iff_statement : Prop :=
  forall St : states, port_map_keeps St <-> map_keeps St.

Definition port_known_laws_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_known_laws St Rs <-> known_laws St Rs.

Definition port_known_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    port_known_claims St Rs Xs <-> known_claims St Rs Xs.

(* ======================================================================== *)
(* 5. The larger groups give the laws and the contracts                     *)
(* ======================================================================== *)

(* [state_laws] gives [known_laws]. *)
Definition state_laws_give_known_laws_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view Simple.t Simplify.decl.Int_ids.Const.Descr.t)
    (cr : Simplify.decl.Int_ids.Const.Descr.t -> FlambdaIdentifiers.const ->
          Prop)
    (N : Type) (tn : table_view Simple.t N)
    (nr : N -> FlambdaIdentifiers.variable -> Prop),
    state_laws St Rs tc cr tn nr T.alias_type_of -> known_laws St Rs.

(* [makers_claims] and [result_flags_claims] give [known_claims]. *)
Definition groups_give_known_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    makers_claims St Rs Xs -> result_flags_claims St ->
    known_claims St Rs Xs.
