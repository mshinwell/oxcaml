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

(* THE UNIT OF THIS FILE, ON THE KIT OF CODES: the shared
   function [Unary_int_arith.simplify] of the unary primitives
   (Simplify_unary_primitive.v 465 to 506) IN ITS BRANCH OF
   [Known_result], AT THE TAGGED IMMEDIATES
   ([Unary_int_arith_tagged_immediate.simplify], 512 to 522), IN THE
   FORM OF THE STATES, with ITS COMPANION (the text keeps the states)
   and ITS JOINT EXAMPLE (SimplifyUnaryArithKnownJointExample.v).
   Scratch; a draft of a unit. THE STRUCTURAL FORM: it says what the
   result and the accumulator returned are made of, not which integers.

   WHAT THE TEXT DOES there: [DA.typing_env] of the accumulator; the
   prover of the tagged immediates, of that environment and the type of
   the argument; at the answer [Known_result ints]: [is_empty] of the
   set and the assertion that it is not empty; the map of the set by
   [Num.swap_byte_endianness] or [Num.not_] (by the operation); the
   type of the numbers of the set mapped ([these_unboxed]);
   [DA.add_variable] of the accumulator, the bound variable and that
   type; [SPR.create] of the term, THE FLAG TRUE, and the accumulator
   that [DA.add_variable] returned.

   WHAT THE THEOREM CONCLUDES ([unary_arith_known_tagged_states_statement]),
   on a return: there are an accumulator [dacc'], a set of numbers
   [possible] and a state [s_t] between the state of the call and the
   state after (in the proof, the state where [these_unboxed] returned;
   the conclusion does not say so), such that
   - the result is a result of the term with the accumulator [dacc']
     ([result_made_of]) and ITS FLAG IS TRUE ([result_flag_is]);
   - [possible] is held at [s_t]; let [ty_m] be the model's
     [these_tagged_immediates] of the integers of [possible] read at
     [s_t]; WHERE [ty_m] IS NO ALIAS: if the model's
     [must_be_singleton] answers that it shows no one constant, the
     accumulator [dacc'] has at the state after a type for the bound
     variable that reads as [ty_m]; if it answers one constant [c], a
     type that reads as the model's [this_const c].
   WHAT IT DOES NOT CONCLUDE.
   - WHICH INTEGERS: that those of [possible] are the images by the
     operation of the integers possible for the argument. That would
     need three claims that no group has: of the reading of
     [Num.swap_byte_endianness] and of [Num.not_] in the model, and of
     the contents of the map of a set. NOT STATED.
   - THE CASE OF ONE INTEGER: there the model's [these_tagged_immediates]
     is the alias of a constant ([FlambdaTypeGrammar.v] 704 to 709 and
     572 to 576), so the conclusion says nothing of the variable's
     type: no claim of the adding of a variable at the alias of a
     tagged immediate exists. (The empty case: the assertion does not
     let the text return where [is_empty] answers true; nothing is
     claimed of the reading of that answer.)
   - that [dacc'] is the accumulator that [DA.add_variable] answered is
     what the proof walks; the conclusion names it only by what it
     has. Nothing of the reading of the typing environment of the text
     of [dacc'], of the bound variable's reading, of a [Let]: those
     are of the theorem of the binding (SimplifyBindingStatesSpec.v),
     not taken. A table outside this tree has what the start of
     [try_to_reify] needs against this.
   - Nothing of the other modules: only the tagged instance is stated.

   THE PREMISES, WHAT THE PROOF USES AND NOTHING MORE.
   - [known_laws]: three laws of [state_laws] (the type of a variable,
     the reading of a type, a type that an accumulator has for a
     variable is held), which [state_laws] gives
     ([state_laws_give_known_laws]).
   - [known_claims]: five claims, each a copy of a field of a larger
     group (makers_claims of SimplifyMakersStatesSpec.v:
     [make_result_ok], [type_these_ok], [make_variable_ok],
     [make_variable_of_one_constant_ok]; result_flags_claims of
     SimplifyDefinitionsStatesSpec.v: [flag_of_create_ok]), which give it
     ([groups_give_known_claims]).
   - [map_keeps]: THE MAP OF A SET OF TAGGED IMMEDIATES KEEPS THE STATES
     WHERE ITS FUNCTION KEEPS THEM. The map takes a function, and no
     declared call that takes a function is in the list of record; so
     it is a premise, not a lemma of the list. It claims nothing of
     the compiler's answer.
   - THE START ([known_start]), of the state [s] of the call: [tenv] is
     not bottom; the accumulator has no type for the variable at [s];
     AT EVERY STATE WITH [ok] AFTER [s] THAT HOLDS THE ACCUMULATOR, the
     typing environment of the text of the accumulator reads as
     [tenv] (the claims of the adding of a variable read it at the
     state of their call; no law carries the text of an accumulator
     here); and THE NEST ([known_answered_calls]): [DA.typing_env]
     from the states after [s], the prover from the states after the
     state at the end of that call, and it answers [Known_result] of a
     set. The set is not named by the nest.
   - EVERY PREMISE has its form over a machine
     (SimplifyUnaryArithKnownMachineSpec.v) with the instance at the
     machine of the text proved equivalent to it.
   WHAT IS ASKED AT EVERY STATE: no landed [accumulator_reads], no
   landed group. The laws are of [stays] and held values (and the
   held type of a variable at a state with [ok]); the claims are of
   the states with [ok] that hold the inputs; the third part of the
   start is of the states with [ok] after [s] that hold the
   accumulator.

   THE COMPANION ([unary_arith_known_keeps_statement]): from a state
   that holds the inputs and after which the nest holds, if the text
   returns, the state after is of the record, holds what the start
   held, comes after it, and holds the result. Its premises are
   [map_keeps] and the nest.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Bound_var Downwards_acc Flambda
  Flambda2_types Flambda_primitive Number_adjuncts Simple
  Simplify_primitive_result.
From SimplifyPortAgainstModel Require Export SimplifyMakersStatesSpec
  SimplifyDefinitionsStatesSpec SimplifyStateLawsSpec
  SimplifyUnaryArithBindsStatesSpec SimplifyUnaryArithKnownMachineSpec.
Import ListNotations.

Module U := SimplifyPort.Simplify_unary_primitive.
Module NA := SimplifyPort.decl.Number_adjuncts.
Module NT := SimplifyPort.decl.Number_adjuncts.For_tagged_immediates.

(* ======================================================================== *)
(* 1. The nest, the start, the map                                         *)
(* ======================================================================== *)

(* The answer of a prover is a set of numbers. *)
Definition is_known_result {A : Type} (answer : T.meet_shortcut A) : Prop :=
  match answer with
  | T.Known_result _ => True
  | _ => False
  end.

Definition known_answered_calls (St : states) {A : Type}
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 dacc (DA.typing_env dacc)
    (fun _ te s1 =>
       later_ok St s1 (te, arg_ty) (prover te arg_ty)
         (fun _ answer _ => is_known_result answer)).

Definition known_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (dacc : DA.t) (arg_ty : T.t)
    (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (s : ocaml_state) : Prop :=
  FlambdaTypingEnv.Typing_env.is_bottom tenv = false
  /\ type_of_variable (Rs s) dacc x = None
  /\ (forall s' : ocaml_state,
        ok St s' -> stays St s s' -> held St s' dacc ->
        env_reads (Rs s') (accumulator_typing_env (Xs s') dacc) tenv)
  /\ known_answered_calls St NT.unboxed_prover dacc arg_ty s.

Definition map_keeps (St : states) : Prop :=
  forall (g : Num.t -> M Num.t) (set : Num.Set_.t),
    (forall a : Num.t, call_keeps St a (g a)) ->
    call_keeps St set (NT.Num.Set_.map g set).

(* ======================================================================== *)
(* 2. The laws and the claims that the proof uses                          *)
(* ======================================================================== *)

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

Record known_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  (* ASSUMED. The evidence of [make_result_ok]. *)
  kc_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc);
  (* ASSUMED. The evidence of [flag_of_create_ok]. *)
  kc_flag :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_flag_is r try_reify);
  (* ASSUMED. The evidence of [type_these_ok]. *)
  kc_these :
    forall set : Num.Set_.t,
      if_returns_ok St set (NT.these_unboxed set)
        (fun _ ty s' =>
           type_reads (Rs s') ty
             (FlambdaTypeGrammar.these_tagged_immediates
                (map (value_of (Rs s')) (contents_of (Rs s') set))));
  (* ASSUMED. The evidence of [make_variable_ok]. *)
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
  (* ASSUMED. The evidence of [make_variable_of_one_constant_ok]. *)
  kc_variable_one :
    forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type) (c : FlambdaModel.const),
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
(* 3. The statement and the companion                                      *)
(* ======================================================================== *)

(* What the result and the accumulator returned are made of. *)
Definition known_result_made (St : states) (Rs : ocaml_state -> readings)
    (term : Named.t) (x : Bound_var.t) (s0 : ocaml_state) (r : SPR.t)
    (s' : ocaml_state) : Prop :=
  exists (dacc' : DA.t) (possible : Num.Set_.t) (s_t : ocaml_state),
    result_made_of r term dacc'
    /\ result_flag_is r true
    /\ stays St s0 s_t /\ stays St s_t s'
    /\ held St s_t possible
    /\ let ty_m :=
         FlambdaTypeGrammar.these_tagged_immediates
           (map (value_of (Rs s_t)) (contents_of (Rs s_t) possible)) in
       FlambdaTypeGrammar.get_alias_opt ty_m = None ->
       (FlambdaTypeGrammar.must_be_singleton ty_m = Some None ->
        exists ty' : T.t,
          type_of_variable (Rs s') dacc' x = Some ty'
          /\ type_reads (Rs s') ty' ty_m)
       /\ (forall c : FlambdaModel.const,
             FlambdaTypeGrammar.must_be_singleton ty_m = Some (Some c) ->
             exists ty' : T.t,
               type_of_variable (Rs s') dacc' x = Some ty'
               /\ type_reads (Rs s') ty' (FlambdaTypeGrammar.this_const c)).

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
(* 4. The premises over a machine, at the machine of the text              *)
(* ======================================================================== *)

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
(* 5. The larger groups give the laws and the claims                       *)
(* ======================================================================== *)

Definition state_laws_give_known_laws_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view Simple.t SimplifyPort.decl.Int_ids.Const.Descr.t)
    (cr : SimplifyPort.decl.Int_ids.Const.Descr.t -> FlambdaModel.const ->
          Prop)
    (N : Type) (tn : table_view Simple.t N)
    (nr : N -> FlambdaModel.variable -> Prop),
    state_laws St Rs tc cr tn nr T.alias_type_of -> known_laws St Rs.

Definition groups_give_known_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    makers_claims St Rs Xs -> result_flags_claims St ->
    known_claims St Rs Xs.
