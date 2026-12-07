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

(* The theorems here, proved in SimplifyUnaryArithBindsStatesProofs.v, are
   about [Unary_int_arith.simplify] (Simplify_unary_primitive.v lines 465 to
   506), which the unary integer arithmetic primitives share, in its branch
   where the prover of its numbers answers [Need_meet]. README.md explains
   the terms reading, contract, Rocq text of Simplify, form of the states,
   states of record, keeps the states and over a machine.

   [unary_arith_unknown_states_statement] assumes one law of the states, two
   contracts (SimplifyUnaryArithPremisesStatesSpec.v) and [prover_keeps]. The
   starting state must have [ok], hold the inputs and meet [unary_arith_start].
   If the function returns, the result is one for the term given, and at the
   state after its accumulator gives the bound variable a type whose reading is
   the model's unknown type of [kind]. By the source, this branch makes its
   result with the reification flag false (Simplify_primitive_result.v lines 91
   to 95; simplify/simplify_primitive_result.ml lines 51 to 54).
   SimplifyUnaryArithBindsFullStatesSpec.v concludes [result_binds_states] and
   [does_not_reify].

   [unary_arith_keeps_statement]: under the same premise on the prover and
   the nest of [unary_arith_start], the function keeps the states of record
   where it returns.

   Two statements show the start condition and [prover_keeps] equivalent to
   their forms over a machine, at the machine of the text. A prover that is a
   call of the list of record keeps the states of record. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Bound_var Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Simple
  Simplify_primitive_result.
From SimplifyAgainstModel Require Export SimplifyUnaryGroupsStatesSpec
  SimplifyStateLawsSpec SimplifyReachedSpec SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyUnaryArithBindsMachineSpec
  SimplifyUnaryArithPremisesStatesSpec.
Import ListNotations.

Module U := Simplify.Simplify_unary_primitive.

(* ======================================================================== *)
(* 1. The start condition                                                   *)
(* ======================================================================== *)

(* [s] is the state of the call; the first conjunct uses the text of [dacc],
   with no call. In the nest, asked after [s], the prover runs after
   [DA.typing_env] ends, on its answer and [arg_ty]; if it returns, it answers
   [Need_meet]. *)
Definition unary_arith_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    {A : Type} (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (s : ocaml_state) : Prop :=
  (forall s' : ocaml_state,
     ok St s' -> stays St s s' -> held St s' dacc ->
     env_reads (Rs s') (accumulator_typing_env (Xs s') dacc) tenv)
  (* CR-someday mshinwell: This conjunct leaves out runs where [tenv] is
     bottom. *)
  /\ Typing_env.is_bottom tenv = false
  (* CR-someday mshinwell: This conjunct leaves out runs where the
     accumulator already gives [x] a type. *)
  /\ type_of_variable (Rs s) dacc x = None
  (* CR-someday mshinwell: This conjunct leaves out runs where the prover
     answers [Known_result] or [Invalid]; SimplifyUnaryArithKnownStatesSpec.v
     and SimplifyUnaryArithInvalidStatesSpec.v state those branches. *)
  /\ need_meet_answered_calls St prover dacc arg_ty s.

(* The prover, an argument of the function, keeps the states on every typing
   environment and type. This premise is not a claim about the compiler. *)
Definition prover_keeps (St : states) (cs : dcode)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    : Prop :=
  forall (te : T.Typing_env.t) (ty : T.t),
    call_keeps St (te, ty) (prover te ty).

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* [starts] chooses the states of record, and [cn] and [cs] are the codes of
   the numbers and of their sets. *)
Definition unary_arith_unknown_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_arith_laws (record_states starts) Rs ->
    unary_arith_claims (record_states starts) Rs Xs ->
    forall (cn cs : dcode) (is_empty : dEl cs -> M bool)
      (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
      (swap_byte_endianness not_ : dEl cn -> M (dEl cn))
      (kind : K.Standard_int_or_float.t)
      (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
      (these : dEl cs -> M T.t) (op : P.unary_int_arith_op) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t),
      prover_keeps (record_states starts) cs prover ->
      if_returns_okp (record_states starts)
        (unary_arith_start (record_states starts) Rs Xs prover dacc arg_ty x
           tenv)
        (dacc, term, arg_ty, x, kind)
        (U.Unary_int_arith.simplify is_empty map swap_byte_endianness not_
           kind prover these op dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           exists (dacc' : DA.t) (ty : T.t),
             port_result_is r term dacc'
             /\ type_of_variable (Rs s') dacc' x = Some ty
             /\ type_reads (Rs s') ty
                  (FlambdaTypeGrammar.unknown (kind_of_int_or_float kind))).

(* ======================================================================== *)
(* 3. The companion: the text keeps the states                              *)
(* ======================================================================== *)

(* If the function returns from a state with [ok] that holds the inputs and
   after which the nest holds, the state after has [ok], holds what the start
   held and the result, and comes after the start. *)
Definition unary_arith_keeps_statement : Prop :=
  forall (starts : run_start -> Prop) (cn cs : dcode)
    (is_empty : dEl cs -> M bool)
    (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
    (swap_byte_endianness not_ : dEl cn -> M (dEl cn))
    (kind : K.Standard_int_or_float.t)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (these : dEl cs -> M T.t) (op : P.unary_int_arith_op) (dacc : DA.t)
    (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t),
    prover_keeps (record_states starts) cs prover ->
    if_returns_okp (record_states starts)
      (fun s =>
         need_meet_answered_calls (record_states starts) prover dacc arg_ty s)
      (dacc, term, arg_ty, x, kind)
      (U.Unary_int_arith.simplify is_empty map swap_byte_endianness not_
         kind prover these op dacc term arg arg_ty x)
      (fun s (r : SPR.t) s' =>
         ok (record_states starts) s'
         /\ grows (record_states starts) s s'
         /\ stays (record_states starts) s s'
         /\ held (record_states starts) s' r).

(* ======================================================================== *)
(* 4. The premises over a machine, at the machine of the text              *)
(* ======================================================================== *)

(* The start condition over a machine ([gunary_arith_start]), taken at the
   machine of the text, the codes of the declared types and the readings of
   each state. *)
Definition port_unary_arith_start (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {A : Type}
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (s : ocaml_state) : Prop :=
  gunary_arith_start opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Bound_var.t) (fun s => port_readings (Rs s))
    (fun s d => accumulator_typing_env (Xs s) d) DA.typing_env
    prover T.Need_meet dacc arg_ty x tenv s.

(* At the machine of the text, the start condition over a machine is
   equivalent to [unary_arith_start]. *)
Definition port_unary_arith_start_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (A : Type)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (s : ocaml_state),
    port_unary_arith_start St Rs Xs prover dacc arg_ty x tenv s
    <-> unary_arith_start St Rs Xs prover dacc arg_ty x tenv s.

(* At the machine of the text, [gprover_keeps] is equivalent to
   [prover_keeps]. *)
Definition port_prover_keeps_iff_statement : Prop :=
  forall (St : states) (cs : dcode)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs))),
    gprover_keeps opaque0 El_o0 opaque1 El_o1 port_machine St
      (dcode_of T.Typing_env.t) (dcode_of T.t)
      (c_opaque1 o_Flambda2_types__meet_shortcut cs) prover
    <-> prover_keeps St cs prover.

(* A prover that is a call of the list of record keeps the states of
   record. *)
Definition prover_keeps_of_list_statement : Prop :=
  forall (starts : run_start -> Prop) (cs : dcode)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs))),
    list_of_record
      (mk_call _ _ (fun p : T.Typing_env.t * T.t => prover (F p) (S p))) ->
    prover_keeps (record_states starts) cs prover.
