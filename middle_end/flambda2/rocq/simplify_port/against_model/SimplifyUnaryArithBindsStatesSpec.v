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

(* THE UNIT unary-arith-binds, ON THE KIT OF CODES, BASE 5: the shared
   function [Unary_int_arith.simplify] of the unary primitives
   (Simplify_unary_primitive.v 465 to 506), IN ITS BRANCH OF
   [Need_meet] (the prover of its numbers answers [Need_meet]), IN THE
   FORM OF THE STATES, with ITS COMPANION (the text keeps the states)
   and ITS JOINT EXAMPLE (SimplifyUnaryArithBindsJointExample.v).
   Scratch; a draft of a unit.

   WHAT THE THEOREM CONCLUDES, AND WHAT IT DOES NOT. On a return of the
   text in the branch of [Need_meet]: the result is a result of the
   term given ([port_result_is]), its accumulator has a type for the
   bound variable at the state after, and that type reads as the
   model's unknown type of the kind of the module. NOTHING ELSE: not
   [result_binds] (that the [Let] that the accumulator answers
   follows), nothing of a [Let], nothing of the flag of the result
   ([does_not_reify]); these need the theorem of the binding over codes
   (the first writer's binding-codes-4) and come in a second
   statement. THE BRANCHES OF [Known_result] AND OF [Invalid] ARE
   OUTSIDE THIS UNIT (the branch of [Invalid] is the unit
   unary-arith-invalid, SimplifyUnaryArithInvalidStatesSpec.v).
   THE FLAG OF REIFICATION: by the source, this branch makes its result
   with the flag false ([SPR.create_unknown] ends in [create
   original_term false dacc]: Simplify_primitive_result.v 91 to 95;
   simplify/simplify_primitive_result.ml 51 to 54); IF that result
   reaches the caller unchanged, the caller does not ask for
   reification here. Neither that nor the flag is proved here: the
   theorem concludes nothing of the flag.

   WHAT IS ASKED AT EVERY STATE: by the rule of 14:34, nothing of the
   seven of the page of the seven. THE LANDED [accumulator_reads] (two
   declared calls, [DA.denv] and [DE.typing_env], asked at every state
   and fuel) IS GONE from the unit, as in the first writer's
   binding-codes-5 (the lead's ruling of 14:50): the start and the
   claim of [SPR.create_unknown] read the accumulator as the typing
   environment of ITS TEXT ([accumulator_typing_env (Xs s) dacc], no
   call), and the law [accumulator_follows] is no longer taken. The
   claims of a call are asked from the states with [ok] that hold the
   inputs; the law that follows is of [stays] and a value held (no
   premise [ok]); the first part of the start is of the states with
   [ok] after the state of the call that hold the accumulator.

   WHAT THE TEXT DOES there: [DA.typing_env] of the accumulator; the
   prover of the module, of that environment and the type of the
   argument; at the answer [Need_meet], [K.Standard_int_or_float.to_kind]
   of the kind of the module, and [SPR.create_unknown] of the
   accumulator, the bound variable, that kind and the term.

   THE STATEMENT ([unary_arith_unknown_states_statement]): at the
   states of record, under WHAT ITS PROOF USES AND NOTHING MORE (the
   reviewer's point 3): one law of the states ([unary_arith_laws]: the
   type of a variable follows the states) and two claims
   ([unary_arith_claims]: [to_kind] and [create_unknown], the second
   with the accumulator read through its text), each a field of a
   larger group ([state_laws]; [kind_contracts_ok], [unary_makers_ok])
   which gives it ([state_laws_give_unary_arith_laws];
   [groups_give_unary_arith_claims], under the two shared claims of
   text of a value, [value_text_claims]); from a state with the
   start condition that holds the inputs, IF THE TEXT RETURNS, the
   conclusion above.
   - THE START CONDITION ([unary_arith_start]), of the state [s] of the
     call: AT EVERY STATE WITH [ok] AFTER [s] THAT HOLDS THE ACCUMULATOR,
     the typing environment of the text of the accumulator reads as
     [tenv] (the claim of [SPR.create_unknown] reads it at the state of
     its call; no law carries the text of an accumulator here: that
     would take the kit's laws of the readings of expressions); [tenv]
     is not bottom; the accumulator has no type for the variable at
     [s]; and THE NEST
     ([need_meet_answered_calls]): [DA.typing_env] asked from the
     states after [s], the prover from the states after the state at
     the end of that call, and it answers [Need_meet]. THE NEST IS
     USED AT ONE PLACE: it chooses the branch of [Need_meet]; each of
     its two levels is taken at the state where the call before ended,
     which is its anchor.
   - The prover is an ARGUMENT of the function: a premise says that it
     KEEPS THE STATES ([prover_keeps], on every environment and type).
     ITS FORM OVER A MACHINE IS [gprover_keeps], and the two are proved
     EQUIVALENT at the machine of the text ([port_prover_keeps_iff]):
     the joint Example proves [gprover_keeps] of its prover. A prover
     that is a call of the list of record has it, one way
     ([prover_keeps_of_list]); each instance's prover is one. It
     claims nothing of the compiler.
   - The types of the numbers and of their sets are the [dEl] of two
     codes ([cn], [cs]), as a type variable of a statement over codes
     is.
   - EVERY PREMISE has its form over a machine with the instance at the
     machine of the text proved equivalent to it: [unary_arith_laws]
     ([port_unary_arith_laws_iff]), [unary_arith_claims]
     ([port_unary_arith_claims_iff]), [prover_keeps]
     ([port_prover_keeps_iff]), the start ([port_unary_arith_start_iff]);
     the joint Example proves the forms over a machine
     ([gunary_arith_laws], [gunary_arith_claims], [gprover_keeps],
     [gunary_arith_start]) together on one toy.

   THE COMPANION ([unary_arith_keeps_statement]): at the states of
   record, from a state that holds the inputs and after which the nest
   holds, if the text returns, the state after is of the record, holds
   what the start held, comes after it, and holds the result. Its one
   premise beyond the nest is [prover_keeps]. No claim, no reading and
   no law of the states is in it.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Bound_var Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Simple
  Simplify_primitive_result.
From SimplifyPortAgainstModel Require Export SimplifyUnaryGroupsStatesSpec
  SimplifyStateLawsSpec SimplifyReachedSpec SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyUnaryArithBindsMachineSpec
  SimplifyUnaryArithPremisesStatesSpec.
Import ListNotations.

Module U := SimplifyPort.Simplify_unary_primitive.

(* ======================================================================== *)
(* 1. The start condition                                                   *)
(* ======================================================================== *)

(* THE START CONDITION, of the state [s] of the call of the text: what
   reads there, and the nest, asked from the states after [s]. *)
Definition unary_arith_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    {A : Type} (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (s : ocaml_state) : Prop :=
  (forall s' : ocaml_state,
     ok St s' -> stays St s s' -> held St s' dacc ->
     env_reads (Rs s') (accumulator_typing_env (Xs s') dacc) tenv)
  /\ Typing_env.is_bottom tenv = false
  /\ type_of_variable (Rs s) dacc x = None
  /\ need_meet_answered_calls St prover dacc arg_ty s.

(* THE PROVER KEEPS THE STATES, on every typing environment and type. *)
Definition prover_keeps (St : states) (cs : dcode)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    : Prop :=
  forall (te : T.Typing_env.t) (ty : T.t),
    call_keeps St (te, ty) (prover te ty).

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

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

(* THE START CONDITION over a machine, at the machine of the text, the
   codes of the declared types and the readings of each state. *)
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

Definition port_unary_arith_start_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (A : Type)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (s : ocaml_state),
    port_unary_arith_start St Rs Xs prover dacc arg_ty x tenv s
    <-> unary_arith_start St Rs Xs prover dacc arg_ty x tenv s.

(* THE PREMISE THAT THE PROVER KEEPS THE STATES IS ITS FORM OVER A
   MACHINE at the machine of the text: an equivalence. *)
Definition port_prover_keeps_iff_statement : Prop :=
  forall (St : states) (cs : dcode)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs))),
    gprover_keeps opaque0 El_o0 opaque1 El_o1 port_machine St
      (dcode_of T.Typing_env.t) (dcode_of T.t)
      (c_opaque1 o_Flambda2_types__meet_shortcut cs) prover
    <-> prover_keeps St cs prover.

(* A PROVER THAT IS A CALL OF THE LIST OF RECORD KEEPS THE STATES OF
   RECORD (one way: a call that keeps need not be in the list). *)
Definition prover_keeps_of_list_statement : Prop :=
  forall (starts : run_start -> Prop) (cs : dcode)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs))),
    list_of_record
      (mk_call _ _ (fun p : T.Typing_env.t * T.t => prover (F p) (S p))) ->
    prover_keeps (record_states starts) cs prover.
