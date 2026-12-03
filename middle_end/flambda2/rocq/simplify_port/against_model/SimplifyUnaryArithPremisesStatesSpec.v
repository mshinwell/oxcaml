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

(* THE PREMISES THAT THE PROOFS OF THE TWO UNITS OF THE UNARY
   ARITHMETIC USE, AND ONLY THOSE, IN THE FORM OF THE STATES, with
   their instances over a machine
   (SimplifyUnaryArithPremisesMachineSpec.v) and what ties them (a
   theorem takes what its proof uses). The two units are those of
   SimplifyUnaryArithBindsStatesSpec.v and of
   SimplifyUnaryArithInvalidStatesSpec.v.
   1. [unary_arith_laws]: one law of [state_laws] ([variable_follows]
      of [follows]).
   2. [unary_arith_claims]: two claims, [to_kind_ok] of
      [kind_contracts_ok] and [unknown_ok] of [unary_makers_ok], THE
      SECOND RESTATED: its accumulator is
      read as the typing environment of the text of the accumulator
      ([accumulator_typing_env], no call), not by the landed
      [accumulator_reads]. [unary_makers_ok] gives it under the two
      shared claims of text of a value ([value_text_claims] of
      SimplifyValueTextsStatesSpec.v, by the lemma
      [text_env_gives_accumulator] of SimplifyValueTextsStatesProofs.v).
   3. [invalid_maker]: [make_invalid_ok] of [makers_claims].
   4. [tagged_invalid_prover]: [prover_invalid_ok] of [provers_claims].
   Each field has the text of the field of which it is a copy (but the
   second claim, restated as above) and a comment that names that
   field for its evidence. THE STATEMENTS (proved in
   SimplifyUnaryArithPremisesStatesProofs.v): each instance over a
   machine at the machine of the text is its form of the states (an
   equivalence); THE LARGER GROUP GIVES EACH (one way).
   WHAT IS ASKED AT EVERY STATE: no claim of a call (the landed
   [accumulator_reads] is in no group of this file). Each claim of a
   call is asked from the states with [ok] that hold its inputs; the
   law that follows ([ual_variable_follows]) is
   asked of every two states in [stays] of which the first holds the
   value, WITH NO PREMISE [ok].

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_var Downwards_acc Flambda
  Flambda2_types Flambda_kind Number_adjuncts Simple
  Simplify_primitive_result.
From SimplifyPortAgainstModel Require Export SimplifyMakersStatesSpec
  SimplifyValueTextsStatesSpec SimplifyUnaryGroupsStatesSpec
  SimplifyStateLawsSpec SimplifyUnaryArithPremisesMachineSpec.

(* ======================================================================== *)
(* 1. The four groups, in the form of the states                            *)
(* ======================================================================== *)

Record unary_arith_laws (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  ual_variable_follows :
    forall (s s' : ocaml_state) (dacc : DA.t) (x : Bound_var.t),
      stays St s s' -> held St s (dacc, x) ->
      type_of_variable (Rs s') dacc x = type_of_variable (Rs s) dacc x
}.

Record unary_arith_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  (* ASSUMED. The evidence of [to_kind_ok]. *)
  uac_to_kind :
    forall k : K.Standard_int_or_float.t,
      if_returns_ok St k (K.Standard_int_or_float.to_kind k)
        (fun _ kind _ => kind_of_compiler kind = kind_of_int_or_float k);
  (* ASSUMED. The evidence of [unknown_ok]; the accumulator is read as
     the typing environment of its text. *)
  uac_unknown :
    forall (dacc : DA.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (x : Bound_var.t) (k : K.t) (term : Named.t),
      if_returns_ok St (dacc, x, term) (SPR.create_unknown dacc x k term)
        (fun s r s' =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
           FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
           type_of_variable (Rs s) dacc x = None ->
           exists (dacc' : DA.t) (ty : T.t),
             port_result_is r term dacc'
             /\ type_of_variable (Rs s') dacc' x = Some ty
             /\ type_reads (Rs s') ty
                  (FlambdaTypeGrammar.unknown (kind_of_compiler k)))
}.

Record invalid_maker (St : states) : Prop := {
  (* ASSUMED. The evidence of [make_invalid_ok]. *)
  im_make_invalid :
    forall dacc : DA.t,
      if_returns_ok St dacc (SPR.create_invalid dacc)
        (fun _ r _ => is_invalid_result r)
}.

Record tagged_invalid_prover (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* ASSUMED. The evidence of [prover_invalid_ok]. *)
  tip_prover_invalid :
    forall (te : T.Typing_env.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      if_returns_ok St (te, ty)
        (SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
           .unboxed_prover te ty)
        (fun s answer _ =>
           env_reads (Rs s) te tenv ->
           type_reads (Rs s) ty ty_m ->
           FlambdaProversSpec.well_formed_input tenv ty_m ->
           answer = T.Invalid ->
           forall i : Z, ~ possible_tagged_immediate tenv ty_m i)
}.

(* ======================================================================== *)
(* 2. The instances over a machine, at the machine of the text             *)
(* ======================================================================== *)

Definition port_unary_arith_laws (St : states) (Rs : ocaml_state -> readings)
    : Prop :=
  gunary_arith_laws opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t)
    (fun s => port_readings (Rs s)).

Definition port_unary_arith_claims (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    : Prop :=
  gunary_arith_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of K.Standard_int_or_float.t) (dcode_of T.t) (dcode_of DA.t)
    (dcode_of Bound_var.t) (dcode_of Named.t)
    (fun s => port_readings (Rs s)) kind_of_compiler kind_of_int_or_float
    (fun s d => accumulator_typing_env (Xs s) d) port_result_is
    K.Standard_int_or_float.to_kind SPR.create_unknown.

Definition port_invalid_maker (St : states) : Prop :=
  ginvalid_maker opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) is_invalid_result SPR.create_invalid.

Definition port_tagged_invalid_prover (St : states)
    (Rs : ocaml_state -> readings) : Prop :=
  gtagged_invalid_prover opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) (@T.Invalid Num.Set_.t)
    SimplifyPort.decl.Number_adjuncts.For_tagged_immediates.unboxed_prover.

Definition port_unary_arith_laws_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_unary_arith_laws St Rs <-> unary_arith_laws St Rs.

Definition port_unary_arith_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    port_unary_arith_claims St Rs Xs <-> unary_arith_claims St Rs Xs.

Definition port_invalid_maker_iff_statement : Prop :=
  forall St : states, port_invalid_maker St <-> invalid_maker St.

Definition port_tagged_invalid_prover_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_tagged_invalid_prover St Rs <-> tagged_invalid_prover St Rs.

(* ======================================================================== *)
(* 3. The larger groups give each                                           *)
(* ======================================================================== *)

Definition state_laws_give_unary_arith_laws_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view Simple.t SimplifyPort.decl.Int_ids.Const.Descr.t)
    (cr : SimplifyPort.decl.Int_ids.Const.Descr.t -> FlambdaModel.const ->
          Prop)
    (N : Type) (tn : table_view Simple.t N)
    (nr : N -> FlambdaModel.variable -> Prop),
    state_laws St Rs tc cr tn nr T.alias_type_of -> unary_arith_laws St Rs.

Definition groups_give_unary_arith_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    kind_contracts_ok St Rs -> unary_makers_ok St Rs ->
    unary_arith_claims St Rs Xs.

Definition makers_give_invalid_maker_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    makers_claims St Rs Xs -> invalid_maker St.

Definition provers_give_tagged_invalid_prover_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    provers_claims St Rs -> tagged_invalid_prover St Rs.
