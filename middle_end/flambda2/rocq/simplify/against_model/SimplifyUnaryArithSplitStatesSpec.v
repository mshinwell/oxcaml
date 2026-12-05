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

(* The statements here are about [Unary_int_arith.simplify]
   (Simplify_unary_primitive.v, lines 465 to 506) in the form of the states:
   in section 2 for the function, with a premise that maps its kind to an
   integer kind [kind_m] of the model, and in section 3 for each of the seven
   integer modules at a fixed kind of the model, with a premise that the
   module declares the matching kind of the compiler. Each restates one of
   these statements of the tree, at the readings of the state after the call:
   - [unary_int_arith_cases_statement] (SimplifyUnaryBindsSpec.v): whatever
     the prover answers, a result satisfies [cases_answer];
   - [unary_int_arith_correct_statement] (SimplifyUnaryKindsSpec.v): whatever
     the prover answers, a result satisfies [correct_answer];
   - [unary_int_arith_unknown_statement] (SimplifyUnaryKindsSpec.v): where the
     prover answers [Need_meet], a result is right ([result_correct]).
   The proofs are in SimplifyUnaryArithSplitStatesProofs.v. README.md explains
   the terms reading, contract, form of the states and list of record.

   All the statements take [term_is_prim]. Those of the unknown case take the
   premises of [unary_arith_unknown_states_statement]
   (SimplifyUnaryArithBindsStatesSpec.v), which include that the prover
   answers [Need_meet] and, for the function only, [prover_keeps]. Those of
   correctness take the same premises except the one on [Need_meet]; those of
   the cases take those of SimplifyUnaryArithBindsFixedKindsStatesSpec.v
   except that one too. Both add [invalid_maker], [result_maker] and, for the
   function only, [known_keeps]. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Debuginfo.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Export
  SimplifyUnaryArithBindsFixedKindsStatesSpec SimplifyMakersStatesSpec.
From SimplifyAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryPrimitivesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premises and the conclusions                                      *)
(* ======================================================================== *)

(* The term is a primitive. This premise does not depend on the state. *)
(* CR-someday mshinwell: The statements leave out calls in which [term] is
   not a primitive. *)
Definition term_is_prim (term : Named.t) : Prop :=
  exists (prim : P.t) (dbg : Simplify.decl.Debuginfo.t),
    term = Simplify.decl.Flambda.Prim prim dbg.

(* The calls of the branch where the prover answers [Known_result], which
   are arguments of the function, keep the states: [is_empty], the map by
   [swap_byte_endianness] and by [not_], and [these], each on a set. *)
Definition known_keeps (St : states) (cn cs : dcode)
    (is_empty : dEl cs -> M bool)
    (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
    (swap_byte_endianness not_ : dEl cn -> M (dEl cn))
    (these : dEl cs -> M T.t) : Prop :=
  (forall set : dEl cs, call_keeps St set (is_empty set))
  /\ (forall set : dEl cs, call_keeps St set (map swap_byte_endianness set))
  /\ (forall set : dEl cs, call_keeps St set (map not_ set))
  /\ (forall set : dEl cs, call_keeps St set (these set)).

(* An unproved claim: from a state with [ok] that holds its inputs, if
   [SPR.create] returns, its result is made of the term and the accumulator
   given ([result_made_of]). *)
Record result_maker (St : states) : Prop := {
  (* The evidence is that of [make_result_ok] (SimplifyMakersStatesSpec.v):
     simplify/simplify_primitive_result.ml lines 27 to 33 and
     simplified_named.ml lines 38 to 61. *)
  rm_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* The start of the statements of correctness, at the state [s] of the
   call: [unary_arith_start] (SimplifyUnaryArithBindsStatesSpec.v) without
   its premise that the prover answers [Need_meet]. *)
Definition split_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (dacc : DA.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (s : ocaml_state) : Prop :=
  (forall s' : ocaml_state,
     ok St s' -> stays St s s' -> held St s' dacc ->
     env_reads (Rs s') (accumulator_typing_env (Xs s') dacc) tenv)
  (* CR-someday mshinwell: This start leaves out the runs where [tenv] is
     bottom, and those where the reading already gives [x] a type in
     [dacc]. *)
  /\ Typing_env.is_bottom tenv = false
  /\ type_of_variable (Rs s) dacc x = None.

(* The start of the statements of the cases: [need_meet_binds_start]
   (SimplifyUnaryArithBindsFullStatesSpec.v) without its premise that the
   prover answers [Need_meet]. *)
Definition cases_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (dacc : DA.t) (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (x_m : variable) (d : named) (s : ocaml_state) : Prop :=
  (forall s' : ocaml_state,
     ok St s' -> stays St s s' -> held St s' dacc ->
     env_reads (Rs s') (accumulator_typing_env (Xs s') dacc) tenv)
  /\ (forall s' : ocaml_state,
        ok St s' -> stays St s s' -> held St s' term ->
        term_reads_as (Rs s') term d)
  /\ bound_variable_reads_after St Vs s x x_m.

(* The conclusion of [unary_int_arith_correct_statement]. [result_correct]
   says that the result has a reading as a decision that is right for [d]. *)
Definition correct_answer (R : readings) (term : Named.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (d : named) (r : SPR.t) : Prop :=
  SimplifyUnaryPrimitivesSpec.result_correct R term x tenv d r
  \/ SimplifyUnaryKindsSpec.computed_type_not_read term r
  \/ SimplifyUnaryKindsSpec.invalid_not_shown r.

(* The conclusion of [unary_int_arith_cases_statement], with
   [result_binds_states]: [result_binds] with the typing environment of the
   accumulator given by [accumulator_typing_env]. *)
Definition cases_answer
    (good good' : Typing_env.t -> static_env -> env -> Prop) (R : readings)
    (X : expr_readings) (x_m : variable) (kind : flambda_kind)
    (tenv : Typing_env.t) (term : Named.t) (d : named) (r : SPR.t) : Prop :=
  (result_binds_states good good' R X x_m kind tenv d r
   /\ SimplifyResultBindsSpec.does_not_reify r)
  \/ SimplifyUnaryKindsSpec.computed_type_not_read term r
  \/ SimplifyUnaryKindsSpec.invalid_not_shown r.

(* ======================================================================== *)
(* 2. The function, at the fixed kind                                       *)
(* ======================================================================== *)

(* The theorem [unary_int_arith_unknown] (SimplifyUnaryKindsProofs.v), in
   the form of the states. *)
Definition unary_arith_unknown_fixed_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_arith_laws (record_states starts) Rs ->
    unary_arith_claims (record_states starts) Rs Xs ->
    forall (cn cs : dcode) (is_empty : dEl cs -> M bool)
      (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
      (swap_byte_endianness not_ : dEl cn -> M (dEl cn))
      (kind : K.Standard_int_or_float.t)
      (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
      (these : dEl cs -> M T.t) (kind_m : standard_int)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg_m : simple),
      (* CR-someday mshinwell: This statement and the two after it leave out
         calls with a float kind: [standard_int_of_int_or_float] gives [None]
         for both float kinds. *)
      standard_int_of_int_or_float kind = Some kind_m ->
      let d := SimplifyUnaryKindsSpec.unary_term (arith_u kind_m op) arg_m in
      prover_keeps (record_states starts) cs prover ->
      term_is_prim term ->
      if_returns_okp (record_states starts)
        (unary_arith_start (record_states starts) Rs Xs prover dacc arg_ty x
           tenv)
        (dacc, term, arg_ty, x, kind)
        (U.Unary_int_arith.simplify is_empty map swap_byte_endianness not_
           kind prover these op dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r).

(* The theorem [unary_int_arith_correct] (SimplifyUnaryKindsProofs.v), in
   the form of the states. *)
Definition unary_arith_correct_fixed_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_arith_laws (record_states starts) Rs ->
    unary_arith_claims (record_states starts) Rs Xs ->
    invalid_maker (record_states starts) ->
    result_maker (record_states starts) ->
    forall (cn cs : dcode) (is_empty : dEl cs -> M bool)
      (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
      (swap_byte_endianness not_ : dEl cn -> M (dEl cn))
      (kind : K.Standard_int_or_float.t)
      (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
      (these : dEl cs -> M T.t) (kind_m : standard_int)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg_m : simple),
      standard_int_of_int_or_float kind = Some kind_m ->
      let d := SimplifyUnaryKindsSpec.unary_term (arith_u kind_m op) arg_m in
      prover_keeps (record_states starts) cs prover ->
      known_keeps (record_states starts) cn cs is_empty map
        swap_byte_endianness not_ these ->
      term_is_prim term ->
      if_returns_okp (record_states starts)
        (split_start (record_states starts) Rs Xs dacc x tenv)
        (dacc, term, arg_ty, x, kind)
        (U.Unary_int_arith.simplify is_empty map swap_byte_endianness not_
           kind prover these op dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' => correct_answer (Rs s') term x tenv d r).

(* The theorem [unary_int_arith_cases] (SimplifyUnaryBindsProofs.v), in the
   form of the states. *)
(* CR-someday mshinwell: [unary_arith_cases_fixed_statement] has no form
   over a machine in this file, no equivalence with one, and no example of
   its premises over a machine holding together. *)
Definition unary_arith_cases_fixed_statement : Prop :=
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
    need_meet_binds_claims (record_states starts) Rs ->
    invalid_maker (record_states starts) ->
    result_maker (record_states starts) ->
    forall (cn cs : dcode) (is_empty : dEl cs -> M bool)
      (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
      (swap_byte_endianness not_ : dEl cn -> M (dEl cn))
      (kind : K.Standard_int_or_float.t)
      (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
      (these : dEl cs -> M T.t) (kind_m : standard_int)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (tenv : Typing_env.t) (x_m : variable) (arg_m : simple),
      standard_int_of_int_or_float kind = Some kind_m ->
      let u := arith_u kind_m op in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      prover_keeps (record_states starts) cs prover ->
      known_keeps (record_states starts) cn cs is_empty map
        swap_byte_endianness not_ these ->
      term_is_prim term ->
      binding_model_premises good good' tenv x_m
        (FlambdaTypeGrammar.unknown (SimplifyUnaryBindsSpec.unary_kind u)) d ->
      if_returns_okp (record_states starts)
        (cases_start (record_states starts) Rs Xs Vs dacc term x tenv x_m d)
        (dacc, term, arg_ty, x, kind)
        (U.Unary_int_arith.simplify is_empty map swap_byte_endianness not_
           kind prover these op dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           cases_answer good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv term d r).

(* ======================================================================== *)
(* 3. The seven modules, at their fixed kinds                               *)
(* ======================================================================== *)

(* The statements of section 2 for one module, given its model kind
   [kind_m], prover and instance [simplify], without [prover_keeps] and
   [known_keeps], which follow from the list of record
   (SimplifyUnaryArithSplitListedLemmas.v). *)
Definition unknown_fixed_states (cs : dcode) (kind_m : standard_int)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (simplify :
       P.unary_int_arith_op -> DA.t -> Named.t -> Simple.t -> T.t ->
       Bound_var.t -> M SPR.t) : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_arith_laws (record_states starts) Rs ->
    unary_arith_claims (record_states starts) Rs Xs ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg_m : simple),
      let d := SimplifyUnaryKindsSpec.unary_term (arith_u kind_m op) arg_m in
      term_is_prim term ->
      if_returns_okp (record_states starts)
        (unary_arith_start (record_states starts) Rs Xs prover dacc arg_ty x
           tenv)
        (dacc, term, arg_ty, x)
        (simplify op dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r).

Definition correct_fixed_states (cs : dcode) (kind_m : standard_int)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (simplify :
       P.unary_int_arith_op -> DA.t -> Named.t -> Simple.t -> T.t ->
       Bound_var.t -> M SPR.t) : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_arith_laws (record_states starts) Rs ->
    unary_arith_claims (record_states starts) Rs Xs ->
    invalid_maker (record_states starts) ->
    result_maker (record_states starts) ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg_m : simple),
      let d := SimplifyUnaryKindsSpec.unary_term (arith_u kind_m op) arg_m in
      term_is_prim term ->
      if_returns_okp (record_states starts)
        (split_start (record_states starts) Rs Xs dacc x tenv)
        (dacc, term, arg_ty, x)
        (simplify op dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' => correct_answer (Rs s') term x tenv d r).

Definition cases_fixed_states (cs : dcode) (kind_m : standard_int)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (simplify :
       P.unary_int_arith_op -> DA.t -> Named.t -> Simple.t -> T.t ->
       Bound_var.t -> M SPR.t) : Prop :=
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
    need_meet_binds_claims (record_states starts) Rs ->
    invalid_maker (record_states starts) ->
    result_maker (record_states starts) ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (tenv : Typing_env.t) (x_m : variable) (arg_m : simple),
      let u := arith_u kind_m op in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      term_is_prim term ->
      binding_model_premises good good' tenv x_m
        (FlambdaTypeGrammar.unknown (SimplifyUnaryBindsSpec.unary_kind u)) d ->
      if_returns_okp (record_states starts)
        (cases_start (record_states starts) Rs Xs Vs dacc term x tenv x_m d)
        (dacc, term, arg_ty, x)
        (simplify op dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           cases_answer good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv term d r).

(* Each statement below takes one more premise, which does not depend on the
   state: an equation that fixes the kind that its module declares
   ([standard_int_or_float_kind]), as in
   SimplifyUnaryArithBindsFixedKindsStatesSpec.v. It then states one of the
   three forms above at that kind, as one theorem of the tree states it. *)

(* The theorem [int_arith_tagged_cases] (SimplifyUnaryBindsProofs.v). *)
Definition int_arith_tagged_cases_fixed_statement : Prop :=
  NAI.For_tagged_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Tagged_immediate ->
  cases_fixed_states (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    Standard_tagged_immediate NAI.For_tagged_immediates.unboxed_prover
    U.Unary_int_arith_tagged_immediate.simplify.

(* The theorem [int_arith_naked_imm_cases] (SimplifyUnaryBindsProofs.v). *)
Definition int_arith_naked_imm_cases_fixed_statement : Prop :=
  NAI.For_naked_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_immediate ->
  cases_fixed_states (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    Standard_naked_immediate NAI.For_naked_immediates.unboxed_prover
    U.Unary_int_arith_naked_immediate.simplify.

(* The theorem [int_arith_int8_cases] (SimplifyUnaryBindsProofs.v). *)
Definition int_arith_int8_cases_fixed_statement : Prop :=
  NAI.For_int8s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int8 ->
  cases_fixed_states (dcode_of NAI.For_int8s.Num.Set_.t)
    Standard_naked_int8 NAI.For_int8s.unboxed_prover
    U.Unary_int_arith_naked_int8.simplify.

(* The theorem [int_arith_int16_cases] (SimplifyUnaryBindsProofs.v). *)
Definition int_arith_int16_cases_fixed_statement : Prop :=
  NAI.For_int16s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int16 ->
  cases_fixed_states (dcode_of NAI.For_int16s.Num.Set_.t)
    Standard_naked_int16 NAI.For_int16s.unboxed_prover
    U.Unary_int_arith_naked_int16.simplify.

(* The theorem [int_arith_int32_cases] (SimplifyUnaryBindsProofs.v). *)
Definition int_arith_int32_cases_fixed_statement : Prop :=
  NAI.For_int32s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int32 ->
  cases_fixed_states (dcode_of NAI.For_int32s.Num.Set_.t)
    Standard_naked_int32 NAI.For_int32s.unboxed_prover
    U.Unary_int_arith_naked_int32.simplify.

(* The theorem [int_arith_int64_cases] (SimplifyUnaryBindsProofs.v). *)
Definition int_arith_int64_cases_fixed_statement : Prop :=
  NAI.For_int64s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int64 ->
  cases_fixed_states (dcode_of NAI.For_int64s.Num.Set_.t)
    Standard_naked_int64 NAI.For_int64s.unboxed_prover
    U.Unary_int_arith_naked_int64.simplify.

(* The theorem [int_arith_nativeint_cases] (SimplifyUnaryBindsProofs.v). *)
Definition int_arith_nativeint_cases_fixed_statement : Prop :=
  NAI.For_nativeints.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_nativeint ->
  cases_fixed_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    Standard_naked_nativeint NAI.For_nativeints.unboxed_prover
    U.Unary_int_arith_naked_nativeint.simplify.

(* The theorem [int_arith_tagged_correct] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_tagged_correct_fixed_statement : Prop :=
  NAI.For_tagged_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Tagged_immediate ->
  correct_fixed_states (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    Standard_tagged_immediate NAI.For_tagged_immediates.unboxed_prover
    U.Unary_int_arith_tagged_immediate.simplify.

(* The theorem [int_arith_naked_imm_correct] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_naked_imm_correct_fixed_statement : Prop :=
  NAI.For_naked_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_immediate ->
  correct_fixed_states (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    Standard_naked_immediate NAI.For_naked_immediates.unboxed_prover
    U.Unary_int_arith_naked_immediate.simplify.

(* The theorem [int_arith_int8_correct] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int8_correct_fixed_statement : Prop :=
  NAI.For_int8s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int8 ->
  correct_fixed_states (dcode_of NAI.For_int8s.Num.Set_.t)
    Standard_naked_int8 NAI.For_int8s.unboxed_prover
    U.Unary_int_arith_naked_int8.simplify.

(* The theorem [int_arith_int16_correct] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int16_correct_fixed_statement : Prop :=
  NAI.For_int16s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int16 ->
  correct_fixed_states (dcode_of NAI.For_int16s.Num.Set_.t)
    Standard_naked_int16 NAI.For_int16s.unboxed_prover
    U.Unary_int_arith_naked_int16.simplify.

(* The theorem [int_arith_int32_correct] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int32_correct_fixed_statement : Prop :=
  NAI.For_int32s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int32 ->
  correct_fixed_states (dcode_of NAI.For_int32s.Num.Set_.t)
    Standard_naked_int32 NAI.For_int32s.unboxed_prover
    U.Unary_int_arith_naked_int32.simplify.

(* The theorem [int_arith_int64_correct] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int64_correct_fixed_statement : Prop :=
  NAI.For_int64s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int64 ->
  correct_fixed_states (dcode_of NAI.For_int64s.Num.Set_.t)
    Standard_naked_int64 NAI.For_int64s.unboxed_prover
    U.Unary_int_arith_naked_int64.simplify.

(* The theorem [int_arith_nativeint_correct] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_nativeint_correct_fixed_statement : Prop :=
  NAI.For_nativeints.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_nativeint ->
  correct_fixed_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    Standard_naked_nativeint NAI.For_nativeints.unboxed_prover
    U.Unary_int_arith_naked_nativeint.simplify.

(* The theorem [int_arith_tagged_unknown] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_tagged_unknown_fixed_statement : Prop :=
  NAI.For_tagged_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Tagged_immediate ->
  unknown_fixed_states (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    Standard_tagged_immediate NAI.For_tagged_immediates.unboxed_prover
    U.Unary_int_arith_tagged_immediate.simplify.

(* The theorem [int_arith_naked_imm_unknown] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_naked_imm_unknown_fixed_statement : Prop :=
  NAI.For_naked_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_immediate ->
  unknown_fixed_states (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    Standard_naked_immediate NAI.For_naked_immediates.unboxed_prover
    U.Unary_int_arith_naked_immediate.simplify.

(* The theorem [int_arith_int8_unknown] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int8_unknown_fixed_statement : Prop :=
  NAI.For_int8s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int8 ->
  unknown_fixed_states (dcode_of NAI.For_int8s.Num.Set_.t)
    Standard_naked_int8 NAI.For_int8s.unboxed_prover
    U.Unary_int_arith_naked_int8.simplify.

(* The theorem [int_arith_int16_unknown] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int16_unknown_fixed_statement : Prop :=
  NAI.For_int16s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int16 ->
  unknown_fixed_states (dcode_of NAI.For_int16s.Num.Set_.t)
    Standard_naked_int16 NAI.For_int16s.unboxed_prover
    U.Unary_int_arith_naked_int16.simplify.

(* The theorem [int_arith_int32_unknown] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int32_unknown_fixed_statement : Prop :=
  NAI.For_int32s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int32 ->
  unknown_fixed_states (dcode_of NAI.For_int32s.Num.Set_.t)
    Standard_naked_int32 NAI.For_int32s.unboxed_prover
    U.Unary_int_arith_naked_int32.simplify.

(* The theorem [int_arith_int64_unknown] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int64_unknown_fixed_statement : Prop :=
  NAI.For_int64s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int64 ->
  unknown_fixed_states (dcode_of NAI.For_int64s.Num.Set_.t)
    Standard_naked_int64 NAI.For_int64s.unboxed_prover
    U.Unary_int_arith_naked_int64.simplify.

(* The theorem [int_arith_nativeint_unknown] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_nativeint_unknown_fixed_statement : Prop :=
  NAI.For_nativeints.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_nativeint ->
  unknown_fixed_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    Standard_naked_nativeint NAI.For_nativeints.unboxed_prover
    U.Unary_int_arith_naked_nativeint.simplify.
