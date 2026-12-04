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

(* THE THREE ANSWERS OF THE PROVER OF [Unary_int_arith.simplify]
   (Simplify_unary_primitive.v 465 to 506), IN THE FORM OF THE STATES:
   the landed statements of the cases, of the right decision and of the
   right decision where the prover knows nothing, at the function and at the
   seven modules of the integers, AT THEIR FIXED MODEL KINDS. The proofs are
   in SimplifyUnaryArithSplitStatesProofs.v, the facts of the list at the
   seven modules in SimplifyUnaryArithSplitListedLemmas.v.

   WHICH LANDED STATEMENTS:
   - SimplifyUnaryBindsSpec.v [unary_int_arith_cases_statement] and
     [int_arith_{tagged,naked_imm,int8,int16,int32,int64,nativeint}_cases_
     statement] -> [unary_arith_cases_fixed_statement] and the seven
     [int_arith_*_cases_fixed_statement];
   - SimplifyUnaryKindsSpec.v [unary_int_arith_correct_statement] and the
     seven [int_arith_*_correct_statement] -> [unary_arith_correct_fixed_
     statement] and the seven [int_arith_*_correct_fixed_statement];
   - SimplifyUnaryKindsSpec.v [unary_int_arith_unknown_statement] and the
     seven [int_arith_*_unknown_statement] -> [unary_arith_unknown_fixed_
     statement] and the seven [int_arith_*_unknown_fixed_statement].
   Each conclusion has every part of the landed one, at the landed fixed
   kind and with the landed [d] ([unary_term u arg_m]), read at the state
   after; for the cases, [result_binds] with the accumulator read through
   its text ([result_binds_states]), as the eight bridges of
   SimplifyUnaryArithBindsFixedKindsStatesSpec.v (THE BRIDGES below).

   THE GROUPS ARE NARROWED, as for THE BRIDGES: NO LANDED GROUP IS TAKEN
   WHOLE. LEFT OUT, of the landed [unary_makers]
   (SimplifyUnaryContractsSpec.v), [add_variable_no_singleton_answer]: it
   does NOT hold of the compiler under a reading that covers its witness
   (README.md of this folder, CLAIMS THAT DO NOT HOLD OF THE COMPILER:
   [T.tag_immediate] of an alias of the naked immediates that holds the
   tagged 0), and no landed proof of these statements uses it: in the branch
   of [Need_meet] the type added is the unknown type of a kind, which is no
   alias and shows no constant; the other branches add no type that is read.
   Left out too: every other field of [makers], [unary_makers] and
   [kind_contracts] that the proofs do not use.

   WHAT IS TAKEN, BY KIND OF STATEMENT.
   - UNKNOWN: exactly the premises of the statement of the branch of
     [Need_meet] ([unary_arith_unknown_states_statement],
     SimplifyUnaryArithBindsStatesSpec.v): [unary_arith_laws] (the type of a
     variable follows the states), [unary_arith_claims] ([to_kind];
     [SPR.create_unknown], where the text of the accumulator reads as an
     environment that is not bottom and the variable has no type, gives the
     variable a type that reads as the unknown type: the landed
     [make_unknown] of [unary_makers]), [prover_keeps] (of the function
     only) and its start [unary_arith_start] (the landed [kinds_premises]:
     the accumulator reads as [tenv], [tenv] not bottom, the variable fresh;
     and the nest that answers [Need_meet], the landed
     [need_meet_answered]); AND ONE MORE: [term_is_prim] below.
   - RIGHT: the same, less the nest (the landed statement has none), and
     MORE: [invalid_maker] (of SimplifyUnaryArithPremisesStatesSpec.v:
     [SPR.create_invalid] gives an Invalid result; the landed [make_invalid]
     of [makers]); [result_maker] below (the landed [make_result] of
     [makers]); and, OF THE FUNCTION ONLY, [known_keeps] below.
   - CASES: the premises of THE BRIDGES (the theorem of the binding's laws,
     claims of text and groups, [need_meet_binds_claims], [prover_keeps] of
     the function, [binding_model_premises] at the unknown type) with the
     start of THE BRIDGES LESS THE NEST ([cases_start] below), and MORE:
     [invalid_maker], [result_maker], [term_is_prim] and, of the function
     only, [known_keeps].

   THE PREMISES THAT THE BRIDGES DO NOT TAKE, and why each is needed:
   - [known_keeps] (of the function, NEW): in the branch of
     [Known_result] the text calls [is_empty] of the set, the map of the
     set by [swap_byte_endianness] or [not_], and [these]; the walk to
     [SPR.create] must keep the states through them. They are arguments
     of the function, as the prover is: a premise that they keep the
     states, like [prover_keeps]. It adds NO NUMERICAL SEMANTICS; the
     keeping of the endpoints is still an obligation about the
     operations given. At the seven modules it is not a premise: each
     is DERIVED from the list of record (decl/ calls
     [Num.Set_.is_empty] and [these_unboxed]; the fourteen map sites of
     [Unary_sites], SimplifyCallSites.v), by [known_keeps_*] of
     SimplifyUnaryArithSplitListedLemmas.v.
   - [result_maker] (NEW here; ASSUMED, the evidence of [make_result_ok]
     of SimplifyMakersStatesSpec.v: Read simplify/simplify_primitive_
     result.ml 27 to 33, simplified_named.ml 38 to 61): of [SPR.create].
   - [invalid_maker] (SimplifyUnaryArithPremisesStatesSpec.v, ASSUMED).
   - [term_is_prim]: the term is a primitive, a premise of no state. The
     landed statements have it from [kinds_inputs_read]
     ([kinds_term_is_prim], SimplifyUnaryKindsProofs.v 78); here the term
     is not read through the landed [kinds_term_reads].
   - In the branch of [Need_meet], RIGHT and UNKNOWN take
     [unary_arith_claims] (the readback of the type of the variable), which
     THE BRIDGES do not: they read the [Let] through the theorem of the
     binding instead.

   THE FORMS OVER A MACHINE of [known_keeps], [result_maker],
   [term_is_prim], [split_start] and [cases_start], with their equivalences,
   are NOT HERE, nor elsewhere in this tree: still owed, with a joint
   Example.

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
  SimplifyUnaryArithBindsFixedKindsStatesSpec SimplifyMakersStatesSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryPrimitivesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The new premises                                                      *)
(* ======================================================================== *)

(* THE TERM IS A PRIMITIVE (no state). *)
Definition term_is_prim (term : Named.t) : Prop :=
  exists (prim : P.t) (dbg : SimplifyPort.decl.Debuginfo.t),
    term = SimplifyPort.decl.Flambda.Prim prim dbg.

(* THE CALLS OF THE BRANCH OF [Known_result] KEEP THE STATES: [is_empty]
   of a set, the map of a set by each of the two operations, [these] of
   a set. Arguments of the function, as the prover. *)
Definition known_keeps (St : states) (cn cs : dcode)
    (is_empty : dEl cs -> M bool)
    (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
    (swap_byte_endianness not_ : dEl cn -> M (dEl cn))
    (these : dEl cs -> M T.t) : Prop :=
  (forall set : dEl cs, call_keeps St set (is_empty set))
  /\ (forall set : dEl cs, call_keeps St set (map swap_byte_endianness set))
  /\ (forall set : dEl cs, call_keeps St set (map not_ set))
  /\ (forall set : dEl cs, call_keeps St set (these set)).

(* [SPR.create]: a result made of the term and the accumulator given. *)
Record result_maker (St : states) : Prop := {
  (* ASSUMED. The evidence of [make_result_ok]. *)
  rm_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* THE START OF THE RIGHT DECISION, of the state [s] of the call: that of
   [unary_arith_start] (SimplifyUnaryArithBindsStatesSpec.v) LESS THE NEST. *)
Definition split_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (dacc : DA.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (s : ocaml_state) : Prop :=
  (forall s' : ocaml_state,
     ok St s' -> stays St s s' -> held St s' dacc ->
     env_reads (Rs s') (accumulator_typing_env (Xs s') dacc) tenv)
  /\ Typing_env.is_bottom tenv = false
  /\ type_of_variable (Rs s) dacc x = None.

(* THE START OF THE CASES: that of [need_meet_binds_start]
   (SimplifyUnaryArithBindsFullStatesSpec.v) LESS THE NEST. *)
Definition cases_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (dacc : DA.t) (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (x_m : variable) (d : named) (s : ocaml_state) : Prop :=
  (forall s' : ocaml_state,
     ok St s' -> stays St s s' -> held St s' dacc ->
     env_reads (Rs s') (accumulator_typing_env (Xs s') dacc) tenv)
  /\ (forall s' : ocaml_state,
        ok St s' -> stays St s s' -> held St s' term ->
        term_reads_as (Rs s') term d)
  /\ bound_variable_reads_after St Vs s x x_m.

(* The landed conclusions, at the readings of the state after. *)
Definition correct_answer (R : readings) (term : Named.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (d : named) (r : SPR.t) : Prop :=
  SimplifyUnaryPrimitivesSpec.result_correct R term x tenv d r
  \/ SimplifyUnaryKindsSpec.computed_type_not_read term r
  \/ SimplifyUnaryKindsSpec.invalid_not_shown r.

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

(* The landed [unary_int_arith_unknown] (SimplifyUnaryKindsProofs.v). *)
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

(* The landed [unary_int_arith_correct] (SimplifyUnaryKindsProofs.v). *)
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

(* The landed [unary_int_arith_cases] (SimplifyUnaryBindsProofs.v). *)
Definition unary_arith_cases_fixed_statement : Prop :=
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

(* THE STATEMENTS OF ONE MODULE, of its kind of the model [kind_m], its
   prover and the instance [simplify] of its module: those of section 2
   WITHOUT [prover_keeps] AND [known_keeps] (calls of the list of record)
   and without the kind as an input held (a declared constant). *)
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

(* Each: the landed field that identifies the module's kind (ONE MORE
   PREMISE, an equality of no state, as the bridges of the seven modules),
   then the statement at the fixed kind. The cases, then the right
   decision, then the unknown, in the order of the landed files. *)

(* The landed [int_arith_tagged_cases] (SimplifyUnaryBindsProofs.v). *)
Definition int_arith_tagged_cases_fixed_statement : Prop :=
  NAI.For_tagged_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Tagged_immediate ->
  cases_fixed_states (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    Standard_tagged_immediate NAI.For_tagged_immediates.unboxed_prover
    U.Unary_int_arith_tagged_immediate.simplify.

(* The landed [int_arith_naked_imm_cases] (SimplifyUnaryBindsProofs.v). *)
Definition int_arith_naked_imm_cases_fixed_statement : Prop :=
  NAI.For_naked_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_immediate ->
  cases_fixed_states (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    Standard_naked_immediate NAI.For_naked_immediates.unboxed_prover
    U.Unary_int_arith_naked_immediate.simplify.

(* The landed [int_arith_int8_cases] (SimplifyUnaryBindsProofs.v). *)
Definition int_arith_int8_cases_fixed_statement : Prop :=
  NAI.For_int8s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int8 ->
  cases_fixed_states (dcode_of NAI.For_int8s.Num.Set_.t)
    Standard_naked_int8 NAI.For_int8s.unboxed_prover
    U.Unary_int_arith_naked_int8.simplify.

(* The landed [int_arith_int16_cases] (SimplifyUnaryBindsProofs.v). *)
Definition int_arith_int16_cases_fixed_statement : Prop :=
  NAI.For_int16s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int16 ->
  cases_fixed_states (dcode_of NAI.For_int16s.Num.Set_.t)
    Standard_naked_int16 NAI.For_int16s.unboxed_prover
    U.Unary_int_arith_naked_int16.simplify.

(* The landed [int_arith_int32_cases] (SimplifyUnaryBindsProofs.v). *)
Definition int_arith_int32_cases_fixed_statement : Prop :=
  NAI.For_int32s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int32 ->
  cases_fixed_states (dcode_of NAI.For_int32s.Num.Set_.t)
    Standard_naked_int32 NAI.For_int32s.unboxed_prover
    U.Unary_int_arith_naked_int32.simplify.

(* The landed [int_arith_int64_cases] (SimplifyUnaryBindsProofs.v). *)
Definition int_arith_int64_cases_fixed_statement : Prop :=
  NAI.For_int64s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int64 ->
  cases_fixed_states (dcode_of NAI.For_int64s.Num.Set_.t)
    Standard_naked_int64 NAI.For_int64s.unboxed_prover
    U.Unary_int_arith_naked_int64.simplify.

(* The landed [int_arith_nativeint_cases] (SimplifyUnaryBindsProofs.v). *)
Definition int_arith_nativeint_cases_fixed_statement : Prop :=
  NAI.For_nativeints.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_nativeint ->
  cases_fixed_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    Standard_naked_nativeint NAI.For_nativeints.unboxed_prover
    U.Unary_int_arith_naked_nativeint.simplify.

(* The landed [int_arith_tagged_correct] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_tagged_correct_fixed_statement : Prop :=
  NAI.For_tagged_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Tagged_immediate ->
  correct_fixed_states (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    Standard_tagged_immediate NAI.For_tagged_immediates.unboxed_prover
    U.Unary_int_arith_tagged_immediate.simplify.

(* The landed [int_arith_naked_imm_correct] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_naked_imm_correct_fixed_statement : Prop :=
  NAI.For_naked_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_immediate ->
  correct_fixed_states (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    Standard_naked_immediate NAI.For_naked_immediates.unboxed_prover
    U.Unary_int_arith_naked_immediate.simplify.

(* The landed [int_arith_int8_correct] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int8_correct_fixed_statement : Prop :=
  NAI.For_int8s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int8 ->
  correct_fixed_states (dcode_of NAI.For_int8s.Num.Set_.t)
    Standard_naked_int8 NAI.For_int8s.unboxed_prover
    U.Unary_int_arith_naked_int8.simplify.

(* The landed [int_arith_int16_correct] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int16_correct_fixed_statement : Prop :=
  NAI.For_int16s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int16 ->
  correct_fixed_states (dcode_of NAI.For_int16s.Num.Set_.t)
    Standard_naked_int16 NAI.For_int16s.unboxed_prover
    U.Unary_int_arith_naked_int16.simplify.

(* The landed [int_arith_int32_correct] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int32_correct_fixed_statement : Prop :=
  NAI.For_int32s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int32 ->
  correct_fixed_states (dcode_of NAI.For_int32s.Num.Set_.t)
    Standard_naked_int32 NAI.For_int32s.unboxed_prover
    U.Unary_int_arith_naked_int32.simplify.

(* The landed [int_arith_int64_correct] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int64_correct_fixed_statement : Prop :=
  NAI.For_int64s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int64 ->
  correct_fixed_states (dcode_of NAI.For_int64s.Num.Set_.t)
    Standard_naked_int64 NAI.For_int64s.unboxed_prover
    U.Unary_int_arith_naked_int64.simplify.

(* The landed [int_arith_nativeint_correct] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_nativeint_correct_fixed_statement : Prop :=
  NAI.For_nativeints.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_nativeint ->
  correct_fixed_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    Standard_naked_nativeint NAI.For_nativeints.unboxed_prover
    U.Unary_int_arith_naked_nativeint.simplify.

(* The landed [int_arith_tagged_unknown] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_tagged_unknown_fixed_statement : Prop :=
  NAI.For_tagged_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Tagged_immediate ->
  unknown_fixed_states (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    Standard_tagged_immediate NAI.For_tagged_immediates.unboxed_prover
    U.Unary_int_arith_tagged_immediate.simplify.

(* The landed [int_arith_naked_imm_unknown] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_naked_imm_unknown_fixed_statement : Prop :=
  NAI.For_naked_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_immediate ->
  unknown_fixed_states (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    Standard_naked_immediate NAI.For_naked_immediates.unboxed_prover
    U.Unary_int_arith_naked_immediate.simplify.

(* The landed [int_arith_int8_unknown] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int8_unknown_fixed_statement : Prop :=
  NAI.For_int8s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int8 ->
  unknown_fixed_states (dcode_of NAI.For_int8s.Num.Set_.t)
    Standard_naked_int8 NAI.For_int8s.unboxed_prover
    U.Unary_int_arith_naked_int8.simplify.

(* The landed [int_arith_int16_unknown] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int16_unknown_fixed_statement : Prop :=
  NAI.For_int16s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int16 ->
  unknown_fixed_states (dcode_of NAI.For_int16s.Num.Set_.t)
    Standard_naked_int16 NAI.For_int16s.unboxed_prover
    U.Unary_int_arith_naked_int16.simplify.

(* The landed [int_arith_int32_unknown] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int32_unknown_fixed_statement : Prop :=
  NAI.For_int32s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int32 ->
  unknown_fixed_states (dcode_of NAI.For_int32s.Num.Set_.t)
    Standard_naked_int32 NAI.For_int32s.unboxed_prover
    U.Unary_int_arith_naked_int32.simplify.

(* The landed [int_arith_int64_unknown] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_int64_unknown_fixed_statement : Prop :=
  NAI.For_int64s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int64 ->
  unknown_fixed_states (dcode_of NAI.For_int64s.Num.Set_.t)
    Standard_naked_int64 NAI.For_int64s.unboxed_prover
    U.Unary_int_arith_naked_int64.simplify.

(* The landed [int_arith_nativeint_unknown] (SimplifyUnaryKindsProofs.v). *)
Definition int_arith_nativeint_unknown_fixed_statement : Prop :=
  NAI.For_nativeints.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_nativeint ->
  unknown_fixed_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    Standard_naked_nativeint NAI.For_nativeints.unboxed_prover
    U.Unary_int_arith_naked_nativeint.simplify.
