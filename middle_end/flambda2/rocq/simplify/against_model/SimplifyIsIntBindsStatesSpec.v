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

(* CR mshinwell: the field [ib_this_bool] asks two calls, the number of
   a boolean and then the type of one naked immediate, in the order of
   the compiler's text. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)

(* The theorems here are about [simplify_is_int] (Simplify_unary_primitive.v
   352), the simplification of [Is_int]. They restate [simplify_is_int_binds]
   and [simplify_is_int_cases] (SimplifyUnaryBindsProofs.v) over the states
   reached from the starts of Simplify, with readings that depend on the
   state. README.md explains the terms reading, contract, model and Rocq text
   of Simplify; the proofs are in SimplifyIsIntBindsStatesProofs.v.

   Without [variant_only], the function calls [DA.add_variable] with the type
   made by [T.this_naked_immediate] if [T.prove_is_int] proves a boolean, and
   [SPR.create_unknown] otherwise. With [variant_only], it passes
   [TE.add_is_int_relation] to [simplify_relational_primitive].

   Each of the two theorems starts from a reached state that satisfies
   [typed_binds_start] and holds [dacc], [term], [arg_ty], [x] and, in the
   second, [arg]. If the function returns a result [r], [result_binds_states]
   (SimplifyUnaryArithBindsFullStatesSpec.v) and [does_not_reify] hold of [r]
   at the readings of the state after. With [variant_only], the second
   theorem allows instead that the term is kept.

   The theorems assume the eight premises of [add_variable_starts_carried]
   (SimplifyBindingStatesSpec.v) for [DA.add_variable], and
   [is_int_binds_claims], whose fields are unproved claims on the other calls.
   They assume [argument_typed] of [arg_m] and [ty_m], that [ty_m] is a
   well-formed input of the model's prover and satisfies
   [constant_alias_is_tagged], and [binds_premises_states]. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Alloc_mode Debuginfo Target_ocaml_int
  Target_system.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From OxCamlFlambda2Types Require FlambdaProvers FlambdaProversSpec.
From SimplifyAgainstModel Require Export SimplifyIsIntGetTagStatesSpec
  SimplifyBoxTagBindsStatesSpec.
From SimplifyAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryPrimitivesSpec SimplifyResultBindsSpec
  FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The claims                                                            *)
(* ======================================================================== *)

(* The record holds the claims on the calls of [simplify_is_int] other than
   [DA.add_variable], each about calls from states with [ok] that hold their
   inputs. The first four are also claims of [is_int_correct_claims]. *)
Record is_int_binds_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  (* If [DA.typing_env] returns an environment, it has at the state after each
     reading that the typing environment of the Rocq record of the accumulator
     has at the state of the call ([typing_env_reads_text]). *)
  ib_typing_env : typing_env_reads_text St Rs Xs;
  (* At each boolean [b] ([prove_is_int_narrow]): if [T.prove_is_int] proves
     [b] of inputs whose readings are a well-formed input of the model that
     satisfies [prover_guard], the model's prover proves [b] too. *)
  ib_prove : forall b : bool, prove_is_int_narrow St Rs b;
  (* If [Target_ocaml_int.bool_] returns the number [i] of [b], then a type
     that [T.this_naked_immediate i] returns, from a later state with [ok] that
     holds [i], has the reading [bool_type b] at the state after. *)
  ib_this_bool :
    forall (mw : Simplify.decl.Target_system.Machine_width.t) (b : bool),
      if_returns_ok St (mw, b) (Simplify.decl.Target_ocaml_int.bool_ mw b)
        (fun _ i s1 =>
           later_ok St s1 i (T.this_naked_immediate i)
             (fun _ ty s'' => type_reads (Rs s'') ty (bool_type b)));
  (* A result that [SPR.create] returns is neither rewritten nor Invalid and
     has the accumulator given. If the term given is a simple or a primitive,
     the result holds it ([result_made_of]). *)
  ib_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc);
  (* If [SPR.create] returns a result that is not rewritten, its flag is the
     flag given. This is [flag_of_create_ok]
     (SimplifyDefinitionsStatesSpec.v). *)
  ib_flag :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_flag_is r try_reify);
  (* If [T.unknown] at [K.naked_immediate] returns a type, that type has the
     reading [naked_immediate_unknown] at the state after. *)
  ib_type_unknown :
    if_returns_ok St K.naked_immediate (T.unknown K.naked_immediate)
      (fun _ ty s' => type_reads (Rs s') ty naked_immediate_unknown);
  (* At [K.naked_immediate], suppose [Q] holds whenever [port_unknown_then_add]
     returns. If [SPR.create_unknown] returns [r] from [s] at [s'], some [dacc']
     satisfies [port_result_is r term dacc'] and [Q s dacc' s']. *)
  ib_create_unknown_adds :
    forall (dacc : DA.t) (x : Bound_var.t) (term : Named.t)
      (Q : ocaml_state -> DA.t -> ocaml_state -> Prop),
      if_returns_ok St (dacc, x, K.naked_immediate, term)
        (port_unknown_then_add dacc x K.naked_immediate) Q ->
      if_returns_ok St (dacc, x, K.naked_immediate, term)
        (SPR.create_unknown dacc x K.naked_immediate term)
        (fun s r s' =>
           exists dacc' : DA.t, port_result_is r term dacc' /\ Q s dacc' s');
  (* If [SPR.create_unknown] at [K.naked_immediate] returns a result that is
     not rewritten, its flag is false ([flag_of_create_unknown_ok]). *)
  ib_unknown_flag :
    forall (dacc : DA.t) (x : Bound_var.t) (term : Named.t),
      if_returns_ok St (dacc, x, K.naked_immediate, term)
        (SPR.create_unknown dacc x K.naked_immediate term)
        (fun _ r _ => result_flag_is r false)
}.

(* ======================================================================== *)
(* 2. The two statements                                                    *)
(* ======================================================================== *)

(* This restates [simplify_is_int_binds], without [variant_only]. *)
Definition simplify_is_int_binds_states_statement : Prop :=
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
    is_int_binds_claims (record_states starts) Rs Xs ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (arg_m : simple) (ty_m : flambda_type),
      let u := FlambdaPrimitiveModel.Is_int false in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      FlambdaModelPrimitiveRunsSpec.argument_typed tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      (* CR-someday mshinwell: This premise, which [simplify_is_int_binds] does
         not take, leaves out arguments whose type in the model is the alias of
         a constant other than a tagged immediate. The next theorem takes it
         too. *)
      constant_alias_is_tagged ty_m ->
      binds_premises_states good good' tenv x_m d
        (SimplifyUnaryBindsSpec.unary_kind u) ->
      if_returns_okp (record_states starts)
        (typed_binds_start (record_states starts) Rs Xs Vs dacc term arg_ty x
           tenv x_m d ty_m)
        (dacc, term, arg_ty, x)
        (is_int_simplify false dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           result_binds_states good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
           /\ SimplifyResultBindsSpec.does_not_reify r).

(* This restates [simplify_is_int_cases], with or without [variant_only], for
   a term that is a primitive. *)
Definition simplify_is_int_cases_states_statement : Prop :=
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
    is_int_binds_claims (record_states starts) Rs Xs ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (variant_only : bool) (dacc : DA.t) (term : Named.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (arg_m : simple) (ty_m : flambda_type),
      let u := FlambdaPrimitiveModel.Is_int variant_only in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      term_is_prim term ->
      FlambdaModelPrimitiveRunsSpec.argument_typed tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      constant_alias_is_tagged ty_m ->
      binds_premises_states good good' tenv x_m d
        (SimplifyUnaryBindsSpec.unary_kind u) ->
      if_returns_okp (record_states starts)
        (typed_binds_start (record_states starts) Rs Xs Vs dacc term arg_ty x
           tenv x_m d ty_m)
        (dacc, term, arg, arg_ty, x)
        (is_int_simplify variant_only dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           (result_binds_states good good' (Rs s') (Xs s') x_m
              (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
            /\ SimplifyResultBindsSpec.does_not_reify r)
           (* CR-someday mshinwell: With [variant_only], the theorem does not
              show [result_binds_states]: [kept_type_not_read]
              (SimplifyUnaryPrimitivesSpec.v) constrains neither the type that
              the variable gets nor the accumulator. *)
           \/ (variant_only = true
               /\ SimplifyUnaryPrimitivesSpec.kept_type_not_read term r)).

(* ======================================================================== *)
(* 3. Bridges (statements)                                                  *)
(* ======================================================================== *)

(* The kind of the [Let], of [bool_type] and of [naked_immediate_unknown] is
   that of naked immediates. *)
Definition is_int_binds_kinds_statement : Prop :=
  (forall variant_only : bool,
     SimplifyUnaryBindsSpec.unary_kind
       (FlambdaPrimitiveModel.Is_int variant_only)
     = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate)
  /\ (forall b : bool,
        FlambdaTypeGrammar.kind (bool_type b)
        = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate)
  /\ FlambdaTypeGrammar.kind naked_immediate_unknown
     = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate.

(* [bool_type] and [naked_immediate_unknown], the types at which the proofs
   use the theorem on binding the variable, satisfy [is_int_types]. *)
Definition is_int_binds_types_statement : Prop :=
  (forall b : bool, SimplifyUnaryBindsSpec.is_int_types (bool_type b))
  /\ SimplifyUnaryBindsSpec.is_int_types naked_immediate_unknown.

(* The groups of contracts named here, with [typing_env_reads_text], give
   [is_int_binds_claims]. *)
Definition groups_give_is_int_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_provers_ok St Rs -> unary_makers_ok St Rs ->
    makers_claims St Rs Xs -> need_meet_binds_claims St Rs ->
    result_flags_claims St -> typing_env_reads_text St Rs Xs ->
    is_int_binds_claims St Rs Xs.

(* [is_int_correct_claims] gives four fields of [is_int_binds_claims]:
   [ib_typing_env], [ib_prove], [ib_this_bool] and [ib_make_result]. The other
   groups named here give the other four. *)
Definition correct_claims_give_is_int_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    is_int_correct_claims St Rs Xs ->
    need_meet_binds_claims St Rs -> unary_makers_ok St Rs ->
    result_flags_claims St -> is_int_binds_claims St Rs Xs.
