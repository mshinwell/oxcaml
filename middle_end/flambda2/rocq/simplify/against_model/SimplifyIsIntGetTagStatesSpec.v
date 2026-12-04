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

(* CR mshinwell: the field [ir_this_bool] asks two calls, the number of
   a boolean and then the type of one naked immediate, in the order of
   the compiler's text. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)

(* The three theorems here, proved in SimplifyIsIntGetTagStatesProofs.v, are
   about [simplify_is_int] and [simplify_get_tag] (Simplify_unary_primitive.v,
   lines 352 and 379), which simplify the primitives [Is_int] and [Get_tag].
   Where [variant_only] is true, and for [Get_tag] where the prover does not
   prove the argument an immediate, they call [simplify_relational_primitive]
   (line 334), which records a relation on the result variable and keeps the
   term. The theorems restate [simplify_is_int_correct],
   [simplify_get_tag_correct] (SimplifyUnaryPrimitivesProofs.v, lines 254 and
   313) and [simplify_get_tag_cases] (SimplifyUnaryBindsProofs.v, line 1230)
   over the states of record, with readings [Rs] and [Xs] that depend on the
   state. README.md explains the terms states of record, reading and contract.

   Each theorem starts at a state of record with [ok] that holds the inputs.
   The term is a primitive, and [ty_m] is a well-formed input of the model's
   prover in [tenv]. In the first two theorems [tenv] gives the model argument
   [arg_m] the type [ty_m] ([argument_type]); the third also allows the type
   of a simple whose canonical element is [arg_m] ([argument_typed]). Each
   assumes that if [ty_m] is the alias type of a constant, the constant is a
   tagged immediate ([constant_alias_is_tagged]). If the function returns a
   result, the first two theorems give [result_correct], and the third gives
   [result_binds_states] and [does_not_reify]. Each allows instead that the
   result keeps the term ([kept_type_not_read]), which for [Is_int] needs
   [variant_only] to be true. Each theorem assumes laws of the readings and
   unproved claims on the calls of its function. Section 5 states six more
   statements, most of them on how groups of other files give these claims. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Alloc_mode Debuginfo Target_ocaml_int
  Target_system.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From OxCamlFlambda2Types Require FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyAgainstModel Require Export SimplifyBoxTagCorrectStatesSpec.
From SimplifyAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryPrimitivesSpec SimplifyResultBindsSpec
  FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The functions, the guard                                              *)
(* ======================================================================== *)

(* The two functions of the Rocq text of Simplify. *)
Definition is_int_simplify (variant_only : bool) (dacc : DA.t)
    (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
    : M SPR.t :=
  Simplify.Simplify_unary_primitive.simplify_is_int variant_only dacc
    term arg arg_ty x.

Definition get_tag_simplify (dacc : DA.t) (term : Named.t) (arg : Simple.t)
    (arg_ty : T.t) (x : Bound_var.t) : M SPR.t :=
  Simplify.Simplify_unary_primitive.simplify_get_tag dacc term arg arg_ty
    x.

(* If the model's type of the argument is the alias type of a constant, the
   constant is a tagged immediate. This excludes the alias types of null, of
   a naked number and of a poison. *)
Definition constant_alias_is_tagged (ty_m : flambda_type) : Prop :=
  forall c : FlambdaModel.const,
    FlambdaTypeGrammar.get_alias_opt ty_m = Some (FlambdaModel.Const c) ->
    exists i : Z, c = FlambdaModel.Tagged_immediate i.

(* The guard of the claims on the prover below: [tenv] gives [ty_m] as the
   type of some argument ([argument_typed]), and [constant_alias_is_tagged]
   holds of [ty_m]. *)
Definition prover_guard (tenv : Typing_env.t) (ty_m : flambda_type) : Prop :=
  (exists a : simple,
     FlambdaModelPrimitiveRunsSpec.argument_typed tenv a ty_m)
  /\ constant_alias_is_tagged ty_m.

(* ======================================================================== *)
(* 2. The claims and the law                                                *)
(* ======================================================================== *)

(* The claims on calls in this section speak of calls from states with [ok]
   that hold their inputs ([if_returns_ok]). This one is on [T.prove_is_int]
   at the boolean [b]: if the call proves [b] of an environment and a type
   with the readings [tenv] and [ty_m] at the state of the call, where [ty_m]
   is a well-formed input of the model's prover in [tenv] and [prover_guard]
   holds, the model's prover proves [b]. *)
Definition prove_is_int_narrow (St : states) (Rs : ocaml_state -> readings)
    (b : bool) : Prop :=
  forall (te : T.Typing_env.t) (ty : T.t) (tenv : Typing_env.t)
    (ty_m : flambda_type),
    if_returns_ok St (te, ty) (T.prove_is_int te ty)
      (fun s answer _ =>
         env_reads (Rs s) te tenv ->
         type_reads (Rs s) ty ty_m ->
         FlambdaProversSpec.well_formed_input tenv ty_m ->
         prover_guard tenv ty_m ->
         answer = T.Proved b ->
         FlambdaProvers.Provers.prove_is_int tenv ty_m
         = Some (FlambdaProvers.Proof_of_property.Proved b)).

(* A claim on [DA.typing_env]: if [tenv] is a reading of the typing
   environment of the text of [dacc] at the state of the call, it is a
   reading of the environment returned at the state after. *)
Definition typing_env_reads_text (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    : Prop :=
  forall (dacc : DA.t) (tenv : Typing_env.t),
    if_returns_ok St dacc (DA.typing_env dacc)
      (fun s te s' =>
         env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
         env_reads (Rs s') te tenv).

(* The model's alias type of the naked immediate 1 or 0, the number of a
   boolean, and the model's unknown type of the naked immediates. *)
Definition bool_type (b : bool) : flambda_type :=
  FlambdaTypeGrammar.this_naked_immediate (if b then 1 else 0)%Z.

Definition naked_immediate_unknown : flambda_type :=
  FlambdaTypeGrammar.unknown
    (FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate).

(* The claims on the calls of [simplify_get_tag]. The claim on
   [SPR.create_invalid] is [invalid_maker]
   (SimplifyUnaryArithPremisesStatesSpec.v). *)
Record get_tag_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  gt_typing_env : typing_env_reads_text St Rs Xs;
  (* The claim on the prover, where it proves true. *)
  gt_prove_true : prove_is_int_narrow St Rs true;
  (* If [SPR.create] returns, its result is made of the term and the
     accumulator given ([result_made_of]). This is the claim
     [make_result_ok]. *)
  gt_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* The claims on the calls of [simplify_is_int]. *)
Record is_int_correct_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  ir_typing_env : typing_env_reads_text St Rs Xs;
  (* The claim on the prover, at both booleans. *)
  ir_prove : forall b : bool, prove_is_int_narrow St Rs b;
  (* If [Target_ocaml_int.bool_] returns a number, then from every later
     state with [ok] that holds it ([later_ok]), if [T.this_naked_immediate]
     of it returns a type, the type has the reading [bool_type b]. This is
     [this_bool_ok] of [unary_makers_ok] (SimplifyUnaryGroupsStatesSpec.v). *)
  ir_this_bool :
    forall (mw : Simplify.decl.Target_system.Machine_width.t) (b : bool),
      if_returns_ok St (mw, b) (Simplify.decl.Target_ocaml_int.bool_ mw b)
        (fun _ i s1 =>
           later_ok St s1 i (T.this_naked_immediate i)
             (fun _ ty s'' => type_reads (Rs s'') ty (bool_type b)));
  (* [DA.add_variable] satisfies [add_variable_reads] with both of its types
     [bool_type b]. This is [alias_variable_ok] at these two types, with the
     typing environment of the accumulator taken from its text. *)
  ir_add_alias :
    forall b : bool,
      add_variable_reads St Rs Xs (bool_type b) (bool_type b);
  (* If [SPR.create_unknown] at [K.naked_immediate] returns, where [tenv] is
     a reading of the typing environment of the text of [dacc], is not bottom
     and the reading gives [x] no type, the result keeps the term and has an
     accumulator that gives [x] a type with the reading
     [naked_immediate_unknown]. With [value_text_claims], [unknown_ok] and
     [naked_immediate_reads_ok] give it
     ([groups_give_is_int_correct_claims_statement]). *)
  ir_unknown :
    forall (dacc : DA.t) (tenv : Typing_env.t) (x : Bound_var.t)
      (term : Named.t),
      if_returns_ok St (dacc, x, term)
        (SPR.create_unknown dacc x K.naked_immediate term)
        (fun s r s' =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
           FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
           type_of_variable (Rs s) dacc x = None ->
           exists (dacc' : DA.t) (ty : T.t),
             port_result_is r term dacc'
             /\ type_of_variable (Rs s') dacc' x = Some ty
             /\ type_reads (Rs s') ty naked_immediate_unknown);
  (* This is the same claim as [gt_make_result]. *)
  ir_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* The law of the two theorems on [Get_tag]: a held type has the same
   reading at a state that comes after. It is the third law of
   [reinterp_correct_laws], [rl_type_follows]. *)
Definition type_reading_follows (St : states) (Rs : ocaml_state -> readings)
    : Prop :=
  forall (s s' : ocaml_state) (t : T.t),
    stays St s s' -> held St s t -> type_of (Rs s') t = type_of (Rs s) t.

(* ======================================================================== *)
(* 3. The start of the theorems on [Get_tag]                                *)
(* ======================================================================== *)

(* The start of the two theorems on [Get_tag] at the state [s] of the call:
   [tenv] is a reading at [s] of the typing environment of the text of
   [dacc], and [arg_ty] has the reading [ty_m] at [s]. *)
Definition prover_start (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (dacc : DA.t) (arg_ty : T.t)
    (tenv : Typing_env.t) (ty_m : flambda_type) (s : ocaml_state) : Prop :=
  env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv
  /\ type_reads (Rs s) arg_ty ty_m.

(* ======================================================================== *)
(* 4. The three statements                                                  *)
(* ======================================================================== *)

(* [d] is the model's term of [Is_int] on [arg_m]. The start satisfies
   [typed_split_start] (SimplifyBoxTagCorrectStatesSpec.v). *)
Definition simplify_is_int_correct_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    reinterp_correct_laws (record_states starts) Rs ->
    is_int_correct_claims (record_states starts) Rs Xs ->
    forall (variant_only : bool) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (arg_m : simple) (ty_m : flambda_type),
      let d :=
        FlambdaModel.Prim
          (FlambdaPrimitiveModel.Unary
             (FlambdaPrimitiveModel.Is_int variant_only))
          [arg_m]
      in
      term_is_prim term ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      (* CR-someday mshinwell: This premise, which the two statements below
         also take, leaves out an argument whose model type is the alias type
         of a constant other than a tagged immediate: null, a poison or a
         naked number. *)
      constant_alias_is_tagged ty_m ->
      if_returns_okp (record_states starts)
        (typed_split_start (record_states starts) Rs Xs dacc arg_ty x tenv
           ty_m)
        (dacc, term, arg, arg_ty, x)
        (is_int_simplify variant_only dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r
           (* CR-someday mshinwell: In the relational case this statement and
              the two below give only that the term is kept, and nothing of
              the type that the variable gets or of the accumulator. *)
           \/ (variant_only = true
               /\ SimplifyUnaryPrimitivesSpec.kept_type_not_read term r)).

(* [d] is the model's term of [Get_tag] on [arg_m]. The start satisfies
   [prover_start]. *)
Definition simplify_get_tag_correct_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    type_reading_follows (record_states starts) Rs ->
    get_tag_claims (record_states starts) Rs Xs ->
    invalid_maker (record_states starts) ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (arg_m : simple)
      (ty_m : flambda_type),
      let d :=
        FlambdaModel.Prim
          (FlambdaPrimitiveModel.Unary FlambdaPrimitiveModel.Get_tag)
          [arg_m]
      in
      term_is_prim term ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      constant_alias_is_tagged ty_m ->
      if_returns_okp (record_states starts)
        (prover_start Rs Xs dacc arg_ty tenv ty_m)
        (dacc, term, arg, arg_ty, x)
        (get_tag_simplify dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r
           \/ SimplifyUnaryPrimitivesSpec.kept_type_not_read term r).

(* The same for [Get_tag], except that on return either [result_binds_states]
   (SimplifyUnaryArithBindsFullStatesSpec.v) holds for the [Let] of [x_m] at
   the readings of the state after and the result does not reify, or the
   result keeps the term. *)
Definition simplify_get_tag_cases_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    type_reading_follows (record_states starts) Rs ->
    get_tag_claims (record_states starts) Rs Xs ->
    invalid_maker (record_states starts) ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (x_m : variable) (dacc : DA.t) (term : Named.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (arg_m : simple) (ty_m : flambda_type),
      let u := FlambdaPrimitiveModel.Get_tag in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      term_is_prim term ->
      FlambdaModelPrimitiveRunsSpec.argument_typed tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      constant_alias_is_tagged ty_m ->
      if_returns_okp (record_states starts)
        (prover_start Rs Xs dacc arg_ty tenv ty_m)
        (dacc, term, arg, arg_ty, x)
        (get_tag_simplify dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           (result_binds_states good good' (Rs s') (Xs s') x_m
              (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
            /\ SimplifyResultBindsSpec.does_not_reify r)
           \/ SimplifyUnaryPrimitivesSpec.kept_type_not_read term r).

(* ======================================================================== *)
(* 5. Bridges (statements)                                                  *)
(* ======================================================================== *)

(* The claim [prove_is_int_ok] of [unary_provers_ok]
   (SimplifyUnaryGroupsStatesSpec.v), written out, gives [prove_is_int_narrow]
   at every boolean. *)
Definition prove_is_int_ok_gives_narrow_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    (forall (te : T.Typing_env.t) (ty : T.t) (tenv : Typing_env.t)
       (ty_m : flambda_type) (b : bool),
       if_returns_ok St (te, ty) (T.prove_is_int te ty)
         (fun s answer _ =>
            env_reads (Rs s) te tenv ->
            type_reads (Rs s) ty ty_m ->
            FlambdaProversSpec.well_formed_input tenv ty_m ->
            answer = T.Proved b ->
            FlambdaProvers.Provers.prove_is_int tenv ty_m
            = Some (FlambdaProvers.Proof_of_property.Proved b))) ->
    forall b : bool, prove_is_int_narrow St Rs b.

(* The premises of each theorem give [prover_guard]: [argument_type] or
   [argument_typed] gives its first part, and [constant_alias_is_tagged] is
   its second. *)
Definition row_premises_give_guard_statement : Prop :=
  (forall (tenv : Typing_env.t) (arg_m : simple) (ty_m : flambda_type),
     FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
     constant_alias_is_tagged ty_m -> prover_guard tenv ty_m)
  /\ (forall (tenv : Typing_env.t) (arg_m : simple) (ty_m : flambda_type),
        FlambdaModelPrimitiveRunsSpec.argument_typed tenv arg_m ty_m ->
        constant_alias_is_tagged ty_m -> prover_guard tenv ty_m).

(* [constant_alias_is_tagged] holds of the alias type of every tagged
   immediate, and of no alias type of a naked immediate. *)
Definition constant_alias_examples_statement : Prop :=
  (forall i : Z,
     constant_alias_is_tagged
       (FlambdaTypeGrammar.this_const (FlambdaModel.Tagged_immediate i)))
  /\ (forall i : Z,
        ~ constant_alias_is_tagged
            (FlambdaTypeGrammar.this_naked_immediate i)).

(* [reinterp_correct_laws] gives [type_reading_follows], and so does
   [type_env_follow]. *)
Definition laws_give_type_reading_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    (reinterp_correct_laws St Rs -> type_reading_follows St Rs)
    /\ (type_env_follow St Rs -> type_reading_follows St Rs).

(* [unary_provers_ok], [makers_claims] and [typing_env_reads_text] give
   [get_tag_claims]. *)
Definition groups_give_get_tag_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_provers_ok St Rs -> makers_claims St Rs Xs ->
    typing_env_reads_text St Rs Xs -> get_tag_claims St Rs Xs.

(* [value_text_claims] at every state, which ties the reading of an
   accumulator to the reading of its text, [unary_provers_ok],
   [unary_makers_ok], [makers_claims] and [typing_env_reads_text] give
   [is_int_correct_claims]. *)
Definition groups_give_is_int_correct_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    unary_provers_ok St Rs -> unary_makers_ok St Rs ->
    makers_claims St Rs Xs -> typing_env_reads_text St Rs Xs ->
    is_int_correct_claims St Rs Xs.
