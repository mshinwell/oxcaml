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


(* UNARY PRIMITIVES OF WHICH SIMPLIFY RECORDS ONLY THE KIND: one statement
   of each whole function of Simplify ([Simplify_unary_primitive]) for
   [Opaque_identity], the seven [Int_arith] (one of the shared function
   [Unary_int_arith.simplify] and one of each instance), [String_length],
   the seven [Num_conv] from an integer kind to an integer kind, and the
   reinterpretation of a tagged integer as a naked [int64]; a second
   statement of each of these but [Opaque_identity], under premises on
   declared calls: the prover answers [Need_meet] ([need_meet_answered])
   and, of [Num_conv], the two kinds differ ([kinds_differ]); and one of
   the dispatcher [simplify_unary_primitive] (at the end of the file).

   REACH OF [unary_primitive_correct]: SAYS NOTHING OF THE COMPILER UNDER
   ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes
   [add_variable_no_singleton_answer] of [unary_makers] (coverage and
   conditions: the whole tagged type whose inner naked-immediate alias
   holds tagged 0, and the public accumulator read as the empty
   nonbottom model environment, with the chosen variable given no type);
   [prove_is_int_proved] of [unary_provers] (coverage and conditions:
   the alias of the null constant and the empty environment), which fail
   separately or cannot hold together, as specified in their respective
   entries (README.md, the section CLAIMS THAT DO NOT HOLD OF THE
   COMPILER). A reading outside an entry's coverage and conditions is
   not classified by that entry; another entry may still apply.

   REACH OF THE OTHER STATEMENTS OF THIS FILE: SAYS NOTHING OF THE
   COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND
   CONDITIONS: each of them assumes [add_variable_no_singleton_answer]
   of [unary_makers] (coverage and conditions: the whole tagged type
   whose inner naked-immediate alias holds tagged 0, and the public
   accumulator read as the empty nonbottom model environment, with the
   chosen variable given no type), which fails as specified in its entry
   (README.md, the section CLAIMS THAT DO NOT HOLD OF THE COMPILER). A
   reading outside an entry's coverage and conditions is not classified
   by that entry; another entry may still apply.

   ON RUNS: reach not shown. No premise of the statements [..._correct] nor
   of the dispatcher is counted on any run. Of the statements [..._unknown]:
   on runs of Simplify on the tree's test units (a count outside this tree,
   at the default flags: 975 units simplified), the following counts are of
   checked calls on which the cited checker reports no failure among its
   selected checks of the statements of the [Let] around them ([..._binds],
   SimplifyUnaryBindsSpec.v), which the counts are of: 6 of the 22 calls of
   the unary [Int_arith] (every kind together, not each instance on its
   own), 28 of the 45 of [String_length], 146 of the 369 that were checked
   (of 421; 369 as a later count outside this tree gives it, with the bound
   33000 on the checker's work in a unit) of [Num_conv] from an integer kind
   (every pair together) and 1 of the 2 of the reinterpretation. Where they
   fail, it is most often that the prover does not answer [Need_meet]; else
   the two kinds of a [Num_conv] are one, or the environment does not read
   as one of the model's (on 4 calls of [Num_conv] and 1 of
   [String_length]); only on the calls whose environment does not read is
   [typing_env_fits] not decided, and elsewhere it is decided of the
   environment read. [need_meet_answered], which is asked from any state, is
   decided at the state of the run only; [binding_keeps] is decided only in
   part; and the claims of the groups of contracts, [good_valid] and
   [good_kept_by_binding] are not counted.

   Under the readings and the groups of contracts that each statement
   shows: if the inputs read as the model's and the function returns,
   then its result reads as a decision that is right of the model's
   term of the primitive, OR one of the NOT COVERED parts below holds of
   it. Of the functions of this file, the right decision is the one
   where Simplify keeps the term and gives the variable the unknown
   type of a kind, or the type of any value of the kind: the result
   reads as [Stays_with_type] of the model's unknown type of the kind,
   and that is right, as every value of the model's primitive is of its
   kind. Of the dispatcher: for the four primitives of
   SimplifyUnaryPrimitivesSpec.v, the conclusions of that file (types
   of tagged and boxed numbers, a boolean, [Invalid]); for these, the
   ones of this file; for the primitives that it does not cover,
   NOTHING IS SAID (below).

   THE DISJUNCTIONS DO NOT SAY WHEN THE RIGHT DECISION HOLDS: their
   NOT COVERED parts say what the result is (the term kept, Invalid,
   the argument), not why. A second statement of each function that
   has such a part says when: under the premise [need_meet_answered]
   on the call of the prover that the function makes, and for
   [Num_conv] also [kinds_differ], the result is right, with no
   disjunction (the seventeen statements [..._unknown], of the
   functions only). [need_meet_answered] is NOT A FACT SEEN IN ONE RUN:
   it is a premise on the call of the prover alone, from any state:
   wherever it returns, it answers [Need_meet]. It is asked of the
   prover on each typing environment that [DA.typing_env] of the run's
   own accumulator answers, wherever that answers ([if_returns]
   nested), at the type of the argument: a premise on two declared
   calls, each from any state, which is a little more than one premise
   on the two calls in turn would ask. No premise writes the two calls
   as one program. One answer [Need_meet] seen in a run does not give
   it. [kinds_differ] is a premise on the test of the two kinds,
   wherever it returns. Neither says that the call returns, and neither
   claims anything of the compiler: they select the case. Of the
   reinterpretation, Simplify makes [DE.machine_width] between the
   typing environment and the prover, so its premise is on the nested
   calls of the getters and the prover ([DA.denv], [DE.typing_env], the
   prover), [if_returns] nested, from any state; [DE.machine_width] is
   named by no premise.

   NOT COVERED, AND SHOWN IN THE CONCLUSION, which is a disjunction:
   - [computed_type_not_read]: where the prover knows the numbers or the
     strings, Simplify computes the results; the term is kept, and
     nothing is said of the type. A LEMMA OF THE MODEL IS MISSING: the
     value of the primitive is the result of the operation on a number
     that the type allows.
   - [invalid_not_shown]: where the prover answers Invalid (or knows no
     string), the result is Invalid, and that it is right is not shown:
     the contracts of these provers and a lemma of the model are
     missing.
   - [argument_not_shown]: [Num_conv] from a kind to itself becomes its
     argument. A LEMMA OF THE MODEL IS MISSING: that conversion is the
     identity.

   THE DISPATCHER SAYS NOTHING OF MOST PRIMITIVES: for each primitive
   that no statement here or in SimplifyUnaryPrimitivesSpec.v covers,
   its conclusion is [not_covered] with the reason ([gap]: through the
   meet; the model has not the primitive; a lemma of the model is
   missing; no value in the model's machine; a reading not given), and
   [not_covered] is [True]. For the others it is the conclusion of the
   function's statement, with its NOT COVERED parts (and, for [Is_int]
   and [Get_tag], [kept_type_not_read]). The table is [unary_answer].
   THE DISPATCHER'S STATEMENT KEEPS THE DISJUNCTIONS of [unary_answer]
   as they are: no statement without disjunction is given of the
   dispatcher; the seventeen are of the functions only.

   NOT COVERED: AN ACCUMULATOR WHOSE TYPING ENVIRONMENT IS BOTTOM, and
   the variable of the result is fresh, as in
   SimplifyUnaryPrimitivesSpec.v: each statement has the two premises.

   The limits of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v. The proofs are in
   SimplifyUnaryKindsProofs.v.

   This file follows no file of the compiler: it names the functions of
   the Rocq text of Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel
  FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Mutability Or_invalid Simple Simplified_named Simplify_primitive_result.
From SimplifyPortAgainstModel Require Export SimplifyAccumulatorContractsSpec
  SimplifyUnaryPrimitivesSpec SimplifyUnaryKindsContractsSpec.
Import ListNotations.

(* NOT COVERED: Simplify computed the results from what the prover
   knew. The result is not Invalid and holds the primitive that Simplify
   was given: the term is kept. NOTHING IS SAID OF THE TYPE THAT THE
   VARIABLE GETS. *)
Definition computed_type_not_read (term : Named.t) (r : SPR.t) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Ok sn =>
      exists (prim : P.t) (dbg : Debuginfo.t),
        term = SimplifyPort.decl.Flambda.Prim prim dbg
        /\ SimplifyPort.decl.Simplified_named.named sn
           = SimplifyPort.decl.Simplified_named.Prim prim dbg
    | SimplifyPort.decl.Or_invalid.Invalid => False
    end
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  end.

(* NOT COVERED: the result is Invalid, and that it is right is not
   shown. *)
Definition invalid_not_shown (r : SPR.t) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    SPR.simplified_named simplified = SimplifyPort.decl.Or_invalid.Invalid
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  end.

(* NOT COVERED: the term becomes the argument [arg], and that it is
   right is not shown. *)
Definition argument_not_shown (arg : Simple.t) (r : SPR.t) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Ok sn =>
      SimplifyPort.decl.Simplified_named.named sn
      = SimplifyPort.decl.Simplified_named.Simple arg
    | SimplifyPort.decl.Or_invalid.Invalid => False
    end
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  end.

(* The premises of every statement here, of the inputs: the inputs read
   as the model's, the environment is not bottom, the variable of the
   result is fresh. *)
Definition kinds_premises (R : readings) (dacc : DA.t) (term : Named.t)
    (arg : Simple.t) (x : Bound_var.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (d : FlambdaModel.named)
    (arg_m : FlambdaModel.simple) : Prop :=
  kinds_inputs_read R dacc term arg tenv d arg_m
  /\ FlambdaTypingEnv.Typing_env.is_bottom tenv = false
  /\ type_of_variable R dacc x = None.

(* The model's term of a unary primitive on [arg_m]. *)
Definition unary_term (u : FlambdaPrimitiveModel.unary_primitive)
    (arg_m : FlambdaModel.simple) : FlambdaModel.named :=
  FlambdaModel.Prim (FlambdaPrimitiveModel.Unary u) [arg_m].

(* ======================================================================== *)
(* [Opaque_identity]                                                        *)
(* ======================================================================== *)

Definition opaque_identity_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R ->
    forall (dacc : DA.t) (kind : K.t) (term : Named.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_opaque_identity dacc
           kind term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

(* ======================================================================== *)
(* [Int_arith]                                                              *)
(* ======================================================================== *)

(* The shared function, with ANY operations of a module of integers,
   whose kind is the integer kind [kind_m]: the prover's answer is not
   read but for its form. *)
Definition unary_int_arith_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (Num_t Num_Set_t : Type) (is_empty : Num_Set_t -> M bool)
      (map : (Num_t -> M Num_t) -> Num_Set_t -> M Num_Set_t)
      (swap_byte_endianness not_ : Num_t -> M Num_t)
      (kind : K.Standard_int_or_float.t)
      (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut Num_Set_t))
      (these : Num_Set_t -> M T.t) (kind_m : FlambdaKindModel.standard_int)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float kind = Some kind_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith kind_m
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.Unary_int_arith.simplify
           is_empty map swap_byte_endianness not_ kind prover these op dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* The instance of the tagged immediates. *)
Definition int_arith_tagged_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_tagged_immediate
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_tagged_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* The instance of the naked immediates. *)
Definition int_arith_naked_imm_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_immediate
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* The instance of the naked int8s. *)
Definition int_arith_int8_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int8
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int8.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* The instance of the naked int16s. *)
Definition int_arith_int16_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int16
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int16.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* The instance of the naked int32s. *)
Definition int_arith_int32_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int32
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int32.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* The instance of the naked int64s. *)
Definition int_arith_int64_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int64
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int64.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* The instance of the naked nativeints. *)
Definition int_arith_nativeint_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_nativeint
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_nativeint.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* ======================================================================== *)
(* [String_length]                                                          *)
(* ======================================================================== *)

Definition string_length_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d := unary_term FlambdaPrimitiveModel.String_length arg_m in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_string_length dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* ======================================================================== *)
(* [Num_conv] from an integer kind to an integer kind                       *)
(* ======================================================================== *)

(* From the tagged immediates, to any integer kind [dst]. *)
Definition int_conv_tagged_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_tagged_immediate dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_tagged_immediate.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* From the naked immediates, to any integer kind [dst]. *)
Definition int_conv_naked_imm_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_immediate dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_immediate.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* From the naked int8s, to any integer kind [dst]. *)
Definition int_conv_int8_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int8 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int8.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* From the naked int16s, to any integer kind [dst]. *)
Definition int_conv_int16_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int16 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int16.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* From the naked int32s, to any integer kind [dst]. *)
Definition int_conv_int32_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int32 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int32.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* From the naked int64s, to any integer kind [dst]. *)
Definition int_conv_int64_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int64 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int64.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* From the naked nativeints, to any integer kind [dst]. *)
Definition int_conv_nativeint_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_nativeint dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_nativeint.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ argument_not_shown arg r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* ======================================================================== *)
(* A tagged integer reinterpreted as a naked [int64]                        *)
(* ======================================================================== *)

Definition reinterp_tagged_int64_correct_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Reinterpret_64_bit_word
             FlambdaPrimitiveModel.Tagged_int63_as_unboxed_int64)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify dacc
           term arg arg_ty x)
        (fun r : SPR.t =>
           result_correct R term x tenv d r
           \/ computed_type_not_read term r
           \/ invalid_not_shown r).

(* ======================================================================== *)
(* WHEN THE RIGHT DECISION IS PROMISED                                      *)
(* ======================================================================== *)

(* The disjunctions above do not say WHEN the right decision holds:
   [computed_type_not_read] and [argument_not_shown] say what the result
   is, not why. The statements below say it: under the premise that
   the call of the prover answers [Need_meet] ([need_meet_answered]),
   on each typing environment that the getters of the run's own
   accumulator answer ([if_returns] nested: [DA.typing_env]; of the
   reinterpretation [DA.denv] then [DE.typing_env]), and for [Num_conv]
   also that the two kinds differ ([kinds_differ]), the result is
   right, with no disjunction. These are of the functions only, not of
   the dispatcher. *)

(* A PREMISE ON THE CALL OF THE PROVER THAT SIMPLIFY MAKES (the same
   declared function on the same arguments): from any state, wherever
   [call] returns, it answers [Need_meet]. It is NOT A FACT SEEN IN ONE
   RUN, and it does not say that the call returns. It selects the case
   and claims nothing of the compiler. *)
Definition need_meet_answered {A : Type} (call : M (T.meet_shortcut A))
    : Prop :=
  if_returns call (fun answer => answer = T.Need_meet).

(* A PREMISE ON A DECLARED CALL: the test of the two kinds answers that
   they differ wherever it returns. It does not say that the call
   returns. *)
Definition kinds_differ (src dst : K.Standard_int_or_float.t) : Prop :=
  if_returns (K.Standard_int_or_float.equal src dst)
    (fun same => same = false).

Definition unary_int_arith_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (Num_t Num_Set_t : Type) (is_empty : Num_Set_t -> M bool)
      (map : (Num_t -> M Num_t) -> Num_Set_t -> M Num_Set_t)
      (swap_byte_endianness not_ : Num_t -> M Num_t)
      (kind : K.Standard_int_or_float.t)
      (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut Num_Set_t))
      (these : Num_Set_t -> M T.t) (kind_m : FlambdaKindModel.standard_int)
      (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float kind = Some kind_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith kind_m
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te => need_meet_answered (prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.Unary_int_arith.simplify
           is_empty map swap_byte_endianness not_ kind prover these op dacc
           term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_arith_tagged_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_tagged_immediate
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_tagged_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_arith_naked_imm_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_immediate
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_naked_immediates
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_immediate.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_arith_int8_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int8
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int8s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int8.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_arith_int16_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int16
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int16s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int16.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_arith_int32_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int32
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int32s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int32.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_arith_int64_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_int64
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int64s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_int64.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_arith_nativeint_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Unary_int_arith
             FlambdaKindModel.Standard_naked_nativeint
             (unary_int_arith_op_of_compiler op))
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_nativeints
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Unary_int_arith_naked_nativeint.simplify op dacc term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition string_length_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d := unary_term FlambdaPrimitiveModel.String_length arg_m in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.typing_env dacc)
        (fun te => need_meet_answered (T.meet_strings te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_string_length dacc
           term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_conv_tagged_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_tagged_immediate dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      kinds_differ
        (SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_tagged_immediate.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_conv_naked_imm_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_immediate dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      kinds_differ
        (SimplifyPort.decl.Number_adjuncts.For_naked_immediates
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_naked_immediates
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_immediate.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_conv_int8_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int8 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      kinds_differ
        (SimplifyPort.decl.Number_adjuncts.For_int8s
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int8s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int8.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_conv_int16_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int16 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      kinds_differ
        (SimplifyPort.decl.Number_adjuncts.For_int16s
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int16s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int16.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_conv_int32_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int32 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      kinds_differ
        (SimplifyPort.decl.Number_adjuncts.For_int32s
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int32s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int32.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_conv_int64_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_int64 dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      kinds_differ
        (SimplifyPort.decl.Number_adjuncts.For_int64s
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_int64s
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_int64.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition int_conv_nativeint_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dst : K.Standard_int_or_float.t)
      (dst_m : FlambdaKindModel.standard_int) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      standard_int_of_int_or_float dst = Some dst_m ->
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Num_conv
             FlambdaKindModel.Standard_naked_nativeint dst_m)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      kinds_differ
        (SimplifyPort.decl.Number_adjuncts.For_nativeints
           .standard_int_or_float_kind)
        dst ->
      if_returns (DA.typing_env dacc)
        (fun te =>
           need_meet_answered
             (SimplifyPort.decl.Number_adjuncts.For_nativeints
                .unboxed_prover te arg_ty)) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_int_conv_naked_nativeint.simplify dst dacc term arg
           arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

Definition reinterp_tagged_int64_unknown_statement : Prop :=
  forall R : readings,
    makers R -> unary_makers R -> kind_contracts R ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple),
      let d :=
        unary_term
          (FlambdaPrimitiveModel.Reinterpret_64_bit_word
             FlambdaPrimitiveModel.Tagged_int63_as_unboxed_int64)
          arg_m
      in
      kinds_premises R dacc term arg x tenv d arg_m ->
      if_returns (DA.denv dacc)
        (fun denv =>
           if_returns (DE.typing_env denv)
             (fun te =>
                need_meet_answered
                  (T.meet_equals_tagged_immediates te arg_ty))) ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive
           .Simplify_reinterpret_tagged_int63_as_unboxed_int64.simplify dacc
           term arg arg_ty x)
        (fun r : SPR.t => result_correct R term x tenv d r).

(* ======================================================================== *)
(* The dispatcher [simplify_unary_primitive]                                *)
(* ======================================================================== *)

(* WHY A CASE IS NOT COVERED. *)
Inductive gap : Type :=
  (* Simplify asks a prover that may go through the meet: no theorem of
     this folder reads its answer yet. (The model has statements of
     these primitives where the prover answers without a meet, and a
     contract of the meet.) *)
  | Through_the_meet
  (* The model has not the primitive. *)
  | Model_has_not_the_primitive
  (* The model has the primitive, and a lemma about it that the case
     needs is missing. *)
  | Model_lemma_missing
  (* The model's machine (FlambdaSemanticsSpec.v) gives the primitive
     no value: a statement of it would say nothing. *)
  | No_value_in_the_machine
  (* The reading of the case is not given here: the tag and the size of
     a block load are not read. *)
  | Reading_not_given.

(* NOT COVERED, for the reason [g]: NOTHING IS SAID of the result. *)
Definition not_covered (g : gap) : Prop := True.

(* What the dispatcher's result says, by the primitive: the conclusion
   of the theorem of the function that it calls, or [not_covered] with
   the reason. [arg_m] is what the argument reads as. *)
Definition unary_answer (R : readings) (prim : P.unary_primitive)
    (arg : Simple.t) (arg_m : FlambdaModel.simple) (term : Named.t)
    (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t) (r : SPR.t)
    : Prop :=
  let right (u : FlambdaPrimitiveModel.unary_primitive) :=
    result_correct R term x tenv (unary_term u arg_m) r
  in
  match prim with
  (* SimplifyUnaryPrimitivesSpec.v *)
  | P.Tag_immediate => right FlambdaPrimitiveModel.Tag_immediate
  | P.Box_number kind _ =>
    right (FlambdaPrimitiveModel.Box_number (boxable_of_compiler kind))
  | P.Is_int variant_only =>
    right (FlambdaPrimitiveModel.Is_int variant_only)
    \/ (variant_only = true /\ kept_type_not_read term r)
  | P.Get_tag =>
    right FlambdaPrimitiveModel.Get_tag \/ kept_type_not_read term r
  (* this file *)
  | P.Opaque_identity _ kind =>
    right (FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind))
  | P.Int_arith kind op =>
    right
      (FlambdaPrimitiveModel.Unary_int_arith (standard_int_of_compiler kind)
         (unary_int_arith_op_of_compiler op))
    \/ computed_type_not_read term r
    \/ invalid_not_shown r
  | P.Num_conv src dst =>
    match standard_int_of_int_or_float src,
          standard_int_of_int_or_float dst with
    | Some src_m, Some dst_m =>
      right (FlambdaPrimitiveModel.Num_conv src_m dst_m)
      \/ argument_not_shown arg r
      \/ computed_type_not_read term r
      \/ invalid_not_shown r
    | _, _ => not_covered Model_has_not_the_primitive
    end
  | P.String_length _ =>
    right FlambdaPrimitiveModel.String_length
    \/ computed_type_not_read term r
    \/ invalid_not_shown r
  | P.Reinterpret_64_bit_word reinterpret =>
    match reinterpret with
    | P.Reinterpret_64_bit_word.Tagged_int63_as_unboxed_int64 =>
      right
        (FlambdaPrimitiveModel.Reinterpret_64_bit_word
           FlambdaPrimitiveModel.Tagged_int63_as_unboxed_int64)
      \/ computed_type_not_read term r
      \/ invalid_not_shown r
    (* the type of any tagged immediate: that the value is one *)
    | P.Reinterpret_64_bit_word.Unboxed_int64_as_tagged_int63 =>
      not_covered Model_lemma_missing
    | P.Reinterpret_64_bit_word.Unboxed_int64_as_unboxed_float64
    | P.Reinterpret_64_bit_word.Unboxed_float64_as_unboxed_int64 =>
      not_covered Model_has_not_the_primitive
    end
  (* not covered *)
  | P.Block_load _ Mutability.Mutable _ =>
    (* the kind of the load: the reading of its access kind; Invalid of
       a constant: a lemma of the model *)
    not_covered Reading_not_given
  | P.Block_load _ (Mutability.Immutable | Mutability.Immutable_unique) _
  | P.Project_function_slot _ _ | P.Project_value_slot _ _
  | P.Unbox_number _ | P.Untag_immediate | P.Array_length _ | P.Is_null =>
    not_covered Through_the_meet
  (* the type of the two booleans: that the value is one *)
  | P.Boolean_not => not_covered Model_lemma_missing
  (* the model's machine has no region; [ghost = true]: no model term *)
  | P.End_region _ | P.End_try_region _ =>
    not_covered No_value_in_the_machine
  | P.Float_arith _ _ | P.Reinterpret_boxed_vector | P.Is_boxed_float
  | P.Is_flat_float_array | P.Int_as_pointer _ | P.Bigarray_length _
  | P.Duplicate_array _ _ _ _ | P.Duplicate_block _ _ | P.Obj_dup _
  | P.Get_header | P.Peek _ | P.Make_lazy _ _ =>
    not_covered Model_has_not_the_primitive
  end.

(* THE DISPATCHER: under all the groups that the functions that it calls
   take, and the premises of all of them, if it returns, its result has
   [unary_answer] of the primitive. [original_prim] is the primitive
   [prim] on [arg]; the type of the argument reads as [ty_m]. *)
Definition unary_primitive_correct_statement : Prop :=
  forall R : readings,
    accumulator R -> makers R -> unary_makers R -> unary_provers R ->
    kind_contracts R ->
    forall (dacc : DA.t) (original_prim : P.t) (prim : P.unary_primitive)
      (arg : Simple.t) (arg_ty : T.t) (dbg : Debuginfo.t)
      (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg_m : FlambdaModel.simple)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      original_prim = P.Unary prim arg ->
      accumulator_reads R dacc tenv ->
      simple_reads R arg arg_m ->
      type_reads R arg_ty ty_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_unary_primitive dacc
           original_prim prim arg arg_ty dbg x)
        (fun r : SPR.t =>
           unary_answer R prim arg arg_m
             (SimplifyPort.decl.Flambda.Prim original_prim dbg) x tenv r).
