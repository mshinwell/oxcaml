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


(* The primitives on runs: what the statements of the model about the
   [Let] of a primitive say, said of the run of the primitive. A lemma
   of the model.

   THIS FILE NAMES THE MODEL ONLY, and one file that moves to the model
   with it (FlambdaModelIntArithOtherPrimitiveSpec.v, for [negation_of]
   and [complement_of]). It names no file of Simplify in Rocq. It is in
   this folder because nothing lands outside the folder until the
   model's stage 140 has landed. After that it moves to the model,
   beside simplify/FlambdaSimplifyPrimitivesSpec.v, and its owner is
   the owner of that file.

   This file is to be reviewed: the four definitions and the
   statements.

   Why. The statements of the model about a primitive of which Simplify
   knows the result are about the [Let] that binds it: the [Let] is
   refined by the [Let] of a constant, or it is [Invalid]
   (simplify/FlambdaSimplifyArithSpec.v,
   simplify/FlambdaSimplifyPrimitivesSpec.v). A proof that follows a
   run of the machine asks the same facts of the run of the defining
   expression (FlambdaSemanticsSpec.exec_named). The proofs of the
   model have these facts on their way, without a name. Here they have
   names.

   What is said of a run. Each of the three is said of every state
   that satisfies the environment strictly, on every heap and with
   every read record.
   - [never_runs tenv d]: [d] has no value.
   - [runs_as tenv d d']: where [d] runs, [d'] runs to the same value,
     the same heap and the same record. At [Simple s] that is: the
     value is the value of [s], and the heap and the record are as
     they came ([runs_as_simple_statement]).
   - [runs_typed tenv d ty]: every value that a run of [d] gives
     satisfies [ty], under the variables of the machine. This is the
     third branch of [outcome_sound]
     (simplify/FlambdaSimplifyPassProofs.v).
   None has a premise on the kind of the value.
   The statements about the [Let] follow from the first two:
   [never_runs_let_statement], [runs_as_let_statement].
   [type_satisfied_in_valuation_statement] takes the type of the third
   from the variables of the machine to a valuation that agrees with
   them, with the variable of the [Let] bound.

   The type of an argument. [argument_typed tenv arg ty]: [ty] is the
   type that the environment answers for [arg]
   (FlambdaSimplifyPrimitivesSpec.argument_type), or the type that it
   answers for a [Simple] of which [arg] is the canonical element.
   Simplify simplifies the arguments of a primitive first
   (middle_end/flambda2/simplify/simplify_primitive.ml): the primitive
   that it then looks at has the canonical elements for arguments, with
   the types that the environment answered for the arguments of the
   term. [argument_type] is not what holds of a canonical element and
   such a type: an environment that the tests of the model accept can
   have a [Simple] and its canonical element at two kinds
   ([Typing_env.add_alias] does not look at kinds; that the two are of
   one kind is the premise [aliases_kinded] of
   types/env/FlambdaTypingEnvKindedSpec.v), and then the type that it
   answers for the canonical element is another. [argument_typed]
   needs no premise about kinds.
   - [argument_typed_argument_statement],
     [argument_typed_canonical_statement]: the two ways to have it.
   - [argument_typed_well_formed_statement]: such a type is well
     formed, so [well_formed_input] of it asks only that the types of
     the environment are well formed.
   - [argument_typed_satisfied_statement]: the value of the argument
     has the type. It is
     [FlambdaSimplifyPrimitivesSpec.argument_type_satisfied_statement]
     for [argument_typed].

   The primitives. Each statement has the premises of the statement
   about the [Let] that it stands beside, with [argument_typed] in the
   place of [argument_type].
   - [prim_canonical_runs_statement]: a primitive at the canonical
     elements of its arguments runs as the primitive runs
     ([FlambdaSimplifyPrimitivesSpec.let_prim_canonical_statement]).
     It is an equality of the two runs.
   - [int_arith_tagged_runs_statement]: the four conclusions of
     [FlambdaSimplifyArithSpec.let_int_arith_tagged_statement].
   - [int_arith_tagged_prim_runs_statement]: the four conclusions of
     [let_int_arith_tagged_prim_statement]
     (FlambdaModelIntArithOtherPrimitiveSpec.v).
   - [int_arith_tagged_these_runs_statement]: the value has the type
     of the tagged immediates of a list that has every result
     ([int_arith_tagged_these_typed_statement] of
     FlambdaModelIntArithTheseTypedSpec.v, for [argument_typed]).
   - [int_arith_tagged_any_runs_statement]: the value is a tagged
     immediate, whatever the arguments (the proof of
     [FlambdaSimplifyArithSpec.let_int_arith_tagged_unknown_statement]
     shows it on its way).
   - [int_comp_tagged_none_runs_statement],
     [int_comp_tagged_one_runs_statement],
     [int_comp_tagged_these_runs_statement]: the three statements of
     FlambdaModelIntCompPossibleSpec.v about the comparison of tagged
     immediates.
   - [phys_equal_runs_statement]:
     [FlambdaSimplifyPrimitivesSpec.let_phys_equal_statement].

   What is assumed is what those files assume: the states satisfy the
   environment strictly (decision D26); the types asked about and the
   types of the environment are well formed (decision D32); the width
   of the tagged immediates is that of a 64-bit target (decision D17);
   a division by zero has no value (decision D14).

   Not here: that Simplify makes these rewrites, and on which inputs;
   the environment after the [Let]; the kind of the value
   ([prim_kind_sound], simplify/FlambdaSimplifyPassProofs.v, is about
   the run already); the unary primitives.

   The proofs are in FlambdaModelPrimitiveRunsProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaPrimitiveModel FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeWellFormedSpec FlambdaTypeMeaningSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvExamplesSpec FlambdaTypingEnvRefinementSpec FlambdaProvers
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec FlambdaSimplifyArithSpec.
From SimplifyPortAgainstModel Require Import
  FlambdaModelIntArithOtherPrimitiveSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* What is said of a run                                                    *)
(* ======================================================================== *)

(* The defining expression has no value, in the states that satisfy the
   environment, on whatever heap and with whatever record the machine
   runs it. *)
Definition never_runs (tenv : Typing_env.t) (d : named) : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env),
    env_satisfies_strictly tenv statics vars ->
    exec_named statics hp rd vars d = None.

(* Where [d] runs, in such a state, [d'] runs to the same value, the
   same heap and the same record. Nothing is asked where [d] has no
   value. *)
Definition runs_as (tenv : Typing_env.t) (d d' : named) : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (v : value),
    env_satisfies_strictly tenv statics vars ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    exec_named statics hp rd vars d' = Some (v, hp', rd').

(* Every value that a run of [d] gives, in such a state, satisfies the
   type, under the variables of the machine. *)
Definition runs_typed (tenv : Typing_env.t) (d : named) (ty : flambda_type)
    : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (v : value),
    env_satisfies_strictly tenv statics vars ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    type_satisfied statics vars v ty.

(* To run as a [Simple] is to have its value and to leave the heap and
   the record as they came. *)
Definition runs_as_simple_statement : Prop :=
  ∀ (tenv : Typing_env.t) (d : named) (s : simple),
    runs_as tenv d (Simple s)
    <-> ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
          (vars : env) (v : value),
          env_satisfies_strictly tenv statics vars ->
          exec_named statics hp rd vars d = Some (v, hp', rd') ->
          eval_simple vars s = Some v ∧ hp' = hp ∧ rd' = rd.

(* The statements about a [Let] follow. *)
Definition never_runs_let_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (d : named) (body : expr),
    never_runs tenv d ->
    expr_equivalent_under tenv (Let x declared d body) Invalid.

Definition runs_as_let_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (d d' : named) (body : expr),
    runs_as tenv d d' ->
    expr_refines_under tenv (Let x declared d body) (Let x declared d' body).

(* A type whose variables may occur in terms says the same of a value
   under the variables of the machine and under a valuation that agrees
   with them, with one more variable bound, which the environment has
   not. The valuation with the variable of a [Let] bound to the value is
   such a one. (FlambdaTypeMeaningSpec.type_satisfied_coincide_statement
   is the fact for any two lists of variables.) *)
Definition type_satisfied_in_valuation_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars valuation : env)
    (x : variable) (v w : value) (ty : flambda_type),
    Typing_env.mem None tenv (Name_var x) = false ->
    (∀ y : variable, y ∈ free_variables ty -> in_scope_in_terms tenv y) ->
    agrees_in_terms tenv valuation vars ->
    (type_satisfied statics vars v ty
     <-> type_satisfied statics ((x, w) :: valuation) v ty).

(* ======================================================================== *)
(* The type of an argument                                                  *)
(* ======================================================================== *)

(* The type that Simplify has for an argument where it simplifies a
   primitive: the type of the argument ([argument_type]), or the type
   of a [Simple] of which the argument is the canonical element. *)
Definition argument_typed (tenv : Typing_env.t) (arg : simple)
    (ty : flambda_type) : Prop :=
  ∃ a : simple,
    argument_type tenv a ty ∧ (a = arg ∨ canonical_in_terms tenv a arg).

Definition argument_typed_argument_statement : Prop :=
  ∀ (tenv : Typing_env.t) (a : simple) (ty : flambda_type),
    argument_type tenv a ty -> argument_typed tenv a ty.

Definition argument_typed_canonical_statement : Prop :=
  ∀ (tenv : Typing_env.t) (a canonical : simple) (ty : flambda_type),
    argument_type tenv a ty ->
    canonical_in_terms tenv a canonical ->
    argument_typed tenv canonical ty.

(* Such a type is an alias type, which is well formed. *)
Definition argument_typed_well_formed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (arg : simple) (ty : flambda_type),
    argument_typed tenv arg ty -> type_well_formed ty = true.

(* In a state that satisfies the environment, the value of the argument
   has the type, under a valuation that satisfies the environment and
   agrees with the machine. *)
Definition argument_typed_satisfied_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env) (arg : simple)
    (ty : flambda_type) (v : value),
    env_satisfies_strictly tenv statics vars ->
    argument_typed tenv arg ty ->
    eval_simple vars arg = Some v ->
    ∃ valuation : env,
      typing_env_satisfied_strictly statics valuation tenv
      ∧ agrees_in_terms tenv valuation vars
      ∧ type_satisfied statics valuation v ty.

(* ======================================================================== *)
(* The canonical elements of the arguments                                  *)
(* ======================================================================== *)

(* A primitive at the canonical elements of its arguments runs as the
   primitive runs: the two runs are equal, where the first has a value
   and where it has none. *)
Definition prim_canonical_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (p : prim) (args args' : list simple),
    Forall2 (canonical_in_terms tenv) args args' ->
    ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env),
      env_satisfies_strictly tenv statics vars ->
      exec_named statics hp rd vars (Prim p args')
      = exec_named statics hp rd vars (Prim p args).

(* ======================================================================== *)
(* The arithmetic of tagged immediates                                      *)
(* ======================================================================== *)

(* [Simplify_binary_primitive], for [Int_arith] on tagged immediates.
   Over the numbers that the two arguments may be:
   - if the operation has no result but one number, the primitive runs
     as that constant;
   - if it has no result but its second argument, the primitive runs as
     that argument; likewise for the first;
   - if it has no result, the primitive has no value. *)
Definition int_arith_tagged_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (op : binary_int_arith_op) (arg1 arg2 : simple)
    (ty1 ty2 : flambda_type),
    argument_typed tenv arg1 ty1 ->
    argument_typed tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    let arith :=
      Prim (Binary (Int_arith Standard_tagged_immediate op)) [arg1; arg2]
    in
    let results (holds : Z -> Z -> option Z -> Prop) : Prop :=
      ∀ i1 i2 : Z,
        possible_tagged_immediate tenv ty1 i1 ->
        possible_tagged_immediate tenv ty2 i2 ->
        holds i1 i2 (eval_int_arith tagged_width op i1 i2)
    in
    (∀ result : Z,
      results (fun _ _ r => ∀ r' : Z, r = Some r' -> r' = result) ->
      runs_as tenv arith (Simple (Const (Tagged_immediate result))))
    ∧ (results (fun _ i2 r => ∀ r' : Z, r = Some r' -> r' = i2) ->
       runs_as tenv arith (Simple arg2))
    ∧ (results (fun i1 _ r => ∀ r' : Z, r = Some r' -> r' = i1) ->
       runs_as tenv arith (Simple arg1))
    ∧ (results (fun _ _ r => r = None) -> never_runs tenv arith).

(* Where the answer is another primitive. Over the numbers that the two
   arguments may be:
   - if the operation has no result but the negation of its second
     argument, the primitive runs as the negation of that argument;
     likewise for the first;
   - if it has no result but the complement of its second argument, the
     primitive runs as the complement of that argument; likewise for
     the first. *)
Definition int_arith_tagged_prim_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (op : binary_int_arith_op) (arg1 arg2 : simple)
    (ty1 ty2 : flambda_type),
    argument_typed tenv arg1 ty1 ->
    argument_typed tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    let arith :=
      Prim (Binary (Int_arith Standard_tagged_immediate op)) [arg1; arg2]
    in
    let results (holds : Z -> Z -> option Z -> Prop) : Prop :=
      ∀ i1 i2 : Z,
        possible_tagged_immediate tenv ty1 i1 ->
        possible_tagged_immediate tenv ty2 i2 ->
        holds i1 i2 (eval_int_arith tagged_width op i1 i2)
    in
    (results
       (fun _ i2 r =>
          ∀ r' : Z,
            r = Some r' -> eval_int_arith tagged_width Sub 0 i2 = Some r') ->
     runs_as tenv arith (negation_of arg2))
    ∧ (results
         (fun i1 _ r =>
            ∀ r' : Z,
              r = Some r' -> eval_int_arith tagged_width Sub 0 i1 = Some r') ->
       runs_as tenv arith (negation_of arg1))
    ∧ (results
         (fun _ i2 r =>
            ∀ r' : Z,
              r = Some r' ->
              r' = eval_unary_int_arith Standard_tagged_immediate Not i2) ->
       runs_as tenv arith (complement_of arg2))
    ∧ (results
         (fun i1 _ r =>
            ∀ r' : Z,
              r = Some r' ->
              r' = eval_unary_int_arith Standard_tagged_immediate Not i1) ->
       runs_as tenv arith (complement_of arg1)).

(* Where the primitive stays with the type of the results: every value
   of the primitive has the type of the tagged immediates of a list
   that has every result. *)
Definition int_arith_tagged_these_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (op : binary_int_arith_op) (arg1 arg2 : simple)
    (ty1 ty2 : flambda_type) (results : list Z),
    argument_typed tenv arg1 ty1 ->
    argument_typed tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    (∀ i1 i2 r : Z,
      possible_tagged_immediate tenv ty1 i1 ->
      possible_tagged_immediate tenv ty2 i2 ->
      eval_int_arith tagged_width op i1 i2 = Some r ->
      r ∈ results) ->
    runs_typed tenv
      (Prim (Binary (Int_arith Standard_tagged_immediate op)) [arg1; arg2])
      (these_tagged_immediates results).

(* Whatever the arguments are, every value of the primitive is a tagged
   immediate. *)
Definition int_arith_tagged_any_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (op : binary_int_arith_op) (arg1 arg2 : simple),
    runs_typed tenv
      (Prim (Binary (Int_arith Standard_tagged_immediate op)) [arg1; arg2])
      any_tagged_immediate.

(* ======================================================================== *)
(* A comparison of tagged immediates                                        *)
(* ======================================================================== *)

(* [Simplify_binary_primitive], for [Int_comp] on tagged immediates: if
   there is no pair of numbers that the two arguments may be, the
   primitive has no value. *)
Definition int_comp_tagged_none_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (behaviour : int_comparison_behaviour)
    (arg1 arg2 : simple) (ty1 ty2 : flambda_type),
    argument_typed tenv arg1 ty1 ->
    argument_typed tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    (∀ i1 i2 : Z,
      possible_tagged_immediate tenv ty1 i1 ->
      possible_tagged_immediate tenv ty2 i2 ->
      False) ->
    never_runs tenv
      (Prim (Binary (Int_comp Standard_tagged_immediate behaviour))
         [arg1; arg2]).

(* If the comparison is one number on every pair of numbers that the
   two arguments may be, the primitive runs as that constant. *)
Definition int_comp_tagged_one_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (behaviour : int_comparison_behaviour)
    (arg1 arg2 : simple) (ty1 ty2 : flambda_type) (c : Z),
    argument_typed tenv arg1 ty1 ->
    argument_typed tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    (∀ i1 i2 : Z,
      possible_tagged_immediate tenv ty1 i1 ->
      possible_tagged_immediate tenv ty2 i2 ->
      eval_int_comp tagged_width behaviour i1 i2 = c) ->
    runs_as tenv
      (Prim (Binary (Int_comp Standard_tagged_immediate behaviour))
         [arg1; arg2])
      (Simple (Const (Naked_immediate c))).

(* Where the primitive stays with the type of the results: every value
   of the primitive has the type of the naked immediates of a list
   that has every result. *)
Definition int_comp_tagged_these_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (behaviour : int_comparison_behaviour)
    (arg1 arg2 : simple) (ty1 ty2 : flambda_type) (results : list Z),
    argument_typed tenv arg1 ty1 ->
    argument_typed tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    (∀ i1 i2 : Z,
      possible_tagged_immediate tenv ty1 i1 ->
      possible_tagged_immediate tenv ty2 i2 ->
      eval_int_comp tagged_width behaviour i1 i2 ∈ results) ->
    runs_typed tenv
      (Prim (Binary (Int_comp Standard_tagged_immediate behaviour))
         [arg1; arg2])
      (these_naked_immediates results).

(* ======================================================================== *)
(* Physical equality                                                        *)
(* ======================================================================== *)

(* [Simplify_binary_primitive.simplify_phys_equal]: where
   [Provers.prove_physical_equality] proves a boolean of the types of
   the two arguments, the primitive runs as that boolean for [Phys_eq]
   and as the other one for [Phys_neq]. *)
Definition phys_equal_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (op : equality_comparison) (arg1 arg2 : simple)
    (ty1 ty2 : flambda_type) (b : bool),
    argument_typed tenv arg1 ty1 ->
    argument_typed tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    Provers.prove_physical_equality tenv ty1 ty2
    = Some (Proof_of_property.Proved b) ->
    let result := match op with Phys_eq => b | Phys_neq => negb b end in
    runs_as tenv (Prim (Binary (Phys_equal op)) [arg1; arg2])
      (Simple (Const (Naked_immediate (if result then 1 else 0)))).
