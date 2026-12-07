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


(* This file states facts of the model about the run of the defining
   expression of a [Let] that binds a primitive. The model's statements about
   such a [Let] (FlambdaSimplifyPrimitivesSpec.v and
   FlambdaSimplifyArithSpec.v, in deprecated/simplify/) give conditions under
   which the [Let] is refined by another [Let], for example that of a
   constant, or is equivalent to [Invalid]. A proof that follows a run of the
   machine needs the same facts of the run of the defining expression
   ([exec_named]). The file names only the model and
   FlambdaModelIntArithOtherPrimitiveSpec.v. README.md explains the terms
   model and strictly satisfies.

   [argument_typed] relates an argument of a primitive to a type that
   Simplify may have for it. Simplify simplifies the arguments first
   (middle_end/flambda2/simplify/simplify_primitive.ml), so the argument may
   be the canonical element of the argument of the term, with the latter's
   type. A typing environment can give the two different kinds
   ([Typing_env.add_alias] does not look at kinds), and then different types.

   The statements about a primitive use [argument_typed] where the model's
   statements about the [Let] use [argument_type]. The statements about runs
   concern states that strictly satisfy the typing environment (D26). Where
   they use [well_formed_input], the argument types and the types of the
   environment must be well formed (D32). Tagged immediates have the width of
   a 64-bit target (D17), and a division by zero has no value (D14). The
   proofs are in FlambdaModelPrimitiveRunsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeWellFormedSpec FlambdaTypeMeaningSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvExamplesSpec FlambdaTypingEnvRefinementSpec FlambdaProvers
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec FlambdaSimplifyArithSpec.
From SimplifyAgainstModel Require Import
  FlambdaModelIntArithOtherPrimitiveSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* Runs of a defining expression                                            *)
(* ======================================================================== *)

(* [d] has no value from any state that strictly satisfies [tenv], whatever
   the heap and the read record. *)
Definition never_runs (tenv : Typing_env.t) (d : named) : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env),
    env_satisfies_strictly tenv statics vars ->
    exec_named statics hp rd vars d = None.

(* Wherever [d] returns a value from such a state, [d'] returns the same
   value, heap and record. Nothing is asked where [d] has no value. *)
Definition runs_as (tenv : Typing_env.t) (d d' : named) : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (v : value),
    env_satisfies_strictly tenv statics vars ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    exec_named statics hp rd vars d' = Some (v, hp', rd').

(* Every value that [d] returns from such a state satisfies [ty], under the
   variables of the machine. *)
Definition runs_typed (tenv : Typing_env.t) (d : named) (ty : flambda_type)
    : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (v : value),
    env_satisfies_strictly tenv statics vars ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    type_satisfied statics vars v ty.

(* [d] runs as [Simple s] exactly when every run of [d] from such a state
   that returns gives the value of [s] and leaves the heap and the record
   unchanged. *)
Definition runs_as_simple_statement : Prop :=
  ∀ (tenv : Typing_env.t) (d : named) (s : simple),
    runs_as tenv d (Simple s)
    <-> ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
          (vars : env) (v : value),
          env_satisfies_strictly tenv statics vars ->
          exec_named statics hp rd vars d = Some (v, hp', rd') ->
          eval_simple vars s = Some v ∧ hp' = hp ∧ rd' = rd.

(* The model's statements about the [Let] follow. *)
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

(* If [tenv] does not bind [x] and the variables of [ty] may occur in terms,
   a value satisfies [ty] under the variables of the machine if and only if
   it does, with [x] bound, under a valuation that agrees with them on the
   variables that may occur in terms. *)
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

(* [ty] is a type that Simplify may have for [arg] where it simplifies a
   primitive: the type of [arg] ([argument_type]), or that of a [Simple]
   whose canonical element is [arg]. *)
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

(* In a state that strictly satisfies [tenv], the value of the argument has
   the type, under some valuation that strictly satisfies [tenv] and agrees
   with the machine on the variables that may occur in terms. *)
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

(* With its arguments replaced by their canonical elements, a primitive
   runs exactly as before, whether or not it has a value. *)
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

(* [Int_arith] on tagged immediates, over the numbers that the arguments may
   be ([possible_tagged_immediate]). If every result of the operation is
   [result], the primitive runs as that constant. If every result is the
   second argument, or the first, it runs as that argument. If the operation
   has no result, the primitive has no value. *)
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

(* If, over the numbers that the arguments may be, every result of the
   operation is the negation of the second argument, or of the first, the
   primitive runs as [negation_of] that argument; likewise for the
   complement and [complement_of]. *)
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

(* If [results] holds every result of the operation over the numbers that
   the arguments may be, every value of the primitive has the type of the
   tagged immediates of [results]. *)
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

(* Whatever the arguments, every value of the primitive is a tagged
   immediate. *)
Definition int_arith_tagged_any_runs_statement : Prop :=
  ∀ (tenv : Typing_env.t) (op : binary_int_arith_op) (arg1 arg2 : simple),
    runs_typed tenv
      (Prim (Binary (Int_arith Standard_tagged_immediate op)) [arg1; arg2])
      any_tagged_immediate.

(* ======================================================================== *)
(* A comparison of tagged immediates                                        *)
(* ======================================================================== *)

(* [Int_comp] on tagged immediates: if there is no pair of numbers that the
   two arguments may be, the primitive has no value. *)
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

(* If the comparison gives [c] on every pair of numbers that the arguments
   may be, the primitive runs as the naked immediate [c]. *)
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

(* If [results] holds the comparison of every pair of numbers that the
   arguments may be, every value of the primitive has the type of the naked
   immediates of [results]. *)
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

(* As in [Simplify_binary_primitive.simplify_phys_equal]: where
   [Provers.prove_physical_equality] proves [b] of the two argument types,
   [Phys_eq] runs as the naked immediate 1 if [b] is true and 0 if not, and
   [Phys_neq] as the other number. *)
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
