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


(* The theorem here is about [Tagged_arith.simplify], which simplifies the
   integer arithmetic of tagged immediates in the Rocq text of Simplify.
   README.md explains the terms reading, contract, model and Rocq text of
   Simplify. The proof is in SimplifyIntArithTaggedBindsProofs.v.

   If the function returns a result [r], then [result_binds] and
   [does_not_reify] hold of [r], for the model's term of the operation [op] on
   the readings of the two arguments, at the kind [Value]. Here [tenv] is a
   reading of the typing environment of [dacc].

   The theorem assumes eleven groups of contracts, including [alias_types]
   below. It assumes that the inputs have readings, that the environment of
   [dacc] gives the machine width 64 bits, that the numbers that the prover of
   tagged immediates answers fit ([answer_fits]), and that the argument types
   are well formed. It assumes [argument_typed] of each argument
   (FlambdaModelPrimitiveRunsSpec.v): its type may be that of a simple whose
   canonical element is the argument. It assumes that both argument types have
   the kind [Value], since Simplify may give the result variable the alias
   type of an argument. Last, it assumes [binds_premises], with
   [arith_result_type] as the types that the function may give the result
   variable. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Name Simple
  Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec.
From SimplifyAgainstModel Require Export SimplifyResultBindsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The alias type of the other argument                                  *)
(* ======================================================================== *)

(* This is the kind that the Rocq text of Simplify gives the results of the
   arithmetic of tagged immediates, by [K.Standard_int_or_float.to_kind]. *)
Definition kind_of_tagged_results : K.t :=
  Simplify.Simplify_binary_primitive.K_Standard_int_or_float_to_kind
    K.Standard_int_or_float.Tagged_immediate.

Record alias_types (R : readings) : Prop := {
  (* If [T.alias_type_of] at [kind_of_tagged_results] returns a type for a
     simple with the reading [s_m], the type has the reading
     [alias_type_of Value s_m], whatever the kind of the simple. *)
  (* Assumed, not proved. Evidence: types/grammar/type_grammar.ml lines 4314
     to 4316 build the alias type of a simple, and kinds/flambda_kind.ml lines
     1327 to 1329 give tagged immediates the kind of values. *)
  alias_of_tagged :
    forall (s : Simple.t) (s_m : simple),
      simple_reads R s s_m ->
      if_returns (T.alias_type_of kind_of_tagged_results s)
        (fun ty => type_reads R ty (alias_type_of Value s_m))
}.

(* ======================================================================== *)
(* 2. The types that the function may give the variable                     *)
(* ======================================================================== *)

(* These are the types that [Tagged_arith.simplify] may give the result
   variable of a result that is not Invalid: the type of the tagged
   immediates of a list, that of any tagged immediate, and the alias types
   of the two arguments. *)
Definition arith_result_type (arg1_m arg2_m : simple) (ty_m : flambda_type)
    : Prop :=
  (exists l : list Z, ty_m = these_tagged_immediates l)
  \/ ty_m = any_tagged_immediate
  \/ ty_m = alias_type_of Value arg1_m
  \/ ty_m = alias_type_of Value arg2_m.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* [term] is the term given to Simplify and [x] the result variable, with
   the reading [x_m]. *)
Definition simplify_arith_tagged_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (op : P.binary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
      inputs_read R dacc term arg1 arg1_ty arg2 arg2_ty tenv
        (arith op arg1_m arg2_m) arg1_m ty1_m arg2_m ty2_m ->
      (* CR-someday mshinwell: the next three premises leave out runs whose
         machine width is not 64 bits, and runs in which the prover of tagged
         immediates answers a number that does not fit. *)
      width_is_64 dacc ->
      answer_fits R dacc arg1_ty ->
      answer_fits R dacc arg2_ty ->
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaTypeGrammar.kind ty1_m = Value ->
      FlambdaTypeGrammar.kind ty2_m = Value ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      binds_premises R X var_of good good' dacc x tenv x_m
        (arith op arg1_m arg2_m) Value (arith_result_type arg1_m arg2_m) ->
      if_returns
        (Tagged_arith.simplify op dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m Value tenv
             (arith op arg1_m arg2_m) r
           /\ does_not_reify r).
