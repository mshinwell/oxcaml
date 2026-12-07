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


(* The readings and contracts of physical equality: what the theorems about
   [simplify_phys_equal], such as the one of SimplifyPhysEqualSpec.v,
   assume beyond SimplifyReadingsSpec.v and SimplifyContractsSpec.v.
   README.md explains the terms reading, contract, model and Rocq text of
   Simplify.

   Section 1 defines the model's comparison and term of physical equality,
   the case that the claim about the prover leaves out, and a reading of
   the inputs of [simplify_phys_equal]. That reading includes the term,
   since [primitive_reads] (SimplifyReadingsSpec.v) gives no reading of a
   physical equality.

   Section 2 declares the group [physical_equality]: three unproved claims
   about declared functions of the compiler. The claim about
   [DA.typing_env] is in the group [accumulator]
   (SimplifyAccumulatorContractsSpec.v).

   Paths of the compiler's files are relative to middle_end/flambda2/. The
   compiler lines cited are those that were read; none is transcribed. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind
  FlambdaPrimitive.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProvers FlambdaProversSpec FlambdaSimplifyPassSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_primitive Simple
  Simplify_primitive_result Target_ocaml_int Target_system.
From SimplifyAgainstModel Require Export SimplifyContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is defined                                                       *)
(* ======================================================================== *)

(* The model's comparison that corresponds to the compiler's [op]. *)
Definition equality_of_compiler (op : P.equality_comparison)
    : FlambdaPrimitive.equality_comparison :=
  match op with
  | P.Eq_ => FlambdaPrimitive.Phys_eq
  | P.Neq_ => FlambdaPrimitive.Phys_neq
  end.

(* The model's term of physical equality on two simples. *)
Definition phys_equal (op : P.equality_comparison)
    (arg1_m arg2_m : FlambdaIdentifiers.simple) : FlambdaTermLanguage.named :=
  FlambdaTermLanguage.Prim
    (FlambdaPrimitive.Binary
       (FlambdaPrimitive.Phys_equal (equality_of_compiler op)))
    [arg1_m; arg2_m].

(* Both types alias the poison constant of one kind. A poison constant of
   the compiler also carries a string, which the model's lacks (the comment
   on [Reg_width_const.equal] at the head of the model's
   types/provers/FlambdaProvers.v). *)
Definition two_poisons_of_one_kind
    (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type) : Prop :=
  exists k : FlambdaKind.flambda_kind,
    FlambdaTypeGrammar.get_alias_opt ty1_m
    = Some (FlambdaIdentifiers.Const (FlambdaIdentifiers.Poison k))
    /\ FlambdaTypeGrammar.get_alias_opt ty2_m
       = Some (FlambdaIdentifiers.Const (FlambdaIdentifiers.Poison k)).

(* A reading of the inputs of [simplify_phys_equal]: [dacc] has [tenv] as a
   reading, the arguments and their types have readings, and [term] is the
   physical equality [op] of two simples with the readings of the arguments. *)
Definition phys_equal_inputs_read (R : readings) (dacc : DA.t)
    (term : Named.t) (op : P.equality_comparison) (arg1 : Simple.t)
    (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (arg1_m : FlambdaIdentifiers.simple)
    (ty1_m : FlambdaTypeGrammar.flambda_type)
    (arg2_m : FlambdaIdentifiers.simple)
    (ty2_m : FlambdaTypeGrammar.flambda_type) : Prop :=
  accumulator_reads R dacc tenv
  /\ simple_reads R arg1 arg1_m
  /\ type_reads R arg1_ty ty1_m
  /\ simple_reads R arg2 arg2_m
  /\ type_reads R arg2_ty ty2_m
  /\ exists (a1 a2 : Simple.t) (dbg : Debuginfo.t),
       term
       = Simplify.decl.Flambda.Prim (P.Binary (P.Phys_equal op) a1 a2)
           dbg
       /\ simple_reads R a1 arg1_m
       /\ simple_reads R a2 arg2_m.

(* ======================================================================== *)
(* 2. The group                                                             *)
(* ======================================================================== *)

Record physical_equality (R : readings) : Prop := {
  (* If [T.prove_physical_equality] answers [Proved b], the model's prover
     answers [Proved b] of the readings, where the typing environment and
     both types have readings, and the model's types are well-formed inputs
     in that environment and do not both alias the poison constant of one
     kind. For types that alias different symbols the compiler answers
     [Proved false]; if their readings alias one symbol of the model, the
     model answers [Proved true]. Types that alias two different variables
     whose readings are one variable are a like case: the model answers
     [Proved true], and the compiler compares their heads. *)
  (* Evidence: types/provers.ml lines 1597 to 1624, read against the
     model's [prove_physical_equality] (types/provers/FlambdaProvers.v). The
     two branch alike on the aliases of the two types except where both are
     aliases of constants. *)
  (* CR mshinwell: this field is false of the compiler for a reading that covers
     the witness in README.md, section "Claims that do not hold of the
     compiler": of two types of boxed 64-bit integers, one that holds the number
     0 and one that holds an alias of a constant that the reading gives as the
     naked 64-bit 0, the compiler's prover answers [Proved false], but the
     model's answers [Unknown]. After a reset, the identifier of that alias
     describes the naked 64-bit 4294967297. *)
  prover_phys_equal :
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
      env_reads R te tenv ->
      type_reads R ty1 ty1_m ->
      type_reads R ty2 ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      if_returns (T.prove_physical_equality te ty1 ty2)
        (fun answer =>
           forall b : bool,
             answer = T.Proved b ->
             FlambdaProvers.Provers.prove_physical_equality tenv ty1_m ty2_m
             = Some (FlambdaProvers.Proof_of_property.Proved b));
  (* At any machine width, if [Simple.untagged_const_bool] returns, its
     result has the model's naked immediate 1 as its reading for true and 0
     for false. *)
  (* Evidence: term_basics/simple.ml lines 28 to 37,
     identifiers/reg_width_const.ml (the untagged constants true and false)
     and numbers/target_ocaml_int.ml lines 337 to 342. The reading of the
     constant follows tests/semantics/types/type_converter.ml, which has no
     Rocq counterpart. *)
  (* CR mshinwell: this field cannot hold together with
     [make_constant_of_number] and [make_zero] of [makers]; the CR at
     [make_constant_of_number] in SimplifyContractsSpec.v says why. *)
  make_bool_constant :
    forall (machine_width : Target_system.Machine_width.t) (b : bool),
      if_returns (Simple.untagged_const_bool machine_width b)
        (fun s =>
           simple_reads R s (FlambdaSimplifyPassSpec.naked_bool_const b));
  (* The type of the naked immediates of [Target_ocaml_int.all_bools], at
     any machine width, has the model's [any_naked_bool] as its reading. *)
  (* Evidence: this type is the compiler's [any_naked_bool]
     (types/grammar/more_type_creators.ml lines 119 to 120); see also
     numbers/target_ocaml_int.ml lines 615 to 616. *)
  type_any_naked_bool :
    forall machine_width : Target_system.Machine_width.t,
      if_returns
        (Simplify.decl.Target_ocaml_int.all_bools machine_width)
        (fun bools =>
           if_returns (T.these_naked_immediates bools)
             (fun ty => type_reads R ty FlambdaTypeGrammar.any_naked_bool))
}.
