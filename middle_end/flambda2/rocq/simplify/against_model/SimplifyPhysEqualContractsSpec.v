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


(* THE READINGS AND THE CONTRACTS OF PHYSICAL EQUALITY: what the theorem
   of SimplifyPhysEqualSpec.v about [simplify_phys_equal] of Simplify
   takes beyond SimplifyReadingsSpec.v and SimplifyContractsSpec.v,
   which it does not change.

   1. DEFINED: the reading of the comparison, the model's term of
      physical equality, the one case that the prover's claim leaves
      out, and the reading of the inputs. [primitive_reads] of
      SimplifyReadingsSpec.v reads no physical equality, so the term
      that Simplify is given is read here.
   2. THE GROUP [physical_equality]: three claims about declared
      functions of the compiler. The claim about [DA.typing_env] is the
      shared group [accumulator] (SimplifyAccumulatorContractsSpec.v).
      Each field has one line of what it says and one line of evidence
      that begins ASSUMED. A CONTRACT IS ASSUMED, NOT PROVED; evidence
      is not a proof. The lines are of files under middle_end/flambda2/
      of the tree of this commit, but rocq/, which is under it too.

      This file follows no file of the compiler: the lines that it names
      as read are named, and none is taken. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel
  FlambdaPrimitiveModel.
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

(* The comparison of the compiler as the model's. *)
Definition equality_of_compiler (op : P.equality_comparison)
    : FlambdaPrimitiveModel.equality_comparison :=
  match op with
  | P.Eq_ => FlambdaPrimitiveModel.Phys_eq
  | P.Neq_ => FlambdaPrimitiveModel.Phys_neq
  end.

(* The model's term of physical equality on two simples. *)
Definition phys_equal (op : P.equality_comparison)
    (arg1_m arg2_m : FlambdaModel.simple) : FlambdaModel.named :=
  FlambdaModel.Prim
    (FlambdaPrimitiveModel.Binary
       (FlambdaPrimitiveModel.Phys_equal (equality_of_compiler op)))
    [arg1_m; arg2_m].

(* THE CASE LEFT OUT: the two types are the alias types of the poison
   constant of one kind. A poison constant of the compiler has a string
   beside its kind, and the model's has the kind only, so two poison
   constants of one kind and of two strings are one constant of the
   model and two of the compiler. The case is recorded in the head of
   the model's types/provers/FlambdaProvers.v (235 to 240) and by the
   test (tests/semantics/types/provers_difftest.ml 1172 to 1179;
   provers_difftest.expected 803 to 805), beside the recorded
   discrepancy P1-1 of the compiler against the model
   (rocq/DECISIONS.md 1061 to 1063), which is of a poison against
   another constant. *)
Definition two_poisons_of_one_kind
    (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type) : Prop :=
  exists k : FlambdaKindModel.flambda_kind,
    FlambdaTypeGrammar.get_alias_opt ty1_m
    = Some (FlambdaModel.Const (FlambdaModel.Poison k))
    /\ FlambdaTypeGrammar.get_alias_opt ty2_m
       = Some (FlambdaModel.Const (FlambdaModel.Poison k)).

(* The inputs of [simplify_phys_equal] read as the model's: those of
   [inputs_read] of SimplifyReadingsSpec.v, but the term, which is the
   physical equality [op] of two simples that read as [arg1_m] and
   [arg2_m], with any debugging information. *)
Definition phys_equal_inputs_read (R : readings) (dacc : DA.t)
    (term : Named.t) (op : P.equality_comparison) (arg1 : Simple.t)
    (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (arg1_m : FlambdaModel.simple)
    (ty1_m : FlambdaTypeGrammar.flambda_type)
    (arg2_m : FlambdaModel.simple)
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
  (* [T.prove_physical_equality], asked of a typing environment and two
     types that read, the types being well-formed inputs and not the
     case left out: where it answers [Proved b], the model's prover
     answers [Proved b] of what they read as. Nothing is asked of the
     answer [Unknown]. The KNOWN counterexample, two poison constants
     of one kind and of two strings, is left out by the premise
     [~ two_poisons_of_one_kind]. THAT THE TWO PROVERS AGREE ON EVERY
     ANSWER [Proved] OUTSIDE IT REMAINS ASSUMED: the reading and the
     tests below support it and do not establish it. It takes for
     granted too that the reading keeps two different symbols apart,
     and two different variables ([type_of] is a function and nothing
     more: if two symbols read as one, the compiler answers
     [Proved false] and the model [Proved true]). *)
  (* ASSUMED. Tested: the two provers are run on the same inputs and
     compared (tests/semantics/types/prover_table.ml 374 to 383;
     provers_difftest.expected 319, 411 and 762: all agree, or the
     compiler stops with a fatal error); the case left out:
     provers_difftest.ml 1172 to 1179, provers_difftest.expected 803 to
     805, and the model's types/provers/FlambdaProvers.v 235 to 240.
     Read: types/provers.ml 1597 to 1624 against
     types/provers/FlambdaProvers.v 1612 to 1636 of the model: the
     branches on the aliases of the two types were read to be the same
     but where both are aliases of constants: a poison constant of the
     compiler has a string beside its kind, and the model's has the
     kind only. *)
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
  (* [Simple.untagged_const_bool] of a boolean, at any machine width,
     reads as the model's naked immediate 1 or 0. *)
  (* ASSUMED. Read: term_basics/simple.ml 28 to 37;
     identifiers/reg_width_const.ml (the untagged constants true and
     false); numbers/target_ocaml_int.ml 337 to 342. The reading of the
     constant: tests/semantics/types/type_converter.ml, which Rocq does
     not have. *)
  (* CR mshinwell: this field cannot hold together with
     [make_constant_of_number] and [make_zero] of [makers]; the CR at
     [make_constant_of_number] in SimplifyContractsSpec.v says why. *)
  make_bool_constant :
    forall (machine_width : Target_system.Machine_width.t) (b : bool),
      if_returns (Simple.untagged_const_bool machine_width b)
        (fun s =>
           simple_reads R s (FlambdaSimplifyPassSpec.naked_bool_const b));
  (* The type of the naked immediates of [Target_ocaml_int.all_bools],
     at any machine width, reads as the model's [any_naked_bool]. *)
  (* ASSUMED. Tested: the compiler's [any_naked_bool], which is this
     type (types/grammar/more_type_creators.ml 119 to 120), against the
     model's (tests/semantics/types/types_difftest.ml 530 and 768;
     types_difftest.expected 163), at the width of the tests only.
     Read: numbers/target_ocaml_int.ml 615 to 616. *)
  type_any_naked_bool :
    forall machine_width : Target_system.Machine_width.t,
      if_returns
        (Simplify.decl.Target_ocaml_int.all_bools machine_width)
        (fun bools =>
           if_returns (T.these_naked_immediates bools)
             (fun ty => type_reads R ty FlambdaTypeGrammar.any_naked_bool))
}.
