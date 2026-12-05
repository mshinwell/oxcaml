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


(* This file defines what the theorems of SimplifyMutableBlockLoadSpec.v and
   SimplifyBlockSetSpec.v need about the load and the store of a field of a
   block, with the group of contracts [block_access] that they assume beside
   the groups of the interface. README.md explains the terms reading,
   contract, model and Rocq text of Simplify.

   Section 1 declares the readings of a tag, of a number of the target and
   of the mark of a store ([block_readings]); the compiler's types of these
   are declared without a text. The theorems take the readings as
   parameters. Section 2 defines from them the readings of an access kind, a
   load and a store as the model's, after the conversion of terms in the
   tests (tests/tools/flsemantics.ml, [convert_or_unknown] and the cases of
   a load and a store). Section 3 defines [result_binds_as]: it is needed
   because [result_term_reads] gives no reading to a load or a store, so
   [result_binds] is false of a result whose term is one. Section 4 gives a
   result of the declared type as the record of the Rocq text.

   The seven fields of [block_access] are unproved claims about declared
   functions. The first five constrain what a call returns, if it returns.
   The last two say that [SPR.create_unknown] and [SPR.create_unit] run as
   their Rocq text ([runs_as_text]), which calls [DA.add_variable]; the
   theorems use [add_variable_starts] (SimplifyBindingSpec.v) for that call.
   The text then calls the declared [Simplified_named.create], for which
   [named_of_term] gives the result term. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_primitive_result.
From Simplify.decl Require Bound_var Downwards_acc Downwards_env
  Flambda Flambda2_types Flambda_kind Flambda_primitive Mutability
  Or_invalid Or_unknown Simple Simplified_named Simplify_primitive_result
  Tag Target_ocaml_int.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Export SimplifyResultBindsSpec
  FlambdaModelBlockLoadRunsSpec FlambdaModelBlockSetRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

Record block_readings : Type := {
  (* The integer of the tag of a scanned block, meant to be the tag itself
     ([Tag.Scannable.to_int] in tests/tools/flsemantics.ml 744). *)
  tag_of : Simplify.decl.Tag.Scannable.t -> Z;
  (* The integer of a number of the target, such as the size of a block or
     the index of a field, meant to be the number itself (the same file, 741
     and 750). *)
  int_of : Simplify.decl.Target_ocaml_int.t -> Z;
  (* The model's mark of a store, if it has one. It is meant to give
     [Assignment] to an assignment, whatever its mode, and nothing to an
     initialization (the same file, 2490 to 2509: the conversion takes only
     a store marked as an assignment). *)
  init_of :
    P.Init_or_assign.t -> option FlambdaPrimitiveModel.init_or_assign
}.

(* ======================================================================== *)
(* 2. What is defined: the two primitives                                   *)
(* ======================================================================== *)

(* The reading of a known value as an integer, or [None] if unknown. *)
Definition known_of {A : Type} (read : A -> Z)
    (known : Simplify.decl.Or_unknown.t A) : option Z :=
  match known with
  | Simplify.decl.Or_unknown.Known a => Some (read a)
  | Simplify.decl.Or_unknown.Unknown => None
  end.

Definition field_kind_of_compiler (k : P.Block_access_field_kind.t)
    : FlambdaPrimitiveModel.block_access_field_kind :=
  match k with
  | P.Block_access_field_kind.Any_value => FlambdaPrimitiveModel.Any_value
  | P.Block_access_field_kind.Immediate => FlambdaPrimitiveModel.Immediate
  end.

Definition mutability_of_compiler (m : Simplify.decl.Mutability.t)
    : FlambdaPrimitiveModel.mutability :=
  match m with
  | Simplify.decl.Mutability.Mutable => FlambdaPrimitiveModel.Mutable
  | Simplify.decl.Mutability.Immutable =>
    FlambdaPrimitiveModel.Immutable
  | Simplify.decl.Mutability.Immutable_unique =>
    FlambdaPrimitiveModel.Immutable_unique
  end.

(* The reading of an access kind of the compiler as the model's. Only an
   access kind of values has one: the model has no block of floats and no
   mixed block. *)
Definition access_kind_of_compiler (B : block_readings)
    (kind : P.Block_access_kind.t)
    : option FlambdaPrimitiveModel.block_access_kind :=
  match kind with
  | P.Block_access_kind.Values tag size field_kind =>
    Some
      (FlambdaPrimitiveModel.Block_access_values (known_of (tag_of B) tag)
         (known_of (int_of B) size) (field_kind_of_compiler field_kind))
  | P.Block_access_kind.Naked_floats _
  | P.Block_access_kind.Mixed _ _ _ _ =>
    None
  end.

(* A load has a reading when its access kind and its argument have
   readings: the model's [block_load] (FlambdaModelBlockLoadRunsSpec.v) on
   these readings, the mutability and the field index. *)
Definition block_load_reads (R : readings) (B : block_readings)
    (prim : P.t) (d : named) : Prop :=
  match prim with
  | P.Unary (P.Block_load kind mut field) arg =>
    exists (kind_m : FlambdaPrimitiveModel.block_access_kind)
      (arg_m : simple),
      access_kind_of_compiler B kind = Some kind_m
      /\ simple_reads R arg arg_m
      /\ d
         = block_load kind_m (mutability_of_compiler mut) (int_of B field)
             arg_m
  | _ => False
  end.

(* A store has a reading when its access kind, its mark and its two
   arguments have readings: the model's [block_set]
   (FlambdaModelBlockSetRunsSpec.v) on these readings and the field
   index. *)
Definition block_set_reads (R : readings) (B : block_readings)
    (prim : P.t) (d : named) : Prop :=
  match prim with
  | P.Binary (P.Block_set kind init field) block new =>
    exists (kind_m : FlambdaPrimitiveModel.block_access_kind)
      (init_m : FlambdaPrimitiveModel.init_or_assign)
      (block_m new_m : simple),
      access_kind_of_compiler B kind = Some kind_m
      /\ init_of B init = Some init_m
      /\ simple_reads R block block_m
      /\ simple_reads R new new_m
      /\ d = block_set kind_m init_m (int_of B field) block_m new_m
  | _ => False
  end.

(* ======================================================================== *)
(* 3. What is defined: the term of a result, and what a result gives        *)
(* ======================================================================== *)

(* The term of a result has the reading [d'] if it is a load or a store with
   that reading. *)
Definition block_result_term_reads (R : readings) (B : block_readings)
    (term : Simplify.decl.Simplified_named.simplified_named)
    (d' : named) : Prop :=
  match term with
  | Simplify.decl.Simplified_named.Prim prim _ =>
    block_load_reads R B prim d' \/ block_set_reads R B prim d'
  | Simplify.decl.Simplified_named.Simple _
  | Simplify.decl.Simplified_named.Set_of_closures _ _
  | Simplify.decl.Simplified_named.Rec_info _ =>
    False
  end.

(* [result_binds] (SimplifyResultBindsSpec.v) with the reading of the term
   of an Ok result given as [reads], and nothing else changed.
   SimplifyMutableBlockLoadSpec.v states that [result_binds] is this
   definition at [result_term_reads]. *)
Definition result_binds_as
    (reads :
       Simplify.decl.Simplified_named.simplified_named -> named -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (R : readings)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (r : SPR.t) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Rewritten _ => False
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Invalid => never_runs tenv d
    | Simplify.decl.Or_invalid.Ok sn =>
      exists (d' : named) (tenv' : Typing_env.t),
        reads (Simplify.decl.Simplified_named.named sn) d'
        /\ runs_as tenv d d'
        /\ accumulator_reads R (SPR.dacc simplified) tenv'
        /\ let_starts good good' tenv x_m kind d tenv'
    end
  end.

(* ======================================================================== *)
(* 4. What is defined: a result, as the text has it                         *)
(* ======================================================================== *)

(* A result of the declared type as the record of the Rocq text of Simplify
   (Simplify_primitive_result.v), field for field, in the manner of
   [simples_result_text] (SimplifyExprContractsSpec.v). *)
Definition result_text (r : SPR.t)
    : Simplify.Simplify_primitive_result.t :=
  match r with
  | Simplify.decl.Simplified_named.Simplified simplified =>
    Simplify.decl.Simplified_named.Simplified
      {| Simplify.Simplify_primitive_result.simplified_named :=
           SPR.simplified_named simplified;
         Simplify.Simplify_primitive_result.try_reify :=
           SPR.try_reify simplified;
         Simplify.Simplify_primitive_result.dacc := SPR.dacc simplified
      |}
  | Simplify.decl.Simplified_named.Rewritten f =>
    Simplify.decl.Simplified_named.Rewritten f
  end.

(* ======================================================================== *)
(* 5. The claims                                                            *)
(* ======================================================================== *)

Record block_access (R : readings) : Prop := {
  (* If [Simple.is_const] answers true of a simple, each reading of the
     simple is a constant. Read: term_basics/simple.ml 65 to 66, true of a
     constant and false of a name; the tests give the reading of a constant
     at tests/semantics/types/type_converter.ml 451. *)
  (* CR mshinwell: [constant_is_constant] is false at a state whose table of
     simples has, for a flagged handle (a simple with auxiliary data, which that
     table holds), an entry that is a bare constant, under a fixed reading that
     gives the handle a variable: [Simple.is_const] looks the handle up and
     answers true, while the reading is not a constant. Such a state exists as a
     value; no call of the compiler is known to make it, and the field is asked
     at every state. *)
  constant_is_constant :
    forall (s : Simple.t) (s_m : simple),
      simple_reads R s s_m ->
      if_returns (Simple.is_const s)
        (fun b => b = true -> exists c : const, s_m = Const c);
  (* [P.result_kind'] of a load with an access kind of values returns
     [K.Value]. Read: terms/flambda_primitive.ml 2967 to 2968, 2961, 1522 to
     1525 and 585 to 587, where the kind of an element of [Values] is
     [K.value], and kinds/flambda_kind.ml 66, where [K.value] is [Value]. *)
  result_kind_of_load :
    forall (tag : Simplify.decl.Or_unknown.t
                    Simplify.decl.Tag.Scannable.t)
      (size : Simplify.decl.Or_unknown.t
                Simplify.decl.Target_ocaml_int.t)
      (field_kind : P.Block_access_field_kind.t)
      (mut : Simplify.decl.Mutability.t)
      (field : Simplify.decl.Target_ocaml_int.t) (arg : Simple.t),
      if_returns
        (P.result_kind'
           (P.Unary
              (P.Block_load (P.Block_access_kind.Values tag size field_kind)
                 mut field)
              arg))
        (fun k => k = K.Value);
  (* [T.unknown] of a kind returns a type whose reading is the model's
     unknown type of that kind ([kind_of_compiler]). Read:
     types/flambda2_types.ml 141, which includes the creators of
     [More_type_creators], and types/grammar/more_type_creators.ml 21 to 37. *)
  type_unknown :
    forall k : K.t,
      if_returns (T.unknown k)
        (fun ty =>
           type_reads R ty (FlambdaTypeGrammar.unknown (kind_of_compiler k)));
  (* At any machine width, [T.this_tagged_immediate] of the number that
     [Target_ocaml_int.zero] returns gives a type whose reading is the
     model's [this_tagged_immediate 0]. Read:
     numbers/target_ocaml_int.ml 295 to 299 and types/grammar/type_grammar.ml
     4680 to 4681. *)
  type_this_tagged_zero :
    forall machine_width : Target_system.Machine_width.t,
      if_returns (Simplify.decl.Target_ocaml_int.zero machine_width)
        (fun i =>
           if_returns (T.this_tagged_immediate i)
             (fun ty =>
                type_reads R ty (FlambdaTypeGrammar.this_tagged_immediate 0)));
  (* For a term that is a simple or a primitive, the record that
     [Simplified_named.create] returns has that simple, or that primitive
     with its debugging information, as its term ([is_the_term],
     SimplifyContractsSpec.v). Read: simplify/simplified_named.ml 38 to 61,
     which raises a fatal error on a set of closures and on static
     constants. [make_result] (SimplifyContractsSpec.v) says the same of
     [SPR.create], which calls this function. *)
  named_of_term :
    forall (machine_width : Target_system.Machine_width.t) (term : Named.t),
      if_returns (Simplify.decl.Simplified_named.create machine_width term)
        (fun sn =>
           is_the_term term (Simplify.decl.Simplified_named.named sn));
  (* [SPR.create_unknown] runs as its text: Simplify_primitive_result.v 91
     to 95, with [create] at 46 to 57, after
     simplify/simplify_primitive_result.ml 51 to 54, with 27 to 33. At every
     fuel and starting state, the declared call followed by [result_text]
     has the same run outcome as the text. *)
  text_create_unknown :
    forall (dacc : DA.t) (x : Bound_var.t) (kind : K.t) (term : Named.t),
      runs_as_text (SPR.create_unknown dacc x kind term) result_text
        (Simplify.Simplify_primitive_result.create_unknown dacc x kind
           term);
  (* [SPR.create_unit] runs as its text: Simplify_primitive_result.v 77 to
     88, with [create] at 46 to 57, after
     simplify/simplify_primitive_result.ml 41 to 49, with 27 to 33. *)
  text_create_unit :
    forall (dacc : DA.t) (x : Bound_var.t) (term : Named.t),
      runs_as_text (SPR.create_unit dacc x term) result_text
        (Simplify.Simplify_primitive_result.create_unit dacc x term)
}.
