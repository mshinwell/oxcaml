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


(* THE UNARY PRIMITIVES: their reading, and two groups of contracts that
   the theorems of SimplifyUnaryPrimitivesSpec.v take, beside the groups
   of SimplifyContractsSpec.v. Each field is one claim about a declared
   name of the compiler, with one line of what it says and one line of
   evidence; as there, A CONTRACT IS ASSUMED, NOT PROVED, and the lines
   are under middle_end/flambda2/ of the tree of this commit.

   1. THE READING of four unary primitives of the compiler (Tag_immediate,
      Box_number, Is_int, Get_tag) as the model's primitive of the same
      name on one argument, of the inputs of a function of Simplify on a
      unary primitive, and of a kind of the compiler as the model's kind
      of that name. Defined from the readings of
      SimplifyReadingsSpec.v; nothing is added to them.
   2. [unary_makers]: the types that the compiler's creators make, what
      two functions of the accumulator and of the result do, and the
      constant of the kind of the naked immediates. (What
      [DA.typing_env] answers is the shared group [accumulator] of
      SimplifyAccumulatorContractsSpec.v.)
   3. [unary_provers]: what an answer of [T.prove_is_int] says.

   This file follows no file of the compiler: the lines that it names
   as read are named, and none is taken. The reading of the four
   primitives names the compiler's constructors only. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel
  FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProvers FlambdaProversSpec.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Alloc_mode Bound_var Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Or_invalid Simple Simplified_named Simplify_primitive_result
  Target_ocaml_int Target_system.
From SimplifyAgainstModel Require Export SimplifyContractsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. The reading                                                           *)
(* ======================================================================== *)

(* A kind of boxed number of the compiler is the model's of that name. *)
Definition boxable_of_compiler (k : K.Boxable_number.t)
    : FlambdaKindModel.boxable_number :=
  match k with
  | K.Boxable_number.Naked_float32 => FlambdaKindModel.Boxable_naked_float32
  | K.Boxable_number.Naked_float => FlambdaKindModel.Boxable_naked_float
  | K.Boxable_number.Naked_int32 => FlambdaKindModel.Boxable_naked_int32
  | K.Boxable_number.Naked_int64 => FlambdaKindModel.Boxable_naked_int64
  | K.Boxable_number.Naked_nativeint =>
    FlambdaKindModel.Boxable_naked_nativeint
  | K.Boxable_number.Naked_vec128 => FlambdaKindModel.Boxable_naked_vec128
  | K.Boxable_number.Naked_vec256 => FlambdaKindModel.Boxable_naked_vec256
  | K.Boxable_number.Naked_vec512 => FlambdaKindModel.Boxable_naked_vec512
  | K.Boxable_number.Naked_mask => FlambdaKindModel.Boxable_naked_mask
  end.

(* A kind of the compiler is the model's of that name. *)
Definition naked_number_kind_of_compiler (k : K.Naked_number_kind.t)
    : FlambdaKindModel.naked_number_kind :=
  match k with
  | K.Naked_number_kind.Naked_immediate =>
    FlambdaKindModel.Kind_naked_immediate
  | K.Naked_number_kind.Naked_float32 => FlambdaKindModel.Kind_naked_float32
  | K.Naked_number_kind.Naked_float => FlambdaKindModel.Kind_naked_float
  | K.Naked_number_kind.Naked_int8 => FlambdaKindModel.Kind_naked_int8
  | K.Naked_number_kind.Naked_int16 => FlambdaKindModel.Kind_naked_int16
  | K.Naked_number_kind.Naked_int32 => FlambdaKindModel.Kind_naked_int32
  | K.Naked_number_kind.Naked_int64 => FlambdaKindModel.Kind_naked_int64
  | K.Naked_number_kind.Naked_nativeint =>
    FlambdaKindModel.Kind_naked_nativeint
  | K.Naked_number_kind.Naked_vec128 => FlambdaKindModel.Kind_naked_vec128
  | K.Naked_number_kind.Naked_vec256 => FlambdaKindModel.Kind_naked_vec256
  | K.Naked_number_kind.Naked_vec512 => FlambdaKindModel.Kind_naked_vec512
  | K.Naked_number_kind.Naked_mask => FlambdaKindModel.Kind_naked_mask
  end.

Definition kind_of_compiler (k : K.t) : FlambdaKindModel.flambda_kind :=
  match k with
  | K.Value => FlambdaKindModel.Value
  | K.Naked_number nk =>
    FlambdaKindModel.Naked_number (naked_number_kind_of_compiler nk)
  | K.Region => FlambdaKindModel.Region
  | K.Rec_info => FlambdaKindModel.Rec_info
  end.

(* The model's primitive of the same name. THE ALLOCATION MODE OF
   [Box_number] IS NOT READ: the model's [Box_number] has no allocation
   mode, and the value that it makes has no identity; the type that
   Simplify gives may have any mode, which the model's meaning of the
   type does not read. No other unary primitive reads here. *)
Definition unary_of_compiler (prim : P.unary_primitive)
    : option FlambdaPrimitiveModel.unary_primitive :=
  match prim with
  | P.Tag_immediate => Some FlambdaPrimitiveModel.Tag_immediate
  | P.Box_number k _ =>
    Some (FlambdaPrimitiveModel.Box_number (boxable_of_compiler k))
  | P.Is_int variant_only =>
    Some (FlambdaPrimitiveModel.Is_int variant_only)
  | P.Get_tag => Some FlambdaPrimitiveModel.Get_tag
  | _ => None
  end.

(* A unary primitive of the compiler on a simple reads as the model's
   primitive on what the simple reads as. *)
Definition unary_primitive_reads (R : readings) (prim : P.t)
    (d : FlambdaModel.named) : Prop :=
  match prim with
  | P.Unary u arg =>
    exists (u_m : FlambdaPrimitiveModel.unary_primitive)
      (arg_m : FlambdaModel.simple),
      unary_of_compiler u = Some u_m
      /\ simple_reads R arg arg_m
      /\ d = FlambdaModel.Prim (FlambdaPrimitiveModel.Unary u_m) [arg_m]
  | _ => False
  end.

(* A term reads so: a primitive that reads, with any debugging
   information. *)
Definition unary_term_reads (R : readings) (term : Named.t)
    (d : FlambdaModel.named) : Prop :=
  match term with
  | Simplify.decl.Flambda.Prim prim _ => unary_primitive_reads R prim d
  | _ => False
  end.

(* The inputs of a function of Simplify on a unary primitive read as the
   model's: the accumulator as [tenv]; the argument and its type; and
   the term that Simplify is given, as the term [d] of which the
   theorem speaks. *)
Definition unary_inputs_read (R : readings) (dacc : DA.t) (term : Named.t)
    (arg : Simple.t) (arg_ty : T.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (d : FlambdaModel.named) (arg_m : FlambdaModel.simple)
    (ty_m : FlambdaTypeGrammar.flambda_type) : Prop :=
  accumulator_reads R dacc tenv
  /\ simple_reads R arg arg_m
  /\ type_reads R arg_ty ty_m
  /\ unary_term_reads R term d.

(* ======================================================================== *)
(* 2. The makers                                                            *)
(* ======================================================================== *)

(* A creator of the type of a boxed number, with any allocation mode,
   of a type that reads: the type made reads as the model's type of the
   boxed numbers of the kind [k] with that contents, at some allocation
   mode of the model. *)
Definition box_reads (R : readings)
    (box : T.t -> Alloc_mode.For_types.t -> M T.t)
    (k : FlambdaKindModel.boxable_number) : Prop :=
  forall (ty : T.t) (ty_m : FlambdaTypeGrammar.flambda_type)
    (alloc_mode : Alloc_mode.For_types.t),
    type_reads R ty ty_m ->
    if_returns (box ty alloc_mode)
      (fun ty' =>
         exists alloc_mode_m : FlambdaTypeGrammar.Alloc_mode.t,
           type_reads R ty'
             (FlambdaTypeGrammar.box_number k ty_m alloc_mode_m)).

Record unary_makers (R : readings) : Prop := {
  (* [T.tag_immediate] of a type that reads: the model's [tag_immediate]
     of what it reads as. *)
  (* ASSUMED. Tested: the creator is run in the model and in the
     compiler and the two types are compared
     (tests/semantics/types/types_difftest.ml 472, 631 and 1014;
     types_difftest.expected 139). *)
  type_tag_immediate :
    forall (ty : T.t) (ty_m : FlambdaTypeGrammar.flambda_type),
      type_reads R ty ty_m ->
      if_returns (T.tag_immediate ty)
        (fun ty' => type_reads R ty' (FlambdaTypeGrammar.tag_immediate ty_m));
  (* The nine creators of the types of boxed numbers. *)
  (* ASSUMED. Tested: as the field before (the same file, 473 to 474 and
     632 to 644; the expected file, 140). *)
  type_box_float32 :
    box_reads R T.box_float32 FlambdaKindModel.Boxable_naked_float32;
  type_box_float :
    box_reads R T.box_float FlambdaKindModel.Boxable_naked_float;
  type_box_int32 :
    box_reads R T.box_int32 FlambdaKindModel.Boxable_naked_int32;
  type_box_int64 :
    box_reads R T.box_int64 FlambdaKindModel.Boxable_naked_int64;
  type_box_nativeint :
    box_reads R T.box_nativeint FlambdaKindModel.Boxable_naked_nativeint;
  type_box_vec128 :
    box_reads R T.box_vec128 FlambdaKindModel.Boxable_naked_vec128;
  type_box_vec256 :
    box_reads R T.box_vec256 FlambdaKindModel.Boxable_naked_vec256;
  type_box_vec512 :
    box_reads R T.box_vec512 FlambdaKindModel.Boxable_naked_vec512;
  type_box_mask :
    box_reads R T.box_mask FlambdaKindModel.Boxable_naked_mask;
  (* The number of a boolean at any width, and [T.this_naked_immediate]
     of it: a type that reads as the model's [this_naked_immediate] of 1
     or of 0. *)
  (* ASSUMED. Read: numbers/target_ocaml_int.ml 341 to 342. Tested: the
     creator, as the fields before (the same file, 467 and 625; the
     expected file, 134). *)
  type_this_bool :
    forall (machine_width : Target_system.Machine_width.t) (b : bool),
      if_returns (Target_ocaml_int.bool_ machine_width b)
        (fun i =>
           if_returns (T.this_naked_immediate i)
             (fun ty =>
                type_reads R ty
                  (FlambdaTypeGrammar.this_naked_immediate
                     (if b then 1 else 0))));
  (* [DA.add_variable], on an accumulator that reads as an environment
     of the model that is not bottom and has no type for the variable,
     with a type that reads as [ty_m] of which the model's
     [must_be_singleton] has no answer (the compiler's fatal error):
     [DA.add_variable] does not return. (The fields [make_variable]
     and [make_variable_of_one_constant] of SimplifyContractsSpec.v are
     for the answers [Some None] and [Some (Some c)].) *)
  (* ASSUMED. Read: types/env/meet_env.ml 78 to 80
     ([replace_concrete_equation] asks [TG.must_be_singleton] of the
     type); types/grammar/type_grammar.ml 5110 to 5175 (its fatal error
     "Immediates case returned wrong kind of constant", where a type of
     the tagged immediates has for its numbers one constant of another
     kind than the naked immediates). Tested: a test outside this tree
     ran the compiler's [DA.add_variable]: 54 cases, each stops with
     that error: [T.tag_immediate] of
     [T.alias_type_of K.naked_immediate] of nine constants of other
     kinds (a naked float, a tagged immediate, naked int64, int32 and
     nativeint, three poisons, null), each in two accumulators (the
     empty one, and one of two variables that is not bottom) and for the
     three name modes of the new variable: 9 x 2 x 3 = 54; the 10
     controls of answer [Some _] return. Such a
     type passes [T.tag_immediate] because an alias type has the kind
     that it is given, whatever the constant. NOT READ: what
     [add_variable] does to a variable that is bound. *)
  (* CR mshinwell: this field is false of the compiler for a reading that
     covers the witness in README.md, section "Claims that do not hold of
     the compiler", entry on adding a variable when the model finds no
     singleton: there [DA.add_variable] adds the variable and returns. *)
  add_variable_no_singleton_answer :
    forall (dacc : DA.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (x : Bound_var.t) (ty : T.t) (ty_m : FlambdaTypeGrammar.flambda_type),
      accumulator_reads R dacc tenv ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      type_reads R ty ty_m ->
      FlambdaTypeGrammar.must_be_singleton ty_m = None ->
      if_returns (DA.add_variable dacc x ty) (fun _ => False);
  (* [DA.add_variable], on an accumulator that reads as an environment
     of the model that is not bottom and has no type for the variable,
     with a type that reads as the model's alias of the naked immediate
     [i]: the accumulator returned
     has, for the variable, a type that reads so too. (The field
     [make_variable] of SimplifyContractsSpec.v is for a type that is
     no alias.) *)
  (* ASSUMED. Read: simplify/env/downwards_acc.ml 163;
     simplify/env/downwards_env.ml 428 to 429; types/env/typing_env.ml
     472 (a bottom environment answers bottom for every variable, and
     for a symbol that has an equation, hence the premise);
     typing_env.ml 656 to 658 (a variable that is bound is refused only
     where the invariants are checked, hence the premise that it has no
     type); types/env/meet_env.ml 288, 293 to 301 and 226 to 252 (an
     equation that is an alias to a constant). NOT READ: what
     [add_variable] does to a variable that is bound. *)
  make_alias_variable :
    forall (dacc : DA.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (x : Bound_var.t) (ty : T.t) (i : Z),
      accumulator_reads R dacc tenv ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      type_reads R ty (FlambdaTypeGrammar.this_naked_immediate i) ->
      if_returns (DA.add_variable dacc x ty)
        (fun dacc' =>
           exists ty' : T.t,
             type_of_variable R dacc' x = Some ty'
             /\ type_reads R ty' (FlambdaTypeGrammar.this_naked_immediate i));
  (* [SPR.create_unknown] at any kind, on an accumulator that reads as
     an environment of the model that is not bottom and has no type for
     the variable: a result that is not Invalid, whose term is the term
     given, and whose accumulator has for the variable a type that
     reads as the model's unknown type of the kind
     ([kind_of_compiler]). *)
  (* ASSUMED. Read: simplify/simplify_primitive_result.ml 51 to 54
     ([T.unknown] of the kind, [DA.add_variable], then [create]);
     types/env/typing_env.ml 472 and 656 to 658, as for the field
     before. Tested: [unknown] as the fields before (the same file, 460
     and 615; the expected file, 127). Read, of the unknown type that a
     level drops (types/env/typing_env_level.ml 142 to 146: an equation
     whose type is obviously unknown is removed): the definition gives
     the variable the binding [MTC.unknown kind] in the cached level
     (types/env/typing_env.ml 669 to 672), and [replace_equation] puts
     the type given there too (790 to 805), so the variable has the
     unknown type of its kind either way; [find] answers from that
     binding (472). NOT READ: as for the field before, what
     [add_variable] does to a variable that is bound; whether the meet
     of [add_equation] calls [replace_equation] on an unknown type. *)
  make_unknown :
    forall (dacc : DA.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (x : Bound_var.t) (kind : K.t) (term : Named.t),
      accumulator_reads R dacc tenv ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      if_returns (SPR.create_unknown dacc x kind term)
        (fun r =>
           match r with
           | Simplify.decl.Simplified_named.Simplified simplified =>
             (exists ty : T.t,
                type_of_variable R (SPR.dacc simplified) x = Some ty
                /\ type_reads R ty
                     (FlambdaTypeGrammar.unknown (kind_of_compiler kind)))
             /\ match SPR.simplified_named simplified with
                | Simplify.decl.Or_invalid.Ok sn =>
                  is_the_term term
                    (Simplify.decl.Simplified_named.named sn)
                | Simplify.decl.Or_invalid.Invalid => False
                end
           | Simplify.decl.Simplified_named.Rewritten _ => False
           end);
  (* The constant [K.naked_immediate] is the kind of the naked
     immediates. *)
  (* ASSUMED. Read: kinds/flambda_kind.ml 70. *)
  kind_naked_immediate :
    K.naked_immediate = K.Naked_number K.Naked_number_kind.Naked_immediate
}.

(* ======================================================================== *)
(* 3. The provers                                                           *)
(* ======================================================================== *)

Record unary_provers (R : readings) : Prop := {
  (* [T.prove_is_int], asked of a typing environment and a type that
     read as [tenv] and [ty_m], [ty_m] being a well-formed input: where
     it proves a boolean, the model's prover proves that boolean. Of
     the answer that it does not know nothing is asked. *)
  (* ASSUMED. Tested: the answer is compared with the model's prover's
     on generated environments and types (tests/semantics/types/
     prover_table.ml 239; provers_difftest.expected 43, 223, 383, 524:
     all agree; 725: the disagreements recorded as C2-2 are where the
     compiler stops on a type of another kind, and so answers
     nothing). *)
  (* CR mshinwell: this field is false of the compiler for a reading that
     covers the witness in README.md, section "Claims that do not hold of
     the compiler": after a reset, the old identifier of the null constant
     denotes the tagged 1, and the compiler proves that an alias of it is an
     immediate, where the model's prover does not know. *)
  prove_is_int_proved :
    forall (te : T.Typing_env.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type) (b : bool),
      env_reads R te tenv ->
      type_reads R ty ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      if_returns (T.prove_is_int te ty)
        (fun answer =>
           answer = T.Proved b ->
           FlambdaProvers.Provers.prove_is_int tenv ty_m
           = Some (FlambdaProvers.Proof_of_property.Proved b))
}.
