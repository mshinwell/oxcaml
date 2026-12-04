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


(* This file defines readings of four unary primitives, and declares two
   groups of contracts that the theorems of SimplifyUnaryPrimitivesSpec.v
   take beside the groups of SimplifyContractsSpec.v. README.md explains the
   terms reading, contract, model and Rocq text of Simplify.

   Section 1 relates four unary primitives of the compiler ([Tag_immediate],
   [Box_number], [Is_int] and [Get_tag]) to the model's primitives of the
   same names, and the compiler's kinds to the model's. It defines readings
   of the inputs of a function of Simplify on a unary primitive, from the
   readings of SimplifyReadingsSpec.v.

   Sections 2 and 3 declare the groups [unary_makers] and [unary_provers],
   whose fields are unproved claims about declared names of the compiler.
   [unary_makers] is about the types that the compiler's creators make,
   about [DA.add_variable] and [SPR.create_unknown], and about the constant
   [K.naked_immediate]. [unary_provers] is about [T.prove_is_int]. What
   [DA.typing_env] answers is in the group [accumulator]
   (SimplifyAccumulatorContractsSpec.v).

   The file transcribes no file of the compiler. The compiler lines that it
   cites are under middle_end/flambda2/. *)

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

(* This gives the model's kind of boxed number of the same name. *)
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

(* This gives the model's naked number kind of the same name. *)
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

(* This gives the model's primitive of the same name for four unary
   primitives, and [None] for the others. The allocation mode of
   [Box_number] is dropped: the model's [Box_number] has none, and the value
   that it makes has no identity. *)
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

(* A unary primitive on a simple has as a reading the model's primitive
   ([unary_of_compiler]) on a reading of the simple. *)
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

(* A term has as a reading a reading of its primitive, with any debugging
   information. *)
Definition unary_term_reads (R : readings) (term : Named.t)
    (d : FlambdaModel.named) : Prop :=
  match term with
  | Simplify.decl.Flambda.Prim prim _ => unary_primitive_reads R prim d
  | _ => False
  end.

(* The inputs of a function of Simplify on a unary primitive have these
   readings: [tenv] of the accumulator, [arg_m] and [ty_m] of the argument
   and its type, and [d] of the term given to Simplify. *)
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

(* For a type with the reading [ty_m] and any allocation mode, if [box]
   returns a type, that type has as a reading the model's type of the boxed
   numbers of kind [k] with contents [ty_m], at some allocation mode. *)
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
  (* For a type with the reading [ty_m], if [T.tag_immediate] returns a
     type, that type has the reading [tag_immediate ty_m]. *)
  type_tag_immediate :
    forall (ty : T.t) (ty_m : FlambdaTypeGrammar.flambda_type),
      type_reads R ty ty_m ->
      if_returns (T.tag_immediate ty)
        (fun ty' => type_reads R ty' (FlambdaTypeGrammar.tag_immediate ty_m));
  (* The nine creators of the types of boxed numbers satisfy [box_reads],
     each at its kind. *)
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
  (* At any machine width, if [Target_ocaml_int.bool_] returns the number
     of a boolean and [T.this_naked_immediate] of it returns a type, that
     type has the reading [this_naked_immediate] of 1 for true and 0 for
     false. Read: numbers/target_ocaml_int.ml lines 341 to 342. *)
  type_this_bool :
    forall (machine_width : Target_system.Machine_width.t) (b : bool),
      if_returns (Target_ocaml_int.bool_ machine_width b)
        (fun i =>
           if_returns (T.this_naked_immediate i)
             (fun ty =>
                type_reads R ty
                  (FlambdaTypeGrammar.this_naked_immediate
                     (if b then 1 else 0))));
  (* Take an accumulator [dacc] with a reading [tenv] that is not bottom, a
     variable to which the reading gives no type in [dacc], and a type with
     the reading [ty_m] for which the model's [must_be_singleton] gives no
     answer. Then [DA.add_variable] does not return. The fields
     [make_variable] and [make_variable_of_one_constant] of
     SimplifyContractsSpec.v are for the answers Some None and
     Some (Some c). Read: types/env/meet_env.ml lines 78 to 80, where
     [replace_concrete_equation] asks [TG.must_be_singleton] of the type;
     types/grammar/type_grammar.ml lines 5110 to 5175, the fatal error
     "Immediates case returned wrong kind of constant", where a type of the
     tagged immediates has for its numbers one constant of a kind other
     than the naked immediates. *)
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
  (* Take an accumulator [dacc] with a reading [tenv] that is not bottom, a
     variable to which the reading gives no type in [dacc], and a type with
     the reading [this_naked_immediate i], the model's alias of the naked
     immediate [i]. If [DA.add_variable] returns an accumulator, the reading
     gives the variable there a type with the same reading. The field
     [make_variable] of SimplifyContractsSpec.v is for a type that is not an
     alias. Read: simplify/env/downwards_acc.ml line 163;
     simplify/env/downwards_env.ml lines 428 to 429; types/env/typing_env.ml
     line 472, where a lookup that finds a cached binding in a bottom
     environment gives a bottom type, hence the premise that [tenv] is not
     bottom; typing_env.ml lines 656 to 658, where a bound variable is
     refused only when the invariants are checked, hence the premise that
     the variable has no type; types/env/meet_env.ml lines 288, 293 to 301
     and 226 to 252, an equation that is an alias to a constant. *)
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
  (* Take an accumulator [dacc] with a reading [tenv] that is not bottom,
     and a variable to which the reading gives no type in [dacc]. If
     [SPR.create_unknown] returns a result, at any kind, the result is
     [Simplified] and not Invalid. If the given term is a simple or a
     primitive, the result's term is that simple, or that primitive with
     its debugging information ([is_the_term]). The reading gives the
     variable, in the result's accumulator, a type with the reading
     [unknown] of the kind ([kind_of_compiler]). Read:
     simplify/simplify_primitive_result.ml lines 51 to 54, which call
     [T.unknown] at the kind, [DA.add_variable], then [create];
     types/env/typing_env.ml lines 472 and 656 to 658, as for
     [make_alias_variable]. A level drops an equation whose type is
     obviously unknown (types/env/typing_env_level.ml lines 142 to 146).
     The variable still has the unknown type of its kind, since [find]
     answers from its binding in the cached level (typing_env.ml line 472):
     its definition binds it there to [MTC.unknown] of the kind (lines 669
     to 672), and [replace_equation] puts the given type there too (lines
     790 to 805). *)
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
  (* [K.naked_immediate] is the kind of the naked immediates. Read:
     kinds/flambda_kind.ml line 70. *)
  kind_naked_immediate :
    K.naked_immediate = K.Naked_number K.Naked_number_kind.Naked_immediate
}.

(* ======================================================================== *)
(* 3. The provers                                                           *)
(* ======================================================================== *)

Record unary_provers (R : readings) : Prop := {
  (* For a typing environment and a type with the readings [tenv] and
     [ty_m], where [ty_m] and the types bound in [tenv] are well formed
     ([well_formed_input]), if [T.prove_is_int] proves a boolean, the
     model's prover proves the same boolean. Nothing is assumed when the
     compiler's prover does not know. *)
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
