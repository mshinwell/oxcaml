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

(* A DRAFT, ON THE KIT OF CODES, WITH THE THEOREM OF THE BINDING
   (SimplifyBindingStatesSpec.v). THE RIGHT DECISION OF [Box_number] AND
   OF [Tag_immediate] ([simplify_box_number] and
   [simplify_tag_immediate] of Simplify's Rocq text,
   Simplify_unary_primitive.v 295 and 321): THE TWO STATEMENTS AT THE
   STATES OF RECORD THAT STATE AGAIN THE LANDED
   [simplify_box_number_correct] AND [simplify_tag_immediate_correct]
   (SimplifyUnaryPrimitivesProofs.v 203 and 152): rows 168 and 167 (THE
   NUMBERS ARE THOSE OF A LIST OF STATEMENTS ABOUT SIMPLIFY WHICH THIS
   TREE HAS NOT; a number with no name beside it names nothing in this
   tree). They are proved in SimplifyBoxTagCorrectStatesProofs.v, and
   the five bridges of section 4 in
   the first part of that file.

   THE LANDED STATEMENTS of the numbers of this file that this file does
   not name: 112 [unary_int_arith_cases], 113 to 119 the seven
   [int_arith_*_cases], 120 [string_length_cases], 121 to 127 the seven
   [int_conv_*_cases], 128 [reinterp_tagged_int64_cases], 129
   [simplify_is_int_cases], 130 [simplify_get_tag_cases]
   (SimplifyUnaryBindsProofs.v); 131 [opaque_identity_correct_statement]
   (SimplifyUnaryKindsSpec.v); 132 [unary_int_arith_correct], 133 to 139
   the seven [int_arith_*_correct], 148 [reinterp_tagged_int64_correct],
   149 [unary_int_arith_unknown], 150 to 156 the seven
   [int_arith_*_unknown], 165 [reinterp_tagged_int64_unknown]
   (SimplifyUnaryKindsProofs.v). The seven are in the order tagged,
   naked_imm, int8, int16, int32, int64, nativeint.

   THE TWO FUNCTIONS.
   - [box_number_simplify]: [Alloc_mode.For_allocations.as_type] of
     the mode given; then, by the kind of the number, one of the nine
     makers [T.box_float32] ... [T.box_mask] on the type of the
     argument and the mode answered; [DA.add_variable] of the variable
     with the type made; [SPR.create] of the term with the flag true.
   - [tag_immediate_simplify]: [T.tag_immediate] of the type of the
     argument; [DA.add_variable]; [SPR.create] with the flag true.
   Neither looks at the argument.

   THE FORMS are those of other files ([split_start] and [term_is_prim],
   SimplifyUnaryArithSplitStatesSpec.v; [result_made_of],
   SimplifyMakersStatesSpec.v; [box_reads_ok],
   SimplifyUnaryGroupsStatesSpec.v) and those of the rows of
   [Reinterpret] (SimplifyReinterpTaggedInt64StatesSpec.v: THE THREE
   LAWS [reinterp_correct_laws]).

   THE TWO STATEMENTS. Each is of a return of the function from a
   state of record with [ok] that holds its inputs (row 168: the
   mode, the accumulator, the term, the type of the argument, the
   variable; row 167: those but the mode). [d] is the model's term
   of the primitive on [arg_m]. UNDER the three laws and the claims
   of the row, where the term is a primitive and the model's
   argument has the type [ty_m] in [tenv] (the landed
   [argument_type]), FROM A STATE WITH [typed_split_start]: IF THE
   FUNCTION RETURNS a result at a state, the landed [result_correct]
   at the readings of that state.
   ROW 167 HAS ONE PREMISE MORE, A NARROWING AGAINST THE LANDED ROW:
   that the model's [must_be_singleton] HAS AN ANSWER of the type
   made, [tag_immediate ty_m] (it is not [None]). The landed proof
   closes that case by a claim that is certified not to hold
   ([add_variable_no_singleton_answer], SimplifyUnaryPrimitivesProofs.v
   193). That claim is not taken here, in any form; the case is
   outside the statement. WHICH TYPES OF THE ARGUMENT THE PREMISE SHUTS
   OUT is said by computation ([tag_immediate_singleton_statement]):
   those at which [must_be_singleton] has no answer, and those that
   show one constant that is neither a naked immediate nor a poison
   of that kind.

   WHAT IS ASSUMED OF THE COMPILER'S CALLS. EACH IS ASSUMED. NOTHING OF
   THEM IS PROVED OF THE COMPILER. What was read and tested of each
   is said at the field whose text it is (named below at each claim).
   [box_correct_claims], eleven:
   - [bx_box_float32] ... [bx_box_mask]: each maker, IF IT RETURNS,
     returns a type that reads, at the state after, as the model's
     type of the boxed numbers of that kind whose contents are what
     the type given read as at the state of the call, at some mode
     of the model ([box_reads_ok]). The texts of the nine fields
     [box_float32_ok] ... [box_mask_ok] of [unary_makers_ok]
     (SimplifyUnaryGroupsStatesSpec.v).
   - [bx_add_boxed]: [DA.add_variable] WITH A TYPE THAT READS AS SUCH A
     TYPE OF BOXED NUMBERS ([add_variable_reads]): on an accumulator
     whose typing environment of the text reads, at the state of the
     call, as an environment that is not bottom, and that has there
     no type for the variable, IF IT RETURNS, the accumulator returned
     has for the variable, at the state after, a type that reads as
     that same type. NARROWER THAN [make_variable_ok]
     (SimplifyMakersStatesSpec.v), which is of every type that is no
     alias and shows no one constant; its text gives it
     ([groups_give_box_correct_claims]).
   - [bx_make_result]: [SPR.create], IF IT RETURNS, returns a result
     made of the term and of the accumulator given
     ([result_made_of]). The text of [make_result_ok]. IT IS TAKEN FOR
     THE ARM THAT IS RIGHT, as in rows 148 and 165: a wider use than
     in rows 112 to 139.
   [tag_correct_claims], four:
   - [tg_tag_immediate]: [T.tag_immediate], IF IT RETURNS, returns a
     type that reads, at the state after, as the model's
     [tag_immediate] of what the type given read as. The text of
     [tag_immediate_ok] of [unary_makers_ok].
   - [tg_add_no_constant]: [DA.add_variable] with a type that reads as
     a [tag_immediate ty_m] THAT SHOWS NO ONE CONSTANT: the variable
     gets a type that reads as that same type. Narrower than
     [make_variable_ok], which gives it.
   - [tg_add_one_constant]: [DA.add_variable] with a type that reads
     as a [tag_immediate ty_m] THAT SHOWS THE ONE CONSTANT [c]: the
     variable gets a type that reads as the model's alias type of
     that constant ([this_const c]). Narrower than
     [make_variable_of_one_constant_ok] (SimplifyMakersStatesSpec.v),
     which gives it.
   - [tg_make_result]: as [bx_make_result].

   THE START ([typed_split_start]): [split_start] of
   SimplifyUnaryArithSplitStatesSpec.v (the typing environment of the
   text of the accumulator reads as [tenv] at every later state with
   [ok] that holds the accumulator; [tenv] is not bottom; the
   accumulator has no type for the variable at the state of the call),
   AND THE TYPE OF THE ARGUMENT READS AT THE STATE OF THE CALL AS
   [ty_m].

   LIMITS THAT GO WITH THE STATEMENTS.
   - Each asks of the term only that it is a primitive: NO READING TIES
     THE ACTUAL TERM OR ARGUMENT TO [d], as in rows 131 to 139, 148
     to 156 and 165. What ties the type of the argument to the
     model is the reading of the start and [argument_type].
   - Nothing says that the function returns, nor anything of an
     exception or of a run out of fuel.
   - The mode of the model's type of row 168 is some mode: the
     model's meaning of the type does not read it (the landed
     comment).

   NOT IN THIS FOLDER: the forms over a machine and their
   equivalences; an Example.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Alloc_mode Debuginfo.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From OxCamlFlambda2Types Require FlambdaSimplifyPrimitivesSpec.
From SimplifyPortAgainstModel Require Export
  SimplifyReinterpTaggedInt64StatesSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryPrimitivesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The functions, the model's terms, the claims                          *)
(* ======================================================================== *)

(* The two functions of the text. *)
Definition box_number_simplify (kind : K.Boxable_number.t)
    (alloc_mode : SimplifyPort.decl.Alloc_mode.For_allocations.t)
    (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
    (x : Bound_var.t) : M SPR.t :=
  SimplifyPort.Simplify_unary_primitive.simplify_box_number kind alloc_mode
    dacc term arg arg_ty x.

Definition tag_immediate_simplify (dacc : DA.t) (term : Named.t)
    (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t) : M SPR.t :=
  SimplifyPort.Simplify_unary_primitive.simplify_tag_immediate dacc term arg
    arg_ty x.

(* The model's terms: the landed ones. *)
Definition box_number_term (kind : K.Boxable_number.t) (arg_m : simple)
    : named :=
  Prim
    (FlambdaPrimitiveModel.Unary
       (FlambdaPrimitiveModel.Box_number (boxable_of_compiler kind)))
    [arg_m].

Definition tag_immediate_term (arg_m : simple) : named :=
  Prim (FlambdaPrimitiveModel.Unary FlambdaPrimitiveModel.Tag_immediate)
    [arg_m].

(* [DA.add_variable] OF A VARIABLE WITH A TYPE THAT READS AS [ty_m]: on an
   accumulator whose typing environment of the text reads, at the
   state of the call, as an environment that is not bottom, and that
   has there no type for the variable, the accumulator returned has
   for the variable, at the state after, a type that reads as
   [ty_res]. A FORM: it is a claim only at the model's types at which
   a record below takes it. *)
Definition add_variable_reads (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (ty_m ty_res : flambda_type)
    : Prop :=
  forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t)
    (tenv : FlambdaTypingEnv.Typing_env.t),
    if_returns_ok St (dacc, x, ty) (DA.add_variable dacc x ty)
      (fun s dacc' s' =>
         env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
         FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
         type_of_variable (Rs s) dacc x = None ->
         type_reads (Rs s) ty ty_m ->
         exists ty' : T.t,
           type_of_variable (Rs s') dacc' x = Some ty'
           /\ type_reads (Rs s') ty' ty_res).

(* THE CLAIMS OF ROW 168 ([Box_number]). *)
Record box_correct_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  bx_box_float32 :
    box_reads_ok St Rs T.box_float32 FlambdaKindModel.Boxable_naked_float32;
  bx_box_float :
    box_reads_ok St Rs T.box_float FlambdaKindModel.Boxable_naked_float;
  bx_box_int32 :
    box_reads_ok St Rs T.box_int32 FlambdaKindModel.Boxable_naked_int32;
  bx_box_int64 :
    box_reads_ok St Rs T.box_int64 FlambdaKindModel.Boxable_naked_int64;
  bx_box_nativeint :
    box_reads_ok St Rs T.box_nativeint
      FlambdaKindModel.Boxable_naked_nativeint;
  bx_box_vec128 :
    box_reads_ok St Rs T.box_vec128 FlambdaKindModel.Boxable_naked_vec128;
  bx_box_vec256 :
    box_reads_ok St Rs T.box_vec256 FlambdaKindModel.Boxable_naked_vec256;
  bx_box_vec512 :
    box_reads_ok St Rs T.box_vec512 FlambdaKindModel.Boxable_naked_vec512;
  bx_box_mask :
    box_reads_ok St Rs T.box_mask FlambdaKindModel.Boxable_naked_mask;
  bx_add_boxed :
    forall (k : FlambdaKindModel.boxable_number) (ty_m : flambda_type)
      (mode_m : FlambdaTypeGrammar.Alloc_mode.t),
      add_variable_reads St Rs Xs
        (FlambdaTypeGrammar.box_number k ty_m mode_m)
        (FlambdaTypeGrammar.box_number k ty_m mode_m);
  bx_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* THE CLAIMS OF ROW 167 ([Tag_immediate]). *)
Record tag_correct_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  tg_tag_immediate :
    forall (ty : T.t) (ty_m : flambda_type),
      if_returns_ok St ty (T.tag_immediate ty)
        (fun s ty' s' =>
           type_reads (Rs s) ty ty_m ->
           type_reads (Rs s') ty' (FlambdaTypeGrammar.tag_immediate ty_m));
  tg_add_no_constant :
    forall ty_m : flambda_type,
      FlambdaTypeGrammar.must_be_singleton
        (FlambdaTypeGrammar.tag_immediate ty_m) = Some None ->
      add_variable_reads St Rs Xs (FlambdaTypeGrammar.tag_immediate ty_m)
        (FlambdaTypeGrammar.tag_immediate ty_m);
  tg_add_one_constant :
    forall (ty_m : flambda_type) (c : FlambdaModel.const),
      FlambdaTypeGrammar.must_be_singleton
        (FlambdaTypeGrammar.tag_immediate ty_m) = Some (Some c) ->
      add_variable_reads St Rs Xs (FlambdaTypeGrammar.tag_immediate ty_m)
        (FlambdaTypeGrammar.this_const c);
  tg_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* ======================================================================== *)
(* 2. The start                                                             *)
(* ======================================================================== *)

(* THE START OF THE TWO ROWS, of the state [s] of the call: that of the
   right decision ([split_start]), and the type of the argument reads
   AT [s] as [ty_m]. *)
Definition typed_split_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (dacc : DA.t) (arg_ty : T.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (ty_m : flambda_type)
    (s : ocaml_state) : Prop :=
  split_start St Rs Xs dacc x tenv s /\ type_reads (Rs s) arg_ty ty_m.

(* ======================================================================== *)
(* 3. The two statements                                                    *)
(* ======================================================================== *)

(* Row 168: [simplify_box_number_correct]. *)
Definition simplify_box_number_correct_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    reinterp_correct_laws (record_states starts) Rs ->
    box_correct_claims (record_states starts) Rs Xs ->
    forall (kind : K.Boxable_number.t)
      (alloc_mode : SimplifyPort.decl.Alloc_mode.For_allocations.t)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (arg_m : simple)
      (ty_m : flambda_type),
      let d := box_number_term kind arg_m in
      term_is_prim term ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      if_returns_okp (record_states starts)
        (typed_split_start (record_states starts) Rs Xs dacc arg_ty x tenv
           ty_m)
        (alloc_mode, dacc, term, arg_ty, x)
        (box_number_simplify kind alloc_mode dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r).

(* Row 167: [simplify_tag_immediate_correct], WHERE THE MODEL'S
   [must_be_singleton] HAS AN ANSWER OF THE TYPE MADE. *)
Definition simplify_tag_immediate_correct_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    reinterp_correct_laws (record_states starts) Rs ->
    tag_correct_claims (record_states starts) Rs Xs ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (arg_m : simple)
      (ty_m : flambda_type),
      let d := tag_immediate_term arg_m in
      term_is_prim term ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      FlambdaTypeGrammar.must_be_singleton
        (FlambdaTypeGrammar.tag_immediate ty_m) <> None ->
      if_returns_okp (record_states starts)
        (typed_split_start (record_states starts) Rs Xs dacc arg_ty x tenv
           ty_m)
        (dacc, term, arg_ty, x)
        (tag_immediate_simplify dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r).

(* ======================================================================== *)
(* 4. Bridges (statements)                                                  *)
(* ======================================================================== *)

(* The two terms are the landed ones. *)
Definition box_tag_terms_statement : Prop :=
  (forall (kind : K.Boxable_number.t) (arg_m : simple),
     box_number_term kind arg_m
     = FlambdaModel.Prim
         (FlambdaPrimitiveModel.Unary
            (FlambdaPrimitiveModel.Box_number (boxable_of_compiler kind)))
         [arg_m])
  /\ (forall arg_m : simple,
        tag_immediate_term arg_m
        = FlambdaModel.Prim
            (FlambdaPrimitiveModel.Unary FlambdaPrimitiveModel.Tag_immediate)
            [arg_m]).

(* WHAT THE NARROWING OF ROW 167 SAYS OF THE TYPE OF THE ARGUMENT: the
   model's [must_be_singleton] of [tag_immediate ty_m], by that of
   [ty_m]. IT HAS NO ANSWER where that of [ty_m] has none, and where
   [ty_m] shows one constant that is neither a naked immediate nor a
   poison of the kind of the naked immediates. *)
Definition tag_immediate_singleton_statement : Prop :=
  forall ty_m : flambda_type,
    FlambdaTypeGrammar.must_be_singleton
      (FlambdaTypeGrammar.tag_immediate ty_m)
    = match FlambdaTypeGrammar.must_be_singleton ty_m with
      | None => None
      | Some None => Some None
      | Some (Some (FlambdaModel.Naked_immediate i)) =>
        Some (Some (FlambdaModel.Tagged_immediate i))
      | Some
          (Some
             (FlambdaModel.Poison
                (FlambdaKindModel.Naked_number
                   FlambdaKindModel.Kind_naked_immediate))) =>
        Some (Some (FlambdaModel.Poison FlambdaKindModel.Value))
      | Some (Some _) => None
      end.

(* THE GENERAL CLAIM ON [DA.add_variable] ([make_variable_ok],
   SimplifyMakersStatesSpec.v), written out, GIVES THE FORM at a model's
   type that is no alias and shows no one constant. One way. *)
Definition make_variable_gives_add_reads_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    (forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t)
       (tenv : FlambdaTypingEnv.Typing_env.t)
       (ty_m : FlambdaTypeGrammar.flambda_type),
       if_returns_ok St (dacc, x, ty) (DA.add_variable dacc x ty)
         (fun s dacc' s' =>
            env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
            FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
            type_of_variable (Rs s) dacc x = None ->
            type_reads (Rs s) ty ty_m ->
            FlambdaTypeGrammar.get_alias_opt ty_m = None ->
            FlambdaTypeGrammar.must_be_singleton ty_m = Some None ->
            exists ty' : T.t,
              type_of_variable (Rs s') dacc' x = Some ty'
              /\ type_reads (Rs s') ty' ty_m)) ->
    forall ty_m : flambda_type,
      FlambdaTypeGrammar.get_alias_opt ty_m = None ->
      FlambdaTypeGrammar.must_be_singleton ty_m = Some None ->
      add_variable_reads St Rs Xs ty_m ty_m.

(* The groups give the claims of row 168. *)
Definition groups_give_box_correct_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_makers_ok St Rs -> makers_claims St Rs Xs ->
    box_correct_claims St Rs Xs.

(* The groups give the claims of row 167. *)
Definition groups_give_tag_correct_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_makers_ok St Rs -> makers_claims St Rs Xs ->
    tag_correct_claims St Rs Xs.
