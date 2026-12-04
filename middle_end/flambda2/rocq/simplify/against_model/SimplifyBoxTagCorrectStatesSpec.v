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

(* The two theorems here, proved in SimplifyBoxTagCorrectStatesProofs.v, are
   about [simplify_box_number] and [simplify_tag_immediate]
   (Simplify_unary_primitive.v, lines 295 and 321). They restate
   [simplify_box_number_correct] and [simplify_tag_immediate_correct]
   (SimplifyUnaryPrimitivesProofs.v, lines 203 and 152) over the states
   reached from the starts of Simplify by the calls of [list_of_record]
   ([record_states]), with readings [Rs] and [Xs] that depend on the state.
   README.md explains the terms reading, contract, model and Rocq text of
   Simplify.

   Each function makes the type of the result variable from the type of the
   argument, by one of nine makers of boxed types or by [T.tag_immediate],
   binds the variable and makes the result; neither looks at the argument.

   Take a state reached in that way that holds ([held]) the inputs listed at
   each theorem and satisfies [typed_split_start], a term that is a
   primitive, and a model argument [arg_m] whose type in [tenv] is [ty_m]
   ([argument_type]). If the function returns a result, the result has a
   reading as a correct decision for the model's term of the primitive on
   [arg_m] ([result_correct]), at the readings of the state after. For
   [simplify_tag_immediate] the theorem also assumes that the model's
   [must_be_singleton] of [tag_immediate ty_m] has an answer. Each theorem
   assumes [reinterp_correct_laws] and the claims on the calls of its
   function, [box_correct_claims] or [tag_correct_claims], whose fields are
   unproved claims. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Alloc_mode Debuginfo.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From OxCamlFlambda2Types Require FlambdaSimplifyPrimitivesSpec.
From SimplifyAgainstModel Require Export
  SimplifyReinterpTaggedInt64StatesSpec.
From SimplifyAgainstModel Require SimplifyUnaryPrimitivesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The functions, the model's terms, the claims                          *)
(* ======================================================================== *)

(* The two functions of the Rocq text of Simplify. *)
Definition box_number_simplify (kind : K.Boxable_number.t)
    (alloc_mode : Simplify.decl.Alloc_mode.For_allocations.t)
    (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
    (x : Bound_var.t) : M SPR.t :=
  Simplify.Simplify_unary_primitive.simplify_box_number kind alloc_mode
    dacc term arg arg_ty x.

Definition tag_immediate_simplify (dacc : DA.t) (term : Named.t)
    (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t) : M SPR.t :=
  Simplify.Simplify_unary_primitive.simplify_tag_immediate dacc term arg
    arg_ty x.

(* The model's terms of the two primitives on [arg_m]. *)
Definition box_number_term (kind : K.Boxable_number.t) (arg_m : simple)
    : named :=
  Prim
    (FlambdaPrimitiveModel.Unary
       (FlambdaPrimitiveModel.Box_number (boxable_of_compiler kind)))
    [arg_m].

Definition tag_immediate_term (arg_m : simple) : named :=
  Prim (FlambdaPrimitiveModel.Unary FlambdaPrimitiveModel.Tag_immediate)
    [arg_m].

(* A form of claim on [DA.add_variable], at a state with [ok] that holds
   [dacc], [x] and [ty] ([if_returns_ok], as for the fields of the records
   below). If there [tenv] is a reading of the typing environment of the text
   of [dacc] and is not bottom, the reading gives [x] no type in [dacc] and
   [ty] has the reading [ty_m], and if the call returns, the accumulator
   returned gives [x] a type with the reading [ty_res] at the state after. *)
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

(* The claims on the calls of [simplify_box_number]. *)
Record box_correct_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  (* If a maker returns and its input type has a reading, its result has a
     boxed type as a reading, with those contents and some model allocation
     mode ([box_reads_ok]). These are the fields [box_float32_ok] to
     [box_mask_ok] of [unary_makers_ok] (SimplifyUnaryGroupsStatesSpec.v). *)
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
  (* [DA.add_variable] satisfies [add_variable_reads] with [ty_m] and [ty_res]
     both the same model type of boxed numbers. [make_variable_ok]
     (SimplifyMakersStatesSpec.v) gives this claim. *)
  bx_add_boxed :
    forall (k : FlambdaKindModel.boxable_number) (ty_m : flambda_type)
      (mode_m : FlambdaTypeGrammar.Alloc_mode.t),
      add_variable_reads St Rs Xs
        (FlambdaTypeGrammar.box_number k ty_m mode_m)
        (FlambdaTypeGrammar.box_number k ty_m mode_m);
  (* If [SPR.create] returns, its result is simplified, not Invalid, and has
     the accumulator given; for a simple or a primitive it keeps the term given
     ([result_made_of]). This is the claim [make_result_ok]. *)
  bx_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* The claims on the calls of [simplify_tag_immediate]. *)
Record tag_correct_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  (* If [T.tag_immediate] returns and the type given has the reading [ty_m]
     at the state of the call, the type returned has the reading
     [tag_immediate ty_m] at the state after. This is [tag_immediate_ok] of
     [unary_makers_ok]. *)
  tg_tag_immediate :
    forall (ty : T.t) (ty_m : flambda_type),
      if_returns_ok St ty (T.tag_immediate ty)
        (fun s ty' s' =>
           type_reads (Rs s) ty ty_m ->
           type_reads (Rs s') ty' (FlambdaTypeGrammar.tag_immediate ty_m));
  (* [DA.add_variable] satisfies [add_variable_reads] with both of its types
     [tag_immediate ty_m], where the model's [must_be_singleton] answers
     [Some None] for that type. [make_variable_ok] gives it. *)
  tg_add_no_constant :
    forall ty_m : flambda_type,
      FlambdaTypeGrammar.must_be_singleton
        (FlambdaTypeGrammar.tag_immediate ty_m) = Some None ->
      add_variable_reads St Rs Xs (FlambdaTypeGrammar.tag_immediate ty_m)
        (FlambdaTypeGrammar.tag_immediate ty_m);
  (* The same where [must_be_singleton] shows the one constant [c]: the
     variable gets a type with the reading [this_const c], the model's alias
     type of [c]. [make_variable_of_one_constant_ok] gives it. *)
  tg_add_one_constant :
    forall (ty_m : flambda_type) (c : FlambdaModel.const),
      FlambdaTypeGrammar.must_be_singleton
        (FlambdaTypeGrammar.tag_immediate ty_m) = Some (Some c) ->
      add_variable_reads St Rs Xs (FlambdaTypeGrammar.tag_immediate ty_m)
        (FlambdaTypeGrammar.this_const c);
  (* This is the same claim as [bx_make_result]. *)
  tg_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* ======================================================================== *)
(* 2. The start                                                             *)
(* ======================================================================== *)

(* The start of the two theorems at the state [s] of the call: [split_start]
   (SimplifyUnaryArithSplitStatesSpec.v) holds at [s], and [arg_ty] has the
   reading [ty_m] at [s]. *)
Definition typed_split_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (dacc : DA.t) (arg_ty : T.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (ty_m : flambda_type)
    (s : ocaml_state) : Prop :=
  split_start St Rs Xs dacc x tenv s /\ type_reads (Rs s) arg_ty ty_m.

(* ======================================================================== *)
(* 3. The two statements                                                    *)
(* ======================================================================== *)

(* [d] is the model's term of [Box_number] on [arg_m]. The start state holds
   the mode, [dacc], [term], [arg_ty] and [x]. *)
Definition simplify_box_number_correct_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    reinterp_correct_laws (record_states starts) Rs ->
    box_correct_claims (record_states starts) Rs Xs ->
    forall (kind : K.Boxable_number.t)
      (alloc_mode : Simplify.decl.Alloc_mode.For_allocations.t)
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

(* [d] is the model's term of [Tag_immediate] on [arg_m]. The start state
   holds [dacc], [term], [arg_ty] and [x]. *)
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
      (* CR-someday mshinwell: This premise leaves out the argument types at
         which the model's [must_be_singleton] of [tag_immediate ty_m] has no
         answer; [tag_immediate_singleton_statement] says which they are. *)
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

(* [box_number_term] and [tag_immediate_term] are the model's terms of
   [Box_number] and [Tag_immediate] on [arg_m]. *)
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

(* This gives the model's [must_be_singleton] of [tag_immediate ty_m] in terms
   of that of [ty_m]. It has no answer where that of [ty_m] has none, and
   where [ty_m] shows one constant that is neither a naked immediate nor the
   poison of the kind of naked immediates. *)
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

(* The claim [make_variable_ok] (SimplifyMakersStatesSpec.v), written out,
   gives [add_variable_reads] at every model type that is not an alias and
   for which [must_be_singleton] answers [Some None]. *)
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

(* The groups [unary_makers_ok] and [makers_claims] give
   [box_correct_claims]. *)
Definition groups_give_box_correct_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_makers_ok St Rs -> makers_claims St Rs Xs ->
    box_correct_claims St Rs Xs.

(* The groups [unary_makers_ok] and [makers_claims] give
   [tag_correct_claims]. *)
Definition groups_give_tag_correct_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_makers_ok St Rs -> makers_claims St Rs Xs ->
    tag_correct_claims St Rs Xs.
