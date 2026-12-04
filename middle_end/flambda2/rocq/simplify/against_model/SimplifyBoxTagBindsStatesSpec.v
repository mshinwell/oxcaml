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
   (SimplifyBindingStatesSpec.v). [Tag_immediate] AND [Box_number] FOR
   THE [Let] ([simplify_tag_immediate] and [simplify_box_number] of
   Simplify's Rocq text, Simplify_unary_primitive.v 321 and 295): THE
   TWO STATEMENTS AT THE STATES OF RECORD THAT STATE AGAIN THE LANDED
   [simplify_tag_immediate_binds] AND [simplify_box_number_binds]
   (SimplifyUnaryBindsProofs.v 735 and 778): rows 109 and 110 (THE
   NUMBERS ARE THOSE OF A LIST OF STATEMENTS ABOUT SIMPLIFY WHICH THIS
   TREE HAS NOT; a number with no name beside it names nothing in this
   tree). They are proved in SimplifyBoxTagBindsStatesProofs.v, and the
   five bridges of section 4 in
   the first part of that file.

   THE LANDED STATEMENTS of the numbers of this file that this file does
   not name: 91 [opaque_identity_binds_statement]
   (SimplifyUnaryBindsSpec.v); 108 [reinterp_tagged_int64_binds], 128
   [reinterp_tagged_int64_cases] (SimplifyUnaryBindsProofs.v); 167
   [simplify_tag_immediate_correct], 168 [simplify_box_number_correct]
   (SimplifyUnaryPrimitivesProofs.v). For 92 to 99 no landed statement
   is given here; SimplifyOpaqueIdentityStatesProofs.v names beside them
   the theorem [unary_arith_binds_states]
   (SimplifyUnaryArithBindsFullStatesProofs.v).

   THE TWO FUNCTIONS are those of rows 167 and 168 (the right decision;
   SimplifyBoxTagCorrectStatesSpec.v has [tag_immediate_simplify] and
   [box_number_simplify]).
   - [tag_immediate_simplify]: [T.tag_immediate] of the type of the
     argument; [DA.add_variable] of the variable with the type made;
     [SPR.create] of the term with the flag true.
   - [box_number_simplify]: [Alloc_mode.For_allocations.as_type] of
     the mode given; then, by the kind of the number, one of the nine
     makers [T.box_float32] ... [T.box_mask] on the type of the
     argument and the mode answered; [DA.add_variable]; [SPR.create]
     with the flag true.
   Neither looks at the argument.

   THE TWO STATEMENTS. Each is of a return of the function from a
   state of record with [ok] that holds its inputs (row 109: the
   accumulator, the term, the type of the argument, the variable; row
   110: those and the mode). [d] is the landed model's term
   ([unary_term]) and the kind is the landed one ([unary_kind]: the
   kind of the values, [box_tag_binds_kinds_statement]). UNDER the
   eight premises of the theorem of the binding and
   the claims of the row; where the model's argument is typed [ty_m]
   in [tenv] (the landed [argument_typed]), [ty_m] is of the kind of
   the number (the landed premise on the kind) and the five
   conditions of no state on the model's values hold
   ([binds_premises_states]); FROM A STATE WITH [typed_binds_start]: IF
   THE FUNCTION RETURNS a result at a state, [result_binds_states] at
   the readings of that state. AS THE LANDED ONES, THEY SAY NOTHING OF
   THE FLAG (the text sets it true).

   WHAT IS ASSUMED OF THE COMPILER'S CALLS. EACH IS ASSUMED. NOTHING OF
   THEM IS PROVED OF THE COMPILER. What was read and tested of each
   is said at the field whose text it is (named below at each claim).
   [tag_binds_claims], two:
   - [tb_tag_immediate]: [T.tag_immediate], IF IT RETURNS, returns a
     type that reads, at the state after, as the model's
     [tag_immediate] of what the type given read as. The text of
     [tag_immediate_ok] of [unary_makers_ok]
     (SimplifyUnaryGroupsStatesSpec.v); it is the claim
     [tg_tag_immediate] of row 167.
   - [tb_make_result]: [SPR.create], IF IT RETURNS, returns a result
     made of the term and of the accumulator given
     ([result_made_of]). The text of [make_result_ok]. IT IS TAKEN FOR
     THE ARM THAT BINDS, as in rows 108 and 128.
   [box_binds_claims], ten: the nine makers ([bb_box_float32] ...
   [bb_box_mask]: each, IF IT RETURNS, returns a type that reads, at
   the state after, as the model's type of the boxed numbers of that
   kind whose contents are what the type given read as, at some mode
   of the model; [box_reads_ok]; the claims [bx_box_...] of row 168),
   and [bb_make_result], as [tb_make_result].
   NO CLAIM ON [DA.add_variable] IS IN THESE TWO RECORDS (rows 167 and
   168 have three). Here that call goes by the theorem
   of the binding ([add_variable_starts_carried]), UNDER ITS EIGHT
   PREMISES: the two laws that the reading of a type and of an
   environment follows the states ([type_env_follow]); the two laws
   that the text of an accumulator and of an environment held is
   held; the two claims of text of a value and the two claims of text
   of the binding, at the reading of expressions of every state; the
   claims on the name of a variable and on the kind of a type
   ([name_kind_claims]); the joined field of the definition
   ([definition_joined]); the claim on the adding of an equation
   ([equation_claims]). EACH IS ASSUMED.
   THE THEOREM IS USED HERE AT TWO KINDS OF TYPE THAT A NOTE ON IT,
   WHICH THIS TREE HAS NOT, IS ABOUT: a type of tagged
   immediates, WHICH MAY SHOW ONE CONSTANT, and a type of boxed
   numbers WITH THE TYPE OF THE ARGUMENT INSIDE. The note says, of
   each claim of the theorem, that by its text it is meant at these
   kinds of type, and that evidence at them is not known.

   THE START ([typed_binds_start]): that of the cases of the rows of
   [Reinterpret] (the typing environment of the text of the
   accumulator reads, AT THE STATE OF THE CALL, as [tenv]; at every
   later state with [ok] that holds the term, the term reads as [d];
   the variable of the result reads, from the states after, as
   [x_m]), AND THE TYPE OF THE ARGUMENT READS AT THE STATE OF THE CALL
   AS [ty_m].

   LIMITS THAT GO WITH THE STATEMENTS.
   - [result_binds_states] is the landed [result_binds] with the
     accumulator read through its text, as in rows 91 to 99, 108 and
     128. NO COROLLARY WITH THE LANDED [result_binds] ITSELF IS STATED
     HERE.
   - Nothing is asked of the reading of the argument. What ties the
     argument to the model is the reading of its type at the state
     of the call, and [argument_typed].
   - NOTHING IS CONCLUDED OF THE ENVIRONMENT BEING KEPT: the conclusion
     has [let_starts] and the reading of the accumulator returned. So
     no premise on the run that an equation keeps the environment is
     taken.
   - Nothing says that the function returns, nor anything of an
     exception or of a run out of fuel.
   - The mode of the model's type of row 110 is some mode: the
     model's meaning of the type does not read it.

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
From SimplifyPortAgainstModel Require Export SimplifyBoxTagCorrectStatesSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The claims                                                            *)
(* ======================================================================== *)

(* THE CLAIMS OF ROW 109 ([Tag_immediate]). *)
Record tag_binds_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  tb_tag_immediate :
    forall (ty : T.t) (ty_m : flambda_type),
      if_returns_ok St ty (T.tag_immediate ty)
        (fun s ty' s' =>
           type_reads (Rs s) ty ty_m ->
           type_reads (Rs s') ty' (FlambdaTypeGrammar.tag_immediate ty_m));
  tb_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* THE CLAIMS OF ROW 110 ([Box_number]). *)
Record box_binds_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  bb_box_float32 :
    box_reads_ok St Rs T.box_float32 FlambdaKindModel.Boxable_naked_float32;
  bb_box_float :
    box_reads_ok St Rs T.box_float FlambdaKindModel.Boxable_naked_float;
  bb_box_int32 :
    box_reads_ok St Rs T.box_int32 FlambdaKindModel.Boxable_naked_int32;
  bb_box_int64 :
    box_reads_ok St Rs T.box_int64 FlambdaKindModel.Boxable_naked_int64;
  bb_box_nativeint :
    box_reads_ok St Rs T.box_nativeint
      FlambdaKindModel.Boxable_naked_nativeint;
  bb_box_vec128 :
    box_reads_ok St Rs T.box_vec128 FlambdaKindModel.Boxable_naked_vec128;
  bb_box_vec256 :
    box_reads_ok St Rs T.box_vec256 FlambdaKindModel.Boxable_naked_vec256;
  bb_box_vec512 :
    box_reads_ok St Rs T.box_vec512 FlambdaKindModel.Boxable_naked_vec512;
  bb_box_mask :
    box_reads_ok St Rs T.box_mask FlambdaKindModel.Boxable_naked_mask;
  bb_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* ======================================================================== *)
(* 2. The start                                                             *)
(* ======================================================================== *)

(* THE START OF THE TWO ROWS, of the state [s] of the call: that of the
   cases of the rows of [Reinterpret] ([reinterp_cases_start]: the
   typing environment of the text of the accumulator reads AT [s] as
   [tenv]; at every later state with [ok] that holds the term, the
   term reads as [d]; the variable of the result reads, from the
   states after [s], as [x_m]), and the type of the argument reads AT
   [s] as [ty_m]. *)
Definition typed_binds_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (dacc : DA.t) (term : Named.t) (arg_ty : T.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (x_m : variable) (d : named) (ty_m : flambda_type)
    (s : ocaml_state) : Prop :=
  reinterp_cases_start St Rs Xs Vs dacc term x tenv x_m d s
  /\ type_reads (Rs s) arg_ty ty_m.

(* ======================================================================== *)
(* 3. The two statements                                                    *)
(* ======================================================================== *)

(* Row 109: [simplify_tag_immediate_binds]. *)
Definition simplify_tag_immediate_binds_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    type_env_follow (record_states starts) Rs ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, binding_text_claims (Xs s)) ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    definition_joined (record_states starts) Rs Vs kind_of definition_holds ->
    equation_claims (record_states starts) Rs tnm nmr ->
    tag_binds_claims (record_states starts) Rs ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (arg_m : simple) (ty_m : flambda_type),
      let u := FlambdaPrimitiveModel.Tag_immediate in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      FlambdaModelPrimitiveRunsSpec.argument_typed tenv arg_m ty_m ->
      FlambdaTypeGrammar.kind ty_m
      = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate ->
      binds_premises_states good good' tenv x_m d
        (SimplifyUnaryBindsSpec.unary_kind u) ->
      if_returns_okp (record_states starts)
        (typed_binds_start (record_states starts) Rs Xs Vs dacc term arg_ty x
           tenv x_m d ty_m)
        (dacc, term, arg_ty, x)
        (tag_immediate_simplify dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           result_binds_states good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv d r).

(* Row 110: [simplify_box_number_binds]. *)
Definition simplify_box_number_binds_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    type_env_follow (record_states starts) Rs ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, binding_text_claims (Xs s)) ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    definition_joined (record_states starts) Rs Vs kind_of definition_holds ->
    equation_claims (record_states starts) Rs tnm nmr ->
    box_binds_claims (record_states starts) Rs ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (kind : K.Boxable_number.t)
      (alloc_mode : SimplifyPort.decl.Alloc_mode.For_allocations.t)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (arg_m : simple) (ty_m : flambda_type),
      let u :=
        FlambdaPrimitiveModel.Box_number (boxable_of_compiler kind) in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      FlambdaModelPrimitiveRunsSpec.argument_typed tenv arg_m ty_m ->
      FlambdaTypeGrammar.kind ty_m
      = unboxed_kind (boxable_of_compiler kind) ->
      binds_premises_states good good' tenv x_m d
        (SimplifyUnaryBindsSpec.unary_kind u) ->
      if_returns_okp (record_states starts)
        (typed_binds_start (record_states starts) Rs Xs Vs dacc term arg_ty x
           tenv x_m d ty_m)
        (alloc_mode, dacc, term, arg_ty, x)
        (box_number_simplify kind alloc_mode dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           result_binds_states good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv d r).

(* ======================================================================== *)
(* 4. Bridges (statements)                                                  *)
(* ======================================================================== *)

(* The two model's terms are those of rows 167 and 168. *)
Definition box_tag_binds_terms_statement : Prop :=
  (forall arg_m : simple,
     SimplifyUnaryKindsSpec.unary_term FlambdaPrimitiveModel.Tag_immediate
       arg_m
     = tag_immediate_term arg_m)
  /\ (forall (kind : K.Boxable_number.t) (arg_m : simple),
        SimplifyUnaryKindsSpec.unary_term
          (FlambdaPrimitiveModel.Box_number (boxable_of_compiler kind)) arg_m
        = box_number_term kind arg_m).

(* The kinds of the two [Let]s: the kind of the values. *)
Definition box_tag_binds_kinds_statement : Prop :=
  SimplifyUnaryBindsSpec.unary_kind FlambdaPrimitiveModel.Tag_immediate
  = FlambdaKindModel.Value
  /\ (forall k : FlambdaKindModel.boxable_number,
        SimplifyUnaryBindsSpec.unary_kind
          (FlambdaPrimitiveModel.Box_number k)
        = FlambdaKindModel.Value).

(* The groups give the claims of row 109. One way. *)
Definition groups_give_tag_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_makers_ok St Rs -> makers_claims St Rs Xs ->
    tag_binds_claims St Rs.

(* The groups give the claims of row 110. One way. *)
Definition groups_give_box_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_makers_ok St Rs -> makers_claims St Rs Xs ->
    box_binds_claims St Rs.

(* THE CLAIMS OF THE RIGHT DECISION GIVE THOSE OF THE BINDING: the claims of
   rows 167 and 168 on the makers and on [SPR.create] are those of
   rows 109 and 110. One way; rows 167 and 168 take claims on
   [DA.add_variable] more, which rows 109 and 110 do not take. *)
Definition correct_claims_give_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    (tag_correct_claims St Rs Xs -> tag_binds_claims St Rs)
    /\ (box_correct_claims St Rs Xs -> box_binds_claims St Rs).
