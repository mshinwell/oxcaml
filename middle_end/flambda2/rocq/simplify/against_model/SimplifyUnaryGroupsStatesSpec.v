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

(* CR mshinwell: the field [this_bool_ok] and [need_meet_answered_calls]
   each ask two calls in the order of the compiler's text. It is a
   predicate of these proofs, and not a transcription of that text as a
   function (PROVENANCE.md has the row). And [port_unknown_then_add] (lines
   115 to 117 of this file) writes out the executable composite of the
   unknown type and then the add, of [create_unknown] of
   Simplify_primitive_result.v, lines 91 to 95
   (simplify_primitive_result.ml, lines 51 to 54), and not only the nests
   above. That text is Simplify_primitive_result.v of the Rocq text, which
   follows middle_end/flambda2/simplify/simplify_primitive_result.ml (Git
   blob edd742341d1004f05363a3640110d5f684f8faea), a file under the
   compiler's licence. The words of its head that this file follows no file
   of the compiler, or writes out no function of it, are of the file as a
   whole, and not of these parts. This file has the MIT header of an
   original file: are more credits owed? *)

(* This file states, at the machine of the text and in the form of the
   states, four groups of contracts on the declared functions that the
   simplification of unary primitives calls, and one premise on the calls
   that lead to a prover. README.md explains the terms contract, reading,
   codes, the machine of the text, the form of the states and anchored.

   The records [kind_contracts_ok], [unary_binders_ok], [unary_makers_ok]
   and [unary_provers_ok] are the four groups; their fields are unproved
   claims. Where a claim uses a reading, it takes the reading at the state
   named. A claim on a call applies from the states with [ok] that hold the
   inputs given; for [later_ok] the state must also come after the anchor
   given. The comment on a field names the field that it restates in this
   form, of [kind_contracts] (SimplifyUnaryKindsContractsSpec.v),
   [unary_binders] (SimplifyUnaryBindsContractsSpec.v), [unary_makers] or
   [unary_provers] (SimplifyUnaryContractsSpec.v), and the compiler lines
   it follows. [need_meet_answered_calls] is a premise of the statements
   about binding, not a contract.

   The four records and the premise on the prover have counterparts over a
   machine in SimplifyUnaryBindersMachineSpec.v and
   SimplifyUnaryMachineSpec.v. The five equivalence statements compare them
   with those counterparts taken at [port_machine];
   SimplifyUnaryGroupsStatesProofs.v proves them. *)

From Stdlib Require Import ZArith.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProvers FlambdaProversSpec.
From Simplify Require Import Port_monad.
From Simplify.decl Require Alloc_mode Bound_var Downwards_acc Flambda
  Flambda2_types Flambda_kind Number_adjuncts Or_invalid Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system.
From SimplifyAgainstModel Require Export SimplifyUnaryKindsContractsSpec.
From SimplifyAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyUnaryBindersMachineSpec
  SimplifyUnaryMachineSpec.

(* ======================================================================== *)
(* 1. Two definitions that the groups use                                 *)
(* ======================================================================== *)

(* [r] is a simplified result, not [Rewritten] and not Invalid, with the
   accumulator [dacc]. If [term] is a simple or a primitive, the term in [r]
   is the same simple or primitive ([is_the_term]). *)
Definition port_result_is (r : SPR.t) (term : Named.t) (dacc : DA.t)
    : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Simplified simplified =>
    SPR.dacc simplified = dacc
    /\ match SPR.simplified_named simplified with
       | Simplify.decl.Or_invalid.Ok sn =>
         is_the_term term (Simplify.decl.Simplified_named.named sn)
       | Simplify.decl.Or_invalid.Invalid => False
       end
  | Simplify.decl.Simplified_named.Rewritten _ => False
  end.

(* The two declared calls that the text of [SPR.create_unknown] makes before
   it makes its result: [T.unknown k], then [DA.add_variable] of [x] at that
   type. *)
Definition port_unknown_then_add (dacc : DA.t) (x : Bound_var.t) (k : K.t)
    : M DA.t :=
  bind (T.unknown k) (fun ty => DA.add_variable dacc x ty).

(* ======================================================================== *)
(* 2. The group of the kinds                                                *)
(* ======================================================================== *)

Record kind_contracts_ok (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* If [K.Standard_int_or_float.to_kind k] returns, [kind_of_compiler]
     maps its answer to [kind_of_int_or_float k]. It restates
     [to_kind_int_or_float]; kinds/flambda_kind.ml, lines 1327 to 1337. *)
  to_kind_ok :
    forall k : K.Standard_int_or_float.t,
      if_returns_ok St k (K.Standard_int_or_float.to_kind k)
        (fun _ kind _ => kind_of_compiler kind = kind_of_int_or_float k);
  (* For each module of Number_adjuncts of naked integers, the model's kind
     of its declared kind, by [standard_int_of_int_or_float], is that of the
     same integers. It restates [kind_naked_immediates] to [kind_nativeints];
     simplify/number_adjuncts.ml, lines 372, 620, 750, 833, 924 and 1015. *)
  kind_naked_immediates_ok :
    standard_int_of_int_or_float
      Simplify.decl.Number_adjuncts.For_naked_immediates
        .standard_int_or_float_kind
    = Some FlambdaKindModel.Standard_naked_immediate;
  kind_int8s_ok :
    standard_int_of_int_or_float
      Simplify.decl.Number_adjuncts.For_int8s.standard_int_or_float_kind
    = Some FlambdaKindModel.Standard_naked_int8;
  kind_int16s_ok :
    standard_int_of_int_or_float
      Simplify.decl.Number_adjuncts.For_int16s.standard_int_or_float_kind
    = Some FlambdaKindModel.Standard_naked_int16;
  kind_int32s_ok :
    standard_int_of_int_or_float
      Simplify.decl.Number_adjuncts.For_int32s.standard_int_or_float_kind
    = Some FlambdaKindModel.Standard_naked_int32;
  kind_int64s_ok :
    standard_int_of_int_or_float
      Simplify.decl.Number_adjuncts.For_int64s.standard_int_or_float_kind
    = Some FlambdaKindModel.Standard_naked_int64;
  kind_nativeints_ok :
    standard_int_of_int_or_float
      Simplify.decl.Number_adjuncts.For_nativeints
        .standard_int_or_float_kind
    = Some FlambdaKindModel.Standard_naked_nativeint;
  (* At every state with [ok], [T.any_naked_int64] has as a reading the
     model's unknown type of naked int64s; the type holds no identifier.
     It restates [type_any_naked_int64]; types/grammar/type_grammar.ml, line
     4376, and more_type_creators.ml, line 30. *)
  type_any_naked_int64_ok :
    forall s : ocaml_state,
      ok St s ->
      type_reads (Rs s) T.any_naked_int64
        (FlambdaTypeGrammar.unknown
           (FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_int64))
}.

Definition port_kind_contracts (St : states) (Rs : ocaml_state -> readings)
    : Prop :=
  gkind_contracts opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of K.Standard_int_or_float.t) (fun s => port_readings (Rs s))
    kind_of_compiler standard_int_of_int_or_float kind_of_int_or_float
    Simplify.decl.Number_adjuncts.For_naked_immediates
      .standard_int_or_float_kind
    Simplify.decl.Number_adjuncts.For_int8s.standard_int_or_float_kind
    Simplify.decl.Number_adjuncts.For_int16s.standard_int_or_float_kind
    Simplify.decl.Number_adjuncts.For_int32s.standard_int_or_float_kind
    Simplify.decl.Number_adjuncts.For_int64s.standard_int_or_float_kind
    Simplify.decl.Number_adjuncts.For_nativeints
      .standard_int_or_float_kind
    T.any_naked_int64 K.Standard_int_or_float.to_kind.

Definition port_kind_contracts_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_kind_contracts St Rs <-> kind_contracts_ok St Rs.

(* ======================================================================== *)
(* 3. The group of the binders                                              *)
(* ======================================================================== *)

Record unary_binders_ok (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* If [T.unknown k] returns, its type has, at the state after, the model's
     unknown type of the kind as a reading. It restates [type_unknown]
     (SimplifyUnaryBindsContractsSpec.v); types/grammar/more_type_creators.ml,
     lines 21 to 37. *)
  type_unknown_ok :
    forall k : K.t,
      if_returns_ok St k (T.unknown k)
        (fun _ ty s' =>
           type_reads (Rs s') ty
             (FlambdaTypeGrammar.unknown (kind_of_compiler k)));
  (* If [port_unknown_then_add dacc x k] satisfies [Q] in this form, then
     whenever [SPR.create_unknown dacc x k term] returns [r] at [s'] from a
     state [s], some [dacc'] satisfies [port_result_is r term dacc'] and
     [Q s dacc' s']. It restates [create_unknown_adds];
     simplify/simplify_primitive_result.ml, lines 51 to 54 and 27 to 33,
     where the final [create] writes no table. *)
  create_unknown_adds_ok :
    forall (dacc : DA.t) (x : Bound_var.t) (k : K.t) (term : Named.t)
      (Q : ocaml_state -> DA.t -> ocaml_state -> Prop),
      if_returns_ok St (dacc, x, k, term) (port_unknown_then_add dacc x k) Q ->
      if_returns_ok St (dacc, x, k, term) (SPR.create_unknown dacc x k term)
        (fun s r s' =>
           exists dacc' : DA.t, port_result_is r term dacc' /\ Q s dacc' s')
}.

Definition port_unary_binders (St : states) (Rs : ocaml_state -> readings)
    : Prop :=
  gunary_binders opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of Bound_var.t) (dcode_of K.t) (dcode_of Named.t)
    (fun s => port_readings (Rs s)) kind_of_compiler port_result_is
    T.unknown port_unknown_then_add SPR.create_unknown.

Definition port_unary_binders_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_unary_binders St Rs <-> unary_binders_ok St Rs.

(* ======================================================================== *)
(* 4. The group of the makers                                               *)
(* ======================================================================== *)

(* A creator [box] of the type of a boxed number of kind [k]: if it returns,
   and the type given has the reading [ty_m] at the state before, the type
   made has at the state after the reading [box_number k ty_m mode_m], for
   some mode [mode_m] of the model. *)
Definition box_reads_ok (St : states) (Rs : ocaml_state -> readings)
    (box : T.t -> Simplify.decl.Alloc_mode.For_types.t -> M T.t)
    (k : FlambdaKindModel.boxable_number) : Prop :=
  forall (ty : T.t) (ty_m : FlambdaTypeGrammar.flambda_type)
    (mode : Simplify.decl.Alloc_mode.For_types.t),
    if_returns_ok St (ty, mode) (box ty mode)
      (fun s ty' s' =>
         type_reads (Rs s) ty ty_m ->
         exists mode_m : FlambdaTypeGrammar.Alloc_mode.t,
           type_reads (Rs s') ty'
             (FlambdaTypeGrammar.box_number k ty_m mode_m)).

Record unary_makers_ok (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* If [T.tag_immediate ty] returns and [ty] has the reading [ty_m] at the
     state before, the type made has at the state after the reading
     [tag_immediate ty_m]. It restates [type_tag_immediate]. *)
  tag_immediate_ok :
    forall (ty : T.t) (ty_m : FlambdaTypeGrammar.flambda_type),
      if_returns_ok St ty (T.tag_immediate ty)
        (fun s ty' s' =>
           type_reads (Rs s) ty ty_m ->
           type_reads (Rs s') ty' (FlambdaTypeGrammar.tag_immediate ty_m));
  (* The nine creators of the types of boxed numbers satisfy
     [box_reads_ok]. It restates [type_box_float32] to [type_box_mask]. *)
  box_float32_ok :
    box_reads_ok St Rs T.box_float32 FlambdaKindModel.Boxable_naked_float32;
  box_float_ok :
    box_reads_ok St Rs T.box_float FlambdaKindModel.Boxable_naked_float;
  box_int32_ok :
    box_reads_ok St Rs T.box_int32 FlambdaKindModel.Boxable_naked_int32;
  box_int64_ok :
    box_reads_ok St Rs T.box_int64 FlambdaKindModel.Boxable_naked_int64;
  box_nativeint_ok :
    box_reads_ok St Rs T.box_nativeint
      FlambdaKindModel.Boxable_naked_nativeint;
  box_vec128_ok :
    box_reads_ok St Rs T.box_vec128 FlambdaKindModel.Boxable_naked_vec128;
  box_vec256_ok :
    box_reads_ok St Rs T.box_vec256 FlambdaKindModel.Boxable_naked_vec256;
  box_vec512_ok :
    box_reads_ok St Rs T.box_vec512 FlambdaKindModel.Boxable_naked_vec512;
  box_mask_ok :
    box_reads_ok St Rs T.box_mask FlambdaKindModel.Boxable_naked_mask;
  (* If [Target_ocaml_int.bool_ mw b] returns [i] at a state [s1], then,
     from the states after [s1], if [T.this_naked_immediate i] returns, its
     type has at the state after the reading [this_naked_immediate] of 1 or
     0, as [b] is true or false. The compiler interns the naked constant.
     It restates [type_this_bool]; numbers/target_ocaml_int.ml, lines 341
     to 342. *)
  this_bool_ok :
    forall (mw : Simplify.decl.Target_system.Machine_width.t) (b : bool),
      if_returns_ok St (mw, b) (Simplify.decl.Target_ocaml_int.bool_ mw b)
        (fun _ i s1 =>
           later_ok St s1 i (T.this_naked_immediate i)
             (fun _ ty s'' =>
                type_reads (Rs s'') ty
                  (FlambdaTypeGrammar.this_naked_immediate
                     (if b then 1 else 0)%Z)));
  (* [DA.add_variable dacc x ty] does not return when, at the state of the
     call, [accumulator_reads] holds of [dacc] and [tenv], [tenv] is not
     bottom, the reading gives [x] no type in [dacc], [ty] has the reading
     [ty_m], and the model's [must_be_singleton] gives [ty_m] no answer.
     It restates [add_variable_no_singleton_answer]; types/env/meet_env.ml,
     lines 78 to 80, and types/grammar/type_grammar.ml, lines 5156 to 5171,
     where the fatal error looks up the constant inside the alias. No
     statement of this folder shows that the meet that the compiler's flags
     choose reaches the singleton check of the compiler under these
     premises. *)
  no_singleton_ok :
    forall (dacc : DA.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (x : Bound_var.t) (ty : T.t) (ty_m : FlambdaTypeGrammar.flambda_type),
      if_returns_ok St (dacc, x, ty) (DA.add_variable dacc x ty)
        (fun s _ _ =>
           accumulator_reads (Rs s) dacc tenv ->
           FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
           type_of_variable (Rs s) dacc x = None ->
           type_reads (Rs s) ty ty_m ->
           FlambdaTypeGrammar.must_be_singleton ty_m = None ->
           False);
  (* If [DA.add_variable dacc x ty] returns [dacc'] under the premises of
     [no_singleton_ok] on [dacc], [tenv] and [x], and [ty] has the reading
     [this_naked_immediate i], then at the state after the reading gives [x]
     in [dacc'] a type with that reading. It restates [make_alias_variable];
     simplify/env/downwards_env.ml, lines 428 to 429; types/env/typing_env.ml,
     lines 472 and 656 to 658; types/env/meet_env.ml, lines 226 to 301. *)
  alias_variable_ok :
    forall (dacc : DA.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (x : Bound_var.t) (ty : T.t) (i : Z),
      if_returns_ok St (dacc, x, ty) (DA.add_variable dacc x ty)
        (fun s dacc' s' =>
           accumulator_reads (Rs s) dacc tenv ->
           FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
           type_of_variable (Rs s) dacc x = None ->
           type_reads (Rs s) ty (FlambdaTypeGrammar.this_naked_immediate i) ->
           exists ty' : T.t,
             type_of_variable (Rs s') dacc' x = Some ty'
             /\ type_reads (Rs s') ty'
                  (FlambdaTypeGrammar.this_naked_immediate i));
  (* If [SPR.create_unknown dacc x k term] returns [r] under the premises of
     [no_singleton_ok] on [dacc], [tenv] and [x], then
     [port_result_is r term dacc'] holds
     for some [dacc'] in which, at the state after, the reading gives [x] a
     type with the model's unknown type of the kind as a reading. The state
     must hold [dacc], [x] and [term]; the kind holds no identifier.
     It restates [make_unknown]; simplify/simplify_primitive_result.ml, and
     types/env/typing_env.ml, lines 472, 656 to 658, 669 to 672 and 790 to
     805. *)
  unknown_ok :
    forall (dacc : DA.t) (tenv : FlambdaTypingEnv.Typing_env.t)
      (x : Bound_var.t) (k : K.t) (term : Named.t),
      if_returns_ok St (dacc, x, term) (SPR.create_unknown dacc x k term)
        (fun s r s' =>
           accumulator_reads (Rs s) dacc tenv ->
           FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
           type_of_variable (Rs s) dacc x = None ->
           exists (dacc' : DA.t) (ty : T.t),
             port_result_is r term dacc'
             /\ type_of_variable (Rs s') dacc' x = Some ty
             /\ type_reads (Rs s') ty
                  (FlambdaTypeGrammar.unknown (kind_of_compiler k)));
  (* [kind_of_compiler] maps [K.naked_immediate] to the model's kind of the
     naked immediates. It restates [kind_naked_immediate];
     kinds/flambda_kind.ml ([naked_immediate]). *)
  naked_immediate_reads_ok :
    kind_of_compiler K.naked_immediate
    = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate
}.

Definition port_unary_makers (St : states) (Rs : ocaml_state -> readings)
    : Prop :=
  gunary_makers opaque0 El_o0 opaque1 El_o1 port_machine St (dcode_of T.t)
    (dcode_of Simplify.decl.Alloc_mode.For_types.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Target_ocaml_int.t) (dcode_of DA.t)
    (dcode_of Bound_var.t) (dcode_of Named.t)
    (fun s => port_readings (Rs s)) kind_of_compiler port_result_is
    K.naked_immediate T.tag_immediate T.box_float32 T.box_float T.box_int32
    T.box_int64 T.box_nativeint T.box_vec128 T.box_vec256 T.box_vec512
    T.box_mask Simplify.decl.Target_ocaml_int.bool_
    T.this_naked_immediate DA.add_variable SPR.create_unknown.

Definition port_unary_makers_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_unary_makers St Rs <-> unary_makers_ok St Rs.

(* ======================================================================== *)
(* 5. The group of the provers                                              *)
(* ======================================================================== *)

Record unary_provers_ok (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* If [T.prove_is_int te ty] answers [T.Proved b], and at the state of the
     call [tenv] is a reading of [te], [ty] has the reading [ty_m] and the
     inputs are well formed ([well_formed_input]), then the model's
     [prove_is_int] proves [b] of [tenv] and [ty_m]. It restates
     [prove_is_int_proved]; types/provers.ml, lines 36 to 39, 79 to 86 and
     131 to 157, and types/expand_head.ml, lines 198 to 222, where a constant
     is looked up in the table. The claim is unproved here for a type of a
     kind other than the one the prover expects. *)
  prove_is_int_ok :
    forall (te : T.Typing_env.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type) (b : bool),
      if_returns_ok St (te, ty) (T.prove_is_int te ty)
        (fun s answer _ =>
           env_reads (Rs s) te tenv ->
           type_reads (Rs s) ty ty_m ->
           FlambdaProversSpec.well_formed_input tenv ty_m ->
           answer = T.Proved b ->
           FlambdaProvers.Provers.prove_is_int tenv ty_m
           = Some (FlambdaProvers.Proof_of_property.Proved b))
}.

Definition port_unary_provers (St : states) (Rs : ocaml_state -> readings)
    : Prop :=
  gunary_provers opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t) (fun s => port_readings (Rs s))
    T.Proved T.prove_is_int.

Definition port_unary_provers_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_unary_provers St Rs <-> unary_provers_ok St Rs.

(* ======================================================================== *)
(* 6. The premise on the answer of a prover, as a nest                      *)
(* ======================================================================== *)

(* A premise of the statements about binding for unary primitives. From
   the states after [s0], the state at which the function of the text is
   called, if [DA.typing_env dacc] returns [te] at [s1], then from the
   states after [s1], if [prover te arg_ty] returns, it answers
   [T.Need_meet]. [unary_int_arith_binds_statement] (SimplifyUnaryBindsSpec.v)
   asks the same of both calls from every state, by [if_returns]. *)
(* CR-someday mshinwell: This premise leaves out the binding cases in which
   the prover answers [Known_result] or [Invalid] rather than
   [T.Need_meet]. *)
Definition need_meet_answered_calls (St : states) {A : Type}
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 dacc (DA.typing_env dacc)
    (fun _ te s1 =>
       later_ok St s1 (te, arg_ty) (prover te arg_ty)
         (fun _ answer _ => answer = T.Need_meet)).

Definition port_need_meet_answered_calls (St : states) {A : Type}
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (s0 : ocaml_state) : Prop :=
  gneed_meet_answered opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t) DA.typing_env
    prover T.Need_meet dacc arg_ty s0.

Definition port_need_meet_answered_iff_statement : Prop :=
  forall (St : states) (A : Type)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (arg_ty : T.t) (s0 : ocaml_state),
    port_need_meet_answered_calls St prover dacc arg_ty s0
    <-> need_meet_answered_calls St prover dacc arg_ty s0.
