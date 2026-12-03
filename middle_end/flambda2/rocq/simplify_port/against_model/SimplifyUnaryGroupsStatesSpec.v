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

(* THE FOUR GROUPS OF THE UNARY PRIMITIVES, AND THE PREMISE ON THE
   ANSWER OF A PROVER, AT THE MACHINE OF SIMPLIFY'S ROCQ TEXT, IN THE
   FORM OF THE STATES; their instances of the forms over a machine and
   the statements that the two are one. On the codes of the declared
   types (SimplifyCodesSpec.v, SimplifyCodesDecl.v); this file was
   written after an earlier template of these proofs. A DRAFT, NOT A
   UNIT: no theorem of a unit is here; SimplifyStateLawsSpec.v is not named.

   THE PORT FORMS. Each group is a Record of claims in the forms of
   SimplifyStatesSpec.v: a claim of one call by [if_returns_ok]; a call
   after another by [later_ok], anchored at the state after the call
   before. The readings are those of the folder (SimplifyReadingsSpec.v:
   [type_reads], [env_reads], [type_of_variable], [accumulator_reads])
   at the state named. The fields and their words of evidence are those
   of the forms over a machine (SimplifyUnaryBindersMachineSpec.v and
   SimplifyUnaryMachineSpec.v of this folder), copied; they were not read
   again here.
   - [kind_contracts_ok], [unary_binders_ok], [unary_makers_ok],
     [unary_provers_ok]: the four groups.
   - [need_meet_answered_calls]: the premise of the statements of the
     binds, as a nest: [DA.typing_env] after [s0], the prover after the
     state at the end of the first call.
   THE INSTANCES ([port_...]): the form over a machine at
   [port_machine], the codes as [dcode_of] of the declared types, the
   readings [fun s => port_readings (Rs s)], the declared structure and
   calls. [..._iff_statement]: the instance and the port form are one
   (SimplifyUnaryGroupsStatesProofs.v proves each).

   TWO DEFINITIONS THAT THE CODES DO NOT HAVE: [port_result_is] (what a
   result of the simplification is), the text of the definition of that
   name of SimplifyPhysEqualMachineSpec.v of this folder, copied; and
   [port_unknown_then_add] (the composite call of the text of
   [SPR.create_unknown]), copied from an earlier draft of these proofs
   that is not in this tree.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProvers FlambdaProversSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Alloc_mode Bound_var Downwards_acc Flambda
  Flambda2_types Flambda_kind Number_adjuncts Or_invalid Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system.
From SimplifyPortAgainstModel Require Export SimplifyUnaryKindsContractsSpec.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyUnaryBindersMachineSpec
  SimplifyUnaryMachineSpec.

(* ======================================================================== *)
(* 1. What the groups name of the text                                      *)
(* ======================================================================== *)

(* What a result of the simplification is, of Simplify's Rocq text. *)
Definition port_result_is (r : SPR.t) (term : Named.t) (dacc : DA.t)
    : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    SPR.dacc simplified = dacc
    /\ match SPR.simplified_named simplified with
       | SimplifyPort.decl.Or_invalid.Ok sn =>
         is_the_term term (SimplifyPort.decl.Simplified_named.named sn)
       | SimplifyPort.decl.Or_invalid.Invalid => False
       end
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  end.

(* The composite call of the text of [SPR.create_unknown]: the bind of
   two declared calls. *)
Definition port_unknown_then_add (dacc : DA.t) (x : Bound_var.t) (k : K.t)
    : M DA.t :=
  bind (T.unknown k) (fun ty => DA.add_variable dacc x ty).

(* ======================================================================== *)
(* 2. The group of the kinds                                                *)
(* ======================================================================== *)

Record kind_contracts_ok (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* [K.Standard_int_or_float.to_kind] gives the kind of that name. *)
  (* ASSUMED. As the landed [to_int_or_float] (kinds/flambda_kind.ml
     1327 to 1337; tested of the landed form on each of the nine
     constructors, outside this tree). It reads no table. MAY FAIL IF
     the function reads a state that a run changes. *)
  to_kind_ok :
    forall k : K.Standard_int_or_float.t,
      if_returns_ok St k (K.Standard_int_or_float.to_kind k)
        (fun _ kind _ => kind_of_compiler kind = kind_of_int_or_float k);
  (* The kinds of the modules of the integers other than the tagged
     immediates: the model's integer kind of each. *)
  (* ASSUMED. As the landed [kind_naked_immediates] to [kind_nativeints]
     (simplify/number_adjuncts.ml 372, 620, 750, 833, 924 and 1015;
     tested of the landed form, outside this tree). No call. MAY FAIL IF
     a declared constant is another constructor. *)
  kind_naked_immediates_ok :
    standard_int_of_int_or_float
      SimplifyPort.decl.Number_adjuncts.For_naked_immediates
        .standard_int_or_float_kind
    = Some FlambdaKindModel.Standard_naked_immediate;
  kind_int8s_ok :
    standard_int_of_int_or_float
      SimplifyPort.decl.Number_adjuncts.For_int8s.standard_int_or_float_kind
    = Some FlambdaKindModel.Standard_naked_int8;
  kind_int16s_ok :
    standard_int_of_int_or_float
      SimplifyPort.decl.Number_adjuncts.For_int16s.standard_int_or_float_kind
    = Some FlambdaKindModel.Standard_naked_int16;
  kind_int32s_ok :
    standard_int_of_int_or_float
      SimplifyPort.decl.Number_adjuncts.For_int32s.standard_int_or_float_kind
    = Some FlambdaKindModel.Standard_naked_int32;
  kind_int64s_ok :
    standard_int_of_int_or_float
      SimplifyPort.decl.Number_adjuncts.For_int64s.standard_int_or_float_kind
    = Some FlambdaKindModel.Standard_naked_int64;
  kind_nativeints_ok :
    standard_int_of_int_or_float
      SimplifyPort.decl.Number_adjuncts.For_nativeints
        .standard_int_or_float_kind
    = Some FlambdaKindModel.Standard_naked_nativeint;
  (* [T.any_naked_int64] reads, at every state with [ok], as the model's
     unknown type of the naked [int64]s. *)
  (* ASSUMED. As the landed [type_any_naked_int64]
     (types/grammar/type_grammar.ml 4376; more_type_creators.ml 30;
     tested of the landed form, outside this tree). It holds no
     identifier. MAY FAIL IF the reading at a state reads a constant
     type through a table. *)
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
    SimplifyPort.decl.Number_adjuncts.For_naked_immediates
      .standard_int_or_float_kind
    SimplifyPort.decl.Number_adjuncts.For_int8s.standard_int_or_float_kind
    SimplifyPort.decl.Number_adjuncts.For_int16s.standard_int_or_float_kind
    SimplifyPort.decl.Number_adjuncts.For_int32s.standard_int_or_float_kind
    SimplifyPort.decl.Number_adjuncts.For_int64s.standard_int_or_float_kind
    SimplifyPort.decl.Number_adjuncts.For_nativeints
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
  (* [T.unknown] of a kind: a type that reads, at the state after, as
     the model's unknown type of that kind. *)
  (* ASSUMED. As the landed [type_unknown]
     (types/grammar/more_type_creators.ml 21 to 37; tested of the
     landed form at the 15 kinds, outside this tree). MAY FAIL IF the
     type made is read through a table that the reading at the state
     after does not follow. *)
  type_unknown_ok :
    forall k : K.t,
      if_returns_ok St k (T.unknown k)
        (fun _ ty s' =>
           type_reads (Rs s') ty
             (FlambdaTypeGrammar.unknown (kind_of_compiler k)));
  (* [SPR.create_unknown] is, from a state, the composite call of its
     text and then the making of the result, which keeps the state:
     what the composite answers, the result is made of. *)
  (* ASSUMED. Read: simplify/simplify_primitive_result.ml 51 to 54
     ([T.unknown] of the kind, [DA.add_variable] of the variable with
     that type, then [create] of the term with that accumulator and
     the flag false) and 27 to 33 ([create] puts the accumulator and
     [Ok] of the term in the result; it reads the machine width of the
     environment and writes no table). Tested of the landed form
     ([create_unknown_adds]: 3300 calls, outside this tree). MAY FAIL IF
     [create] writes a table (then the state after the composite is not
     the state after [SPR.create_unknown]), or if the two calls of
     [T.unknown] (the composite's and the function's own) give two
     types that read apart. *)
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

(* A creator of the type of a boxed number: from a state that holds the
   type and the mode, the type made reads at the state after as the
   model's box of what the type given read as at the state before, at
   some mode of the model. *)
Definition box_reads_ok (St : states) (Rs : ocaml_state -> readings)
    (box : T.t -> SimplifyPort.decl.Alloc_mode.For_types.t -> M T.t)
    (k : FlambdaKindModel.boxable_number) : Prop :=
  forall (ty : T.t) (ty_m : FlambdaTypeGrammar.flambda_type)
    (mode : SimplifyPort.decl.Alloc_mode.For_types.t),
    if_returns_ok St (ty, mode) (box ty mode)
      (fun s ty' s' =>
         type_reads (Rs s) ty ty_m ->
         exists mode_m : FlambdaTypeGrammar.Alloc_mode.t,
           type_reads (Rs s') ty'
             (FlambdaTypeGrammar.box_number k ty_m mode_m)).

Record unary_makers_ok (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* [T.tag_immediate] of a type that reads. *)
  (* ASSUMED. As the landed [type_tag_immediate]. Tested of the landed
     form (tests/semantics/types/types_difftest.ml 472, 631 and
     1014; types_difftest.expected 139). MAY FAIL IF the creator reads
     a table in a way that the reading at the state does not follow. *)
  tag_immediate_ok :
    forall (ty : T.t) (ty_m : FlambdaTypeGrammar.flambda_type),
      if_returns_ok St ty (T.tag_immediate ty)
        (fun s ty' s' =>
           type_reads (Rs s) ty ty_m ->
           type_reads (Rs s') ty' (FlambdaTypeGrammar.tag_immediate ty_m));
  (* The nine creators of the types of boxed numbers. *)
  (* ASSUMED. As the landed [type_box_...] (the same test file, 632 to
     644; the expected file, 140). MAY FAIL IF as the field before. *)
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
  (* The number of a boolean, and [T.this_naked_immediate] of it: the
     type made reads, at the state after it, as the model's
     [this_naked_immediate] of 1 or of 0. The call interns the naked
     constant; its identifier is the table's, whatever slot it took.
     THE SECOND CALL IS ASKED AFTER THE STATE AT THE END OF THE FIRST
     ([later_ok]). *)
  (* ASSUMED. As the landed [type_this_bool] (numbers/target_ocaml_int.ml
     341 to 342; the test file, 467 and 625; the expected file, 134). In
     this form the tagged and the naked constant of one number no longer
     meet: each is read at its state through the table. MAY FAIL IF the
     reading of the type at the state after does not read its constant
     by the table of that state. *)
  this_bool_ok :
    forall (mw : SimplifyPort.decl.Target_system.Machine_width.t) (b : bool),
      if_returns_ok St (mw, b) (SimplifyPort.decl.Target_ocaml_int.bool_ mw b)
        (fun _ i s1 =>
           later_ok St s1 i (T.this_naked_immediate i)
             (fun _ ty s'' =>
                type_reads (Rs s'') ty
                  (FlambdaTypeGrammar.this_naked_immediate
                     (if b then 1 else 0)%Z)));
  (* CERTIFIED FALSE IN ITS LANDED FORM ([add_variable_no_singleton_answer]).
     [DA.add_variable] does not return, where the model's
     [must_be_singleton] has no answer of the type read AT THE STATE. *)
  (* ASSUMED. Read: types/env/meet_env.ml 78 to 80;
     types/grammar/type_grammar.ml 5156 to 5171 (the fatal error reads
     the description of the constant inside the alias, RWC.descr). In
     this form the guard reads that constant at the state, by the table
     of the state. MAY FAIL IF the reading at the state does not read
     the constant inside an alias by its description there (the kit's
     [alias_by_simple] and [consts_read]), or if the meet that the flags
     choose does not reach [must_be_singleton] (not decided). *)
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
  (* [DA.add_variable] at an alias of the naked immediate [i]: the
     variable has, at the state after, a type that reads so. *)
  (* ASSUMED. As the landed [make_alias_variable] (simplify/env/
     downwards_env.ml 428 to 429; types/env/typing_env.ml 472 and 656 to
     658; types/env/meet_env.ml 226 to 301). MAY FAIL IF as
     [no_singleton_ok]. *)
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
  (* [SPR.create_unknown] at any kind: a result whose term is the term
     given, and whose accumulator has for the variable, at the state
     after, a type that reads as the model's unknown type of the kind.
     The kind holds no identifier: the state is asked to hold the
     accumulator, the variable and the term. *)
  (* ASSUMED. As the landed [make_unknown] (simplify/
     simplify_primitive_result.ml: [T.unknown] of the kind,
     [DA.add_variable], then [create]; types/env/typing_env.ml 472, 656
     to 658, 669 to 672 and 790 to 805). MAY FAIL IF the reading at the
     state after of the accumulator answered does not follow the table
     of that state. *)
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
  (* The kind of the naked immediates reads as the model's. *)
  (* ASSUMED. As the landed [kind_naked_immediate], of which it is what
     the proofs use (kinds/flambda_kind.ml: [naked_immediate]). It reads
     no state. MAY FAIL IF the declared constant is another kind. *)
  naked_immediate_reads_ok :
    kind_of_compiler K.naked_immediate
    = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate
}.

Definition port_unary_makers (St : states) (Rs : ocaml_state -> readings)
    : Prop :=
  gunary_makers opaque0 El_o0 opaque1 El_o1 port_machine St (dcode_of T.t)
    (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Target_ocaml_int.t) (dcode_of DA.t)
    (dcode_of Bound_var.t) (dcode_of Named.t)
    (fun s => port_readings (Rs s)) kind_of_compiler port_result_is
    K.naked_immediate T.tag_immediate T.box_float32 T.box_float T.box_int32
    T.box_int64 T.box_nativeint T.box_vec128 T.box_vec256 T.box_vec512
    T.box_mask SimplifyPort.decl.Target_ocaml_int.bool_
    T.this_naked_immediate DA.add_variable SPR.create_unknown.

Definition port_unary_makers_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_unary_makers St Rs <-> unary_makers_ok St Rs.

(* ======================================================================== *)
(* 5. The group of the provers                                              *)
(* ======================================================================== *)

Record unary_provers_ok (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* CERTIFIED FALSE IN ITS LANDED FORM ([prove_is_int_proved]). Where
     [T.prove_is_int] proves a boolean, the model's prover proves it, of
     the environment and the type read at the state where it is
     asked. *)
  (* ASSUMED. Read: types/provers.ml 79 to 86 and 131 to 157;
     types/expand_head.ml 198 to 222 (a constant is read by its
     description in the table). Tested in the landed form: on generated
     environments and types (tests/semantics/types/prover_table.ml 239;
     provers_difftest.expected 43, 223, 383, 524). In this form the type
     is read at the state, so the state whose table disagrees with a
     fixed reading falls away. MAY FAIL IF as [no_singleton_ok], or at
     a type of another kind than the prover's (types/provers.ml 36 to
     39: not decided). *)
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

(* A PREMISE OF THE STATEMENTS OF THE BINDS, not a claim of a group: from
   the states that follow [s0] (the state of the call of the text) and
   hold the accumulator, [DA.typing_env] of it, if it returns the
   environment [te] at a state [s1], is such that, from the states that
   follow [s1] and hold [te] and the type of the argument, the prover,
   if it returns, answers [Need_meet]. In the landed form of this
   premise (SimplifyUnaryBindsSpec.v 276-277, with [need_meet_answered]
   of SimplifyUnaryKindsSpec.v 720) both calls are asked by [if_returns],
   at every state. *)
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
