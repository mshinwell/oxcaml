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

(* CR mshinwell: one field of [gunary_makers], and
   [gneed_meet_answered], each ask two calls in the order of the
   compiler's text. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)

(* THE GROUPS OF THE MAKERS AND OF THE PROVERS OF THE UNARY PRIMITIVES,
   AND THE PREMISE ON THE ANSWER OF A PROVER, OVER A MACHINE AND OVER
   CODES. MACHINE FORMS: NOTHING IS PROVED HERE; other files take them (e.g.
   SimplifyUnaryArithBindsMachineSpec.v). The two groups [gunary_makers] and
   [gunary_provers] of an earlier draft of these proofs that is not in this
   tree, stated again under the same names, over a machine whose held values
   have codes (SimplifyCodesSpec.v), with the readings of
   SimplifyMachineReadingsSpec.v; and the premise "the prover answers Need_meet
   on the typing environment of the accumulator" of the statements of the binds
   (SimplifyUnaryBindsSpec.v, e.g. [unary_int_arith_binds_statement]:
   [if_returns (DA.typing_env dacc) (fun te => need_meet_answered (prover te
   arg_ty))]), as a nest ([gneed_meet_answered]). Their instances at Simplify's
   Rocq text are NOT here: [port_unary_makers], [port_unary_provers] and
   [port_need_meet_answered_calls] of SimplifyUnaryGroupsStatesSpec.v.

   THE CODES. [gif_returns_ok St x m Q] finds the code of the type of
   [x] from its text. So EVERY TYPE OF AN INPUT OF A CALL IS [El] OF A
   CODE THAT THE GROUP TAKES: in [gunary_makers] a type, a mode, the
   machine width, a naked immediate, the accumulator, the bound
   variable and the term ([ty_c], [mode_c], [mw_c], [imm_c], [dacc_c],
   [bvar_c], [named_c]); in [gunary_provers] the typing environment and
   a type ([te_c], [ty_c]); in the nest the accumulator, the typing
   environment and a type. A TYPE THAT NO CLAIM ASKS TO BE HELD stays
   an ordinary type that the group takes: an answer that no call is
   given (a result, the answer of a prover), the kind of
   [create_unknown] (not among the inputs held, as before: it holds no
   identifier), and the types that the readings only read. An instance
   may give such a type as the [El] of a code. No call of a group takes
   a function as an input; no field quantifies over an instance of the
   class of the codes.

   A CALL AFTER ANOTHER. One field is of two calls, the second on what
   the first answered: [g_this_bool_ok] ([Target_ocaml_int.bool_], then
   [T.this_naked_immediate] of its answer). The first is asked by
   [gif_returns_ok]. THE SECOND IS ASKED BY [glater_ok], ANCHORED AT
   THE STATE AFTER THE FIRST: from the states with [gok] that follow
   that state ([gstays]) and hold the naked immediate.
   [glater_ok St s1 x m Q] is, by definition,
   [gif_returns_okp St (fun s => gstays St s1 s) x m Q]. In the form
   before the codes the second call was asked from EVERY state with
   [gok] that holds its input. THE NEST [gneed_meet_answered] is a
   premise: the first call ([DA.typing_env]) asked after the state
   [s0] of the call of the text, the prover after the state at the end
   of the first. In the form before, both were asked by [if_returns],
   at every state.
   WHAT THE NEST DOES NOT SAY: that the state after a call follows the
   state of the call. Over an arbitrary record of states the bare nest
   does not give it. At the set reached the keeping of each call of the list
   gives it; with that, and with [gstays] reflexive and transitive, every state
   asked along a nested path follows the first ([creached_call_keeps],
   [creached_stays_laws] of SimplifyCodesSpec.v). THE NEST ASKS OF EVERY FUTURE
   of the state that it is anchored at. Each is a claim on what is returned, if
   the call returns: nothing says that a call returns.

   THE FIELDS KEEP THE TEXT OF THE EARLIER DRAFT, but for the types
   ([El] of a code where a type stood) and for the nest of
   [g_this_bool_ok]. Each field is a claim about the compiler, as the
   field of the earlier draft of which it is the new form; its evidence
   is that of that field. The two fields certified false in their
   landed form ([g_no_singleton_ok], [g_prove_is_int_ok]) keep their
   reading at the state, as in the earlier draft.

   No field says that a call keeps the states.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProvers FlambdaProversSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec.

Section Unary_groups.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  (* ====================================================================== *)
  (* 1. The group of the makers                                             *)
  (* ====================================================================== *)

  (* A creator of the type of a boxed number, over a machine: from a
     state with [gok] that holds the type and the mode, the type made reads at
     the state after as the model's box of what the type given read as at the
     state before, at some mode of the model. *)
  Definition gbox_reads_ok (St : gstates) (ty_c mode_c : code)
      {Dacc Te Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc Te (El ty_c) Smp BVar)
      (box : El ty_c -> El mode_c -> m_comp MC (El ty_c))
      (k : FlambdaKindModel.boxable_number) : Prop :=
    forall (ty : El ty_c) (ty_m : FlambdaTypeGrammar.flambda_type)
      (mode : El mode_c),
      gif_returns_ok St (ty, mode) (box ty mode)
        (fun s ty' s' =>
           r_type (Rs s) ty = Some ty_m ->
           exists mode_m : FlambdaTypeGrammar.Alloc_mode.t,
             r_type (Rs s') ty'
             = Some (FlambdaTypeGrammar.box_number k ty_m mode_m)).

  (* THE GROUP OF THE MAKERS. The pieces of structure: what a kind reads as
     ([kind_reads]), what a result of a simplification is ([result_is]), and
     the kind of the naked immediates ([naked_immediate]). [result_is] is
     left abstract; the group requires it in the return conditions below.
     Its instance [port_result_is] requires a Simplified/Ok result, the
     named accumulator and [is_the_term] of the given term. That predicate
     compares Simple and Prim; for the other three forms of Named.t it is
     True. *)
  Record gunary_makers (St : gstates)
      (ty_c mode_c mw_c imm_c dacc_c bvar_c named_c : code)
      {Te Smp Kind Res : Type}
      (Rs : m_state MC -> greadings (El dacc_c) Te (El ty_c) Smp (El bvar_c))
      (kind_reads : Kind -> FlambdaKindModel.flambda_kind)
      (result_is : Res -> El named_c -> El dacc_c -> Prop)
      (naked_immediate : Kind)
      (tag_immediate : El ty_c -> m_comp MC (El ty_c))
      (box_float32 box_float box_int32 box_int64 box_nativeint box_vec128
         box_vec256 box_vec512 box_mask :
         El ty_c -> El mode_c -> m_comp MC (El ty_c))
      (bool_ : El mw_c -> bool -> m_comp MC (El imm_c))
      (this_naked_immediate : El imm_c -> m_comp MC (El ty_c))
      (add_variable :
         El dacc_c -> El bvar_c -> El ty_c -> m_comp MC (El dacc_c))
      (create_unknown :
         El dacc_c -> El bvar_c -> Kind -> El named_c -> m_comp MC Res)
      : Prop := {
    (* [T.tag_immediate] of a type that reads. *)
    (* ASSUMED. As the landed [type_tag_immediate]. Tested of the landed
       form (tests/semantics/types/types_difftest.ml 472, 631 and
       1014; types_difftest.expected 139). MAY FAIL IF the creator reads
       a table in a way that the reading at the state does not follow. *)
    g_tag_immediate_ok :
      forall (ty : El ty_c) (ty_m : FlambdaTypeGrammar.flambda_type),
        gif_returns_ok St ty (tag_immediate ty)
          (fun s ty' s' =>
             r_type (Rs s) ty = Some ty_m ->
             r_type (Rs s') ty'
             = Some (FlambdaTypeGrammar.tag_immediate ty_m));
    (* The nine creators of the types of boxed numbers. *)
    (* ASSUMED. As the landed [type_box_...] (the same test file, 632 to
       644; the expected file, 140). MAY FAIL IF as the field before. *)
    g_box_float32_ok :
      gbox_reads_ok St ty_c mode_c Rs box_float32
        FlambdaKindModel.Boxable_naked_float32;
    g_box_float_ok :
      gbox_reads_ok St ty_c mode_c Rs box_float
        FlambdaKindModel.Boxable_naked_float;
    g_box_int32_ok :
      gbox_reads_ok St ty_c mode_c Rs box_int32
        FlambdaKindModel.Boxable_naked_int32;
    g_box_int64_ok :
      gbox_reads_ok St ty_c mode_c Rs box_int64
        FlambdaKindModel.Boxable_naked_int64;
    g_box_nativeint_ok :
      gbox_reads_ok St ty_c mode_c Rs box_nativeint
        FlambdaKindModel.Boxable_naked_nativeint;
    g_box_vec128_ok :
      gbox_reads_ok St ty_c mode_c Rs box_vec128
        FlambdaKindModel.Boxable_naked_vec128;
    g_box_vec256_ok :
      gbox_reads_ok St ty_c mode_c Rs box_vec256
        FlambdaKindModel.Boxable_naked_vec256;
    g_box_vec512_ok :
      gbox_reads_ok St ty_c mode_c Rs box_vec512
        FlambdaKindModel.Boxable_naked_vec512;
    g_box_mask_ok :
      gbox_reads_ok St ty_c mode_c Rs box_mask
        FlambdaKindModel.Boxable_naked_mask;
    (* The number of a boolean, and [T.this_naked_immediate] of it: the
       type made reads, at the state after it, as the model's
       [this_naked_immediate] of 1 or of 0. The call interns the naked
       constant; its identifier is the table's, whatever slot it took.
       THE SECOND CALL IS ASKED AFTER THE STATE AT THE END OF THE
       FIRST ([glater_ok]). *)
    (* ASSUMED. As the landed [type_this_bool] (numbers/target_ocaml_int.ml
       341 to 342; the test file, 467 and 625; the expected file, 134).
       In this form the tagged and the naked constant of one number no
       longer meet: each is read at its state through the table. MAY
       FAIL IF the reading of the type at the state after does not read
       its constant by the table of that state. *)
    g_this_bool_ok :
      forall (mw : El mw_c) (b : bool),
        gif_returns_ok St (mw, b) (bool_ mw b)
          (fun _ i s1 =>
             glater_ok St s1 i (this_naked_immediate i)
               (fun _ ty s'' =>
                  r_type (Rs s'') ty
                  = Some (FlambdaTypeGrammar.this_naked_immediate
                            (if b then 1 else 0)%Z)));
    (* CERTIFIED FALSE IN ITS LANDED FORM ([add_variable_no_singleton_answer]).
       [DA.add_variable], on an accumulator that reads at the state as
       an environment that is not bottom and has no type for the
       variable, does not return, where the model's [must_be_singleton]
       has no answer of the type read AT THE STATE. *)
    (* ASSUMED. Read: types/env/meet_env.ml 78 to 80;
       types/grammar/type_grammar.ml 5156 to 5175 (the fatal error reads
       the description of the constant inside the alias, RWC.descr). In
       this form the guard reads that constant at the state, by the
       table of the state. MAY FAIL IF the reading at the state does not read
       the constant inside an alias by its description there ([alias_by_simple]
       of SimplifyStateLawsSpec.v, [consts_read] of SimplifyStatesSpec.v), or if
       the meet that the flags choose does not reach [must_be_singleton] (not
       decided). *)
    g_no_singleton_ok :
      forall (dacc : El dacc_c) (tenv : FlambdaTypingEnv.Typing_env.t)
        (x : El bvar_c) (ty : El ty_c)
        (ty_m : FlambdaTypeGrammar.flambda_type),
        gif_returns_ok St (dacc, x, ty) (add_variable dacc x ty)
          (fun s _ _ =>
             r_accumulator (Rs s) dacc tenv ->
             FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
             r_type_of_variable (Rs s) dacc x = None ->
             r_type (Rs s) ty = Some ty_m ->
             FlambdaTypeGrammar.must_be_singleton ty_m = None ->
             False);
    (* [DA.add_variable] at an alias of the naked immediate [i], on an
       accumulator that reads at the state as an environment that is
       not bottom and has no type for the variable: the variable has, at
       the state after, a type that reads so. *)
    (* ASSUMED. As the landed [make_alias_variable] (simplify/env/
       downwards_env.ml 428 to 429; types/env/typing_env.ml 472 and 656
       to 658; types/env/meet_env.ml 226 to 301). MAY FAIL IF as
       [g_no_singleton_ok]. *)
    g_alias_variable_ok :
      forall (dacc : El dacc_c) (tenv : FlambdaTypingEnv.Typing_env.t)
        (x : El bvar_c) (ty : El ty_c) (i : Z),
        gif_returns_ok St (dacc, x, ty) (add_variable dacc x ty)
          (fun s dacc' s' =>
             r_accumulator (Rs s) dacc tenv ->
             FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
             r_type_of_variable (Rs s) dacc x = None ->
             r_type (Rs s) ty
             = Some (FlambdaTypeGrammar.this_naked_immediate i) ->
             exists ty' : El ty_c,
               r_type_of_variable (Rs s') dacc' x = Some ty'
               /\ r_type (Rs s') ty'
                  = Some (FlambdaTypeGrammar.this_naked_immediate i));
    (* [SPR.create_unknown] at any kind, on an accumulator that reads at
       the state as an environment that is not bottom and has no type for the
       variable: a result whose term is the term given, and whose accumulator
       has for the variable, at the state after, a type that reads as the
       model's unknown type of the kind. The kind holds no identifier: the state
       is asked to hold the accumulator, the variable and the term. *)
    (* ASSUMED. As the landed [make_unknown] (simplify/
       simplify_primitive_result.ml: [T.unknown] of the kind,
       [DA.add_variable], then [create]; types/env/typing_env.ml 472,
       656 to 658, 669 to 672 and 790 to 805). MAY FAIL IF the reading
       at the state after of the accumulator answered does not follow
       the table of that state. *)
    g_unknown_ok :
      forall (dacc : El dacc_c) (tenv : FlambdaTypingEnv.Typing_env.t)
        (x : El bvar_c) (k : Kind) (term : El named_c),
        gif_returns_ok St (dacc, x, term) (create_unknown dacc x k term)
          (fun s r s' =>
             r_accumulator (Rs s) dacc tenv ->
             FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
             r_type_of_variable (Rs s) dacc x = None ->
             exists (dacc' : El dacc_c) (ty : El ty_c),
               result_is r term dacc'
               /\ r_type_of_variable (Rs s') dacc' x = Some ty
               /\ r_type (Rs s') ty
                  = Some (FlambdaTypeGrammar.unknown (kind_reads k)));
    (* The kind of the naked immediates reads as the model's. *)
    (* ASSUMED. As the landed [kind_naked_immediate], of which it is
       what the proofs use (kinds/flambda_kind.ml: [naked_immediate]).
       It reads no state. MAY FAIL IF the declared constant is another
       kind. *)
    g_naked_immediate_reads :
      kind_reads naked_immediate
      = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate
  }.

  (* ====================================================================== *)
  (* 2. The group of the provers                                            *)
  (* ====================================================================== *)

  (* THE GROUP OF THE PROVERS. The piece of structure: the answer Proved
     of a prover ([proved]). *)
  Record gunary_provers (St : gstates) (te_c ty_c : code)
      {Dacc Smp BVar Proof : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (proved : bool -> Proof)
      (prove_is_int : El te_c -> El ty_c -> m_comp MC Proof) : Prop := {
    (* CERTIFIED FALSE IN ITS LANDED FORM ([prove_is_int_proved]). Where
       [T.prove_is_int] proves a boolean, the model's prover proves it, of the
       environment and the type read at the state where it is asked, where they
       are a well-formed input of the model's prover. *)
    (* ASSUMED. Read: types/provers.ml 79 to 86 and 131 to 157;
       types/expand_head.ml 198 to 222 (a constant is read by its
       description in the table). Tested in the landed form: on
       generated environments and types (tests/semantics/types/
       prover_table.ml 239; provers_difftest.expected 43, 223, 383,
       524). In this form the type is read at the state, so the state
       whose table disagrees with a fixed reading falls away. MAY FAIL
       IF as [g_no_singleton_ok], or at a type of another kind than the
       prover's (types/provers.ml 36 to 39: not decided). *)
    g_prove_is_int_ok :
      forall (te : El te_c) (ty : El ty_c)
        (tenv : FlambdaTypingEnv.Typing_env.t)
        (ty_m : FlambdaTypeGrammar.flambda_type) (b : bool),
        gif_returns_ok St (te, ty) (prove_is_int te ty)
          (fun s answer _ =>
             r_env (Rs s) te tenv ->
             r_type (Rs s) ty = Some ty_m ->
             FlambdaProversSpec.well_formed_input tenv ty_m ->
             answer = proved b ->
             FlambdaProvers.Provers.prove_is_int tenv ty_m
             = Some (FlambdaProvers.Proof_of_property.Proved b))
  }.

  (* ====================================================================== *)
  (* 3. The premise on the answer of a prover, as a nest                    *)
  (* ====================================================================== *)

  (* A PREMISE OF THE STATEMENTS OF THE BINDS, not a claim of a group:
     from the states with [gok] that follow [s0] (the state of the call of the
     text) and hold the accumulator, [DA.typing_env] of it, if it returns the
     environment [te] at a state [s1], is such that, from the states with [gok]
     that follow [s1] and hold [te] and the type of the argument, the prover, if
     it returns, answers [Need_meet]. The piece of structure: that answer
     ([need_meet]). Nothing is said of an exception, or of a state that does not
     follow the state at the end of the call before. *)
  Definition gneed_meet_answered (St : gstates) (dacc_c te_c ty_c : code)
      {Answer : Type}
      (typing_env : El dacc_c -> m_comp MC (El te_c))
      (prover : El te_c -> El ty_c -> m_comp MC Answer)
      (need_meet : Answer) (dacc : El dacc_c) (arg_ty : El ty_c)
      (s0 : m_state MC) : Prop :=
    glater_ok St s0 dacc (typing_env dacc)
      (fun _ te s1 =>
         glater_ok St s1 (te, arg_ty) (prover te arg_ty)
           (fun _ answer _ => answer = need_meet)).

End Unary_groups.
