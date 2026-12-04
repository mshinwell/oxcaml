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

(* This file declares the groups of contracts [gunary_makers] and
   [gunary_provers], over a machine and over codes, and the premise
   [gneed_meet_answered] on the answer of a prover. Nothing is proved here;
   other files take these definitions, for example
   SimplifyUnaryArithBindsMachineSpec.v. Their instances at the machine of
   the text are [port_unary_makers], [port_unary_provers] and
   [port_need_meet_answered_calls] (SimplifyUnaryGroupsStatesSpec.v).
   README.md explains the terms contract, reading, codes, held, anchored,
   over a machine and Rocq text of Simplify.

   The fields of the two groups are unproved claims about declared functions
   and a constant of the compiler. At each state, the readings [Rs]
   (SimplifyMachineReadingsSpec.v) relate simples, types, typing
   environments and accumulators to the model, where they have readings, and
   give the types that an accumulator gives variables. Each held input has a
   code; the groups take codes for the abstract types of inputs as
   parameters. A type that no claim asks to be held, such as an answer, the
   kind given to [create_unknown] or a type that only the readings
   interpret, is an ordinary type parameter.

   The claims about calls apply from the states with [gok] that hold the
   inputs, and constrain a call only if it returns. Where a claim is about
   two calls, the second on the answer of the first, the second is asked by
   [glater_ok], anchored at the state where the first returns: only from the
   states that come after it ([gstays]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProvers FlambdaProversSpec.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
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

  (* A maker [box] of the type of the boxed number [k]: from a state with
     [gok] that holds the type and the mode, if the type given has the
     reading [ty_m] at that state, the type made has at the state after the
     reading [box_number k ty_m mode_m], for some mode [mode_m]. *)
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

  (* The group of the makers. It takes as abstract parameters a reading of
     kinds [kind_reads], what a result of a simplification is [result_is],
     and the kind of the naked immediates [naked_immediate]. At
     the machine of the text, [result_is] is [port_result_is]: a Simplified
     result with the accumulator given, whose term is Ok and [is_the_term]
     of the term given. *)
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
    (* [tag_immediate]: if the type given has the reading [ty_m] at the
       state before, the type made has the reading [tag_immediate ty_m] at
       the state after. Its evidence is that of [type_tag_immediate]
       (SimplifyUnaryContractsSpec.v). *)
    g_tag_immediate_ok :
      forall (ty : El ty_c) (ty_m : FlambdaTypeGrammar.flambda_type),
        gif_returns_ok St ty (tag_immediate ty)
          (fun s ty' s' =>
             r_type (Rs s) ty = Some ty_m ->
             r_type (Rs s') ty'
             = Some (FlambdaTypeGrammar.tag_immediate ty_m));
    (* The nine makers of the types of boxed numbers ([gbox_reads_ok]).
       Their evidence is that of [type_box_float32] to [type_box_mask]
       (SimplifyUnaryContractsSpec.v). *)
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
    (* [bool_], then [this_naked_immediate] of its answer: the type made
       has, at the state after the second call, the reading
       [this_naked_immediate] of 1 if [b] is true and of 0 otherwise. The
       second call is asked by [glater_ok], anchored at the state after the
       first. Read: numbers/target_ocaml_int.ml 341 to 342. Its evidence is
       that of [type_this_bool]. *)
    g_this_bool_ok :
      forall (mw : El mw_c) (b : bool),
        gif_returns_ok St (mw, b) (bool_ mw b)
          (fun _ i s1 =>
             glater_ok St s1 i (this_naked_immediate i)
               (fun _ ty s'' =>
                  r_type (Rs s'') ty
                  = Some (FlambdaTypeGrammar.this_naked_immediate
                            (if b then 1 else 0)%Z)));
    (* From a state with [gok] that holds the accumulator, the variable and
       the type, [add_variable] does not return when, at that state, the
       accumulator has a reading [tenv] that is not bottom, the readings give
       the variable no type in the accumulator, and the type given has a
       reading [ty_m] for which the model's [must_be_singleton] gives no
       answer. Read: types/env/meet_env.ml 78 to 80;
       types/grammar/type_grammar.ml 5156 to 5175, where the fatal error
       looks up the description of the constant inside the alias. *)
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
    (* [add_variable] of a type with the reading [this_naked_immediate i],
       on an accumulator with a reading that is not bottom, in which the
       readings give the variable no type: at the state after, the
       readings give the variable in the new accumulator a type with that
       reading. Read: simplify/env/downwards_env.ml 428 to 429;
       types/env/typing_env.ml 472 and 656 to 658; types/env/meet_env.ml 226
       to 301. *)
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
    (* [create_unknown] at any kind [k], on an accumulator with a reading
       that is not bottom, in which the readings give the variable no type:
       the result satisfies [result_is] with the term
       given and an accumulator in which, at the state after, the readings
       give the variable a type with the reading [unknown (kind_reads k)].
       Read: simplify/simplify_primitive_result.ml ([T.unknown] of the kind,
       [DA.add_variable], then [create]); types/env/typing_env.ml 472, 656 to
       658, 669 to 672 and 790 to 805. *)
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
    (* [kind_reads] gives [naked_immediate] the model's kind of naked
       immediates. Read: kinds/flambda_kind.ml ([naked_immediate]). Its
       evidence is that of [kind_naked_immediate]. *)
    g_naked_immediate_reads :
      kind_reads naked_immediate
      = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate
  }.

  (* ====================================================================== *)
  (* 2. The group of the provers                                            *)
  (* ====================================================================== *)

  (* The group of the provers. [proved] gives the answer Proved of a
     prover. *)
  Record gunary_provers (St : gstates) (te_c ty_c : code)
      {Dacc Smp BVar Proof : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (proved : bool -> Proof)
      (prove_is_int : El te_c -> El ty_c -> m_comp MC Proof) : Prop := {
    (* Where [prove_is_int] answers that it proves [b], the model's prover
       proves [b] of a reading [tenv] of the environment and the reading
       [ty_m] of the type at the state of the call, if these are a
       well-formed input of the model's prover. Read: types/provers.ml 36 to
       39, 79 to 86 and 131 to 157; types/expand_head.ml 198 to 222, where
       [Reg_width_const.descr] gives the description of the constant. *)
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

  (* A premise of the statements about binding the result of a unary
     primitive (SimplifyUnaryArithBindsMachineSpec.v), not a claim of a
     group. [typing_env] is asked from the states with [gok] that come after
     [s0], the state of the call of the function of the text, and hold
     [dacc]. If it returns [te] at a state [s1], the prover is asked from the
     states with [gok] that come after [s1] and hold [te] and [arg_ty]: if it
     returns, it answers [need_meet]. *)
  Definition gneed_meet_answered (St : gstates) (dacc_c te_c ty_c : code)
      {Answer : Type}
      (typing_env : El dacc_c -> m_comp MC (El te_c))
      (prover : El te_c -> El ty_c -> m_comp MC Answer)
      (need_meet : Answer) (dacc : El dacc_c) (arg_ty : El ty_c)
      (s0 : m_state MC) : Prop :=
    glater_ok St s0 dacc (typing_env dacc)
      (fun _ te s1 =>
         glater_ok St s1 (te, arg_ty) (prover te arg_ty)
           (* CR-someday mshinwell: The statements that take this premise
              leave out the runs in which the prover returns an answer other
              than [need_meet]. *)
           (fun _ answer _ => answer = need_meet)).

End Unary_groups.
