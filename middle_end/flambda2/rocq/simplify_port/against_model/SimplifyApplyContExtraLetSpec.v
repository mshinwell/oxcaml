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


(* (U) THE WAY UP OF AN [Apply_cont] WHOSE REWRITE ADDS ARGUMENTS, SOME
   OF THEM [Let]s OF NEW VARIABLES: THE STATEMENT (its proof:
   SimplifyApplyContExtraLetProofs.v). The second statement of the
   leaf of SimplifyApplyContExtraSpec.v: as there, [k] stays,
   with no shortcut, and has a rewrite that reads as two masks, but at
   this use an extra argument may be a [New_let_binding v prim]:
   Simplify binds [v] to [prim] and passes [v] (Apply_cont_rewrite.v,
   [make_rewrite]), and puts the [Let]s around the rebuilt application
   ([RE.bind_no_simplification], from [EB.rewrite_apply_cont0]).

   THE ORDER OF THE [Let]s. That [make_rewrite] puts the binding of
   each extra argument before those of the extra arguments before it
   is SHOWN by the proof, from its text ([make_rewrite_lets]). That
   [bind_no_simplification] reverses that list and puts each binding
   around the term made so far, so that the first of the list it is
   given is outermost, is PART OF THE ASSUMED CLAIM [re_bind_lets]
   below (simplify/rebuilt_expr.ml 313 to 340; Rebuilt_expr.v 523 to
   565). So the [Let] of the LAST extra argument is OUTERMOST: the term
   is [nest_lets (rev lets) application], where [lets] are the
   bindings in the order of the extra arguments.

   THE CONCLUSION, as in SimplifyApplyContExtraSpec.v: the rebuilt term is a
   rebuilding of the application under [answers_masked_at], by the
   model's leaf at the innermost environment and the model's rule of
   a [Let] of a new variable ([let_new_rebuilt_statement],
   FlambdaModelLetContExtraSpec.v) for each [Let], from the outermost.
   ITS MODEL PREMISES: from the environment of the application, each
   [Let], outermost first, has a value of its kind from every start
   ([named_gives_value]) and starts the next environment
   ([let_starts]) ([lets_start]); the canonical elements that the
   environment of the application answers for its arguments have the
   values of the arguments also from every start under the innermost
   environment (the rebuilt application is run there); no variable of a
   [Let] is free in the application, nor read by [passes], nor by
   [after] ([answers_stable]); and the premise of the model's leaf
   ([passes_at_use]) at the innermost environment, where the extra
   arguments include the variables of the [Let]s.

   ITS PREMISES ON SIMPLIFY: the groups of SimplifyApplyContExtraSpec.v and
   [inline_texts], [inline_terms] (SimplifyExprInlineContractsSpec.v,
   for the readings of variables and of [Are_rebuilding_terms]); and,
   its own, the group [extra_let_texts], ASSUMED and tested as facts
   of the compiler's values: [Flambda.Named.create_prim] of a primitive
   that reads ([PRp]) gives a term that reads ([PRt]);
   [Bound_var.create] gives a bound variable of the variable given;
   [RE.bind_no_simplification] of bindings that read, around a term
   that reads, reads as the [Let]s in the order above. [PRt] is any
   relation: no law of [PRt] and free names is assumed; of the free
   names, the group has only what [re_bind_lets] claims of what
   [RE.bind_no_simplification] answers, where it returns.

   WHICH [New_let_binding]s THIS REACHES. [PRp] (of a primitive) and
   [PRt] (of a term) are arguments. In the compiler, the only maker of
   [New_let_binding] is the unboxing of continuation parameters
   (simplify/unboxing/unboxing_epa.ml 64 to 74), with the primitive
   [unboxing_prim] of an unboxer (unboxers.ml): [Unary Untag_immediate]
   (line 49), [Unary (Unbox_number _)] (68 to 214), an immutable [Unary
   Block_load] (226 to 227), [Unary Project_value_slot] (243 to 245).
   By a count at the calls of [make_rewrite] in the standard library
   and the tests, the primitives of a [New_let_binding] are mostly
   [Untag_immediate]; [Block_load] is at 6 or 19 calls in each set of
   files compiled. Of the readings in the tree, only [block_load_reads]
   (SimplifyBlockAccessContractsSpec.v) reads one of them: a
   [Block_load] of access kind [Values], not [Naked_floats] nor [Mixed];
   [primitive_reads] and [kinds_primitive_reads] read neither
   [Untag_immediate] nor [Unbox_number]; [Project_value_slot] reads
   nowhere. So, with [PRp := block_load_reads], this reaches only those
   few [Block_load]s; the others wait for readings of their primitives.

   NOT COVERED: an extra argument [New_let_binding] that is UNUSED
   (the text keeps its [Let] where another extra argument needs it:
   [required_by_other_extra_args]); [New_let_binding_with_named_args]
   (the text stops at an [Apply_cont]: vacuous); what
   SimplifyApplyContExtraSpec.v does not cover.

   This file follows no file of the compiler; it names functions of
   Simplify's Rocq text and writes out none. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaBindersSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaRunUnderSpec FlambdaNominalSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr SimplifyPort.Apply_cont_rewrite.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Apply_cont_expr Apply_cont_rewrite
  Apply_cont_rewrite_id Are_rebuilding_terms Bound_var Code_size Continuation
  Continuation_extra_params_and_args Cost_metrics Debuginfo Flambda
  Flambda_debug_uid Flambda_primitive Name_mode Name_occurrences Or_invalid
  Rebuilt_expr Simple Simplify_common Upwards_acc Variable_.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraMaskedSpec
  SimplifyExprInlineReadingsSpec SimplifyExprInlineContractsSpec
  SimplifyApplyContExtraSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprRewriteContractsSpec.
Import ListNotations.

Local Abbreviation EAt :=
  SimplifyPort.decl.Continuation_extra_params_and_args.Extra_arg.t.
Local Abbreviation Lt :=
  (FlambdaModel.variable * FlambdaKindModel.flambda_kind
   * FlambdaModel.named)%type.

(* ======================================================================== *)
(* The readings                                                             *)
(* ======================================================================== *)

(* The [Let]s nested, the first outermost. *)
Fixpoint nest_lets (lets : list Lt) (e : FlambdaModel.expr)
    : FlambdaModel.expr :=
  match lets with
  | [] => e
  | (x, kind, d) :: lets => FlambdaModel.Let x kind d (nest_lets lets e)
  end.

(* An extra argument reads as the simple [s_m] passed, and the [Let]
   that it needs, if any: a [Simple] in scope, none; a new variable
   bound to a primitive that reads, that [Let]. *)
Definition extra_arg_reads (R : readings)
    (I : SimplifyExprInlineReadingsSpec.inline_readings)
    (PRp : SimplifyPort.decl.Flambda_primitive.t -> FlambdaModel.named ->
           Prop)
    (ea : EAt) (s_m : FlambdaModel.simple) (lt : option Lt) : Prop :=
  match ea with
  | SimplifyPort.decl.Continuation_extra_params_and_args.Extra_arg
      .Already_in_scope s =>
    simple_reads R s s_m /\ lt = None
  | SimplifyPort.decl.Continuation_extra_params_and_args.Extra_arg
      .New_let_binding v prim =>
    exists (x : FlambdaModel.variable) (d : FlambdaModel.named),
      SimplifyExprInlineReadingsSpec.var_of I v = Some x
      /\ s_m = FlambdaModel.Var x
      /\ PRp prim d
      /\ lt = Some (x, SimplifyExprInlineReadingsSpec.var_kind I v, d)
  | SimplifyPort.decl.Continuation_extra_params_and_args.Extra_arg
      .New_let_binding_with_named_args _ _ =>
    False
  end.

(* The [Let]s of a list of the readings, in its order. *)
Fixpoint lets_of (lts : list (option Lt)) : list Lt :=
  match lts with
  | [] => []
  | None :: lts => lets_of lts
  | Some lt :: lts => lt :: lets_of lts
  end.

(* The rewrite records, for the use [id], extra arguments that read as
   [extra_m] with the [Let]s [lets]; each that has a [Let] is used. *)
Definition use_extra_lets (R : readings)
    (I : SimplifyExprInlineReadingsSpec.inline_readings)
    (PRp : SimplifyPort.decl.Flambda_primitive.t -> FlambdaModel.named ->
           Prop)
    (W : rewrite_readings) (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (extra_mask : list bool) (extra_m : list FlambdaModel.simple)
    (lets : list Lt) : Prop :=
  exists (eas : list EAt) (lts : list (option Lt)),
    rid_find W _ (SimplifyPort.Apply_cont_rewrite.extra_args (acr_text W rw))
      id
    = Some (SimplifyPort.decl.Or_invalid.Ok eas)
    /\ length eas = length extra_m
    /\ length eas = length lts
    /\ (forall (n : nat) (ea : EAt) (s_m : FlambdaModel.simple)
          (lt : option Lt),
          nth_error eas n = Some ea -> nth_error extra_m n = Some s_m ->
          nth_error lts n = Some lt ->
          extra_arg_reads R I PRp ea s_m lt
          /\ (lt <> None -> nth_error extra_mask n = Some true))
    /\ lets = lets_of lts.

(* ======================================================================== *)
(* What Simplify's text is assumed to do                                    *)
(* ======================================================================== *)
(* ITS OWN CLAIMS, ASSUMED and tested as facts of the compiler's values
   (the readings of this file are not asked by the test); none against
   it. Read: middle_end/flambda2/terms/flambda.ml (Named.create_prim),
   middle_end/flambda2/bound_identifiers/bound_var.ml (create). *)
Record extra_let_texts (X : expr_readings) (U : up_readings)
    (I : SimplifyExprInlineReadingsSpec.inline_readings)
    (PRp : SimplifyPort.decl.Flambda_primitive.t -> FlambdaModel.named ->
           Prop)
    (PRt : SimplifyPort.decl.Flambda.Named.t -> FlambdaModel.named -> Prop)
    : Prop := {
  (* Tested: create_prim answers Prim of the primitive and debug info given. *)
  named_create_prim_reads :
    forall (prim : SimplifyPort.decl.Flambda_primitive.t)
      (dbg : SimplifyPort.decl.Debuginfo.t) (d : FlambdaModel.named),
      PRp prim d ->
      if_returns (SimplifyPort.decl.Flambda.Named.create_prim prim dbg)
        (fun t => PRt t d);
  (* Tested: the var of what Bound_var.create answers is the variable given. *)
  bound_var_create_var :
    forall (v : SimplifyPort.decl.Variable_.t)
      (duid : SimplifyPort.decl.Flambda_debug_uid.t),
      if_returns
        (SimplifyPort.decl.Bound_var.create v duid
           SimplifyPort.decl.Name_mode.normal)
        (fun bv => SimplifyExprInlineReadingsSpec.bv_var I bv = v);
  (* Read: simplify/rebuilt_expr.ml 313 to 340 (a fold over [List.rev
     bindings], each step [create_let] around the term so far); Rocq
     text: Rebuilt_expr.v 523 to 565. THE ORDER IS PART OF THE CLAIM:
     the first binding given OUTERMOST; the free names, those of the
     nested term. Tested: it answers the Lets in the order given, the
     first outermost, around the body, with the free names of that
     term. The compiler's own calls have at most two bindings; the order
     was also asked at made-up calls of two to four bindings. *)
  re_bind_lets :
    forall (art : SimplifyPort.decl.Are_rebuilding_terms.t)
      (bindings :
         list (tuple3 SimplifyPort.decl.Bound_var.t
                 SimplifyPort.decl.Code_size.t
                 SimplifyPort.decl.Flambda.Named.t))
      (body : SimplifyPort.decl.Rebuilt_expr.t)
      (cm : SimplifyPort.decl.Cost_metrics.t)
      (fnb : SimplifyPort.decl.Name_occurrences.t) (lets : list Lt)
      (b : FlambdaModel.expr),
      SimplifyExprInlineReadingsSpec.art_rebuilds I art ->
      Forall2
        (fun (bi : tuple3 SimplifyPort.decl.Bound_var.t
                     SimplifyPort.decl.Code_size.t
                     SimplifyPort.decl.Flambda.Named.t) (lt : Lt) =>
           let '(T3 bv _ t) := bi in
           let '(x, kind, d) := lt in
           SimplifyExprInlineReadingsSpec.var_of I
             (SimplifyExprInlineReadingsSpec.bv_var I bv)
           = Some x
           /\ SimplifyExprInlineReadingsSpec.var_kind I
                (SimplifyExprInlineReadingsSpec.bv_var I bv)
              = kind
           /\ PRt t d)
        bindings lets ->
      rebuilt_reads X body b ->
      names_read U fnb (FlambdaBindersSpec.free_variables_of_expr b) ->
      if_returns
        (SimplifyPort.decl.Rebuilt_expr.bind_no_simplification art bindings
           body cm fnb)
        (fun r =>
           match r with
           | T3 re _ fn =>
             rebuilt_reads X re (nest_lets lets b)
             /\ names_read U fn
                  (FlambdaBindersSpec.free_variables_of_expr
                     (nest_lets lets b))
           end)
}.

(* ======================================================================== *)
(* What the model asks of the [Let]s                                       *)
(* ======================================================================== *)

(* From [tenv], the [Let]s, the first outermost, each give a value of
   their kind and start the next environment; [tenv'] is the
   innermost. *)
Fixpoint lets_start
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop)
    (tenv : FlambdaTypingEnv.Typing_env.t) (lets : list Lt)
    (tenv' : FlambdaTypingEnv.Typing_env.t) : Prop :=
  match lets with
  | [] => tenv' = tenv
  | (x, kind, d) :: lets =>
    FlambdaModelLetContExtraSpec.named_gives_value good tenv kind d
    /\ exists tenv1 : FlambdaTypingEnv.Typing_env.t,
         FlambdaModelExitsSpec.let_starts good good tenv x kind d tenv1
         /\ lets_start good tenv1 lets tenv'
  end.

(* ======================================================================== *)
(* The statement                                                            *)
(* ======================================================================== *)

Definition rebuild_apply_cont_extra_lets_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings)
    (I : SimplifyExprInlineReadingsSpec.inline_readings)
    (PRp : SimplifyPort.decl.Flambda_primitive.t -> FlambdaModel.named ->
           Prop)
    (PRt : SimplifyPort.decl.Flambda.Named.t -> FlambdaModel.named -> Prop),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    SimplifyExprInlineContractsSpec.inline_texts X ->
    SimplifyExprInlineContractsSpec.inline_terms R X U I ->
    rewrites R X W -> SimplifyApplyContExtraSpec.lists_extra ->
    extra_let_texts X U I PRp PRt ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop)
      (tenv tenv_in : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (metadata : FlambdaModel.handler_metadata)
      (mask extra_mask : list bool)
      (passes :
         FlambdaSemanticsSpec.env -> FlambdaExitWorldSpec.exit_world ->
         list FlambdaValueSpec.value -> Prop)
      (names : list FlambdaModel.variable) (ac_m : FlambdaModel.apply_cont)
      (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (args : list SimplifyPort.decl.Simple.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t)
      (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
      (extra_m : list FlambdaModel.simple) (lets : list Lt)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
      (Q : SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      FlambdaModel.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      shortcut_of X uacc (fst (fst (ac_parts X ac))) = None ->
      rewrite_of X uacc (fst (fst (ac_parts X ac))) = Some rw ->
      SimplifyApplyContExtraSpec.rewrite_reads_extra W rw mask extra_mask ->
      use_extra_lets R I PRp W rw id extra_mask extra_m lets ->
      SimplifyApplyContExtraSpec.stays_kept X uacc
        (fst (fst (ac_parts X ac))) ->
      SimplifyExprInlineReadingsSpec.uacc_rebuilds X I uacc ->
      length (FlambdaModel.ac_args ac_m) = length mask ->
      length extra_m = length extra_mask ->
      (* The model's premises. *)
      lets_start good tenv (rev lets) tenv_in ->
      (forall s s' : FlambdaModel.simple,
         FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv s s' ->
         FlambdaModelExitsSpec.simple_as good tenv_in s s') ->
      (forall (x : FlambdaModel.variable)
         (kind : FlambdaKindModel.flambda_kind) (d : FlambdaModel.named),
         In (x, kind, d) lets ->
         ~ FlambdaNominalSpec.var_free_in_expr x
             (FlambdaModel.Apply_cont ac_m)
         /\ FlambdaModelLetContExtraMaskedSpec.passes_stable [x] passes
         /\ FlambdaModelExitsSpec.answers_stable [x] after) ->
      SimplifyApplyContExtraSpec.passes_at_use good tenv_in metadata
        extra_mask passes ac_m extra_m ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelLetContExtraMaskedSpec.answers_masked_at
              (FlambdaModel.ac_continuation ac_m) metadata (Some mask)
              (SimplifyApplyContExtraSpec.places_of mask extra_mask)
              (Some extra_mask) passes after)
           (FlambdaModel.Apply_cont ac_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.
