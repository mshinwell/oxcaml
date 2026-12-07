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


(* The theorem here, proved in SimplifyApplyContExtraLetProofs.v, is about
   [rebuild_apply_cont] (Simplify_apply_cont_expr.v) on an [Apply_cont] whose
   continuation has a rewrite that adds extra arguments and, as in the first
   theorem of SimplifyApplyContExtraSpec.v, stays ([stays_kept]: it is not
   inlinable, or is a return or exception continuation). Here an extra
   argument may also be a [New_let_binding v prim]: Simplify binds [v] to
   [prim] and passes [v] ([make_rewrite], Apply_cont_rewrite.v), and puts the
   [Let]s around the rebuilt application ([RE.bind_no_simplification], called
   from [EB.rewrite_apply_cont0]). README.md explains the terms reading,
   contract, model and Rocq text of Simplify.

   The proof shows from the text that [make_rewrite] lists the new bindings
   in the reverse order of the extra arguments, and [re_bind_lets] below
   assumes that [RE.bind_no_simplification] puts the first binding outermost.
   So the rebuilt term is [nest_lets (rev lets)] around the application, with
   [lets] in the order of the extra arguments.

   As in SimplifyApplyContExtraSpec.v, if [after_rebuild] gives [Q] on return
   for each rebuilt term that [rebuilt_under] accepts as a rebuilding of
   [Apply_cont ac_m] under [answers_masked_at], and for each accumulator that
   keeps the upwards environment and creation accumulator of [uacc] and adds the
   free variables of that term to its names, [rebuild_apply_cont] gives [Q] on
   return. The theorem assumes the groups of contracts of that file,
   [inline_texts] and [inline_terms] (SimplifyExprInlineContractsSpec.v), and
   [extra_let_texts] below, whose fields are unproved claims. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind FlambdaBindersSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaRunUnderSpec FlambdaNominalSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_cont_expr Simplify.Apply_cont_rewrite.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Apply_cont_expr Apply_cont_rewrite
  Apply_cont_rewrite_id Are_rebuilding_terms Bound_var Code_size Continuation
  Continuation_extra_params_and_args Cost_metrics Debuginfo Flambda
  Flambda_debug_uid Flambda_primitive Name_mode Name_occurrences Or_invalid
  Rebuilt_expr Simple Simplify_common Upwards_acc Variable_.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraMaskedSpec
  SimplifyExprInlineReadingsSpec SimplifyExprInlineContractsSpec
  SimplifyApplyContExtraSpec.
From SimplifyAgainstModel Require Export SimplifyExprRewriteContractsSpec.
Import ListNotations.

Local Abbreviation EAt :=
  Simplify.decl.Continuation_extra_params_and_args.Extra_arg.t.
Local Abbreviation Lt :=
  (FlambdaIdentifiers.variable * FlambdaKind.flambda_kind
   * FlambdaTermLanguage.named)%type.

(* ======================================================================== *)
(* The readings                                                             *)
(* ======================================================================== *)

(* [nest_lets lets e] nests the [Let]s of [lets] around [e], the first
   outermost. *)
Fixpoint nest_lets (lets : list Lt) (e : FlambdaTermLanguage.expr)
    : FlambdaTermLanguage.expr :=
  match lets with
  | [] => e
  | (x, kind, d) :: lets => FlambdaTermLanguage.Let x kind d (nest_lets lets e)
  end.

(* An extra argument has the model simple [s_m] and the optional [Let] [lt].
   A simple in scope needs no [Let]. For a new variable [v] bound to [prim],
   [s_m] is the reading of [v], and [lt] binds it to a term that [PRp]
   relates to [prim]. An extra argument with named arguments has none. *)
Definition extra_arg_reads (R : readings)
    (I : SimplifyExprInlineReadingsSpec.inline_readings)
    (PRp : Simplify.decl.Flambda_primitive.t -> FlambdaTermLanguage.named ->
           Prop)
    (ea : EAt) (s_m : FlambdaIdentifiers.simple) (lt : option Lt) : Prop :=
  match ea with
  | Simplify.decl.Continuation_extra_params_and_args.Extra_arg
      .Already_in_scope s =>
    simple_reads R s s_m /\ lt = None
  | Simplify.decl.Continuation_extra_params_and_args.Extra_arg
      .New_let_binding v prim =>
    exists (x : FlambdaIdentifiers.variable) (d : FlambdaTermLanguage.named),
      SimplifyExprInlineReadingsSpec.var_of I v = Some x
      /\ s_m = FlambdaIdentifiers.Var x
      /\ PRp prim d
      /\ lt = Some (x, SimplifyExprInlineReadingsSpec.var_kind I v, d)
  | Simplify.decl.Continuation_extra_params_and_args.Extra_arg
      .New_let_binding_with_named_args _ _ =>
    False
  end.

(* [lets_of] keeps the [Let]s of a list of optional [Let]s, in its
   order. *)
Fixpoint lets_of (lts : list (option Lt)) : list Lt :=
  match lts with
  | [] => []
  | None :: lts => lets_of lts
  | Some lt :: lts => lt :: lets_of lts
  end.

(* For the use [id], the rewrite records extra arguments with the readings
   [extra_m] and the [Let]s [lets], in their order, and [extra_mask] keeps
   each extra argument that needs a [Let]. *)
Definition use_extra_lets (R : readings)
    (I : SimplifyExprInlineReadingsSpec.inline_readings)
    (PRp : Simplify.decl.Flambda_primitive.t -> FlambdaTermLanguage.named ->
           Prop)
    (W : rewrite_readings) (rw : Simplify.decl.Apply_cont_rewrite.t)
    (id : Simplify.decl.Apply_cont_rewrite_id.t)
    (extra_mask : list bool) (extra_m : list FlambdaIdentifiers.simple)
    (lets : list Lt) : Prop :=
  exists (eas : list EAt) (lts : list (option Lt)),
    rid_find W _ (Simplify.Apply_cont_rewrite.extra_args (acr_text W rw))
      id
    = Some (Simplify.decl.Or_invalid.Ok eas)
    /\ length eas = length extra_m
    /\ length eas = length lts
    /\ (forall (n : nat) (ea : EAt) (s_m : FlambdaIdentifiers.simple)
          (lt : option Lt),
          nth_error eas n = Some ea -> nth_error extra_m n = Some s_m ->
          nth_error lts n = Some lt ->
          extra_arg_reads R I PRp ea s_m lt
          /\ (lt <> None -> nth_error extra_mask n = Some true))
    /\ lets = lets_of lts.

(* ======================================================================== *)
(* What Simplify's text is assumed to do                                    *)
(* ======================================================================== *)
(* The contracts of this file. [PRp] relates primitives, and [PRt] terms, of
   the compiler to the model's [named]; no law links [PRt] to free names.
   The claims are about the values that the calls give on return. Read:
   middle_end/flambda2/terms/flambda.ml (Named.create_prim),
   middle_end/flambda2/bound_identifiers/bound_var.ml (create). *)
Record extra_let_texts (X : expr_readings) (U : up_readings)
    (I : SimplifyExprInlineReadingsSpec.inline_readings)
    (PRp : Simplify.decl.Flambda_primitive.t -> FlambdaTermLanguage.named ->
           Prop)
    (PRt : Simplify.decl.Flambda.Named.t -> FlambdaTermLanguage.named -> Prop)
    : Prop := {
  (* [Flambda.Named.create_prim] of a primitive that [PRp] relates to [d]
     gives a term that [PRt] relates to [d]. *)
  named_create_prim_reads :
    forall (prim : Simplify.decl.Flambda_primitive.t)
      (dbg : Simplify.decl.Debuginfo.t) (d : FlambdaTermLanguage.named),
      PRp prim d ->
      if_returns (Simplify.decl.Flambda.Named.create_prim prim dbg)
        (fun t => PRt t d);
  (* [Bound_var.create] of a variable at the normal name mode gives a bound
     variable whose variable ([bv_var]) is the one given. *)
  bound_var_create_var :
    forall (v : Simplify.decl.Variable_.t)
      (duid : Simplify.decl.Flambda_debug_uid.t),
      if_returns
        (Simplify.decl.Bound_var.create v duid
           Simplify.decl.Name_mode.normal)
        (fun bv => SimplifyExprInlineReadingsSpec.bv_var I bv = v);
  (* Suppose that terms are rebuilt, the bindings have the readings [lets],
     the body has the reading [b], and its name occurrences [fnb] have the
     free variables of [b] as reading. Then [RE.bind_no_simplification] gives
     a term with the reading [nest_lets lets b], the first binding outermost,
     whose name occurrences have the free variables of that term as reading.
     Read: simplify/rebuilt_expr.ml lines 313 to 340, a fold over
     [List.rev bindings] that puts each [Let] around the term so far; Rocq
     text: Rebuilt_expr.v lines 523 to 565. *)
  re_bind_lets :
    forall (art : Simplify.decl.Are_rebuilding_terms.t)
      (bindings :
         list (tuple3 Simplify.decl.Bound_var.t
                 Simplify.decl.Code_size.t
                 Simplify.decl.Flambda.Named.t))
      (body : Simplify.decl.Rebuilt_expr.t)
      (cm : Simplify.decl.Cost_metrics.t)
      (fnb : Simplify.decl.Name_occurrences.t) (lets : list Lt)
      (b : FlambdaTermLanguage.expr),
      SimplifyExprInlineReadingsSpec.art_rebuilds I art ->
      Forall2
        (fun (bi : tuple3 Simplify.decl.Bound_var.t
                     Simplify.decl.Code_size.t
                     Simplify.decl.Flambda.Named.t) (lt : Lt) =>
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
        (Simplify.decl.Rebuilt_expr.bind_no_simplification art bindings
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

(* From [tenv], each [Let], the first outermost, satisfies
   [named_gives_value]: from a [good] start in range with closed static code,
   its defining expression returns a value of its kind in range and leaves
   the heap and record as they are. It starts the environment of the next
   ([let_starts]); [tenv'] is the environment inside the last. *)
Fixpoint lets_start
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop)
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

(* [ac] has the reading [ac_m] ([apply_cont_described]), [rw] is the rewrite
   of its continuation in [uacc], and [tenv_in] is the environment inside the
   [Let]s, where the rebuilt application runs. *)
Definition rebuild_apply_cont_extra_lets_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings)
    (I : SimplifyExprInlineReadingsSpec.inline_readings)
    (PRp : Simplify.decl.Flambda_primitive.t -> FlambdaTermLanguage.named ->
           Prop)
    (PRt : Simplify.decl.Flambda.Named.t -> FlambdaTermLanguage.named -> Prop),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    SimplifyExprInlineContractsSpec.inline_texts X ->
    SimplifyExprInlineContractsSpec.inline_terms R X U I ->
    rewrites R X W -> SimplifyApplyContExtraSpec.lists_extra ->
    extra_let_texts X U I PRp PRt ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop)
      (tenv tenv_in : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (metadata : FlambdaTermLanguage.handler_metadata)
      (mask extra_mask : list bool)
      (passes :
         FlambdaSemanticsStateSpec.env -> FlambdaExitWorldSpec.exit_world ->
         list FlambdaValueSpec.value -> Prop)
      (names : list FlambdaIdentifiers.variable) (ac_m : FlambdaApplyContExpr.apply_cont)
      (ac : Simplify.decl.Apply_cont_expr.t)
      (args : list Simplify.decl.Simple.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (uacc : Simplify.decl.Upwards_acc.t)
      (rw : Simplify.decl.Apply_cont_rewrite.t)
      (extra_m : list FlambdaIdentifiers.simple) (lets : list Lt)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (Q : Simplify.decl.Rebuilt_expr.t * Simplify.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      (* CR-someday mshinwell: The next five premises leave out an
         [Apply_cont] with a trap action, a use specialised to another
         continuation, a continuation with a shortcut, and a rewrite that
         uses a parameter or an extra parameter as an invariant. *)
      FlambdaApplyContExpr.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      shortcut_of X uacc (fst (fst (ac_parts X ac))) = None ->
      rewrite_of X uacc (fst (fst (ac_parts X ac))) = Some rw ->
      SimplifyApplyContExtraSpec.rewrite_reads_extra W rw mask extra_mask ->
      (* CR-someday mshinwell: This premise leaves out extra arguments
         recorded as invalid for the use, a [New_let_binding] that
         [extra_mask] drops, a [New_let_binding_with_named_args], at which
         the text stops, and a primitive that [PRp] relates to no term. In the
         compiler only the unboxing of continuation parameters makes a
         [New_let_binding] (simplify/unboxing/unboxing_epa.ml lines 64 to 74),
         with the primitive of an unboxer (unboxers.ml lines 49, 68 to 214,
         226 to 227 and 243 to 245), and of these primitives only a
         [Block_load] of access kind [Values] has a reading in the tree
         ([block_load_reads], SimplifyBlockAccessContractsSpec.v). *)
      use_extra_lets R I PRp W rw id extra_mask extra_m lets ->
      SimplifyApplyContExtraSpec.stays_kept X uacc
        (fst (fst (ac_parts X ac))) ->
      SimplifyExprInlineReadingsSpec.uacc_rebuilds X I uacc ->
      length (FlambdaApplyContExpr.ac_args ac_m) = length mask ->
      length extra_m = length extra_mask ->
      (* The premises on the model: the [Let]s start [tenv_in] from [tenv];
         whenever [tenv] gives a simple a canonical element, the two
         evaluate to the same result from every start under [tenv_in]; no
         variable of a [Let] is free in the application, and [passes] and
         [after] say the same with it bound; and [passes_at_use] holds at
         [tenv_in]. *)
      lets_start good tenv (rev lets) tenv_in ->
      (forall s s' : FlambdaIdentifiers.simple,
         FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv s s' ->
         FlambdaModelExitsSpec.simple_as good tenv_in s s') ->
      (forall (x : FlambdaIdentifiers.variable)
         (kind : FlambdaKind.flambda_kind) (d : FlambdaTermLanguage.named),
         In (x, kind, d) lets ->
         ~ FlambdaFreeNamesRelationsSpec.var_free_in_expr x
             (FlambdaTermLanguage.Apply_cont ac_m)
         /\ FlambdaModelLetContExtraMaskedSpec.passes_stable [x] passes
         /\ FlambdaModelExitsSpec.answers_stable [x] after) ->
      SimplifyApplyContExtraSpec.passes_at_use good tenv_in metadata
        extra_mask passes ac_m extra_m ->
      uacc_names X U uacc names ->
      (forall (re : Simplify.decl.Rebuilt_expr.t)
         (uacc' : Simplify.decl.Upwards_acc.t) (e' : FlambdaTermLanguage.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelLetContExtraMaskedSpec.answers_masked_at
              (FlambdaApplyContExpr.ac_continuation ac_m) metadata (Some mask)
              (SimplifyApplyContExtraSpec.places_of mask extra_mask)
              (Some extra_mask) passes after)
           (FlambdaTermLanguage.Apply_cont ac_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (Simplify.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.
