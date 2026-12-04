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


(* THE WAY UP OF AN [Apply_cont] OF THE INDUCTION OVER A TERM, AT THE
   ONE CHOICE (SimplifyExprCorrectSpec.v): the premise [correct_up_case]
   at [is_apply_cont], with [R], [X], [S], [U], [W] and [I] each one
   reading, the same at every state, and [Gs], [Iu], [Ps], [PRp] and
   [PRt] any families of the state ([SU], one reading, is taken only by
   [switches_up]). Below, the same at every choice of the clauses at a direct
   call. Statements only; the proofs are in SimplifyApplyContUpCorrectProofs.v.

   IT ASSUMES [re_create_apply_cont] (of an [Apply_cont] that reads as
   one of the model, what [Rebuilt_expr.create_apply_cont] answers, at
   either mark of cold, wherever it returns, reads as that
   [Apply_cont]), A FIELD OF THE LANDED GROUP [up_terms], THROUGH THAT
   GROUP. With a [Pop] read with its raise kind ([trap_reads] of
   SimplifyExprReadingsSpec.v), that claim names one term of the model.

   (THIS PARAGRAPH NAMES THE THEOREMS THAT THE PROOF USES AND SOME OF WHAT
   EACH GIVES; the whole is each statement. The proof is that of
   [simplify_apply_cont_up_correct_gen], whose instance at the choice that
   picks no call is the landed theorem.) At a simplified [Apply_cont] (its
   data, [apply_cont_data]), the text of [rebuild_expr] takes its parts by
   the eliminator of a simplified [Apply_cont] and calls the declared
   [Simplify_apply_cont_expr.rebuild_apply_cont] with the continuation that
   notes the removed operations, marks the term cold where the expression
   is, and calls [after_rebuild]; the declared function runs as its text.
   What the text hands that continuation is, where the continuation stays
   or is unreachable, what the landed [rebuild_apply_cont_up] says, at the
   answers [after1] that the landed [relates_answers] gives of the choice's
   relation, the rebuilding under [after1] being one under the answers
   given by the landed [rebuilt_weaker]; and, where its handler is inlined
   at this use under a rewrite that reads as a mask (the choice's
   [inlined_here]), what the landed [rebuild_ac_dropped_inlined] says, at
   the start of the handler at the kept parameters that the choice's
   relation gives for the use that [inlined_here] links to this
   [Apply_cont], the rebuilding being one under the answers given by the
   landed [relates_dropped_inlined]; and, where the continuation stays or
   is unreachable with a rewrite that reads as a mask, what the landed
   [rebuild_apply_cont_dropping] says, at the answers that the landed
   [relates_dropping] gives, through [rebuilt_weaker]; and, where the
   continuation stays or is unreachable with a rewrite that adds extra
   arguments (the choice's [extra_here]), what
   [rebuild_apply_cont_extra_lets] (SimplifyApplyContExtraLetSpec.v) or
   [rebuild_apply_cont_extra_unreachable] (SimplifyApplyContExtraSpec.v)
   says, at what the choice's relation gives there
   ([extra_answers_related], at each continuation whose rewrite reads as
   two masks: WHERE IT STAYS ([stays_kept]), for some metadata, some
   [passes] and some answers, the answers of the model's leaf weaker than
   those given and, at each use that [Ps] names, what may be passed there
   ([passes_at_use]), with [passes] and those answers stable at each
   variable of its [Let]s; WHERE IT IS UNREACHABLE ([unreachable_kept]),
   answers that permit every ending at the exits by it), through
   [rebuilt_weaker]. The proof of [simplify_apply_cont_up_correct_gen]
   copies the five theorems to say also that the two fields that the
   choice's [the_acc_ok] reads are those of the accumulator given (the last
   two in SimplifyApplyContExtraAccProofs.v, stated in
   SimplifyApplyContExtraAccSpec.v).
   THE PREMISES: the landed groups ([cmaps], [apply_conts], [up_texts],
   [up_terms], [switches_up] for [UA.notify_removed]),
   [simplified_eliminator], [inline_terms], [rewrites] (for a rewrite
   that reads as a mask), and, for the inlined handler, [inline_texts],
   [create_simple_is_simple] and [simple_equal_is_equality]
   (SimplifyExprInlineContractsSpec.v: [Simple.equal] of two simples
   that read is the equality of what they read as, of each pair of
   simples; A CASE IS KNOWN in which that claim does not hold, under a
   coverage: it is said at the claim and in README.md, the section
   CLAIMS THAT DO NOT HOLD OF THE COMPILER, the entry THE EQUALITY OF
   SIMPLES THAT READ AS POISON); for a rewrite that adds extra
   arguments, [lists_extra] (SimplifyApplyContExtraSpec.v: three claims
   on the standard library, its three fields: [List.fold_left2] of two
   lists that are not empty is the step then the rest, with no guard of
   equal lengths; [List.rev] answers the reverse; [List.rev_append]
   answers the reverse of the first, then the second) and, at the
   readings [PRp] and [PRt] of each state, [extra_let_texts]
   (SimplifyApplyContExtraLetSpec.v: three claims on Simplify's text,
   its three fields: [Flambda.Named.create_prim] of a primitive that
   [PRp] reads gives a term that [PRt] reads; [Bound_var.create] gives a
   bound variable of the variable given; where terms are rebuilt,
   [RE.bind_no_simplification] of bindings that read, around a term
   that reads with its free names, reads as the [Let]s in their order,
   the first outermost, with the free names of that term);
   what the run asks is the choice's [asks_up_apply_cont]; and three
   new:
   - [apply_cont_up_texts], TWO CLAIMS ABOUT THE COMPILER: the
     eliminator of a simplified [Apply_cont] runs its function on the
     parts that [sac_parts] reads; the declared [rebuild_apply_cont]
     runs as its text, with every [after_rebuild];
   - [apply_cont_parts_held], A LAW OF THE STATES: at a state with
     [ok], of a held simplified expression whose terminator is a
     simplified [Apply_cont] (whatever is around it), the arguments, the
     rewrite id and the [Apply_cont] of that [Apply_cont], as one value,
     are held, and so is its count of removed operations;
   - [rebuild_apply_cont_text_keeps], A WALK OWED: at every fuel, from a
     state with [ok] that holds what it is given, the text with the
     [after_rebuild] that answers what it is given ([rebuilt_pair]),
     where it returns, keeps the states of record: the state after has
     [ok], holds the answer and every value that the state of the call
     held ([grows]), and [stays] (nothing is said of a raise or of a run
     out of fuel). It has no condition. A proof of the walk needs the
     list of record to have the call of the text that takes a function,
     [match_exn] at
     [Continuation_callsite_map.find] (Simplify_apply_cont_expr.v 117 to
     125); that is not a guard of this premise.
   THE RESTRICTION: [R], [X], [S], [U], [W] AND [I] OF NO STATE; [Gs],
   [Iu], [Ps], [PRp] and [PRt] stay families of the state. The way down
   (SimplifyApplyContCorrectSpec.v) fixes [R], [X] and [S] only.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Name.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyPortAgainstModel Require SimplifyApplyContSpec
  SimplifySwitchContractsSpec SimplifySwitchUpContractsSpec
  SimplifyExprInlineContractsSpec SimplifyExprUpContractsSpec
  SimplifyExprRewriteContractsSpec FlambdaPortIntArithOtherSideResultSpec.
From SimplifyPort.decl Require Apply_cont_rewrite_id Rebuilt_expr
  Removed_operations Simple Simplified_expr Simplify_apply_cont_expr
  Simplify_common Upwards_acc.
Require SimplifyPort.Simplify_apply_cont_expr.
From SimplifyPortAgainstModel Require SimplifyApplyContExtraSpec
  SimplifyApplyContExtraLetSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectSpec.
From SimplifyPortAgainstModel Require SimplifyExprGeneralChoiceSpec.
(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* The [after_rebuild] that answers what it is given. *)
Definition rebuilt_pair : SimplifyPort.decl.Simplify_common.after_rebuild :=
  fun re uacc => ret (re, uacc).

(* TWO CLAIMS ABOUT THE COMPILER, at the way up of an [Apply_cont]. *)
Record apply_cont_up_texts (X : expr_readings) : Prop := {
  (* [SE.match_simplified_apply_cont_ sac f] runs as [f] on the three
     parts of [sac]. *)
  (* ASSUMED. Read: decl/Simplified_expr.v 92 to 93 (the extraction is
     the record pattern of the three fields) and simplify/
     simplified_expr.ml (the type). FALSE IF [sac_parts] reads the
     parts wrongly. Tested outside this tree, the record of the test
     being kept there with the same claim: 52 inputs built by hand,
     none against it (no file of this tree holds that record or the
     inputs). *)
  sac_parts_eliminated :
    forall (A : Type)
      (sac : SimplifyPort.decl.Simplified_expr.simplified_apply_cont_)
      (f : SimplifyPort.decl.Flambda.Import_.Apply_cont.t ->
           list SimplifyPort.decl.Simple.t ->
           SimplifyPort.decl.Apply_cont_rewrite_id.t -> M A)
      (n : nat) (s : ocaml_state),
      SimplifyPort.Port_monad.run
        (SimplifyPort.decl.Simplified_expr.match_simplified_apply_cont_ sac
           f) n s
      = SimplifyPort.Port_monad.run
          (let '(ac, args, id) := sac_parts X sac in f ac args id) n s;
  (* The declared [rebuild_apply_cont] runs as its text, with every
     [after_rebuild]. *)
  (* ASSUMED. Text: Simplify_apply_cont_expr.v 110 to 240; the original:
     simplify/simplify_apply_cont_expr.ml 72 to 174. Tested outside this
     tree (recorded there with the claim above): 312 inputs built by
     hand, none against it; not an inlined handler, a rewrite with
     extra arguments, a specialised use. TAKEN NOW ALSO WHERE THE
     HANDLER IS INLINED, which that test did not have. *)
  text_up_apply_cont :
    forall (args : list SimplifyPort.decl.Simple.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild),
      runs_as_text
        (SimplifyPort.decl.Simplify_apply_cont_expr.rebuild_apply_cont args
           id ac uacc after_rebuild)
        (fun p => p)
        (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args id
           ac uacc after_rebuild)
}.

(* THE PARTS OF A HELD SIMPLIFIED [Apply_cont] ARE HELD, AT A STATE WITH
   [ok]: where a simplified expression that the state holds has as its
   terminator a simplified [Apply_cont] with a count of removed
   operations (its parts by [se_parts], whatever [Let]s and [Let_cont]s
   are around it and whatever its mark of cold), the arguments, the
   rewrite id and the [Apply_cont] of that [Apply_cont] (by
   [sac_parts]), as one value, are held, and so is that count. A LAW OF
   THE STATES, ASSUMED. *)
Definition apply_cont_parts_held (St : states) (X : expr_readings) : Prop :=
  forall (s : ocaml_state) (se : SimplifyPort.decl.Simplified_expr.t)
    (lets : SimplifyPort.decl.Simplified_expr.simplified_lets_and_let_conts_)
    (sac : SimplifyPort.decl.Simplified_expr.simplified_apply_cont_)
    (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool)
    (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (args : list SimplifyPort.decl.Simple.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t),
    ok St s -> held St s se ->
    se_parts X se
    = (lets, SimplifyPort.decl.Simplified_expr.Simplified_apply_cont sac,
       removed, is_cold) ->
    sac_parts X sac = (ac, args, id) ->
    held St s (args, id, ac) /\ held St s removed.

(* THE WALK OWED: at every fuel, from a state with [ok] that holds what
   it is given, the text with [rebuilt_pair], where it returns, keeps the
   states of record (the state after has [ok], holds the answer and every
   value that the state of the call held, and stays). *)
Definition rebuild_apply_cont_text_keeps (starts : run_start -> Prop)
    : Prop :=
  forall (args : list SimplifyPort.decl.Simple.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (uacc : SimplifyPort.decl.Upwards_acc.t) (n : nat) (s : ocaml_state),
    ok (record_states starts) s ->
    held (record_states starts) s (args, id, ac, uacc) ->
    wp (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
          uacc rebuilt_pair)
      (fun p s1 =>
         ok (record_states starts) s1
         /\ held (record_states starts) s1 p
         /\ grows (record_states starts) s s1
         /\ SimplifyStatesSpec.stays (record_states starts) s s1)
      any_exn n s.

Definition simplify_apply_cont_up_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (W : rewrite_readings)
    (I : inline_readings)
    (SU : SimplifySwitchUpContractsSpec.switch_up_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type),
    cmaps X -> apply_conts X -> SimplifyExprUpContractsSpec.up_texts X ->
    SimplifyExprUpContractsSpec.up_terms R X U ->
    SimplifySwitchUpContractsSpec.switches_up R X S U SU ->
    simplified_eliminator X ->
    SimplifyExprInlineContractsSpec.inline_terms R X U I ->
    SimplifyExprInlineContractsSpec.inline_texts X ->
    FlambdaPortIntArithOtherSideResultSpec.create_simple_is_simple ->
    SimplifyExprInlineContractsSpec.simple_equal_is_equality R ->
    SimplifyExprRewriteContractsSpec.rewrites R X W ->
    SimplifyApplyContExtraSpec.lists_extra ->
    (forall s : ocaml_state,
       SimplifyApplyContExtraLetSpec.extra_let_texts X U I (PRp s) (PRt s)) ->
    apply_cont_up_texts X ->
    apply_cont_parts_held (record_states starts) X ->
    rebuild_apply_cont_text_keeps starts ->
    correct_up_case starts (fun _ => R) (fun _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good is_apply_cont.

(* The statement above at every choice of the clauses at a direct
   call (SimplifyExprGeneralChoiceSpec.v), with the same premises; at
   [D_none], the statement above. *)
Definition simplify_apply_cont_up_correct_gen_statement : Prop :=
  forall (D : SimplifyExprGeneralChoiceSpec.direct_clauses)
    (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (W : rewrite_readings)
    (I : inline_readings)
    (SU : SimplifySwitchUpContractsSpec.switch_up_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Iu : ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type),
    cmaps X -> apply_conts X -> SimplifyExprUpContractsSpec.up_texts X ->
    SimplifyExprUpContractsSpec.up_terms R X U ->
    SimplifySwitchUpContractsSpec.switches_up R X S U SU ->
    simplified_eliminator X ->
    SimplifyExprInlineContractsSpec.inline_terms R X U I ->
    SimplifyExprInlineContractsSpec.inline_texts X ->
    FlambdaPortIntArithOtherSideResultSpec.create_simple_is_simple ->
    SimplifyExprInlineContractsSpec.simple_equal_is_equality R ->
    SimplifyExprRewriteContractsSpec.rewrites R X W ->
    SimplifyApplyContExtraSpec.lists_extra ->
    (forall s : ocaml_state,
       SimplifyApplyContExtraLetSpec.extra_let_texts X U I (PRp s) (PRt s)) ->
    apply_cont_up_texts X ->
    apply_cont_parts_held (record_states starts) X ->
    rebuild_apply_cont_text_keeps starts ->
    SimplifyExprGeneralChoiceSpec.correct_up_case_gen D starts (fun _ => R) (fun
      _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good is_apply_cont.
