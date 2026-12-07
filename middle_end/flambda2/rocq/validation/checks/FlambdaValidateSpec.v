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

(* Validating what Simplify did to a compilation unit.

   This file is to be reviewed: [validate_unit] and the two statements.
   It is extracted and run by the test of
   middle_end/flambda2/tests/semantics/ on the term of a unit before
   Simplify and the term after.

   [validate_unit] is the whole check, so that one theorem covers what
   it accepts. If the two terms as given fail the comparison, it
   rewrites the calls and loops of the term before as Simplify does,
   normalises it by rewrites that refine it ([normalise_before]) and
   the term after by equivalences ([normalise_after]), tidies both and
   compares them. Failing that, it compares again with the static
   bindings of the names given removed, and then with the [Let]s given
   lifted to static bindings ([lifted_in_turn]).

   A comparison ([expr_says_at_least]) asks that the two terms be the
   same up to bound names, except that the one made from the term
   before may state more of the subkinds of parameters and of code
   results; the machine tests those of parameters, and Simplify states
   less in places (decision D25). It gives that the term made from the
   term after refines the other. So the term after refines the term
   before, run on its own, for every verdict but [Not_validated], and
   under all environments for the first two.

   The caller chooses the rounds, the names and value slots to remove,
   the code to loopify, the liftings and the code whose calls are not
   inlined; none is trusted. The README.md of middle_end/flambda2/rocq/
   explains the terms used here. The proofs are in
   FlambdaValidateProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaCompareSpec FlambdaCompareOrderSpec FlambdaNormaliseSpec
  FlambdaBlockLoadSpec
  FlambdaCodeLetsSpec FlambdaCseSpec FlambdaDeadParamsSpec FlambdaForwardSpec
  FlambdaForwardKindedSpec FlambdaForwardArmSpec FlambdaLiftContsSpec
  FlambdaIdentitiesSpec FlambdaMergeSwitchesSpec FlambdaMergeTablesSpec
  FlambdaInlineSiblingsSpec FlambdaInlineTailSpec FlambdaLoopAliasesSpec
  FlambdaLoopLetsSpec
  FlambdaParamAliasesSpec FlambdaRecHandlersSpec
  FlambdaRecoverComparisonSpec FlambdaRenameApartSpec
  FlambdaSameComparisonSpec
  FlambdaShareProjectionsSpec FlambdaShortcutSpec FlambdaSinkContsSpec
  FlambdaSinkUsesSpec FlambdaUnaliasParamsSpec
  FlambdaStaticsOrderSpec FlambdaUnboxSpec FlambdaUnboxVariantsSpec
  FlambdaUnusedContsSpec
  FlambdaUnusedParamsSpec FlambdaUnusedProjectionsSpec
  FlambdaReadsAfterSpec
  FlambdaUnusedStaticsSpec FlambdaWellFormedSpec FlambdaLiftSpec
  FlambdaUnusedSlotsSpec FlambdaKnownSymbolsSpec FlambdaKnownClosuresSpec
  FlambdaFloatCodeSpec FlambdaHoistCodeSpec FlambdaLoopifySpec
  FlambdaLiftFromCodeSpec FlambdaLiftFromArmsSpec FlambdaLiftAroundSpec
  FlambdaHoistStaticsSpec
  FlambdaGuardScopeSpec FlambdaGroupsUpSpec.
From OxCamlFlambda2 Require Import FlambdaWrapReturnsSpec
  FlambdaUntagParamsSpec FlambdaGiveScrutineeSpec FlambdaArmNumbersSpec
  FlambdaShadowParamsSpec FlambdaTwinParamsSpec.
From OxCamlFlambda2 Require Import FlambdaAliasLetsSpec.
From OxCamlFlambda2 Require Import FlambdaKnownSiblingsSpec.
From OxCamlFlambda2 Require Import FlambdaDemoteSpec.
From OxCamlFlambda2 Require Import FlambdaKnownSlotsSpec.
From OxCamlFlambda2 Require Import FlambdaSharedReadsSpec.
From OxCamlFlambda2 Require Import FlambdaStubCallsSpec.
From OxCamlFlambda2 Require Import FlambdaCopyCodeSpec.
From OxCamlFlambda2 Require Import FlambdaClosureCallsSpec.
From OxCamlFlambda2 Require Import FlambdaSlotsThroughSpec.
From OxCamlFlambda2 Require Import FlambdaNeverReturnsSpec.
From OxCamlFlambda2 Require Import FlambdaUnusedHeadStaticsSpec.
From OxCamlFlambda2 Require Import FlambdaSameHandlersSpec.
From OxCamlFlambda2 Require Import FlambdaUntagAtBinderSpec.
From OxCamlFlambda2 Require Import FlambdaStatedScopeSpec
  FlambdaRecHandlersStatedSpec FlambdaCodeStatedSpec.
From OxCamlFlambda2 Require FlambdaBindConstParamsSpec.
From OxCamlFlambda2 Require Import FlambdaUnaliasRecParamsSpec.
From OxCamlFlambda2 Require Import FlambdaMadeLengthsSpec.
From OxCamlFlambda2 Require Import FlambdaUnboxParamsSpec
  FlambdaUnboxInScopeSpec FlambdaUnboxLoopsSpec FlambdaUnboxTogetherSpec.
From OxCamlFlambda2Types Require Import FlambdaAliasesSpec.
From OxCamlFlambda2Types Require FlambdaSimplifyPassSpec.
From OxCamlFlambda2Types Require FlambdaSimplifyCarriedSpec.
Import ListNotations.

(* ======================================================================== *)
(* The normalisations                                                       *)
(* ======================================================================== *)

(* A rewrite applied [rounds] times at most. It stops after the first
   application that gives back its input up to bound names ([expr_eqb]),
   and the result is what that application gave: so, where [rounds] is
   not zero, the result has the names that the rewrite gives binders. *)
Fixpoint iterate (rounds : nat) (f : expr -> expr) (e : expr) : expr :=
  match rounds with
  | O => e
  | S rounds =>
    let e' := f e in
    if expr_eqb [] [] e e' then e' else iterate rounds f e'
  end.

(* One round for an expression of the term before. Its rewrites go into
   the handlers of non-recursive continuations, [follow_aliases_in_loops]
   into those of recursive ones too, and none into code. It first makes
   the control flow simpler; [shortcut_switches] comes after the
   inlining of continuations applied once, as Simplify makes no shortcut
   to a continuation that it inlines. It then follows values and shares
   what was computed; the length of a known immutable array and a load
   from one are not read here (FlambdaValidateReadingSpec.v says why).
   Last it removes what is left unused, and a parameter left unused of a
   continuation that a call returns to ([wrap_returns]). *)
Definition normalise_expr_before (e : expr) : expr :=
  let e :=
    shortcut_switches
      (share_handlers
         (thread_switches
            (inline_tail_conts
               (sink_let_conts
                  (remove_unused_conts
                     (merge_switches
                        (collapse_switches (fold_constants e))))))))
  in
  let e :=
    apply_identities
      (follow_aliases_in_loops []
         (follow_aliases []
            (share_known_projections
               (share_known_primitives
                  (recover_known_comparisons
                     (fold_same_comparisons
                        (unbox_known_numbers (load_known_blocks e))))))))
  in
  wrap_returns
    (drop_unused_params
       (remove_unused_defined_lets []
          (remove_unused_lets (fold_constants e)))).

(* One round for the body of code in the term before: the round for an
   expression, and the same in the handler of each of its recursive
   continuations, loops in loops included. *)
Definition normalise_code_before (body : expr) : expr :=
  rewrite_rec_handlers normalise_expr_before (normalise_expr_before body).

(* One round for the term before once its calls are inlined and its
   binders have names of their own: [normalise_code_before] on the term,
   the static bindings tidied, then [normalise_code_before] on the body
   of each piece of code. None of these makes a name. *)
Definition normalise_before_inlined (e : expr) : expr :=
  rewrite_code normalise_code_before
    (merge_statics (drop_deleted_code (normalise_code_before e))).

(* The twins of the parameters of continuations that hold a tagged
   immediate. For each parameter that [twin_params] selects, the
   continuation gets a twin that holds its untagged number, which the
   handler reads. If a twin was made, the round of
   [normalise_before_inlined] follows; if not, the term is given back as it
   was. Every rewrite refines.

   This is done only to a term that a round has left as it was. Where a
   handler untags such a parameter for a [Switch] whose arms can be merged
   into arithmetic, Simplify makes the arithmetic on the parameter. The
   rounds do the same in two steps, which may take two rounds:
   [merge_switches] tags the scrutinee, and the sharing of primitives finds
   that the tagging of the untagging is the parameter. A twin made earlier
   would take the place of the untagging, and nothing here knows that the
   tagging of a twin is the parameter. *)
Definition with_twins (avoid : list continuation) (e : expr) : expr :=
  let shadowed :=
    rename_apart_avoiding avoid (rewrite_code shadow_params (shadow_params e))
  in
  let twinned := rewrite_code twin_params (twin_params shadowed) in
  if expr_eqb [] [] shadowed twinned then e
  else normalise_before_inlined twinned.

(* One round for the term before. The calls of known code are inlined,
   except those of the code given, and in the bodies of code so are the
   calls of the other code of their group ([inline_sibling_calls]). Where
   its own comparison accepts the renaming, [rename_apart_avoiding] then
   gives each binder a name of its own, none of them one of the
   continuations given; otherwise it keeps the term. Then comes
   [normalise_before_inlined], and [with_twins] where all that has left the
   term as it was up to bound names. Every rewrite refines. *)
Definition normalise_before_round_avoiding (avoid : list continuation)
    (kept : list code_id) (e : expr) : expr :=
  let e' :=
    normalise_before_inlined
      (rename_apart_avoiding avoid
         (inline_sibling_calls kept (inline_calls kept [] e)))
  in
  if expr_eqb [] [] e e' then with_twins avoid e' else e'.

(* With no continuation to avoid: the round where nothing is lifted, as
   no check then goes by a name that the term does not mention. *)
Definition normalise_before_round (kept : list code_id) (e : expr) : expr :=
  normalise_before_round_avoiding [] kept e.

(* One round of the first phase for an expression of the term before, given
   what is known of the symbols in scope. It makes the control flow simpler
   and forwards the applications of continuations whose handler only applies
   another ([forward_applications]). It then does what Simplify does to the
   parameters of continuations: it unboxes or untags the parameters of
   continuations and loops where the checks of [unbox_variants_knowing],
   [unbox_loops_knowing], [untag_params] and [unbox_together_knowing] pass,
   binds a parameter that every application gives the same thing at the head
   of its handler ([bind_aliased_params]), and removes the parameters left
   unused ([drop_dead_params]). *)
Definition normalise_expr_params_knowing (known : facts) (e : expr)
    : expr :=
  let e :=
    shortcut_switches
      (share_handlers
         (thread_switches
            (inline_tail_conts
               (sink_let_conts
                  (remove_unused_conts
                     (merge_switches
                        (collapse_switches (fold_constants e))))))))
  in
  let e := remove_unused_conts (forward_applications e) in
  let e :=
    unbox_together_knowing known
      (untag_params
         (unbox_loops_knowing known
            (unbox_variants_knowing known
               (follow_aliases_in_loops []
                  (follow_aliases []
                     (unbox_known_numbers (load_known_blocks e)))))))
  in
  drop_dead_params
    (bind_aliased_params
       (remove_unused_defined_lets [] (remove_unused_lets (fold_constants e)))).

Definition normalise_expr_params (e : expr) : expr :=
  normalise_expr_params_knowing no_facts e.

(* The same for the body of code: the round for the handler of each of
   its recursive continuations, then for the body. The handlers come
   first: [forward_applications] goes into the handler of a loop and
   must find the continuations bound inside it as the round leaves them.
   Each handler is given what is known of the symbols in scope at its
   [Let_cont] ([rewrite_rec_handlers_in_scope]). *)
Definition normalise_code_params_knowing (known : facts) (body : expr)
    : expr :=
  normalise_expr_params_knowing known
    (rewrite_rec_handlers_in_scope normalise_expr_params_knowing known body).

Definition normalise_code_params (body : expr) : expr :=
  normalise_code_params_knowing no_facts body.

(* One round of the first phase for the term before. First, in the term
   and its code, a [Switch] whose arms give a continuation the elements
   of a static immutable array in scope becomes a load from that array
   ([merge_tables]), as Simplify makes such a load. Then the round above
   on the term, with nothing known, and on the body of each piece of
   code, with the static blocks and boxed numbers of the [Let_static]s
   around its binding and of its own group ([rewrite_code_in_scope]).
   No call is inlined. *)
Definition normalise_params_round (e : expr) : expr :=
  rewrite_code_in_scope normalise_code_params_knowing no_facts
    (normalise_code_params (merge_tables e)).

(* What follows [normalise_params_round] in the first phase. A loop
   parameter that every turn passes on as it is, and that the loop is given
   one variable for, is taken away and bound to that variable at the head of
   the handler ([unalias_rec_params_under]). Where every application gives
   the parameter that a handler tests a number, [lift_handler_conts] can
   move the continuations that the handler binds on its way to the [Switch]
   outside it, and the applications can then go directly to their arms
   ([forward_to_arms]). They are forwarded at once ([forward_applications]):
   otherwise the next round would inline a continuation bound outside the
   handler where a branch applies it. The term after has the second and
   third rewrites, by equivalences, in [inline_once_applied_after].

   [S] is what is known of the variables bound around the term, which
   [unalias_rec_params_under] needs where the handler states something of
   the parameter ([is_stated_at], decision D25). *)
Definition arms_expr_before_stated (S : stated_in_scope) (e : expr) : expr :=
  remove_unused_conts
    (forward_applications
       (forward_to_arms (lift_handler_conts (unalias_rec_params_under S e)))).

(* That step with nothing known. *)
Definition arms_expr_before (e : expr) : expr := arms_expr_before_stated [] e.

(* The step in the handlers of the recursive continuations of a term,
   each with what it states of its parameters and what is known around
   its [Let_cont] ([rewrite_rec_handlers_stated]), and then in the term.
   [first_phase_round] gives the body of code what the code states of
   its parameters ([rewrite_code_stated]). *)
Definition arms_code_before_stated (S : stated_in_scope) (body : expr)
    : expr :=
  arms_expr_before_stated S
    (rewrite_rec_handlers_stated arms_expr_before_stated S body).

Definition arms_code_before (body : expr) : expr :=
  arms_code_before_stated [] body.

Definition first_phase_round (e : expr) : expr :=
  rewrite_code_stated arms_code_before_stated
    (arms_code_before (normalise_params_round e)).

(* What ends the normalisation of the term before. The exception
   handlers that no call can raise to become ordinary continuations, and
   the trap actions that name them are removed, in the term, its
   handlers and its code ([demote_handlers]). It is applied with no name
   in scope, and is an equivalence whatever names it is given
   ([demote_handlers_equivalent_statement]). It does not look at the
   kind of a raise: on a unit compiled with debugging information,
   Simplify keeps the handler that a raise with a backtrace reaches, and
   the validation may then fail. The rounds of both phases, without the
   inlining of calls, then tidy what was a [try], as Simplify does once
   it has found that the handler can be demoted. *)
Definition demote_and_tidy (rounds : nat) (e : expr) : expr :=
  iterate rounds normalise_before_inlined
    (iterate rounds first_phase_round (demote_handlers [] e)).

(* The normalisation of the term before, in two phases. The first
   ([first_phase_round]) is what Simplify does to the continuations of
   the term as it is: the front end makes every mutable variable in
   scope a parameter of a loop and of the continuation after an [if],
   and Simplify removes those that are always given the same thing. The
   second inlines the calls of known code, as the rounds of the term
   after do ([normalise_after_round]). It does not repeat
   [normalise_params_round]: where it inlines a call that Simplify
   left, the term after would need the removal of a parameter, which
   is not an equivalence.

   Between the rounds of the second phase and the same rounds once more
   come the rewrites that Simplify makes from the types
   ([simplify_by_types_carried]); on a term whose code is closed, what
   they give is taken only if it keeps scope ([guard_scope]). They come
   once, where the term has the shape that they read. The demotion of
   exception handlers ([demote_and_tidy]) comes last: in a round, a
   handler demoted before the raises to it reach the arms of a [Switch]
   would be inlined in the continuation that raises. *)
Definition normalise_before (rounds : nat) (kept : list code_id) (e : expr)
    : expr :=
  demote_and_tidy rounds
    (iterate rounds (normalise_before_round kept)
       (guard_scope FlambdaSimplifyCarriedSpec.simplify_by_types_carried
          (iterate rounds (normalise_before_round kept)
             (iterate rounds first_phase_round e)))).

(* For the term after, what [normalise_expr_before] does first for the term
   before, by equivalences. A continuation applied once is moved to its
   application and inlined there where [inline_tail_conts_kinded] allows:
   the validation inlines calls that Simplify left, whose continuations are
   then applied once. Then, as in [arms_expr_before_stated], where every
   application gives the tested parameter a number, [lift_handler_conts] can
   move continuations outside the handler, and applications can then go
   directly to their arms ([forward_to_arms_kinded]). Where the applications
   give different numbers, Simplify does as much only under a flag that no
   level of optimisation sets; the head of FlambdaForwardArmSpec.v says
   which, and when Simplify decides such a [Switch] without it. A parameter
   that every application then gives one constant or one symbol is bound to
   it at the head of the handler ([bind_const_params]). An application of a
   continuation whose handler is one [Apply_cont] becomes that [Apply_cont]
   where [forward_kinded] allows, and an arm of a [Switch] that goes to a
   [Switch] on the same scrutinee goes to its arm ([thread_switches]). *)
Definition inline_once_applied_after (e : expr) : expr :=
  remove_unused_conts
    (thread_switches
       (forward_kinded
          (FlambdaBindConstParamsSpec.bind_const_params
             (forward_to_arms_kinded
                (lift_handler_conts
                   (inline_tail_conts_kinded
                      (sink_let_conts (remove_unused_conts e)))))))).

(* The same for the term after. Every rewrite is an equivalence. Before the
   aliases are followed, a [Let] of a variable to the one that the [Let]
   around it has just bound is merged with it where the kinds agree and the
   outer variable is not free in what follows ([merge_alias_lets]): nothing
   is renamed apart in the term after, and a second copy of an inlined body
   binds the same names. Then what a known block holds is read where the
   read is sure to have a value ([load_known_blocks_surely]), and the length
   of a mutable array that a [Let] in scope has made becomes its constant
   ([fold_made_lengths]); where the validation inlines a call in both terms,
   the term before loses the same by refinements. Last, the unused
   projections of function slots, allocations of constants and [Let]s that
   are sure to have a value are removed, the [Let]s in the handlers of
   recursive continuations too. *)
(* CR-someday mshinwell: [normalise_expr_after] does not fold the length of a
   known immutable array, nor a load from one. *)
Definition normalise_expr_after (e : expr) : expr :=
  remove_unused_defined_lets_in_loops []
    (remove_constant_allocations
       (remove_unused_projections
          (fold_constants
             (fold_made_lengths (load_known_blocks_surely
                (follow_aliases_in_loops []
                   (follow_aliases []
                      (merge_alias_lets
                         (inline_once_applied_after e))))))))).

Definition normalise_code_after (body : expr) : expr :=
  rewrite_rec_handlers normalise_expr_after (normalise_expr_after body).

(* A round of the term after. The calls of known code are inlined where
   that is an equivalence ([inline_known_calls]), and in the body of code
   so are those of the other code of its group
   ([inline_known_sibling_calls]), as in a round of the term before:
   Simplify inlines a function at a call outside its group and leaves
   the calls inside. Last come two passes into the bodies of code, with
   the parameters of the code in scope at the kinds of its arity
   ([forward_kinded_in_code], [forward_to_arms_in_code]), and the removal
   of the unused [Let]s of code that are sure to have a value. *)
Definition normalise_after_round (kept : list code_id) (e : expr) : expr :=
  remove_unused_defined_lets_in_code
    (forward_to_arms_in_code
       (forward_kinded_in_code
          (rewrite_code normalise_code_after
             (merge_statics
                (drop_deleted_code
                   (rewrite_rec_handlers normalise_expr_after
                      (remove_unused_defined_lets_in_loops []
                         (remove_constant_allocations
                            (remove_unused_projections
                               (fold_constants
                                  (fold_made_lengths (load_known_blocks_surely
                                     (inline_known_sibling_calls kept
                                        (inline_known_calls kept [] []
                                           (follow_aliases_in_loops []
                                              (follow_aliases []
                                                 (merge_alias_lets
                                                    (inline_once_applied_after
                                                       e)))))))))))))))))).

Definition normalise_after (rounds : nat) (kept : list code_id) (e : expr)
    : expr :=
  iterate rounds (normalise_after_round kept) e.

(* Removes the static bindings of the names given, if nothing refers to
   them, and tidies the groups of bindings again. *)
Definition without_statics (D : dropped) (e : expr) : expr :=
  match drop_statics D e with
  | Some e' => merge_statics (drop_deleted_code e')
  | None => e
  end.

(* For the term after: [without_statics], where the checks of
   [head_statics_removable] pass. The bindings removed are then among
   those of the groups at the head of the term, and the term, run on its
   own, refines the result ([drop_head_statics_program_refines_statement]).
   Simplify leaves such bindings, the code and the closure of a call,
   where it left a call that the normalisation inlines in both terms. As
   this holds only of a unit run on its own, [validate_unit] applies it
   after the first three comparisons. *)
Definition without_head_statics (D : dropped) (e : expr) : expr :=
  if head_statics_removable D e then without_statics D e else e.

(* Makes the [Let]s that [L] names static bindings of the symbols that it
   gives, each lifting only where its conditions hold: those to bind at the
   head of the unit ([lift_to_head_unit]), those in the bodies of code
   ([lift_from_code_unit]), those outside code ([lift_unit]), and those made
   aliases of symbols that a group around them binds ([lift_around_unit]).
   Each path refers to the input of its lifting. The liftings ask, among
   their conditions, that the unit exits with constants and symbols only
   ([exits_plain_fine]). Then [add_head_tables] binds the tables given at
   the head of the unit where its checks pass: Simplify binds such a table
   where it makes a load of a [Switch] whose arms give constants, and a
   round that makes the same load in the term before needs it in scope.
   Last, [with_copies] makes each copy of code given that [copy_static_code]
   accepts; with no copy given, the result is as without that step
   ([with_copies_none_statement]). *)
Definition with_lifting (L : lifting) (e : expr) : expr :=
  let e :=
    match lift_to_head_unit (lifting_unit L) (lifted_to_head L) e with
    | Some e' => e'
    | None => e
    end
  in
  let e :=
    match lift_from_code_unit (lifting_unit L) (lifted_out_of_code L) e with
    | Some e' => e'
    | None => e
    end
  in
  let e :=
    match lift_unit L e with
    | Some e' => e'
    | None => e
    end
  in
  let e :=
    match
      lift_around_unit (lifting_unit L) (lifted_around L) (groups_put L) e
    with
    | Some e' => e'
    | None => e
    end
  in
  with_copies (code_copied L) (add_head_tables (tables_put L) e).

(* Where [fold_known_unit] applies, the primitives and projections
   applied to symbols that the unit binds to constants are replaced by
   their values. *)
Definition with_known (e : expr) : expr :=
  match fold_known_unit e with
  | Some e' => e'
  | None => e
  end.

(* A round of the normalisation of a term in which something was lifted:
   [normalise_before_round_avoiding], followed by the use of what is known
   of the static closures in sight ([use_known_closures]), of what the unit
   binds its symbols to ([with_known]), and of the value slots that every
   set of closures of the unit gives one symbol or constant
   ([read_known_slots]), and by the sharing of the reads of places that one
   group of static bindings gave one variable ([share_static_reads]).
   [normalise_lifted] has the first phase of the term before, these rounds,
   and the rewrites from the types between them as in [normalise_before], as
   its input, the result of a lifting, has not been through
   [normalise_before]. *)
Definition normalise_lifted_round (avoid : list continuation)
    (kept : list code_id) (e : expr) : expr :=
  share_static_reads
    (read_known_slots
       (with_known
          (use_known_closures
             (normalise_before_round_avoiding avoid kept e)))).

Definition normalise_lifted (rounds : nat) (avoid : list continuation)
    (kept : list code_id) (e : expr) : expr :=
  iterate rounds (normalise_lifted_round avoid kept)
    (guard_scope FlambdaSimplifyCarriedSpec.simplify_by_types_carried
       (iterate rounds (normalise_lifted_round avoid kept)
          (iterate rounds first_phase_round e))).

(* Makes direct the calls of the closures that a [Let] makes, in the
   term and in the bodies of its code ([call_made_closures], which does
   not go into code). *)
Definition with_made_closures_called (e : expr) : expr :=
  rewrite_code call_made_closures (call_made_closures e).

(* A round of [normalise_lifted], followed, where [calling] is set, by
   [with_made_closures_called]. Simplify makes such a call direct from
   the type of the closure, and may then inline it; a call made direct
   here is one that the next round may inline. *)
Definition normalise_lifted_round_calling (calling : bool)
    (avoid : list continuation) (kept : list code_id) (e : expr) : expr :=
  let round := normalise_lifted_round avoid kept e in
  if calling then with_made_closures_called round else round.

(* [normalise_lifted] with those rounds. With [calling] unset it is
   [normalise_lifted] ([normalise_lifted_calling_unset_statement]). *)
Definition normalise_lifted_calling (calling : bool) (rounds : nat)
    (avoid : list continuation) (kept : list code_id) (e : expr) : expr :=
  iterate rounds (normalise_lifted_round_calling calling avoid kept)
    (guard_scope FlambdaSimplifyCarriedSpec.simplify_by_types_carried
       (iterate rounds (normalise_lifted_round_calling calling avoid kept)
          (iterate rounds first_phase_round e))).

Definition normalise_lifted_calling_unset_statement : Prop :=
  ∀ (rounds : nat) (avoid : list continuation) (kept : list code_id)
    (e : expr),
    normalise_lifted_calling false rounds avoid kept e
    = normalise_lifted rounds avoid kept e.

(* A round of [normalise_lifted_calling], followed, where [own] is set, by
   [know_own_closures_through]. In the bodies of the code of the unit, this
   uses what [my_closure] is known to be from its code, as Simplify does
   from the type that it gives [my_closure]: a call of [my_closure], of a
   closure of its set projected from it, or of a value slot of it that every
   set with its code gives a closure in sight of one code, is made direct,
   and a value slot of [my_closure] that every set with its code gives one
   symbol or constant is that symbol or constant ([know_own_closures]). Then
   a value slot that the body reads through a closure held in a value slot
   of a closure of known code is read from the closure of known code itself,
   where every set with that code gave the two value slots from one simple
   ([read_slots_through]). *)
Definition normalise_lifted_round_own (calling own : bool)
    (avoid : list continuation) (kept : list code_id) (e : expr) : expr :=
  let round := normalise_lifted_round_calling calling avoid kept e in
  if own then know_own_closures_through round else round.

(* [normalise_lifted_calling] with those rounds. With [own] unset it is
   [normalise_lifted_calling] ([normalise_lifted_own_unset_statement]),
   and so with both unset it is [normalise_lifted]. *)
Definition normalise_lifted_own (calling own : bool) (rounds : nat)
    (avoid : list continuation) (kept : list code_id) (e : expr) : expr :=
  iterate rounds (normalise_lifted_round_own calling own avoid kept)
    (guard_scope FlambdaSimplifyCarriedSpec.simplify_by_types_carried
       (iterate rounds (normalise_lifted_round_own calling own avoid kept)
          (iterate rounds first_phase_round e))).

Definition normalise_lifted_own_unset_statement : Prop :=
  ∀ (calling : bool) (rounds : nat) (avoid : list continuation)
    (kept : list code_id) (e : expr),
    normalise_lifted_own calling false rounds avoid kept e
    = normalise_lifted_calling calling rounds avoid kept e.

(* The return and the exception continuations of the units of the
   liftings given: the names by which a lifting checks the unit
   ([lift_unit]), which the term need not mention. *)
Definition unit_continuations (Ls : list lifting) : list continuation :=
  flat_map
    (fun L => [unit_return (lifting_unit L); unit_exn (lifting_unit L)]) Ls.

(* What ends the normalisation of a term in which something was lifted:
   [demote_and_tidy], then rounds of what [normalise_lifted_round] uses
   after its round, each followed by [demote_and_tidy] again. A handler
   that is demoted may come to be applied to a symbol that a lifting
   bound, and Simplify, which knows what the symbol is bound to, uses
   that in the handler. These rounds inline no call and rename nothing
   apart, so they make no name. *)
Definition demote_and_tidy_known_round (rounds : nat) (e : expr) : expr :=
  demote_and_tidy rounds
    (share_static_reads
       (read_known_slots (with_known (use_known_closures e)))).

Definition demote_and_tidy_known (rounds : nat) (e : expr) : expr :=
  iterate rounds (demote_and_tidy_known_round rounds)
    (demote_and_tidy rounds e).

(* The term with each of the liftings given applied in turn, each
   followed by [normalise_lifted_own] with the flags of the lifting. A
   lifting after the first names [Let]s of the term that those before it
   give. [validate_unit] gives as [avoid] the continuations of the units
   of all the liftings ([unit_continuations]), so that no round makes a
   binder with one of those names. After the last lifting, the known
   value slots are read once more with every symbol of the unit taken to
   be in scope ([read_known_slots_anywhere]), as Simplify reads such a
   slot in code bound above the symbol. The result need not have every
   symbol bound where it is mentioned; nothing after it relies on that
   without testing it. Last comes [demote_and_tidy_known]. *)
Fixpoint lifted_in_turn (rounds : nat) (avoid : list continuation)
    (Ls : list lifting) (kept : list code_id) (e : expr) : expr :=
  match Ls with
  | [] => demote_and_tidy_known rounds (read_known_slots_anywhere e)
  | L :: Ls =>
    lifted_in_turn rounds avoid Ls kept
      (normalise_lifted_own (made_closures_called L) (own_closures_known L)
         rounds avoid kept (with_lifting L e))
  end.

(* Removes the value slots given from the static sets of closures, if
   nothing projects them ([drop_unused_slots]), and then the [Let]s that
   nothing uses, in the term and in the bodies of its code. As this
   comes after the last round, a [Let] whose only use was such a slot is
   removed here: the closure of a function once the call through the
   slot is inlined. Its code is then left for [without_statics]. *)
Definition without_slots (slots : list value_slot) (e : expr) : expr :=
  match drop_unused_slots slots e with
  | Some e' => rewrite_code remove_unused_lets (remove_unused_lets e')
  | None => e
  end.

(* The unit with all its code bound first, where the checks of
   [hoist_code] pass, and its groups of static bindings tidied again.
   Simplify binds the code of a closure that it lifts in a handler in
   that handler, and the term before binds all the code of the unit
   first. *)
Definition with_code_first (e : expr) : expr :=
  match hoist_code e with
  | Some e' => merge_statics (drop_deleted_code e')
  | None => e
  end.

(* The unit with the static bindings that need nothing from around them
   (the code, and the symbols whose constants mention no variable) bound
   first, where the checks of [hoist_statics] pass for the unit of the
   first lifting given, and its groups of static bindings tidied again;
   the term as it is if no lifting is given. Simplify binds a symbol
   that it lifts out of the arm of a test under the last [Let] before
   the test, and the term before binds it at its head. *)
Definition with_statics_first (Ls : list lifting) (e : expr) : expr :=
  match Ls with
  | [] => e
  | L :: _ =>
    match hoist_statics (lifting_unit L) e with
    | Some e' => merge_statics (drop_deleted_code e')
    | None => e
    end
  end.

(* What is done once, when the rounds are over, to each term compared
   after the first comparison. A non-recursive [Let_cont] goes down past
   the bindings under it, and into the handler under it that alone names
   its continuation, as far as [sink_conts_to_uses] moves it, in the
   term, the handlers of its recursive continuations and its code.
   Simplify binds a continuation that it makes for a call at the call,
   under the [Let]s of the arguments, where the term before binds it
   above them. This is not in a round: the rewrites of a round that look
   at where a continuation is bound follow Simplify on the term as the
   rounds leave it. *)
Definition place_conts (e : expr) : expr :=
  rewrite_rec_handlers sink_conts_to_uses (sink_conts_to_uses e).

Definition placed (e : expr) : expr :=
  rewrite_code place_conts (place_conts e).

(* What is done in rounds to each term compared, once its continuations are
   placed. One round for an expression of the term before. An arm may pass
   its scrutinee in place of its number where that lets a parameter be taken
   away ([give_scrutinees_under]). A parameter that every application gives
   one variable is taken away, where the checks of [unalias_params_under],
   or of [unalias_rec_params_under] for loops, on its binding and subkind
   pass, and bound to that variable at the head of the handler.
   [numbers_in_arms] puts the number of the arm for the variable that a
   [Switch] tests, at the reads that FlambdaArmNumbersSpec.v lists. What
   that makes constant is folded, and the applications, [Switch]es and
   continuations that this leaves are simplified as a round of the
   normalisation does after its fold. Then the untagging of a parameter that
   states a tagged immediate, of a continuation that a call returns to, is
   bound at the head of the handler ([bind_untaggings]); primitives computed
   again are shared, aliases are followed and unused [Let]s removed.

   [S] is what is known of the variables bound around the term, which the
   first three rewrites need where a handler states something of the
   parameter that they take away ([is_stated_at], decision D25).
   [bind_untaggings] reads what the handler itself states. It is an
   equivalence because the machine tests the subkind of a parameter on entry
   to a handler (decision D25). FlambdaUntagAtBinderSpec.v describes a
   machine without that test, in which it is not one. *)
Definition tidy_expr_before_stated (S : stated_in_scope) (e : expr) : expr :=
  remove_unused_defined_lets []
    (remove_unused_lets
       (follow_aliases_in_loops []
          (follow_aliases []
             (share_known_primitives
                (bind_untaggings
                   (inline_tail_conts
                      (sink_let_conts
                         (remove_unused_conts
                            (merge_switches
                               (collapse_switches
                                  (forward_applications
                                     (fold_constants
                                        (numbers_in_arms
                                           (unalias_rec_params_under S
                                              (unalias_params_under S
                                                 (give_scrutinees_under S
                                                    e)))))))))))))))).

(* That round with nothing known. *)
Definition tidy_expr_before (e : expr) : expr := tidy_expr_before_stated [] e.

(* The same for the body of code: that round, and the same in the
   handler of each of its recursive continuations, with what the handler
   states of its parameters and what is known of the variables bound
   around its [Let_cont] ([rewrite_rec_handlers_stated]). *)
Definition tidy_code_before_stated (S : stated_in_scope) (body : expr)
    : expr :=
  rewrite_rec_handlers_stated tidy_expr_before_stated S
    (tidy_expr_before_stated S body).

Definition tidy_code_before (body : expr) : expr :=
  tidy_code_before_stated [] body.

(* One round for the term before: that on the term itself, and on the
   body of each piece of code with what the code states of its
   parameters ([rewrite_code_stated]). *)
Definition tidy_before_round (e : expr) : expr :=
  rewrite_code_stated tidy_code_before_stated (tidy_code_before e).

(* The term before as it is compared, once the rounds of the
   normalisation are over: its continuations placed, then the rounds
   above. Outside code and loops, a group of static bindings at the head
   of the body of a [Let_cont] is then bound before the [Let_cont], and
   groups that then follow one another are made one ([groups_up]). *)
Definition tidied_before (rounds : nat) (e : expr) : expr :=
  groups_up (iterate rounds tidy_before_round (placed e)).

(* The same for the term after, by equivalences only. The arms of a
   [Switch] are not merged, nor a [Switch] whose arms are all the same
   made that arm; a continuation applied once is inlined where
   [inline_tail_conts_kinded] allows; and of the unused [Let]s, only
   those that are sure to have a value are removed. After the fold,
   applications are forwarded where [forward_kinded] allows, as
   [forward_applications] does in the term before. [lift_handler_conts]
   and [forward_to_arms_kinded] come again, as in
   [inline_once_applied_after], because the rounds may leave a
   continuation that [lift_handler_conts] refuses and that the rewrites
   before it here make one that it accepts.

   [S] is given to the same three rewrites as in
   [tidy_expr_before_stated]. The other rewrites that test what a
   handler states ([forward_kinded], [forward_to_arms_kinded],
   [inline_tail_conts_kinded]) start from nothing known. *)
Definition tidy_expr_after_stated (S : stated_in_scope) (e : expr) : expr :=
  remove_unused_defined_lets_in_loops []
    (follow_aliases_in_loops []
       (follow_aliases []
          (share_known_primitives
             (bind_untaggings
                (inline_tail_conts_kinded
                   (sink_let_conts
                      (remove_unused_conts
                         (forward_to_arms_kinded
                            (lift_handler_conts
                               (forward_kinded
                                  (fold_constants
                                     (numbers_in_arms
                                        (unalias_rec_params_under S
                                           (unalias_params_under S
                                              (give_scrutinees_under S
                                                 e))))))))))))))).

(* That round with nothing known. *)
Definition tidy_expr_after (e : expr) : expr := tidy_expr_after_stated [] e.

(* The same for the body of code: that round, then the round for the
   handler of each of its recursive continuations, with what the handler
   states of its parameters and what is known of the variables bound
   around its [Let_cont] ([rewrite_rec_handlers_stated]). Inside a loop
   the three rewrites so know what the loop states of its parameters,
   and may take away a parameter that every application gives a
   parameter of the loop stated the same. *)
Definition tidy_code_after_stated (S : stated_in_scope) (body : expr)
    : expr :=
  rewrite_rec_handlers_stated tidy_expr_after_stated S
    (tidy_expr_after_stated S body).

Definition tidy_code_after (body : expr) : expr :=
  tidy_code_after_stated [] body.

(* One round for the term after: that on the term itself, and on the
   body of each piece of code with what the code states of its
   parameters ([rewrite_code_stated]); then the unused [Let]s of code
   that are sure to have a value are removed. *)
Definition tidy_after_round (e : expr) : expr :=
  remove_unused_defined_lets_in_code
    (rewrite_code_stated tidy_code_after_stated (tidy_code_after e)).

Definition tidied_after (rounds : nat) (e : expr) : expr :=
  groups_up (iterate rounds tidy_after_round (placed e)).

(* The calls of the term before, once its rounds are over. A call that
   returns to a continuation whose handler passes its parameters on as
   they are is made to return to the continuation that the handler
   applies ([forward_applications_with] with the calls), as Simplify
   does (FlambdaForwardSpec.v says where), and the continuations that
   this leaves unused are removed. This is done in a term and in the
   handlers of its recursive continuations ([take_returns_on]), and in
   the body of each piece of code ([returns_taken_on]). *)
Definition take_returns_on (e : expr) : expr :=
  rewrite_rec_handlers remove_unused_conts
    (remove_unused_conts (forward_applications_with true e)).

Definition returns_taken_on (e : expr) : expr :=
  rewrite_code take_returns_on (take_returns_on e).

(* Whether a term has a call that would be taken on: the forwarding
   with the calls, in the term and in the bodies of its code, gives
   another term than the forwarding without them. *)
Definition forwarded_in_unit (calls : bool) (e : expr) : expr :=
  rewrite_code (forward_applications_with calls)
    (forward_applications_with calls e).

Definition keeps_a_return (e : expr) : bool :=
  negb
    (expr_eqb [] [] (forwarded_in_unit true e) (forwarded_in_unit false e)).

(* The term before with its calls taken on, or as it is. [validate_unit]
   sets [taken] to false where the term after, as it is compared, has a call
   that would be taken on: the rewrite is not an equivalence, so it cannot
   be applied to the term after. Simplify can keep a return through a
   handler that ends a region before it passes its parameters on, and the
   model has no end of region. *)
Definition with_returns (taken : bool) (e : expr) : expr :=
  if taken then returns_taken_on e else e.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* The route by which [validate_unit] accepted a pair, or
   [Not_validated]. "Same" is up to bound names and up to what the
   binders state, of which the term made from the term before may state
   more ([expr_says_at_least]). [Same_once_unused_statics_removed] has
   the bindings removed from the term before only;
   [Same_once_head_statics_removed] has them removed from the head of
   the term after too ([without_head_statics]), and so has
   [Same_once_lifted] where there are such bindings. The two comparisons
   of lifted terms share [Same_once_lifted]. *)
Inductive validation : Type :=
  | Same_up_to_bound_names
  | Same_once_normalised
  | Same_once_unused_statics_removed
  | Same_once_head_statics_removed
  | Same_once_lifted
  | Not_validated.

(* Before each comparison of normalised terms, the bindings of each
   group of static bindings of the term before are put in the order of
   the term after ([order_statics_as]): Simplify builds the group of a
   set of closures again, in an order of its own. In the first
   comparison of lifted terms, the bindings of code are moved to the
   head of what they are in ([float_code]), as the two terms do not bind
   the code of a lifted closure in the same place. *)
(* CR-someday mshinwell: [validate_unit] does not reapply [cut_returns]
   (FlambdaNeverReturnsSpec.v) to calls exposed by inlining or by making a
   call direct during normalisation. *)
Definition validate_unit (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr) : validation :=
  if expr_says_at_least [] [] before after then Same_up_to_bound_names
  else
    let before :=
      loopify_unit G (cut_returns [] (demote_full_stub_calls before))
    in
    let after := tidied_after rounds (normalise_after rounds kept after) in
    let taken := negb (keeps_a_return after) in
    let normalised :=
      tidied_before rounds
        (with_returns taken (normalise_before rounds kept before))
    in
    if expr_says_at_least [] [] (order_statics_as after normalised) after
    then Same_once_normalised
    else if
      expr_says_at_least [] []
        (order_statics_as after (without_statics unused normalised)) after
    then Same_once_unused_statics_removed
    else
    let after := without_head_statics unused after in
    if
      expr_says_at_least [] []
        (order_statics_as after (without_statics unused normalised)) after
    then Same_once_head_statics_removed
    else if
      expr_says_at_least [] []
        (order_statics_as (float_code (with_code_first after))
           (float_code
              (without_statics unused
                 (without_slots slots
                    (tidied_before rounds
                       (with_returns taken
                          (lifted_in_turn rounds (unit_continuations Ls) Ls
                             kept before)))))))
        (float_code (with_code_first after))
    then Same_once_lifted
    else if
      expr_says_at_least [] []
        (order_statics_as (with_statics_first Ls after)
           (with_statics_first Ls
              (without_statics unused
                 (without_slots slots
                    (tidied_before rounds
                       (with_returns taken
                          (lifted_in_turn rounds (unit_continuations Ls) Ls
                             kept before)))))))
        (with_statics_first Ls after)
    then Same_once_lifted
    else Not_validated.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* A unit that is validated refines the unit it came from, run on its own
   from empty environments. *)
Definition validate_unit_sound_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr),
    validate_unit rounds unused slots G Ls kept before after
    <> Not_validated ->
    program_refines before after.

(* Under all environments, the term after refines the term before for the
   verdicts [Same_up_to_bound_names] and [Same_once_normalised]. *)
Definition validate_unit_sound_everywhere_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr),
    validate_unit rounds unused slots G Ls kept before after
    = Same_up_to_bound_names
    ∨ validate_unit rounds unused slots G Ls kept before after
      = Same_once_normalised ->
    expr_refines before after.
