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

(* The validation, for a unit run from its imports.

   This file is to be reviewed: [verdict_holds_from] and
   [verdict_knowing_holds_from], which are extracted and used by the
   test tool of middle_end/flambda2/tests/semantics/, with what they
   are made of ([holds_from], [lifted_holds_from] and the tests that
   it puts together); [holds_from_imports], the three verdicts that
   are accepted under no condition; the ten statements of the
   validation; and [static_names_free_in_head_statement].

   [validate_unit_sound_statement] (FlambdaValidateSpec.v) runs both
   units from the empty static environment. A unit that names a symbol
   of another unit runs instead from the static environment of its
   imports ([imports_statics], FlambdaImportsSpec.v), which has no code
   and binds each import to something that holds no value. A run from
   there is undefined at a call of a function of another unit; from other
   static environments, the statements cover only calls of code of the
   model. The statements of the validation conclude [unit_refines] from the
   imports, or [refines] from a static environment whose code and
   values avoid the names in [unused] ([statics_free_of]) and a heap
   whose cells avoid them ([heap_free_of]).

   Three verdicts need no condition ([holds_from_imports]): their
   normalisations and comparisons are refinements or equivalences under
   all environments, and removing unused static bindings from the term
   before is a refinement wherever the names removed do not occur. The
   verdict that removes static bindings from the head of the term after
   holds where the static environment binds none of the names that the
   groups at that head bind ([holds_from]). The verdict that lifts holds
   from the imports where the tests of [lifted_holds_from] pass: the
   laws of the liftings and of some later passes assume that the imports
   bind no name that their term binds, and the validation is not given
   the imports. Each statement of the validation has a form for
   [validate_unit_knowing] (FlambdaValidateKnowingSpec.v).

   The README.md of middle_end/flambda2/rocq/ explains refinement and
   the run of a unit from its imports. The proofs are in
   FlambdaValidateImportsProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaCompareSpec FlambdaCompareOrderSpec FlambdaStaticsOrderSpec
  FlambdaUnusedStaticsSpec FlambdaUnusedHeadStaticsSpec FlambdaLoopifySpec
  FlambdaStubCallsSpec FlambdaNeverReturnsSpec
  FlambdaLiftSpec FlambdaLiftFromCodeSpec FlambdaLiftFromArmsSpec
  FlambdaLiftAroundSpec FlambdaKnownSymbolsSpec FlambdaKnownClosuresSpec
  FlambdaKnownSlotsSpec FlambdaSharedReadsSpec FlambdaHoistCodeSpec
  FlambdaHoistStaticsSpec
  FlambdaFloatCodeSpec FlambdaGuardScopeSpec
  FlambdaValidateSpec FlambdaValidateKnowingSpec
  FlambdaImportsSpec.
From OxCamlFlambda2Types Require FlambdaSimplifyCarriedSpec.
Import ListNotations.

(* Whether a verdict of [validate_unit] holds, with no condition, of a
   unit run from its imports: every verdict but [Not_validated], the one
   that removes static bindings from the head of the term after, and the
   one that lifts. *)
Definition holds_from_imports (v : validation) : bool :=
  match v with
  | Same_up_to_bound_names | Same_once_normalised
  | Same_once_unused_statics_removed =>
    true
  | Same_once_head_statics_removed | Same_once_lifted | Not_validated =>
    false
  end.

(* A unit validated in one of the three ways that [holds_from_imports]
   accepts refines the unit it came from, each run on its own from the
   same imports. *)
Definition validate_unit_sound_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    holds_from_imports
      (validate_unit rounds unused slots G Ls kept before after)
    = true ->
    unit_refines imports before after.

(* The same, for [validate_unit_knowing]. *)
Definition validate_unit_knowing_sound_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    holds_from_imports
      (validate_unit_knowing rounds unused slots G Ls kept before after)
    = true ->
    unit_refines imports before after.

(* The same, from any static environment whose code and values avoid the
   names in [unused] ([statics_free_of]), and from any heap whose cells
   avoid them ([heap_free_of]). *)
(* The premise on the heap matches the one on the static environment, as in
   FlambdaUnusedStaticsSpec.drop_statics_refines_statement: a step reads
   the heap, and a symbol that only the heap names could otherwise be
   removed although a read still reaches it. *)
Definition validate_unit_sound_from_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (rounds : nat)
    (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    holds_from_imports
      (validate_unit rounds unused slots G Ls kept before after)
    = true ->
    (* CR-someday mshinwell: [statics_free_of] and [heap_free_of] here, and
       in the three statements below that share them, leave out a static
       environment whose code or values, or a heap whose cells, mention a
       name in [unused], even where the verdict removes no binding. *)
    statics_free_of unused statics = true ->
    heap_free_of unused hp = true ->
    refines (State before [] [] statics hp rd)
      (State after [] [] statics hp rd).

(* The same, for [validate_unit_knowing]. *)
Definition validate_unit_knowing_sound_from_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (rounds : nat)
    (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    holds_from_imports
      (validate_unit_knowing rounds unused slots G Ls kept before after)
    = true ->
    statics_free_of unused statics = true ->
    heap_free_of unused hp = true ->
    refines (State before [] [] statics hp rd)
      (State after [] [] statics hp rd).

(* ======================================================================== *)
(* The verdict that removes static bindings from the head of the term after *)
(* ======================================================================== *)

(* Whether a verdict of [validate_unit] holds of the unit run from the
   static environment [statics]: the three of [holds_from_imports], and
   the one that removes static bindings from the head of the term after
   where [statics] binds none of the names that the groups at that head
   bind ([head_free_in]). That term is [after] normalised and tidied, as
   [validate_unit] computes it. The statements from a static environment
   in general also assume [statics_free_of] and [heap_free_of], which
   this test does not check. *)
Definition holds_from (statics : static_env) (rounds : nat)
    (kept : list code_id) (after : expr) (v : validation) : bool :=
  match v with
  | Same_up_to_bound_names | Same_once_normalised
  | Same_once_unused_statics_removed =>
    true
  | Same_once_head_statics_removed =>
    (* CR-someday mshinwell: [head_free_in] here rejects a unit whose head
       binds a name that [statics] binds, even where that binding is not
       removed. *)
    head_free_in statics
      (tidied_after rounds (normalise_after rounds kept after))
  (* CR-someday mshinwell: [Same_once_lifted] gives false here, so the
     statements from a static environment in general leave out the verdict
     that lifts. It is stated only from the imports
     ([validate_unit_sound_verdict_imports_statement]). *)
  | Same_once_lifted | Not_validated => false
  end.

(* A static environment that binds no name that a term binds
   ([static_names_free_in]) binds none that the groups at its head
   bind. *)
Definition static_names_free_in_head_statement : Prop :=
  ∀ (statics : static_env) (e : expr),
    static_names_free_in statics e = true -> head_free_in statics e = true.

(* A unit validated in one of the ways that [holds_from] accepts refines
   the unit it came from, each run from a static environment and a heap
   that pass [statics_free_of] and [heap_free_of]. *)
(* The premise on the heap is the one of
   [validate_unit_sound_from_statement] and of
   FlambdaUnusedHeadStaticsSpec.drop_head_statics_refines_from_statement. *)
Definition validate_unit_sound_head_from_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (rounds : nat)
    (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    holds_from statics rounds kept after
      (validate_unit rounds unused slots G Ls kept before after)
    = true ->
    statics_free_of unused statics = true ->
    heap_free_of unused hp = true ->
    refines (State before [] [] statics hp rd)
      (State after [] [] statics hp rd).

(* The same, for [validate_unit_knowing]. [holds_from] tests the term
   after that it gives [validate_unit]: the term after normalised with
   what is known of its names. *)
Definition validate_unit_knowing_sound_head_from_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (rounds : nat)
    (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    holds_from statics rounds kept
      (normalise_knowing (normalise_after_round kept) rounds after)
      (validate_unit_knowing rounds unused slots G Ls kept before after)
    = true ->
    statics_free_of unused statics = true ->
    heap_free_of unused hp = true ->
    refines (State before [] [] statics hp rd)
      (State after [] [] statics hp rd).

(* The two statements above at the static environment of the imports.
   There the verdict that removes static bindings from the head of the
   term after requires that the groups at that head bind no imported
   symbol. *)
Definition validate_unit_sound_head_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    holds_from (imports_statics imports) rounds kept after
      (validate_unit rounds unused slots G Ls kept before after)
    = true ->
    unit_refines imports before after.

Definition validate_unit_knowing_sound_head_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    holds_from (imports_statics imports) rounds kept
      (normalise_knowing (normalise_after_round kept) rounds after)
      (validate_unit_knowing rounds unused slots G Ls kept before after)
    = true ->
    unit_refines imports before after.

(* ======================================================================== *)
(* The verdict that lifts                                                   *)
(* ======================================================================== *)

(* Where a step of [with_lifting] gives a term, whether the static
   environment binds no name that the term binds ([static_names_free_in]):
   the premise of the law from the imports of each of the four
   liftings. *)
Definition made_free_in (statics : static_env) (made : option expr) : bool :=
  match made with
  | Some e' => static_names_free_in statics e'
  | None => true
  end.

(* For a lifting with a nonempty list of tables, whether the static
   environment binds none of the names that the groups at the head of the
   result of [add_head_tables] bind, even where that step returns its
   input unchanged: the premise of
   FlambdaUnusedHeadStaticsSpec.add_head_tables_refines_imports_statement.
   [with_lifting] copies code after this step. *)
Definition tables_free_in (statics : static_env) (L : lifting) (e : expr)
    : bool :=
  match tables_put L with
  | [] => true
  | _ :: _ => head_free_in statics (add_head_tables (tables_put L) e)
  end.

(* [made_free_in] of each of the four liftings of [with_lifting L e], and
   [tables_free_in], on the terms that [with_lifting] computes. The copies
   of code that end [with_lifting] need no test
   (FlambdaCopyCodeSpec.with_copies_refines_imports_statement). *)
Definition lifting_free_in (statics : static_env) (L : lifting) (e : expr)
    : bool :=
  let to_head := lift_to_head_unit (lifting_unit L) (lifted_to_head L) e in
  let e :=
    match to_head with
    | Some e' => e'
    | None => e
    end
  in
  let from_code :=
    lift_from_code_unit (lifting_unit L) (lifted_out_of_code L) e
  in
  let e :=
    match from_code with
    | Some e' => e'
    | None => e
    end
  in
  let where_bound := lift_unit L e in
  let e :=
    match where_bound with
    | Some e' => e'
    | None => e
    end
  in
  let around :=
    lift_around_unit (lifting_unit L) (lifted_around L) (groups_put L) e
  in
  let e :=
    match around with
    | Some e' => e'
    | None => e
    end
  in
  made_free_in statics to_head
  && made_free_in statics from_code
  && made_free_in statics where_bound
  && made_free_in statics around
  && tables_free_in statics L e.

(* Whether, in each round of [normalise_lifted] where [fold_known_unit]
   gives a term, the static environment binds no name that the term given
   to [fold_known_unit] binds: the premise of
   FlambdaKnownSymbolsSpec.fold_known_unit_refines_imports_statement. The
   terms are those of [normalise_lifted_round], and the test stops where
   [iterate] stops: when the rounds run out, or when [expr_eqb [] []]
   accepts the input and the result of a round. *)
Fixpoint known_free_in (statics : static_env) (rounds : nat)
    (avoid : list continuation) (kept : list code_id) (e : expr) : bool :=
  match rounds with
  | O => true
  | S rounds =>
    let given :=
      use_known_closures (normalise_before_round_avoiding avoid kept e)
    in
    let rest (e' : expr) : bool :=
      if expr_eqb [] [] e e' then true
      else known_free_in statics rounds avoid kept e'
    in
    match fold_known_unit given with
    | Some folded =>
      static_names_free_in statics given
      && rest (share_static_reads (read_known_slots folded))
    | None => rest (share_static_reads (read_known_slots given))
    end
  end.

(* [known_free_in] of the rounds of [normalise_lifted rounds avoid kept e]:
   those before the rewrites that Simplify makes from the types, and those
   after. *)
Definition normalise_lifted_free_in (statics : static_env) (rounds : nat)
    (avoid : list continuation) (kept : list code_id) (e : expr) : bool :=
  let e := iterate rounds first_phase_round e in
  known_free_in statics rounds avoid kept e
  && known_free_in statics rounds avoid kept
       (guard_scope FlambdaSimplifyCarriedSpec.simplify_by_types_carried
          (iterate rounds (normalise_lifted_round avoid kept) e)).

(* [known_free_in] of the rounds of
   FlambdaValidateSpec.normalise_lifted_calling: in each round,
   [known_free_in] of one round on the term that the round is given. The
   step that follows the round where [calling] is set needs no test, as it
   is a refinement under all environments. With [calling] unset this is
   [known_free_in] ([known_calling_free_in_unset_statement]). *)
Fixpoint known_calling_free_in (statics : static_env) (calling : bool)
    (rounds : nat) (avoid : list continuation) (kept : list code_id)
    (e : expr) : bool :=
  match rounds with
  | O => true
  | S rounds =>
    known_free_in statics 1 avoid kept e
    && (let e' := normalise_lifted_round_calling calling avoid kept e in
        if expr_eqb [] [] e e' then true
        else known_calling_free_in statics calling rounds avoid kept e')
  end.

Definition known_calling_free_in_unset_statement : Prop :=
  ∀ (statics : static_env) (rounds : nat) (avoid : list continuation)
    (kept : list code_id) (e : expr),
    known_calling_free_in statics false rounds avoid kept e
    = known_free_in statics rounds avoid kept e.

(* [normalise_lifted_free_in] for
   [normalise_lifted_calling calling rounds avoid kept e]. With [calling]
   unset it is [normalise_lifted_free_in]
   ([normalise_lifted_calling_free_in_unset_statement]). *)
Definition normalise_lifted_calling_free_in (statics : static_env)
    (calling : bool) (rounds : nat) (avoid : list continuation)
    (kept : list code_id) (e : expr) : bool :=
  let e := iterate rounds first_phase_round e in
  known_calling_free_in statics calling rounds avoid kept e
  && known_calling_free_in statics calling rounds avoid kept
       (guard_scope FlambdaSimplifyCarriedSpec.simplify_by_types_carried
          (iterate rounds (normalise_lifted_round_calling calling avoid kept)
             e)).

Definition normalise_lifted_calling_free_in_unset_statement : Prop :=
  ∀ (statics : static_env) (rounds : nat) (avoid : list continuation)
    (kept : list code_id) (e : expr),
    normalise_lifted_calling_free_in statics false rounds avoid kept e
    = normalise_lifted_free_in statics rounds avoid kept e.

(* [known_free_in] of the rounds of FlambdaValidateSpec.normalise_lifted_own,
   as in [known_calling_free_in]. The step that ends the round where [own]
   is set (FlambdaSlotsThroughSpec.know_own_closures_through) needs no
   test, as its law from the imports has no premise. With [own] unset this
   is [known_calling_free_in] ([known_own_free_in_unset_statement]). *)
Fixpoint known_own_free_in (statics : static_env) (calling own : bool)
    (rounds : nat) (avoid : list continuation) (kept : list code_id)
    (e : expr) : bool :=
  match rounds with
  | O => true
  | S rounds =>
    known_free_in statics 1 avoid kept e
    && (let e' := normalise_lifted_round_own calling own avoid kept e in
        if expr_eqb [] [] e e' then true
        else known_own_free_in statics calling own rounds avoid kept e')
  end.

Definition known_own_free_in_unset_statement : Prop :=
  ∀ (statics : static_env) (calling : bool) (rounds : nat)
    (avoid : list continuation) (kept : list code_id) (e : expr),
    known_own_free_in statics calling false rounds avoid kept e
    = known_calling_free_in statics calling rounds avoid kept e.

(* [normalise_lifted_free_in] for
   [normalise_lifted_own calling own rounds avoid kept e]. With [own]
   unset it is [normalise_lifted_calling_free_in]
   ([normalise_lifted_own_free_in_unset_statement]). *)
Definition normalise_lifted_own_free_in (statics : static_env)
    (calling own : bool) (rounds : nat) (avoid : list continuation)
    (kept : list code_id) (e : expr) : bool :=
  let e := iterate rounds first_phase_round e in
  known_own_free_in statics calling own rounds avoid kept e
  && known_own_free_in statics calling own rounds avoid kept
       (guard_scope FlambdaSimplifyCarriedSpec.simplify_by_types_carried
          (iterate rounds (normalise_lifted_round_own calling own avoid kept)
             e)).

Definition normalise_lifted_own_free_in_unset_statement : Prop :=
  ∀ (statics : static_env) (calling : bool) (rounds : nat)
    (avoid : list continuation) (kept : list code_id) (e : expr),
    normalise_lifted_own_free_in statics calling false rounds avoid kept e
    = normalise_lifted_calling_free_in statics calling rounds avoid kept e.

(* The test of [known_free_in] in each round of
   FlambdaValidateSpec.demote_and_tidy_known that uses what the unit binds
   its symbols to. The terms are those of [demote_and_tidy_known_round],
   with [inner] the number of rounds that it gives [demote_and_tidy], and
   the test stops where [iterate] stops. *)
Fixpoint tidy_known_free_in (statics : static_env) (inner rounds : nat)
    (e : expr) : bool :=
  match rounds with
  | O => true
  | S rounds =>
    let given := use_known_closures e in
    let rest (e' : expr) : bool :=
      if expr_eqb [] [] e e' then true
      else tidy_known_free_in statics inner rounds e'
    in
    match fold_known_unit given with
    | Some folded =>
      static_names_free_in statics given
      && rest
           (demote_and_tidy inner
              (share_static_reads (read_known_slots folded)))
    | None =>
      rest
        (demote_and_tidy inner (share_static_reads (read_known_slots given)))
    end
  end.

Definition demote_and_tidy_known_free_in (statics : static_env)
    (rounds : nat) (e : expr) : bool :=
  tidy_known_free_in statics rounds rounds (demote_and_tidy rounds e).

(* For each lifting, in the order in which [lifted_in_turn] applies them,
   the test of the lifting ([lifting_free_in]) and that of the
   normalisation that follows it ([normalise_lifted_own_free_in]). After
   the last, [demote_and_tidy_known_free_in], on the term with its
   known value slots read with every symbol in scope
   (FlambdaKnownSlotsSpec.read_known_slots_anywhere, which needs no test,
   as its law from the imports has no premise). *)
Fixpoint lifted_free_in (statics : static_env) (rounds : nat)
    (avoid : list continuation) (Ls : list lifting) (kept : list code_id)
    (e : expr) : bool :=
  match Ls with
  | [] =>
    demote_and_tidy_known_free_in statics rounds (read_known_slots_anywhere e)
  | L :: Ls =>
    lifting_free_in statics L e
    && normalise_lifted_own_free_in statics (made_closures_called L)
         (own_closures_known L) rounds avoid kept (with_lifting L e)
    && lifted_free_in statics rounds avoid Ls kept
         (normalise_lifted_own (made_closures_called L)
            (own_closures_known L) rounds avoid kept (with_lifting L e))
  end.

(* Where [Ls] starts with [L] and [hoist_statics (lifting_unit L) e]
   returns a term, whether the static environment binds no name that [e]
   binds: the premise of
   FlambdaHoistStaticsSpec.hoist_statics_equivalent_imports_statement. *)
Definition statics_first_free_in (statics : static_env) (Ls : list lifting)
    (e : expr) : bool :=
  match Ls with
  | [] => true
  | L :: _ =>
    match hoist_statics (lifting_unit L) e with
    | Some _ => static_names_free_in statics e
    | None => true
    end
  end.

(* Where [drop_head_statics D e] gives a term (its checks pass, whether or
   not a binding goes), whether the static environment binds none of the
   names that the groups at the head of [e] bind: the premise of
   FlambdaUnusedHeadStaticsSpec.drop_head_statics_refines_from_statement. *)
Definition head_removal_free_in (statics : static_env) (D : dropped)
    (e : expr) : bool :=
  match drop_head_statics D e with
  | Some _ => head_free_in statics e
  | None => true
  end.

(* A sufficient condition for the verdict [Same_once_lifted] to hold of
   the unit run from its imports, with [statics] the static environment
   of the imports. On the terms that [validate_unit] compares, computed
   again, it asks [head_removal_free_in] of the term after and [lifted_free_in]
   of the term before. Where the verdict comes from the second comparison
   of lifted terms, it also asks [statics_first_free_in] of both terms
   that the second compares. The other passes of the validation of a
   lifted term need no test: their laws from the imports have no premise,
   or they are refinements under all environments. *)
(* CR-someday mshinwell: [lifted_holds_from] is sufficient, not necessary:
   it rejects some units validated by lifting that may still refine the
   unit they came from, run from its imports. *)
Definition lifted_holds_from (statics : static_env) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr) : bool :=
  let before :=
    loopify_unit G (cut_returns [] (demote_full_stub_calls before))
  in
  let tidied := tidied_after rounds (normalise_after rounds kept after) in
  let taken := negb (keeps_a_return tidied) in
  let after := without_head_statics unused tidied in
  let lifted :=
    without_statics unused
      (without_slots slots
         (tidied_before rounds
            (with_returns taken
               (lifted_in_turn rounds (unit_continuations Ls) Ls kept
                  before))))
  in
  head_removal_free_in statics unused tidied
  && lifted_free_in statics rounds (unit_continuations Ls) Ls kept before
  && (expr_says_at_least [] []
        (order_statics_as (float_code (with_code_first after))
           (float_code lifted))
        (float_code (with_code_first after))
      || statics_first_free_in statics Ls after
         && statics_first_free_in statics Ls lifted).

(* The check of a verdict [v], with [statics] the static environment of
   the imports in the statements below: [lifted_holds_from] for the
   verdict that lifts, [holds_from] for the others. [v] is to be the
   verdict that [validate_unit] gives on the same arguments; the function
   does not compute it. *)
Definition verdict_holds_from (statics : static_env) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr)
    (v : validation) : bool :=
  match v with
  | Same_once_lifted =>
    lifted_holds_from statics rounds unused slots G Ls kept before after
  | Same_up_to_bound_names | Same_once_normalised
  | Same_once_unused_statics_removed | Same_once_head_statics_removed
  | Not_validated =>
    holds_from statics rounds kept after v
  end.

(* The same for a verdict of [validate_unit_knowing], on its arguments:
   the test is of the two terms that it gives [validate_unit]. *)
Definition verdict_knowing_holds_from (statics : static_env) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr)
    (v : validation) : bool :=
  verdict_holds_from statics rounds unused slots G Ls kept
    (normalise_knowing
       (normalise_before_round_avoiding
          (unit_continuations Ls ++ map snd G) kept)
       rounds before)
    (normalise_knowing (normalise_after_round kept) rounds after)
    v.

(* A unit whose verdict [verdict_holds_from] accepts at the static
   environment of its imports refines the unit it came from, each run on
   its own from those imports. *)
(* CR-someday mshinwell: [validate_unit_sound_verdict_imports_statement] is
   about [step] (FlambdaSemanticsSpec.v), which executes no trap action. No
   statement in validation/ combines it with [stack_agrees_from_statement]
   (FlambdaTrapSpec.v) to give refinement on the machine with a stack. *)
Definition validate_unit_sound_verdict_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G Ls
      kept before after
      (validate_unit rounds unused slots G Ls kept before after)
    = true ->
    unit_refines imports before after.

(* The same, for [validate_unit_knowing]. *)
Definition validate_unit_knowing_sound_verdict_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    verdict_knowing_holds_from (imports_statics imports) rounds unused slots
      G Ls kept before after
      (validate_unit_knowing rounds unused slots G Ls kept before after)
    = true ->
    unit_refines imports before after.
