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

(* A direct call may use a closure of a newer version of the code it names.
   On a machine that is given a code age relation, under the premises of
   [direct_call_newer_version_refines_statement], the call that names the
   newer version refines the call.

   The machine is [step_aged age_of], a second machine beside [step],
   where [age_of] gives each static environment a code age relation. It
   is [step] except at a direct call that has a callee: there the callee
   must be a closure of the code named or of a newer version of it, and
   the call goes by the code named. [step_aged_extends_statement] says
   that where the result of [step] is not [Undefined], the machine has
   the same result, and [step_aged_empty_statement] that with the empty
   relation it is [step]. Hence every behaviour other than going wrong
   that a state has on [step], it has on the machine
   ([behaves_aged_extends_statement]). The rest of the model is of
   [step]; three of its statements do not hold on this machine as they
   stand (the last section). No statement outside this file and
   FlambdaCodeVersionsSpec.v is of this machine.

   The replacement in the form in which Simplify makes it is to be read
   against [simplify_direct_function_call] of
   middle_end/flambda2/simplify/simplify_apply_expr.ml. The README.md of
   middle_end/flambda2/rocq/ explains the terms machine, behaviour and
   refinement; the section "FlambdaCodeAgeCallsSpec.v" of README.md in
   this folder gives the whole account. *)

From Stdlib Require Import PArith ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaStubCallsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaCodeAgeRelation FlambdaCodeAgeRelationSpec.
Import ListNotations.

(* ======================================================================== *)
(* Runs, behaviours and refinement, of a machine given by its step          *)
(* ======================================================================== *)

(* [run], [behaves] and [refines] of FlambdaSemanticsSpec.v, word for
   word, with the step of the machine a parameter [machine_step]. *)
Section Machine.

Variable machine_step : state -> step_result.

Fixpoint run_by (fuel : nat) (s : state) : step_result :=
  match fuel with
  | O => Step s
  | S fuel =>
    match machine_step s with
    | Step s' => run_by fuel s'
    | result => result
    end
  end.

Definition behaves_by (s : state) (b : behaviour) : Prop :=
  match b with
  | Exits k vs hp =>
    ∃ (fuel : nat) (rd : read_record), run_by fuel s = Exit k vs hp rd
  | Goes_wrong => ∃ fuel : nat, run_by fuel s = Undefined
  | Diverges => ∀ fuel : nat, ∃ s' : state, run_by fuel s = Step s'
  end.

Definition refines_by (source target : state) : Prop :=
  (∀ (k : continuation) (vs : list value) (hp : heap),
    behaves_by source (Exits k vs hp) -> behaves_by target (Exits k vs hp))
  ∧ (∀ b : behaviour,
      b <> Diverges ->
      behaves_by target b ->
      behaves_by source b ∨ behaves_by source Goes_wrong).

(* Refinement of the results of two steps: the first is undefined; or
   both are states and the second refines the first; or both are exits
   by the same continuation with the same values and heap. Exits are
   compared as [refines] compares them (decision D40); the read records
   are not compared, as a behaviour has none. *)
Definition result_refines_by (source target : step_result) : Prop :=
  match source, target with
  | Undefined, _ => True
  | Step s, Step s' => refines_by s s'
  | Exit k vs hp _, Exit k' vs' hp' _ => k = k' ∧ vs = vs' ∧ hp = hp'
  | Step _, (Exit _ _ _ _ | Undefined) => False
  | Exit _ _ _ _, (Step _ | Undefined) => False
  end.

End Machine.

(* At [step], [run_by] is [run] and [refines_by] is [refines]. *)
Definition run_by_step_statement : Prop :=
  ∀ (fuel : nat) (s : state), run_by step fuel s = run fuel s.

Definition refines_by_step_statement : Prop :=
  ∀ source target : state,
    refines_by step source target <-> refines source target.

(* ======================================================================== *)
(* The machine that is given a code age relation                            *)
(* ======================================================================== *)

(* The shape of a direct call that names [named], of the callee [closure],
   under [rel]; [None] where the call is undefined. The callee must be a
   closure of the code named or of a newer version of it, and the code
   named must be bound; that code gives the arguments and the shape of the
   call ([arguments_for_code], [shape_of_code_call]). *)
(* CR mshinwell: a direct call of a closure whose code is not the code
   named, nor a newer version of it in the relation, is undefined here,
   as it is on [step] (discrepancy C0-1). The backend would run the
   code named with that closure. That test is not what Simplify
   computes: Simplify has the code id that the type of the callee
   gives, and not the code of the closure. Where neither that code id
   nor the code named is a newer version of the other, and the
   relation says so, [meet_set] of the two answers [Bottom], and
   Simplify makes the call [Invalid] (simplify/simplify_apply_expr.ml,
   [simplify_direct_function_call]): it takes such a call for one that
   cannot be reached. But where the code id of the type is an older
   version of the code named, the two are comparable: [meet_set]
   answers the code named, and Simplify keeps the call, though the
   type allows a closure of the older code, of which the call is
   undefined here; and where a relation is missing [meet_set] may
   answer both code ids. So that a direct call is undefined wherever
   its callee is not a closure of the code named or of a newer version
   of it is a choice of this machine, which the answer [Bottom]
   supports in the first case only. Is that restriction the one
   intended: in particular, is a direct call undefined where its
   callee is a closure of an older version of the code named?
   And a direct call is defined here where the code of
   its callee is not bound, if the code named is bound and the callee
   is a closure of a newer version of it: only the code named is
   looked up. May the code of a closure that a run holds be deleted,
   so that such a call is to have a meaning? (For a call of unknown
   arity the model says no, on trust: decision D20.) *)
Definition shape_of_aged_direct_call (rel : Code_age_relation.t)
    (statics : static_env) (closure : value) (named : code_id)
    (vs : list value) (args_arity return_arity : arity)
    : option call_shape :=
  match closure_of statics closure with
  | Some (called, _) =>
    if same_or_newer_b rel called named
    then
      match lookup named (static_code statics) with
      | Some c =>
        let* '(vs', args_arity') :=
          arguments_for_code statics c vs args_arity
        in
        shape_of_code_call closure c vs' args_arity' return_arity
      | None => None
      end
    else None
  | None => None
  end.

(* The step of the machine. It is [step] except at a direct call that
   has a callee: there the call has the shape that
   [shape_of_aged_direct_call] gives, and runs as every call does
   ([run_call]). A direct call with no callee goes by [step]. *)
Definition step_aged (age_of : static_env -> Code_age_relation.t)
    (s : state) : step_result :=
  match s with
  | State (Apply ap) vars conts statics hp rd =>
    match ap_callee ap, ap_call_kind ap with
    | Some callee_simple, Direct named =>
      match
        eval_simple vars callee_simple, eval_simples vars (ap_args ap),
        eval_simples vars (exn_extra_simples ap)
      with
      | Some callee, Some vs, Some extra =>
        let return_to := resolve (ap_continuation ap) conts in
        run_call
          (fun partial => apply_cont_value return_to [partial] statics hp rd)
          (shape_of_aged_direct_call (age_of statics) statics callee named
             vs (ap_args_arity ap) (ap_return_arity ap))
          (ap_return_arity ap) return_to
          (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
          statics hp rd
      | _, _, _ => Undefined
      end
    | None, _ | _, (Indirect_unknown_arity | Indirect_known_arity _) => step s
    end
  | _ => step s
  end.

(* These are the runs, behaviours and refinement of this machine. *)
Definition run_aged (age_of : static_env -> Code_age_relation.t)
    : nat -> state -> step_result :=
  run_by (step_aged age_of).

Definition behaves_aged (age_of : static_env -> Code_age_relation.t)
    : state -> behaviour -> Prop :=
  behaves_by (step_aged age_of).

Definition refines_aged (age_of : static_env -> Code_age_relation.t)
    : state -> state -> Prop :=
  refines_by (step_aged age_of).

Definition result_refines_aged (age_of : static_env -> Code_age_relation.t)
    : step_result -> step_result -> Prop :=
  result_refines_by (step_aged age_of).

(* Wherever the result of [step] is not [Undefined], the machine has the
   same result; and with the empty relation the machine is [step]. *)
Definition step_aged_extends_statement : Prop :=
  ∀ (age_of : static_env -> Code_age_relation.t) (s : state),
    step s <> Undefined -> step_aged age_of s = step s.

Definition step_aged_empty_statement : Prop :=
  ∀ s : state, step_aged (fun _ => Code_age_relation.empty) s = step s.

(* Every behaviour other than going wrong that a state has on [step], it
   has on the machine. *)
Definition behaves_aged_extends_statement : Prop :=
  ∀ (age_of : static_env -> Code_age_relation.t) (s : state) (b : behaviour),
    b <> Goes_wrong -> behaves s b -> behaves_aged age_of s b.

(* ======================================================================== *)
(* A relation that is sound for a closure                                   *)
(* ======================================================================== *)

(* [v] is a closure of the code [id] or of a newer version of it. *)
Definition closure_at_least (rel : Code_age_relation.t)
    (statics : static_env) (v : value) (id : code_id) : Prop :=
  ∃ (called : code_id) (slots : list (value_slot * value)),
    closure_of statics v = Some (called, slots)
    ∧ same_or_newer rel called id.

(* For [v] under [statics], [c'] has the parameter and result arities and
   [is_tupled] of [c]. Its full call refines that of [c] under [age_of], for
   all arguments, call arities, continuations, heaps and read records. *)
(* CR mshinwell: does a newer version of code always have the arity of
   the parameters, the arity of the results and [is_tupled] of the code
   that it is a newer version of? Simplify makes the new code of a
   function with the [params_arity] and the [is_tupled] of the old
   (simplify/simplify_set_of_closures.ml, [simplify_function0]). If
   another pass may change them and still say [newer_version_of], a
   direct call that names the older code and one that names the newer
   are not the same call, and this hypothesis is too strong. *)
Definition code_refines_for (age_of : static_env -> Code_age_relation.t)
    (statics : static_env) (v : value) (c c' : code) : Prop :=
  code_params_arity c' = code_params_arity c
  ∧ code_result_arity c' = code_result_arity c
  ∧ code_is_tupled c' = code_is_tupled c
  ∧ ∀ (vs : list value) (args_arity return_arity : arity)
      (return_to exn_to : cont_value) (hp : heap) (rd : read_record),
      result_refines_aged age_of
        (call_code v c vs args_arity return_arity return_to exn_to statics hp
           rd)
        (call_code v c' vs args_arity return_arity return_to exn_to statics
           hp rd).

(* The relation is sound for the closure [v]: wherever [v] is a closure
   of a code or of a newer version of it, that code refines its older
   version for [v] ([code_refines_for]), where both are bound. *)
Definition sound_for (age_of : static_env -> Code_age_relation.t)
    (statics : static_env) (v : value) : Prop :=
  ∀ (newer older : code_id) (c c' : code),
    closure_at_least (age_of statics) statics v newer ->
    Code_age_relation.get_older_version_of (age_of statics) newer
    = Some older ->
    lookup older (static_code statics) = Some c ->
    lookup newer (static_code statics) = Some c' ->
    code_refines_for age_of statics v c c'.

(* Every code id that is [newer] or older than it, and [older] or newer
   than it, is bound. *)
Definition versions_bound (rel : Code_age_relation.t)
    (statics : static_env) (newer older : code_id) : Prop :=
  ∀ id : code_id,
    same_or_newer rel newer id ->
    same_or_newer rel id older ->
    (* CR-someday mshinwell: This leaves out calls where a version between
       [newer] and [older] is not bound, though the machine looks up only
       the code that a call names (semantics/README.md). *)
    ∃ c : code, lookup id (static_code statics) = Some c.

(* [Apply_expr.with_call_kind]: the same call, of another kind. *)
Definition with_call_kind (ap : apply_expr) (kind : call_kind)
    : apply_expr :=
  Apply_expr (ap_callee ap) kind (ap_args ap) (ap_continuation ap)
    (ap_exn_continuation ap) (ap_exn_extra_args ap) (ap_args_arity ap)
    (ap_return_arity ap).

(* ======================================================================== *)
(* A direct call may use a closure of a newer version                       *)
(* ======================================================================== *)

(* The statement assumes that a direct call names [named], that its
   callee is a closure of [newer] or of a newer version, that [newer] is
   [named] or a newer version of it, [versions_bound] and [sound_for].
   Then the call that names [newer] refines the call. *)
Definition direct_call_newer_version_refines_statement : Prop :=
  ∀ (age_of : static_env -> Code_age_relation.t) (ap : apply_expr)
    (named newer : code_id) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) (callee : value),
    ap_call_kind ap = Direct named ->
    eval_callee vars ap = Some callee ->
    closure_at_least (age_of statics) statics callee newer ->
    same_or_newer (age_of statics) newer named ->
    versions_bound (age_of statics) statics newer named ->
    sound_for age_of statics callee ->
    refines_aged age_of (State (Apply ap) vars conts statics hp rd)
      (State (Apply (with_call_kind ap (Direct newer))) vars conts statics hp
         rd).

(* Simplify meets the sets of one code id of the call and of the type of
   the callee; if it finds the metadata of the one code id [met] of the
   answer, the call names [met]. The callee is assumed to be a closure of
   [from_type], the code id of the type, or of a newer version of it. *)
Definition direct_call_meet_set_refines_statement : Prop :=
  ∀ (age_of : static_env -> Code_age_relation.t) (steps : nat)
    (ap : apply_expr) (named from_type met : code_id) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record)
    (callee : value),
    length (age_of statics) < steps ->
    (* CR-someday mshinwell: This leaves out meets across compilation
       units, and the cases where Simplify names the code id of the type:
       the meet answers several code ids, or no metadata is found for
       the one it answers. *)
    meet_set_in_unit steps (age_of statics) [named] [from_type]
    = Some (Or_bottom.Ok [met]) ->
    ap_call_kind ap = Direct named ->
    eval_callee vars ap = Some callee ->
    closure_at_least (age_of statics) statics callee from_type ->
    versions_bound (age_of statics) statics met named ->
    sound_for age_of statics callee ->
    refines_aged age_of (State (Apply ap) vars conts statics hp rd)
      (State (Apply (with_call_kind ap (Direct met))) vars conts statics hp
         rd).

(* Where the answer is [Bottom], the call is undefined on the machine,
   so anything refines it: Simplify puts [Invalid] in its place. *)
Definition direct_call_meet_set_bottom_statement : Prop :=
  ∀ (age_of : static_env -> Code_age_relation.t) (steps : nat)
    (ap : apply_expr) (named from_type : code_id) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record)
    (callee : value),
    length (age_of statics) < steps ->
    meet_set_in_unit steps (age_of statics) [named] [from_type]
    = Some Or_bottom.Bottom ->
    ap_call_kind ap = Direct named ->
    eval_callee vars ap = Some callee ->
    closure_at_least (age_of statics) statics callee from_type ->
    step_aged age_of (State (Apply ap) vars conts statics hp rd) = Undefined.

(* ======================================================================== *)
(* Two units                                                                *)
(* ======================================================================== *)

Section Examples.

Let x : variable := 1%positive.
Let my_closure : variable := 2%positive.
Let callee : variable := 3%positive.
Let ret : continuation := 1%positive.
Let exn : continuation := 2%positive.
Let original : code_id := 1%positive.
Let version_one : code_id := 2%positive.
Let version_two : code_id := 3%positive.

(* Code of one parameter that returns the simple given. *)
Definition age_example_code (result : simple) : code :=
  Code [x] my_closure ret exn
    (make_code_metadata [Singleton Value] [Singleton Value])
    (Apply_cont (Apply_cont_expr ret [result] None)).

(* A call of the variable [callee], of the kind given, with one
   argument. *)
Definition age_example_call (kind : call_kind) : apply_expr :=
  Apply_expr (Some (Var callee)) kind [Const (Tagged_immediate 5)] ret exn []
    [Singleton Value] [Singleton Value].

(* The state in which that call is made, of a closure of [version_one],
   under the code given. *)
Definition age_example_state (code : list (code_id * code))
    (kind : call_kind) : state :=
  State (Apply (age_example_call kind))
    [(callee, Value_closure version_one [])]
    [(ret, Outer ret); (exn, Outer exn)]
    {| static_code := code; static_values := [] |}
    empty_heap no_reads.

(* [version_one] and [version_two] are two newer versions of
   [original]. *)
Definition age_example_relation : Code_age_relation.t :=
  Code_age_relation.add
    (Code_age_relation.add Code_age_relation.empty version_one original)
    version_two original.

(* The three code ids are bound to one code, which returns its
   argument. *)
Definition age_example_same_code : list (code_id * code) :=
  [(original, age_example_code (Var x));
   (version_one, age_example_code (Var x));
   (version_two, age_example_code (Var x))].

(* The direct call that names [original], of the closure of
   [version_one], has no step on [step]; the machine runs it, and it
   exits with the argument, as the call that names [version_one] does. *)
Definition direct_call_older_code_example_statement : Prop :=
  let age_of := fun _ : static_env => age_example_relation in
  let exit :=
    Exit ret [Value_const (Tagged_immediate 5)] empty_heap no_reads
  in
  step (age_example_state age_example_same_code (Direct original))
  = Undefined
  ∧ run_aged age_of 2
      (age_example_state age_example_same_code (Direct original))
    = exit
  ∧ run_aged age_of 2
      (age_example_state age_example_same_code (Direct version_one))
    = exit.

(* The condition on the closure cannot be dropped. [version_two] is a
   newer version of [original], the three are bound, and the relation is
   sound for the closure; but the closure is of [version_one], which is
   neither [version_two] nor a newer version of it, and the call that
   names [version_two] does not refine the call that names [original]. *)
Definition direct_call_other_version_statement : Prop :=
  let age_of := fun _ : static_env => age_example_relation in
  let statics :=
    {| static_code := age_example_same_code; static_values := [] |}
  in
  same_or_newer age_example_relation version_two original
  ∧ versions_bound age_example_relation statics version_two original
  ∧ sound_for age_of statics (Value_closure version_one [])
  ∧ ~ refines_aged age_of
        (age_example_state age_example_same_code (Direct original))
        (age_example_state age_example_same_code (Direct version_two)).

(* [version_one] is a newer version of [original], and the two codes
   differ: the older returns 0 and the newer returns 1. The relation is
   not sound. *)
Definition age_example_unsound_relation : Code_age_relation.t :=
  Code_age_relation.add Code_age_relation.empty version_one original.

Definition age_example_other_code : list (code_id * code) :=
  [(original, age_example_code (Const (Tagged_immediate 0)));
   (version_one, age_example_code (Const (Tagged_immediate 1)))].

(* The code named runs: the direct call that names [original], of the
   closure of [version_one], exits with 0, and the indirect call of the
   same closure exits with 1. *)
Definition direct_call_runs_code_named_statement : Prop :=
  let age_of := fun _ : static_env => age_example_unsound_relation in
  run_aged age_of 2
    (age_example_state age_example_other_code (Direct original))
  = Exit ret [Value_const (Tagged_immediate 0)] empty_heap no_reads
  ∧ run_aged age_of 2
      (age_example_state age_example_other_code Indirect_unknown_arity)
    = Exit ret [Value_const (Tagged_immediate 1)] empty_heap no_reads.

End Examples.

(* ======================================================================== *)
(* Three statements of FlambdaStubCallsSpec.v, on the second machine        *)
(* ======================================================================== *)

(* [demote_call_step_statement], [demote_calls_refines_statement] and
   [demote_full_call_step_statement] of FlambdaStubCallsSpec.v do not hold
   on this machine: in the unit of [direct_call_runs_code_named_statement]
   the direct call and the call made indirect exit with different values. *)
Definition demote_call_step_aged_fails_statement : Prop :=
  ~ (∀ (age_of : static_env -> Code_age_relation.t) (ids : list code_id)
       (ap : apply_expr) (vars : env) (conts : cont_env)
       (statics : static_env) (hp : heap) (rd : read_record),
       step_aged age_of (State (Apply ap) vars conts statics hp rd)
       <> Undefined ->
       step_aged age_of
         (State (Apply (demote_call ids ap)) vars conts statics hp rd)
       = step_aged age_of (State (Apply ap) vars conts statics hp rd)).

Definition demote_calls_refines_aged_fails_statement : Prop :=
  ~ (∀ (age_of : static_env -> Code_age_relation.t) (ids : list code_id)
       (e : expr) (vars : env) (conts : cont_env) (statics : static_env)
       (hp : heap) (rd : read_record),
       refines_aged age_of (State e vars conts statics hp rd)
         (State (demote_calls ids e) vars conts statics hp rd)).

Definition demote_full_call_step_aged_fails_statement : Prop :=
  ~ (∀ (age_of : static_env -> Code_age_relation.t)
       (known : list (code_id * code)) (ap : apply_expr) (vars : env)
       (conts : cont_env) (statics : static_env) (hp : heap)
       (rd : read_record),
       statics_know_signatures known statics ->
       step_aged age_of (State (Apply ap) vars conts statics hp rd)
       <> Undefined ->
       step_aged age_of
         (State (Apply (demote_full_call known ap)) vars conts statics hp rd)
       = step_aged age_of (State (Apply ap) vars conts statics hp rd)).
