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

(* A copy of code for static sets of closures: a normalisation that refines.

   This file is to be reviewed: [copy_static_code] and what it is made
   of, against what Simplify does (below); the check; and the
   statements, the last two of which are the rewrite computed on a
   small unit whose code is copied twice. [copy_static_code] is
   extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, on the term before, with
   each lifting (FlambdaValidateSpec.with_lifting).

   For each function of a set that it simplifies, Simplify can make a new
   code id ([Code_id.rename]) and simplify the code with what it knows of
   the value slots where the set is
   (simplify/simplify_set_of_closures_context.ml,
   [compute_old_to_new_code_ids_all_sets]; simplify/simplify_set_of_closures.ml,
   [simplify_function]). It can make two versions of one code, where the set
   is in a function body and in an inlined copy of that body.

   When the check [copy_ok] passes, [copy_static_code ids symbols e]
   follows each binding of code whose id [ids] pairs with a new one by a
   binding of the same code under the new id, and the static sets of
   closures bound to [symbols] use the new ids. A direct call of copied
   code whose callee is a variable or a constant becomes indirect, since
   in a copy a call through [my_closure] would name the wrong code.

   The rewrite refines the unit whatever [ids] and [symbols] are. Only
   static sets get the copies: a symbol is the same value in both runs,
   where a closure that a [Let] makes is a value that holds its code ids.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   normalisation, refinement and observer. The proofs are in
   FlambdaCopyCodeProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaUnusedStaticsSpec
  FlambdaImportsSpec FlambdaObserversSpec.
Import ListNotations.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* The new id that [ids] pairs with [id], or [id] itself if there is
   none. *)
Definition copy_of (ids : list (code_id * code_id)) (id : code_id)
    : code_id :=
  match lookup id ids with
  | Some id' => id'
  | None => id
  end.

(* The functions of a set, each with the copy of its code. *)
Definition copy_decls (ids : list (code_id * code_id))
    (function_decls : list (function_slot * code_id))
    : list (function_slot * code_id) :=
  map (fun decl => (fst decl, copy_of ids (snd decl))) function_decls.

(* A static set of closures with the copies of its code. *)
Definition copy_static_const (ids : list (code_id * code_id))
    (const : static_const) : static_const :=
  match const with
  | Static_const_set_of_closures code value_slots =>
    Static_const_set_of_closures (copy_of ids code) value_slots
  | Static_const_closure_of_set slot closure_symbols function_decls
      value_slots =>
    Static_const_closure_of_set slot closure_symbols
      (copy_decls ids function_decls) value_slots
  | Static_const_block _ _ | Static_const_boxed_number _
  | Static_const_immutable_string _
  | Static_const_immutable_value_array _ =>
    const
  end.

(* The call [ap] with the call kind [kind]. *)
Definition with_call_kind (kind : call_kind) (ap : apply_expr)
    : apply_expr :=
  Apply_expr (ap_callee ap) kind (ap_args ap) (ap_continuation ap)
    (ap_exn_continuation ap) (ap_exn_extra_args ap) (ap_args_arity ap)
    (ap_return_arity ap).

(* Whether one of [code_ids] is code that [ids] copies. *)
Definition names_copied (ids : list (code_id * code_id))
    (code_ids : list code_id) : bool :=
  existsb (fun id => among id (map fst ids)) code_ids.

(* A direct call to one of [symbols] names the new code id if [ids] gives
   it one. A direct call of copied code whose callee is a variable or a
   constant becomes a call of unknown arity. A call of known arity whose
   list names copied code loses its list
   (FlambdaKnownAritySpec.known_arity_forget_statement). Other calls are
   left. *)
Definition copy_call (ids : list (code_id * code_id))
    (symbols : list symbol) (ap : apply_expr) : apply_expr :=
  match ap_call_kind ap with
  | Indirect_unknown_arity | Indirect_known_arity None => ap
  | Indirect_known_arity (Some code_ids) =>
    if names_copied ids code_ids
    then with_call_kind (Indirect_known_arity None) ap
    else ap
  | Direct id =>
    match ap_callee ap with
    | Some (Symbol s) =>
      if among s symbols
      then with_call_kind (Direct (copy_of ids id)) ap
      else ap
    | Some (Var _ | Const _) =>
      match lookup id ids with
      | Some _ => with_call_kind Indirect_unknown_arity ap
      | None => ap
      end
    | None => ap
    end
  end.

(* The rewrite of an expression, a handler, a static binding and code. A
   binding of copied code is followed by one of the same code under the new
   id. The copy has the same older version ([cm_newer_version_of]) as the
   code copied, where the new code of Simplify names the old code; the
   conversion of the test tool gives no code an older version. *)
Fixpoint copy_expr (ids : list (code_id * code_id)) (symbols : list symbol)
    (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (copy_expr ids symbols body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (copy_expr ids symbols body)
  | Let_static bindings body =>
    Let_static (flat_map (copy_binding ids symbols) bindings)
      (copy_expr ids symbols body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (copy_handler ids symbols h)
      (copy_expr ids symbols body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, copy_handler ids symbols h)) handlers)
      (copy_expr ids symbols body)
  | Apply ap => Apply (copy_call ids symbols ap)
  | Apply_cont _ | Switch _ _ | Invalid => e
  end
with copy_handler (ids : list (code_id * code_id)) (symbols : list symbol)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (copy_expr ids symbols handler)
  end
with copy_binding (ids : list (code_id * code_id)) (symbols : list symbol)
    (binding : static_binding) : list static_binding :=
  match binding with
  | Bind_code id c =>
    let c' := copy_code ids symbols c in
    Bind_code id c'
    :: match lookup id ids with
       | Some id' => [Bind_code id' c']
       | None => []
       end
  | Bind_deleted_code _ => [binding]
  | Bind_symbol s const =>
    [Bind_symbol s
       (if among s symbols then copy_static_const ids const else const)]
  end
with copy_code (ids : list (code_id * code_id)) (symbols : list symbol)
    (c : code) : code :=
  match c with
  | Code params my_closure ret exn metadata body =>
    Code params my_closure ret exn metadata (copy_expr ids symbols body)
  end.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* Whether [e] binds no code id of [new], including in its handlers and
   code. A binding of deleted code binds nothing
   (FlambdaSemanticsLetSpec.eval_static_bindings). *)
Fixpoint binds_no_code (new : list code_id) (e : expr) : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => binds_no_code new body
  | Let_static bindings body =>
    forallb (binding_binds_no_code new) bindings && binds_no_code new body
  | Let_cont_non_recursive _ h body =>
    handler_binds_no_code new h && binds_no_code new body
  | Let_cont_recursive handlers body =>
    forallb (fun '(_, h) => handler_binds_no_code new h) handlers
    && binds_no_code new body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => true
  end
with handler_binds_no_code (new : list code_id) (h : continuation_handler)
    : bool :=
  match h with
  | Handler _ _ handler => binds_no_code new handler
  end
with binding_binds_no_code (new : list code_id) (binding : static_binding)
    : bool :=
  match binding with
  | Bind_code id c => negb (among id new) && code_binds_no_code new c
  | Bind_deleted_code _ | Bind_symbol _ _ => true
  end
with code_binds_no_code (new : list code_id) (c : code) : bool :=
  match c with
  | Code _ _ _ _ _ body => binds_no_code new body
  end.

(* The check: the old code ids are distinct, the new ones are distinct,
   and the unit binds none of the new. *)
Definition copy_ok (ids : list (code_id * code_id)) (e : expr) : bool :=
  distinct (map fst ids) && distinct (map snd ids)
  && binds_no_code (map snd ids) e.

(* The unit with copies of its code, by [ids], for the static sets of
   closures that it binds to [symbols], if the check passes. *)
Definition copy_static_code (ids : list (code_id * code_id))
    (symbols : list symbol) (e : expr) : option expr :=
  if copy_ok ids e then Some (copy_expr ids symbols e) else None.

(* [copy_static_code] of each pair of [copies] in turn, where a copy whose
   check fails is left out. *)
Fixpoint with_copies
    (copies : list (list (code_id * code_id) * list symbol)) (e : expr)
    : expr :=
  match copies with
  | [] => e
  | (ids, symbols) :: copies =>
    with_copies copies
      match copy_static_code ids symbols e with
      | Some e' => e'
      | None => e
      end
  end.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* What [copy_static_code] gives refines the unit, run on its own. *)
Definition copy_static_code_program_refines_statement : Prop :=
  ∀ (ids : list (code_id * code_id)) (symbols : list symbol) (e e' : expr),
    copy_static_code ids symbols e = Some e' -> program_refines e e'.

(* The same, for a unit run from its imports. It needs no further premise:
   the imports bind no code, and no import is a closure. *)
Definition copy_static_code_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (ids : list (code_id * code_id))
    (symbols : list symbol) (e e' : expr),
    copy_static_code ids symbols e = Some e' -> unit_refines imports e e'.

(* The same, for a unit followed by an observer: the unit and its
   rewrite are run from the static environment of the imports and a
   continuation environment of observers (FlambdaObserversSpec.observers),
   which the rewrite leaves as they are. *)
Definition copy_static_code_refines_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (slots : list value_slot)
    (ids : list (code_id * code_id)) (symbols : list symbol)
    (conts : cont_env) (e e' : expr),
    copy_static_code ids symbols e = Some e' ->
    observers slots conts ->
    refines (State e [] conts (imports_statics imports) empty_heap no_reads)
      (State e' [] conts (imports_statics imports) empty_heap no_reads).

(* With no copy asked for, [with_copies] leaves the term as it is. *)
Definition with_copies_none_statement : Prop :=
  ∀ e : expr, with_copies [] e = e.

(* The three refinements hold for any list of copies: [with_copies] leaves
   out each copy whose check fails. *)
Definition with_copies_program_refines_statement : Prop :=
  ∀ (copies : list (list (code_id * code_id) * list symbol)) (e : expr),
    program_refines e (with_copies copies e).

Definition with_copies_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (copies : list (list (code_id * code_id) * list symbol)) (e : expr),
    unit_refines imports e (with_copies copies e).

Definition with_copies_refines_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (slots : list value_slot)
    (copies : list (list (code_id * code_id) * list symbol))
    (conts : cont_env) (e : expr),
    observers slots conts ->
    refines (State e [] conts (imports_statics imports) empty_heap no_reads)
      (State (with_copies copies e) [] conts (imports_statics imports)
         empty_heap no_reads).

(* The rewrite, the check and [with_copies] commute with renaming, which
   renames no code id and no symbol. *)
Definition copy_expr_equivariant_statement : Prop :=
  ∀ (r : renaming) (ids : list (code_id * code_id)) (symbols : list symbol)
    (e : expr),
    rename_expr r (copy_expr ids symbols e)
    = copy_expr ids symbols (rename_expr r e).

Definition binds_no_code_equivariant_statement : Prop :=
  ∀ (r : renaming) (new : list code_id) (e : expr),
    binds_no_code new (rename_expr r e) = binds_no_code new e.

Definition with_copies_equivariant_statement : Prop :=
  ∀ (r : renaming) (copies : list (list (code_id * code_id) * list symbol))
    (e : expr),
    rename_expr r (with_copies copies e)
    = with_copies copies (rename_expr r e).

(* ======================================================================== *)
(* One code copied twice                                                    *)
(* ======================================================================== *)

(* The rewrite computed on a small unit. One piece of code, which calls
   itself through [my_closure] by a direct call, is the code of two static
   closures, and the unit calls the second. Simplify may give each closure
   new code of its own; one copy gives a code id one new id, so the two new
   versions are made by two copies in turn. *)
Section Examples.

Let x : variable := 1%positive.
Let my_closure : variable := 2%positive.
Let ret : continuation := 1%positive.
Let exn : continuation := 2%positive.
Let done : continuation := 3%positive.
Let old : code_id := 1%positive.
Let first_new : code_id := 2%positive.
Let second_new : code_id := 3%positive.
Let first_closure : symbol := 1%positive.
Let second_closure : symbol := 2%positive.

Definition copied_arity : arity := [Singleton Value].

(* The code, with [kind] as the call kind of its call of itself. *)
Definition copied_code (kind : call_kind) : code :=
  Code [x] my_closure ret exn
    (make_code_metadata copied_arity copied_arity)
    (Apply
       (Apply_expr (Some (Var my_closure)) kind [Var x] ret exn [] copied_arity
          copied_arity)).

(* The unit, with the bindings of code [code_bindings] and with [first]
   and [second] as the code of the two closures; the call of the second
   closure names [second]. *)
Definition copied_unit (code_bindings : list static_binding)
    (first second : code_id) : expr :=
  Let_static
    (code_bindings
     ++ [Bind_symbol first_closure (Static_const_set_of_closures first []);
         Bind_symbol second_closure (Static_const_set_of_closures second [])])
    (Apply
       (Apply_expr (Some (Symbol second_closure)) (Direct second)
          [Const (Tagged_immediate 0)] done exn [] copied_arity
          copied_arity)).

Definition copied_twice_before : expr :=
  copied_unit [Bind_code old (copied_code (Direct old))] old old.

(* Each closure has a copy of its own, and the call of the second closure
   names the second copy. The call of the code by itself is indirect in the
   code and in the two copies. *)
Definition copied_twice_after : expr :=
  copied_unit
    [Bind_code old (copied_code Indirect_unknown_arity);
     Bind_code second_new (copied_code Indirect_unknown_arity);
     Bind_code first_new (copied_code Indirect_unknown_arity)]
    first_new second_new.

(* Two copies in turn, one for each closure, give [copied_twice_after]. *)
Definition with_copies_twice_statement : Prop :=
  with_copies
    [([(old, first_new)], [first_closure]);
     ([(old, second_new)], [second_closure])]
    copied_twice_before
  = copied_twice_after.

(* One copy that pairs the code with two new ids is not made: its check
   fails, and the unit is left as it is. *)
Definition with_copies_two_in_one_statement : Prop :=
  copy_static_code [(old, first_new); (old, second_new)]
    [first_closure; second_closure] copied_twice_before
  = None
  ∧ with_copies
      [([(old, first_new); (old, second_new)],
        [first_closure; second_closure])]
      copied_twice_before
    = copied_twice_before.

End Examples.
