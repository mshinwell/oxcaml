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

(* A copy of code for the sets of closures that a [Let] makes. Where
   Simplify has given such a set new code, the term before is given a
   copy of the old code under the new ids, and the [Let] uses the copy.

   This file is to be reviewed: [copy_named], [copy_lets_expr],
   [copy_lets_in_code] and [copy_let_code], against what Simplify does
   (below); the two tests that [copy_let_code] makes of the unit and
   the one that it makes of the copy ([copies_apart]); and the
   statements, the last two of which are the rewrite computed on
   a small unit. [with_let_copies] is extracted and run by the
   validation of middle_end/flambda2/tests/semantics/, in the term
   that FlambdaValidateCopyingSpec.before_copied makes of the term
   before; no function of FlambdaValidateSpec.v calls it.

   What Simplify does. It gives new code to every set of closures that
   it simplifies (FlambdaCopyCodeSpec.v has the places in the compiler).
   A set met twice, in a function that stays and in an inlined copy of
   its body, gets two newer versions of its code; where the closure of
   the copy stays a [Let], that [Let] uses a new code id in the term after.

   When its tests pass, [copy_let_code] applies
   FlambdaCopyCodeSpec.copy_static_code, then has the [Let]s at the paths
   given make their closures of the copies. Refinement here compares exit
   values and heaps by equality, not up to locations as in decision D40,
   so a closure with a new code id at an exit, or in the heap at the
   exit, can tell the runs apart. The tests, those
   of a lifting to a symbol, are that every exit gives only symbols and
   constants (FlambdaLiftSpec.exits_plain_fine) and that the run executes
   no primitive of the heap (FlambdaHeapFreeSpec.free_of_heap_fine,
   decision D65); a third, [copies_apart], is of the copy. Physical
   equality has no value on two allocated values
   (FlambdaPrimitiveSpec.eval_phys_equal), so it cannot tell a closure of
   the copy from one of the old code.

   The statements say that the result of this normalisation refines the
   unit run on its own and from its imports, whatever copies are given,
   and that the rewrite commutes with renaming. The README.md of
   middle_end/flambda2/rocq/ explains these terms.

   The proofs are in FlambdaCopyLetsProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaUnusedStaticsSpec
  FlambdaImportsSpec FlambdaLiftSpec FlambdaHeapFreeSpec
  FlambdaCopyCodeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The [Let]s given make their closures of the copies                       *)
(* ======================================================================== *)

(* A set of closures, or a closure of a set, with the copy of each of
   its code ids (FlambdaCopyCodeSpec.copy_of: the id itself where [ids]
   gives it no copy). Any other defining expression is left as it is. *)
Definition copy_named (ids : list (code_id * code_id)) (d : named) : named :=
  match d with
  | Set_of_closures code value_slots =>
    Set_of_closures (copy_of ids code) value_slots
  | Closure_of_set slot function_decls value_slots =>
    Closure_of_set slot (copy_decls ids function_decls) value_slots
  | Simple _ | Prim _ _ | Project_value_slot _ _
  | Project_value_slot_from _ _ _ | Project_function_slot _ _ _ =>
    d
  end.

(* [copy_named] applied to the [Let]s of [e] that stand at the paths
   [lets]. [at_path] is the path of [e], as in FlambdaLiftSpec.lift_expr.
   Static bindings, and so bodies of code, are not entered. *)
Fixpoint copy_lets_expr (ids : list (code_id * code_id)) (lets : list path)
    (at_path : path) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind (if among at_path lets then copy_named ids d else d)
      (copy_lets_expr ids lets (xO at_path) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (copy_lets_expr ids lets (xO at_path) body)
  | Let_static bindings body =>
    Let_static bindings (copy_lets_expr ids lets (xO at_path) body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (copy_lets_handler ids lets (xI at_path) h)
      (copy_lets_expr ids lets (xO at_path) body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (rec_handlers_map (copy_lets_handler ids lets) (xI at_path) handlers)
      (copy_lets_expr ids lets (xO at_path) body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with copy_lets_handler (ids : list (code_id * code_id)) (lets : list path)
    (at_path : path) (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (copy_lets_expr ids lets at_path handler)
  end.

(* The same in the body of a piece of code that [in_code] names by its
   code id, at the paths that it gives for that code, from [root]. So the
   body of a copy is entered only if [in_code] names the new id. *)
Definition copy_lets_binding (ids : list (code_id * code_id))
    (in_code : list (code_id * list path)) (binding : static_binding)
    : static_binding :=
  match binding with
  | Bind_code id (Code params my_closure ret exn metadata body) =>
    match lookup id in_code with
    | Some lets =>
      Bind_code id
        (Code params my_closure ret exn metadata
           (copy_lets_expr ids lets root body))
    | None => binding
    end
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end.

(* [copy_lets_binding] applied to every static binding of the unit
   outside code, including those in handlers. Bodies of code are not
   searched: the code of a well-formed unit binds nothing static. *)
Fixpoint copy_lets_in_code (ids : list (code_id * code_id))
    (in_code : list (code_id * list path)) (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (copy_lets_in_code ids in_code body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (copy_lets_in_code ids in_code body)
  | Let_static bindings body =>
    Let_static (map (copy_lets_binding ids in_code) bindings)
      (copy_lets_in_code ids in_code body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (copy_lets_in_code_handler ids in_code h)
      (copy_lets_in_code ids in_code body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, copy_lets_in_code_handler ids in_code h))
         handlers)
      (copy_lets_in_code ids in_code body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with copy_lets_in_code_handler (ids : list (code_id * code_id))
    (in_code : list (code_id * list path)) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (copy_lets_in_code ids in_code handler)
  end.

(* ======================================================================== *)
(* One copy for [Let]s, and the copies in turn                              *)
(* ======================================================================== *)

(* What one copy is given: pairs of an old code id and its new one; the
   symbols of the static sets of closures that take the new ids, as for
   FlambdaCopyCodeSpec.copy_static_code; the paths of the [Let]s outside
   code that take them; and code ids, each with such paths in its body. *)
Definition let_copy : Type :=
  (list (code_id * code_id) * list symbol
   * (list path * list (code_id * list path)))%type.

(* No code id that is given a copy is among the new ones: no pair
   asks for the copy of a copy. *)
(* CR mshinwell: this is a limit of the proof, and is not known to be
   a condition of the rewrite. Where [ids] pairs a code id with a
   second and the second with a third, a [Let] that makes a closure
   of the second is given the third, which nothing binds:
   FlambdaCopyCodeSpec.copy_static_code binds the second, as the copy
   of the first, and no copy of it, the unit binding none of the new
   ids. In the unit that closure cannot be called, the second not
   being bound there; in the unit with its static copies, which the
   proof goes by, it can. A pair whose old code id is among the new
   ones copies no code, for the same reason, so a caller loses
   nothing by leaving such a pair out. The test is of the whole
   list: where one pair fails it the rewrite is the identity, and
   the copies that the other pairs ask for are not made either. *)
Definition copies_apart (ids : list (code_id * code_id)) : bool :=
  forallb (fun id => negb (among id (map snd ids))) (map fst ids).

(* The unit with one copy, if the unit passes [exits_plain_fine],
   [free_of_heap_fine] and the check of
   FlambdaCopyCodeSpec.copy_static_code, and the copy passes
   [copies_apart]; otherwise the unit as it is. *)
Definition copy_let_code (copy : let_copy) (e : expr) : expr :=
  let '(ids, symbols, (lets, in_code)) := copy in
  if exits_plain_fine e && free_of_heap_fine e && copies_apart ids
  then
    match copy_static_code ids symbols e with
    | Some e' =>
      copy_lets_in_code ids in_code (copy_lets_expr ids lets root e')
    | None => e
    end
  else e.

(* Each of the copies given, in turn. The paths of a copy are paths in
   the term that the earlier copies give, where every [Let] stands where
   it stood. *)
Fixpoint with_let_copies (copies : list let_copy) (e : expr) : expr :=
  match copies with
  | [] => e
  | copy :: copies => with_let_copies copies (copy_let_code copy e)
  end.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* What [copy_let_code] gives refines the unit run on its own. There is
   no premise: where a test fails, the result is the unit. *)
Definition copy_let_code_program_refines_statement : Prop :=
  ∀ (copy : let_copy) (e : expr), program_refines e (copy_let_code copy e).

(* The same, run from the imports of the unit. There is no premise
   either: the imports bind no code, and no import is a closure. *)
Definition copy_let_code_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (copy : let_copy) (e : expr),
    unit_refines imports e (copy_let_code copy e).

(* With no copy asked for, the term is as it was. *)
Definition with_let_copies_none_statement : Prop :=
  ∀ e : expr, with_let_copies [] e = e.

(* The two refinement statements above, for [with_let_copies]. *)
Definition with_let_copies_program_refines_statement : Prop :=
  ∀ (copies : list let_copy) (e : expr),
    program_refines e (with_let_copies copies e).

Definition with_let_copies_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (copies : list let_copy)
    (e : expr),
    unit_refines imports e (with_let_copies copies e).

(* The rewrite commutes with renaming. A renaming renames no code id
   and no symbol and keeps every [Let] at its path. *)
Definition copy_let_code_equivariant_statement : Prop :=
  ∀ (r : renaming) (copy : let_copy) (e : expr),
    rename_expr r (copy_let_code copy e) = copy_let_code copy (rename_expr r e).

Definition with_let_copies_equivariant_statement : Prop :=
  ∀ (r : renaming) (copies : list let_copy) (e : expr),
    rename_expr r (with_let_copies copies e)
    = with_let_copies copies (rename_expr r e).

(* ======================================================================== *)
(* One [Let] copied, and one unit left as it is                             *)
(* ======================================================================== *)

(* The rewrite on a small unit. One piece of code is the code of two
   closures, each made by a [Let]; the unit calls the first closure by a
   direct call and exits with a constant. The copy is asked for the first
   [Let], by its path: the static binding of the code is at the root, and
   the [Let] is its body. *)
Section Examples.

Let x : variable := 1%positive.
Let my_closure : variable := 2%positive.
Let first_made : variable := 3%positive.
Let second_made : variable := 4%positive.
Let result : variable := 5%positive.
Let ret : continuation := 1%positive.
Let exn : continuation := 2%positive.
Let done : continuation := 3%positive.
Let failed : continuation := 4%positive.
Let returned : continuation := 5%positive.
Let old : code_id := 1%positive.
Let new : code_id := 2%positive.

Definition let_copied_arity : arity := [Singleton Value].

(* The code: it returns its argument. *)
Definition let_copied_code : code :=
  Code [x] my_closure ret exn
    (make_code_metadata let_copied_arity let_copied_arity)
    (Apply_cont (Apply_cont_expr ret [Var x] None)).

(* The unit, given the bindings of code, the code of each of the two
   closures, the kind of the call of the first, and what the unit exits
   with. *)
Definition let_copied_unit (code_bindings : list static_binding)
    (first second : code_id) (kind : call_kind) (exits_with : simple)
    : expr :=
  Let_static code_bindings
    (Let first_made Value (Set_of_closures first [])
       (Let second_made Value (Set_of_closures second [])
          (Let_cont_non_recursive returned
             (Handler [result] (make_handler_metadata [Value])
                (Apply_cont (Apply_cont_expr done [exits_with] None)))
             (Apply
                (Apply_expr (Some (Var first_made)) kind
                   [Const (Tagged_immediate 0)] returned failed []
                   let_copied_arity let_copied_arity))))).

Definition let_copied_before (exits_with : simple) : expr :=
  let_copied_unit [Bind_code old let_copied_code] old old (Direct old)
    exits_with.

(* The copy for the first [Let], whose path is that of the body of the
   term. *)
Definition let_copied_copy : let_copy :=
  ([(old, new)], [], ([xO root], [])).

(* The code gets a copy, the first [Let] makes its closure of the copy
   and the second of the old code, and the call of the first, whose
   callee is no symbol, becomes indirect. *)
Definition copy_let_code_one_let_statement : Prop :=
  copy_let_code let_copied_copy
    (let_copied_before (Const (Tagged_immediate 0)))
  = let_copied_unit
      [Bind_code old let_copied_code; Bind_code new let_copied_code] new old
      Indirect_unknown_arity (Const (Tagged_immediate 0)).

(* The same unit, but exiting with the first closure: the test of the
   exits fails, and the unit is left as it is. *)
Definition copy_let_code_exit_with_closure_statement : Prop :=
  copy_let_code let_copied_copy (let_copied_before (Var first_made))
  = let_copied_before (Var first_made).

End Examples.
