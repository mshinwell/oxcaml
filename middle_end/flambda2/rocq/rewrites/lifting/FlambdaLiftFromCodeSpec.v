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

(* Lifting constants out of the bodies of functions.

   This file is to be reviewed: [closed_named], [lifted_out],
   [lift_from_code], [lifted_out_bindings], [once_each] and
   [put_once_each], against what Simplify does (below);
   [lift_from_code_unit], which is extracted and run by the validation
   of middle_end/flambda2/tests/semantics/; and the statements, the
   last two of which are the rewrite computed on two small units: one
   symbol given to two [Let]s of two bodies that make the same block,
   and to two that do not.

   What Simplify does. Simplify lifts a closure, an immutable block, a boxed
   number or an immutable array made of symbols and constants out of a
   function body too (FlambdaLiftSpec.v has the conditions), and binds its
   symbol at toplevel, around the code. FlambdaLiftSpec.lift_expr binds it
   where the [Let] stands. A call of code whose body binds something static
   is undefined.

   The caller guesses the paths of [Let]s in the bodies of code, handlers of
   recursive continuations included, and their targets. Where the defining
   expression passes [closed_named] and FlambdaLiftSpec.lift_named accepts
   the target, [lift_from_code] puts the bindings that [lift_named] gives
   before the code in its group and makes the [Let] an alias of the symbol
   that it gives. The guess is not trusted.

   Two [Let]s may be given one symbol, as Simplify may do where inlining has
   made two [Let]s of one closure that captures nothing. Across the code of
   one group, a lifted binding is left out if an earlier lifted one binds the
   same symbol to the same constant ([put_once_each]); with any other symbol
   bound twice the result is not a well-formed unit. What is lifted has no
   identity: physical equality has no value on two allocated values (D19).

   [lift_from_code_unit] lifts only in a unit that passes
   FlambdaLiftSpec.exits_plain_fine and FlambdaHeapFreeSpec.free_of_heap_fine
   (either check can pass on the part outside code when that part makes no
   calls: decision D65) and whose result is a well-formed unit. The result
   refines the unit run on its own, and from its imports if it binds no name
   that they bind; the rewrite commutes with renaming. The README.md of
   middle_end/flambda2/rocq/ explains these terms. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaWellFormedSpec
  FlambdaUnusedStaticsSpec FlambdaImportsSpec FlambdaHeapFreeSpec
  FlambdaLiftSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is lifted out                                                       *)
(* ======================================================================== *)

(* A defining expression that makes something and mentions no variable:
   its arguments, or its value slots, are symbols and constants. *)
Definition closed_named (d : named) : bool :=
  match d with
  | Prim _ args => forallb plain_simple args
  | Set_of_closures _ value_slots
  | Closure_of_set _ _ value_slots =>
    forallb (fun slot => plain_simple (snd slot)) value_slots
  | Simple _ | Project_value_slot _ _ | Project_value_slot_from _ _ _
  | Project_function_slot _ _ _ =>
    false
  end.

(* The bindings and the symbol that stand for the [Let] of [d] at [at_path]:
   None if the guess has nothing for the path, if [d] mentions a variable,
   or if [lift_named] refuses [d] at the target guessed. *)
Definition lifted_out (lets : list (path * lift_to)) (at_path : path)
    (d : named) : option (list static_binding * symbol) :=
  match lookup at_path lets with
  | Some target => if closed_named d then lift_named target d else None
  | None => None
  end.

(* The guess: for a code id, the [Let]s of the body of its code to lift
   out, by their paths in the body. *)
Definition lets_in_code : Type :=
  list (code_id * list (path * lift_to)).

Definition lets_of (K : lets_in_code) (id : code_id)
    : list (path * lift_to) :=
  match lookup id K with
  | Some lets => lets
  | None => []
  end.

(* The static bindings that stand for the [Let]s of [e] that are lifted out,
   in the order of FlambdaLiftSpec.lift_expr: the body of a [Let_cont]
   before its handlers. *)
Fixpoint lifted_out_bindings (lets : list (path * lift_to)) (at_path : path)
    (e : expr) : list static_binding :=
  match e with
  | Let _ _ d body =>
    match lifted_out lets at_path d with
    | Some (bindings, _) => bindings
    | None => []
    end
    ++ lifted_out_bindings lets (xO at_path) body
  | Let_set_of_closures _ _ _ body =>
    lifted_out_bindings lets (xO at_path) body
  | Let_static _ body => lifted_out_bindings lets (xO at_path) body
  | Let_cont_non_recursive _ h body =>
    lifted_out_bindings lets (xO at_path) body
    ++ handler_lifted_out_bindings lets (xI at_path) h
  | Let_cont_recursive handlers body =>
    lifted_out_bindings lets (xO at_path) body
    ++ rec_handlers_bindings (handler_lifted_out_bindings lets) (xI at_path)
         handlers
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with handler_lifted_out_bindings (lets : list (path * lift_to))
    (at_path : path) (h : continuation_handler) : list static_binding :=
  match h with
  | Handler _ _ handler => lifted_out_bindings lets at_path handler
  end.

(* Two bindings of one symbol to the same constant. *)
Definition same_binding (binding binding' : static_binding) : bool :=
  match binding, binding' with
  | Bind_symbol s const, Bind_symbol s' const' =>
    Pos.eqb s s' && if static_const_eq_dec const const' then true else false
  | (Bind_code _ _ | Bind_deleted_code _ | Bind_symbol _ _), _ => false
  end.

(* [bindings] without each binding that is the same as one of [seen] or as
   one before it: two [Let]s that are given one symbol and make the same
   constant have one binding. *)
Fixpoint once_each (seen bindings : list static_binding)
    : list static_binding :=
  match bindings with
  | [] => []
  | binding :: rest =>
    if existsb (same_binding binding) seen then once_each seen rest
    else binding :: once_each (binding :: seen) rest
  end.

(* The bindings of a group, rewritten. [parts] gives, for each binding in
   turn, the bindings lifted out of its code and the binding rewritten. A
   lifted binding is put before its code unless it is the same as one of
   [seen] or an earlier lifted one; the bindings of the group stay. *)
Fixpoint put_once_each (seen : list static_binding)
    (parts : list (list static_binding * static_binding))
    : list static_binding :=
  match parts with
  | [] => []
  | (lifted, binding) :: rest =>
    let put := once_each seen lifted in
    put ++ binding :: put_once_each (put ++ seen) rest
  end.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* [e], at path [at_path], with each [Let] at a path of [lets] made an alias
   where [lifted_out] gives a symbol, and every group of static bindings
   rewritten by [put_once_each], with the [Let]s that [K] gives for its
   code. [binding_lift_from_code] rewrites one binding. *)
Fixpoint lift_from_code (K : lets_in_code) (lets : list (path * lift_to))
    (at_path : path) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    let body := lift_from_code K lets (xO at_path) body in
    match lifted_out lets at_path d with
    | Some (_, s) => Let x kind (Simple (Symbol s)) body
    | None => Let x kind d body
    end
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (lift_from_code K lets (xO at_path) body)
  | Let_static bindings body =>
    Let_static
      (put_once_each [] (map (binding_lift_from_code K) bindings))
      (lift_from_code K lets (xO at_path) body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (handler_lift_from_code K lets (xI at_path) h)
      (lift_from_code K lets (xO at_path) body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (rec_handlers_map (handler_lift_from_code K lets) (xI at_path) handlers)
      (lift_from_code K lets (xO at_path) body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with handler_lift_from_code (K : lets_in_code)
    (lets : list (path * lift_to)) (at_path : path)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (lift_from_code K lets at_path handler)
  end
with binding_lift_from_code (K : lets_in_code)
    (binding : static_binding) : list static_binding * static_binding :=
  match binding with
  | Bind_code id (Code params my_closure ret exn metadata body) =>
    ( lifted_out_bindings (lets_of K id) root body,
      Bind_code id
        (Code params my_closure ret exn metadata
           (lift_from_code K (lets_of K id) root body)) )
  | Bind_deleted_code _ | Bind_symbol _ _ => ([], binding)
  end.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* The unit lifted, if it passes FlambdaLiftSpec.exits_plain_fine and
   FlambdaHeapFreeSpec.free_of_heap_fine and the result is a well-formed
   unit. The heap guard is a limit: the CR at FlambdaLiftSpec.lift_unit. *)
Definition lift_from_code_unit (u : unit_interface) (K : lets_in_code)
    (e : expr) : option expr :=
  let lifted := lift_from_code K [] root e in
  if
    exits_plain_fine e
    && free_of_heap_fine e
    && well_formed_unit u lifted
  then Some lifted
  else None.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* What [lift_from_code_unit] gives refines the unit, run on its own. Where
   the unit runs a [Let] that is undefined, such as a block with a field that
   is a symbol bound to nothing (decision D8), the refinement asks nothing
   more. *)
Definition lift_from_code_unit_program_refines_statement : Prop :=
  ∀ (u : unit_interface) (K : lets_in_code) (e e' : expr),
    lift_from_code_unit u K e = Some e' -> program_refines e e'.

(* The same for a unit run from its imports. A symbol that the guess gives
   to a [Let] and that is an import would be bound twice. *)
Definition lift_from_code_unit_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (u : unit_interface)
    (K : lets_in_code) (e e' : expr),
    lift_from_code_unit u K e = Some e' ->
    (* CR-someday mshinwell: [static_names_free_in] leaves out a result
       that binds a name of the imports, even in a binding that no run
       reaches. *)
    static_names_free_in (imports_statics imports) e' = true ->
    unit_refines imports e e'.

(* The rewrite commutes with renaming of variables and continuations, in
   code too: a [Let] is named by its path, and its defining expression, if
   it is lifted out, mentions no variable. *)
Definition lifted_out_bindings_equivariant_statement : Prop :=
  ∀ (r : renaming) (lets : list (path * lift_to)) (at_path : path)
    (e : expr),
    lifted_out_bindings lets at_path (rename_expr r e)
    = lifted_out_bindings lets at_path e.

Definition lift_from_code_equivariant_statement : Prop :=
  ∀ (r : renaming) (K : lets_in_code) (lets : list (path * lift_to))
    (at_path : path) (e : expr),
    rename_expr r (lift_from_code K lets at_path e)
    = lift_from_code K lets at_path (rename_expr r e).

(* ======================================================================== *)
(* The rewrite computed on two small units                                  *)
(* ======================================================================== *)

(* In each unit one group binds two pieces of code, [first] and
   [second]. The body of each makes a block of two constants by the
   [Let] at its root and returns a constant; the guess gives the two
   [Let]s the one symbol [shared]. *)
Section Examples.

Let x : variable := 1%positive.
Let my_closure : variable := 2%positive.
Let made : variable := 3%positive.
Let y : variable := 4%positive.
Let my_closure' : variable := 5%positive.
Let made' : variable := 6%positive.
Let ret : continuation := 1%positive.
Let exn : continuation := 2%positive.
Let ret' : continuation := 3%positive.
Let exn' : continuation := 4%positive.
Let done : continuation := 5%positive.
Let raised : continuation := 6%positive.
Let first : code_id := 1%positive.
Let second : code_id := 2%positive.
Let shared : symbol := 1%positive.

Definition two_bodies_arity : arity := [Singleton Value].

Definition two_bodies_block (n : Z) : named :=
  Prim (Variadic (Make_block (Block_kind_values 0)))
    [Const (Tagged_immediate 1); Const (Tagged_immediate n)].

(* The code [first], with the defining expression given for its
   [Let]. *)
Definition two_bodies_first (d : named) : code :=
  Code [x] my_closure ret exn
    (make_code_metadata two_bodies_arity two_bodies_arity)
    (Let made Value d
       (Apply_cont (Apply_cont_expr ret [Const (Tagged_immediate 0)] None))).

(* The code [second], the same under other names. *)
Definition two_bodies_second (d : named) : code :=
  Code [y] my_closure' ret' exn'
    (make_code_metadata two_bodies_arity two_bodies_arity)
    (Let made' Value d
       (Apply_cont
          (Apply_cont_expr ret' [Const (Tagged_immediate 0)] None))).

(* The unit: [first] makes the block of 1 and 2, and [second] the
   block of 1 and [n]. *)
Definition two_bodies_unit (n : Z) : expr :=
  Let_static
    [Bind_code first (two_bodies_first (two_bodies_block 2));
     Bind_code second (two_bodies_second (two_bodies_block n))]
    (Apply_cont (Apply_cont_expr done [Const (Tagged_immediate 0)] None)).

(* The guess: the [Let] at the root of each body, to [shared]. *)
Definition two_bodies_guess : lets_in_code :=
  [(first, [(root, Lift_to_symbol shared)]);
   (second, [(root, Lift_to_symbol shared)])].

(* Where the two [Let]s make the same block, [shared] is bound to it
   once, before [first], and both [Let]s are aliases of it. *)
Definition lift_from_code_two_bodies_statement : Prop :=
  lift_from_code_unit (Unit_interface done raised) two_bodies_guess
    (two_bodies_unit 2)
  = Some
      (Let_static
         [Bind_symbol shared
            (Static_const_block 0
               [Const (Tagged_immediate 1); Const (Tagged_immediate 2)]);
          Bind_code first (two_bodies_first (Simple (Symbol shared)));
          Bind_code second (two_bodies_second (Simple (Symbol shared)))]
         (Apply_cont
            (Apply_cont_expr done [Const (Tagged_immediate 0)] None))).

(* Where they make two different blocks, [shared] would be bound twice,
   and [lift_from_code_unit] gives nothing. *)
Definition lift_from_code_two_blocks_statement : Prop :=
  lift_from_code_unit (Unit_interface done raised) two_bodies_guess
    (two_bodies_unit 3)
  = None.

End Examples.
